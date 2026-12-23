#!/usr/bin/env python3
"""Tests of the module builder and the sBPF compiler, end to end.

    lake build && python3 tests/test_emit_sbpf.py [--seeds N] [--count N] [--spirv-val PATH] [--device NAME]

* `leanspv-emit --suite`: every module passes `spirv-val` (Vulkan 1.2 for SPIR-V 1.5, Vulkan 1.3 for 1.6)
  and `leanspv-inspect`, and no type is declared twice;
* `leanspv-emit --diff`: random programs, compiled, run under the SIMT-Step semantics and compared with
  `Sbpf.eval`; their modules pass both validators too;
* `leanspv-emit --flat`: flat programs with arbitrary jumps, calls and accesses of 1 to 8 bytes, among them loops with
  two entries, backward and crossing jumps, recursion and code that is never reached. The structured program is compared with the flat machine, and then treated like
  the programs above. Every module the compiler returns has been lifted again and compared with its program;
* `leanspv-emit --compile`: many more random flat programs, only compiled. The compiler may refuse none;
* the same modules, run on a Vulkan driver, leave the buffer `Sbpf.eval` predicts;
* damaged inputs to these checks are noticed.

`spirv-val` and a Vulkan device are optional; the summary says when they are missing. `--require-all`
makes that a failure.
"""
import argparse, concurrent.futures as cf, json, os, pathlib, shutil, struct, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
BIN = ROOT / ".lake/build/bin"
RUNNER = ROOT / "tests/vulkan_run.py"
failures, checks, skipped = [], 0, []


def check(ok, what):
    global checks
    checks += 1
    if not ok:
        failures.append(what)


def run(*args, timeout=600):
    return subprocess.run([str(a) for a in args], capture_output=True, text=True, timeout=timeout)


def instructions(path):
    words = struct.unpack(f"<{path.stat().st_size // 4}I", path.read_bytes())
    pos = 5
    while pos < len(words):
        n = words[pos] >> 16
        yield words[pos] & 0xFFFF, words[pos + 1:pos + n]
        pos += n


def types_unique(path):
    """Each `OpType*` (19 to 39) occurs once with given operands. Structures may legally repeat."""
    seen = [(op, ws[1:]) for op, ws in instructions(path) if 19 <= op <= 39 and op != 30]
    return len(seen) == len(set(seen))


def validate(files, val, pool):
    p = run(BIN / "leanspv-inspect", "--json", *files)
    rows = {r["file"]: r for r in map(json.loads, p.stdout.splitlines())}
    for f in files:
        r = rows.get(str(f), {})
        check(r.get("ok") and r.get("roundTrip"), f"leanspv-inspect refuses {f.name}: {r.get('error')}")
        check(types_unique(f), f"{f.name}: a type is declared twice")
    if val:
        env = lambda f: "vulkan1.3" if f.read_bytes()[4:8] == b"\0\6\1\0" else "vulkan1.2"
        for f, r in zip(files, pool.map(lambda f: run(val, "--target-env", env(f), f), files)):
            check(r.returncode == 0, f"spirv-val refuses {f.name}: {r.stdout}{r.stderr}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seeds", type=int, default=6)
    ap.add_argument("--count", type=int, default=4)
    ap.add_argument("--flat-count", type=int, default=6, help="random flat programs per seed")
    ap.add_argument("--compile-count", type=int, default=40, help="random flat programs per seed that are only compiled")
    ap.add_argument("--spirv-val", default=shutil.which("spirv-val"))
    ap.add_argument("--device", action="append", help="run on this device (repeatable); default: the first usable")
    ap.add_argument("--require-all", action="store_true")
    args = ap.parse_args()
    if not args.spirv_val:
        skipped.append("spirv-val")
    with tempfile.TemporaryDirectory() as tmp, cf.ThreadPoolExecutor(min(6, os.cpu_count() or 1)) as pool:
        tmp = pathlib.Path(tmp)
        demo = tmp / "demo.spv"
        check(run(BIN / "leanspv-emit", "--sbpf-demo", demo).returncode == 0, "--sbpf-demo")
        p = run(BIN / "leanspv-emit", "--suite", tmp / "suite")
        check(p.returncode == 0, f"--suite: {p.stderr}")
        suite = sorted((tmp / "suite").glob("*.spv"))
        check(len(suite) >= 61, f"only {len(suite)} modules in the suite")
        dirs = [tmp / f"seed{i}" for i in range(1, args.seeds + 1)]
        jobs = [pool.submit(run, BIN / "leanspv-emit", "--diff", i, args.count, d) for i, d in enumerate(dirs, 1)]
        flat_dirs = [tmp / f"flat{i}" for i in range(args.seeds + 1)]
        flat_jobs = [pool.submit(run, BIN / "leanspv-emit", "--flat", i, args.flat_count if i else 0, d)
                     for i, d in enumerate(flat_dirs)]
        for i, j in enumerate(jobs, 1):
            r = j.result()
            check(r.returncode == 0, f"--diff {i}: {r.stderr[:1500]}")
            print(f"seed {i}: {r.stdout.strip()}")
        compile_dirs = [tmp / f"compile{i}" for i in range(1, args.seeds + 1)]
        compile_jobs = [pool.submit(run, BIN / "leanspv-emit", "--compile", i, args.compile_count, d)
                        for i, d in enumerate(compile_dirs, 1)]
        dispatched = 0
        for i, j in enumerate(flat_jobs):
            r = j.result()
            check(r.returncode == 0, f"--flat {i}: {r.stderr[:1500]}")
            print(f"flat {i}: {r.stdout.strip()}")
            dispatched += int(r.stdout.split(" flat programs, ")[1].split()[0]) if r.returncode == 0 else 0
        check(dispatched > 0, "no random flat program needed a dispatch loop")
        for i, j in enumerate(compile_jobs, 1):
            r = j.result()
            check(r.returncode == 0, f"--compile {i}: {r.stderr[:1500]}")
            print(f"compile {i}: {r.stdout.strip()}")
        dirs += flat_dirs
        files = [demo, *suite, *(f for d in dirs + compile_dirs for f in sorted(d.glob("*.spv")))]
        validate(files, args.spirv_val, pool)

        for device in args.device or [None]:
            opts = ["--device", device] if device else []
            rs = [run(sys.executable, RUNNER, d, *opts) for d in dirs]
            if any(r.returncode == 3 for r in rs):
                skipped.append(f"Vulkan device {device or ''}: {rs[0].stdout.strip()}")
                continue
            for d, r in zip(dirs, rs):
                check(r.returncode == 0, f"{d.name} on a driver: {r.stdout[-1500:]}{r.stderr[-1500:]}")
                print(r.stdout.strip().splitlines()[-1] if r.stdout.strip() else "no output")
            # a wrong expectation, and a wrong shader (OpISub becomes OpIAdd), must both be noticed
            bad = tmp / "bad"
            shutil.copytree(dirs[0], bad, dirs_exist_ok=True)
            out = bad / "sbpf_loop.out"
            data = bytearray(out.read_bytes())
            data[0] ^= 1
            out.write_bytes(data)
            check(run(sys.executable, RUNNER, bad, *opts).returncode == 1, "a wrong expected buffer went unnoticed")
            shutil.copy(dirs[0] / "sbpf_loop.out", out)
            shader = bad / "sbpf_loop.spv"
            code = shader.read_bytes()
            sub, add = struct.pack("<I", 5 << 16 | 130), struct.pack("<I", 5 << 16 | 128)
            check(sub in code, "no OpISub to damage")
            shader.write_bytes(code.replace(sub, add))
            check(run(sys.executable, RUNNER, bad, *opts).returncode == 1, "a wrong shader went unnoticed")

    if args.require_all:
        for s in skipped:
            check(False, f"missing: {s}")
    for f in failures:
        print(f"FAIL {f}", file=sys.stderr)
    note = f"; NOT RUN for want of: {', '.join(skipped)}" if skipped else ""
    print(f"test_emit_sbpf: {checks - len(failures)}/{checks} checks passed, {len(files)} modules{note}")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
