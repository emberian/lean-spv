#!/usr/bin/env python3
"""Compare refusals of `leanspv-inspect` with `spirv-val` on random mutants of real modules.

    python3 tests/fuzz_against_spirv_val.py --exe <leanspv-inspect> [--count N] [--seed S] <file.spv>...

`spirv-val` checks far more (types, dominance, limits), so the claim tested is one-sided: every
mutant that `spirv-val` accepts must be accepted here too, and every decoded mutant must round-trip.
Mutations keep to words and whole instructions, so most mutants reach the later checks.
"""
import argparse, collections, concurrent.futures, json, pathlib, random, re, struct, subprocess, sys, tempfile


def instructions(words):
    pos = 5
    while pos < len(words):
        yield pos, words[pos] >> 16
        pos += words[pos] >> 16


def mutate(rng, words):
    w, insts = list(words), list(instructions(words))
    (a, n), (b, k) = rng.choice(insts), rng.choice(insts)
    kind = rng.choice(["word", "small", "id", "delete", "duplicate", "swap", "move", "capability"])
    if kind in ("word", "small", "id"):
        i = rng.randrange(a, a + n)
        w[i] = {"word": w[i] ^ 1 << rng.randrange(32), "small": rng.randrange(64), "id": rng.randrange(w[3] + 2)}[kind]
    elif kind == "capability":  # drop one OpCapability, or exchange its operand
        c, _ = rng.choice([i for i in insts if words[i[0]] & 0xFFFF == 17])
        if rng.random() < 0.5:
            del w[c:c + 2]
        else:
            w[c + 1] = rng.choice([1, 2, 6, 9, 10, 11, 12, 22, 39, 61, 64, 4433, 4434, 5345, 5347])
    elif kind == "delete":
        del w[a:a + n]
    elif kind == "duplicate":
        w[a:a] = words[b:b + k]
    elif kind == "swap":
        nxt = words[a + n:a + n + (words[a + n] >> 16)] if a + n < len(words) else []
        w[a:a + n + len(nxt)] = nxt + words[a:a + n]
    else:
        inst = words[a:a + n]
        del w[a:a + n]
        at = b if b < a else b - n if b > a else a
        w[at:at] = inst
    return kind, w


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--exe", required=True)
    ap.add_argument("--count", type=int, default=2000)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--env", default="spv1.6", help="target environment of spirv-val")
    ap.add_argument("--vulkan", action="store_true", help="pass --vulkan, and compare with --env vulkan1.3")
    ap.add_argument("files", nargs="+", type=pathlib.Path)
    ap.add_argument("--vulkan-full", action="store_true", help="pass --vulkan-full, and compare with --env vulkan1.3")
    a = ap.parse_args()
    flags = ["--vulkan-full"] if a.vulkan_full else ["--vulkan"] if a.vulkan else []
    if flags:
        a.env = "vulkan1.3"
    rng = random.Random(a.seed)
    seeds = [list(struct.unpack(f"<{p.stat().st_size // 4}I", p.read_bytes())) for p in a.files]
    with tempfile.TemporaryDirectory() as tmp:
        mutants = []
        for i in range(a.count):
            kind, w = mutate(rng, rng.choice(seeds))
            p = pathlib.Path(tmp) / f"{i}-{kind}.spv"
            p.write_bytes(struct.pack(f"<{len(w)}I", *w))
            mutants.append(p)

        def ours(ps):
            out = subprocess.run([a.exe, "--json", *flags, *map(str, ps)], capture_output=True, text=True).stdout
            return [json.loads(l) for l in out.splitlines()]

        def theirs(p):
            r = subprocess.run(["spirv-val", "--target-env", a.env, str(p)], capture_output=True, text=True, errors="replace")
            return r.returncode == 0, (r.stderr + r.stdout).split("\n")[0]

        with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
            reference = list(pool.map(theirs, mutants))
            got = [r for rs in pool.map(ours, [mutants[i:i + 100] for i in range(0, a.count, 100)]) for r in rs]
        assert len(got) == a.count
        tally, bad, lenient, caps = collections.Counter(), 0, collections.Counter(), collections.Counter()
        for p, g, (ok, message) in zip(mutants, got, reference):
            tally[("accept" if g["ok"] else "refuse", "accept" if ok else "refuse")] += 1
            if g.get("roundTrip") is False or (ok and not g["ok"]):
                bad += 1
                print(f"MISMATCH {p.name}: {g.get('error', '')[:400]}; round trip {g.get('roundTrip')}", file=sys.stderr)
            if p.stem.endswith("capability"):
                caps[g["ok"], ok] += 1
            if g["ok"] and not ok:
                lenient[re.sub(r"'[^']*'|%?\d+\[?[^ ]*", "_", message)[:110]] += 1
        for (o, t), n in sorted(tally.items()):
            print(f"here {o}, spirv-val {t}: {n}")
        print(f"capability mutants: {caps[True, True]} accepted by both, {caps[False, False]} refused by both, "
              f"{caps[True, False]} refused only by spirv-val, {caps[False, True]} only here")
        print("refused only by spirv-val, most frequent reasons:")
        for m, n in lenient.most_common(25):
            print(f"  {n:4} {m}")
        sys.exit(bad > 0)


if __name__ == "__main__":
    main()
