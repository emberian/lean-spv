#!/usr/bin/env python3
"""Size, memory model and barrier semantics of the binaries in tests/fixtures.

    python3 docs/paper/evidence/fixture_stats.py [REV] > docs/paper/evidence/fixtures.log

Reads the files from the commit REV (default HEAD) with git, and nothing else.
"""
import pathlib, struct, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parents[3]
MODEL = {0: "Simple", 1: "GLSL450", 2: "OpenCL", 3: "Vulkan"}


def git(*args):
    return subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True, check=True).stdout


def stats(data):
    w = struct.unpack(f"<{len(data) // 4}I", data)
    pos, insts, blocks, model, consts, barriers = 5, 0, 0, None, {}, []
    while pos < len(w):
        op, n = w[pos] & 0xFFFF, w[pos] >> 16
        if op == 14:  # OpMemoryModel
            model = MODEL[w[pos + 2]]
        elif op == 43:  # OpConstant
            consts[w[pos + 2]] = w[pos + 3]
        elif op == 248:  # OpLabel
            blocks += 1
        elif op == 224:  # OpControlBarrier: execution scope, memory scope, semantics
            barriers.append(tuple(consts[x] for x in w[pos + 1:pos + 4]))
        insts, pos = insts + 1, pos + n
    return len(w), insts, blocks, model, barriers


def main():
    rev = sys.argv[1] if len(sys.argv) > 1 else "HEAD"
    names = [n for n in git("ls-tree", "-r", "--name-only", rev, "tests/fixtures").decode().split() if n.endswith(".spv")]
    for n in names:
        words, insts, blocks, model, barriers = stats(git("show", f"{rev}:{n}"))
        sem = ", ".join(sorted({f"{e}/{m}/{s}" for e, m, s in barriers})) or "none"
        print(f"{pathlib.Path(n).stem}: {words} words, {insts} instructions, {blocks} blocks, {model}, "
              f"{len(barriers)} barriers, scopes and semantics {sem}")


if __name__ == "__main__":
    main()
