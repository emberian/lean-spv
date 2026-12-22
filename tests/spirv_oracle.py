#!/usr/bin/env python3
"""Summarize a module with SPIRV-Tools, as the reference for `leanspv-inspect --json`.

    python3 tests/spirv_oracle.py [--env vulkan1.3] <file.spv>... > expected.json

Needs `spirv-dis` and `spirv-val` on PATH. Nothing here uses the Lean code.
"""
import argparse, collections, json, pathlib, re, subprocess

TERMINATORS = {"OpBranch", "OpBranchConditional", "OpSwitch", "OpReturn", "OpReturnValue", "OpKill", "OpUnreachable",
               "OpTerminateInvocation"}


def strip_strings(line):
    return re.sub(r'"(?:[^"\\]|\\.)*"', '""', line, flags=re.S)


def summarize(path, env):
    text = subprocess.run(["spirv-dis", "--raw-id", "--no-color", "--no-indent", str(path)],
                          check=True, capture_output=True, text=True).stdout
    val = subprocess.run(["spirv-val", "--target-env", env, str(path)], capture_output=True, text=True)
    header = dict(re.findall(r"^; (Version|Bound): (.*)$", text, re.M))
    body = re.sub(r"\A(;.*\n)+", "", text)
    # String literals may contain newlines and text that looks like an instruction.
    strings = re.findall(r'^OpEntryPoint (\w+) %(\d+) "((?:[^"\\]|\\.)*)"', body, re.M)
    lines = [l for l in strip_strings(body).split("\n") if l.strip()]
    ops, functions, defined = collections.Counter(), [], 0
    capabilities = []
    for l in lines:
        m = re.match(r"(?:%(\d+) = )?(Op\w+)(.*)", l)
        assert m, f"{path}: cannot read {l!r}"
        rid, op, rest = m.groups()
        ops[op] += 1
        defined += rid is not None
        if op == "OpCapability":
            capabilities.append(rest.strip())
        elif op == "OpFunction":
            functions.append(dict(id=int(rid), params=0, blocks=0, edges=0, merges=0))
        elif op == "OpFunctionParameter":
            functions[-1]["params"] += 1
        elif op == "OpLabel":
            functions[-1]["blocks"] += 1
        elif op in ("OpSelectionMerge", "OpLoopMerge"):
            functions[-1]["merges"] += 1
        elif op in TERMINATORS:
            ids = len(re.findall(r"%\d+", rest))
            functions[-1]["edges"] += {"OpBranch": ids, "OpBranchConditional": ids - 1,
                                       "OpSwitch": ids - 1}.get(op, 0)
    return dict(bytes=path.stat().st_size, version=header["Version"], bound=int(header["Bound"]),
                instructions=sum(ops.values()), opcodes=dict(sorted(ops.items())), capabilities=capabilities,
                entryPoints=[dict(model=m, id=int(i), name=n) for m, i, n in strings], definedIds=defined,
                functions=functions, valid=val.returncode == 0, validator=re.sub(r"\s+", " ", val.stderr + val.stdout).strip())


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--env", default="vulkan1.3")
    ap.add_argument("files", nargs="+", type=pathlib.Path)
    a = ap.parse_args()
    print(json.dumps({p.name: summarize(p, a.env) for p in a.files}, indent=1))
