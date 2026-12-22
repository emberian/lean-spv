#!/usr/bin/env python3
"""Strict proof-hygiene & public-hygiene gate for LeanSpv."""
import pathlib, re, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
FORBIDDEN_PROOF = [
    (re.compile(r"\bsorry\b"), "sorry"),
    (re.compile(r"\badmit\b"), "admit"),
    (re.compile(r"^\s*axiom\s+", re.M), "custom axiom"),
    (re.compile(r"\bbv_decide\b"), "bv_decide"),
    (re.compile(r"\bnative_decide\b"), "native_decide"),
]
FORBIDDEN_PUBLIC = [
    re.compile(r"\b(xbus|tokeman|hbox|persvati|dregg-forge|/Users/ember)\b", re.I),
]

errors = []
for p in sorted(ROOT.rglob("*.lean")):
    if ".lake" in p.parts or "vendor" in p.parts:
        continue
    txt = p.read_text(encoding="utf-8")
    # strip line comments and block comments for proof token scan
    stripped = re.sub(r"/-.*?-/", "", txt, flags=re.S)
    stripped = re.sub(r"--[^\n]*", "", stripped)
    for rx, label in FORBIDDEN_PROOF:
        if rx.search(stripped):
            errors.append(f"{p.relative_to(ROOT)}: forbidden `{label}`")
    for rx in FORBIDDEN_PUBLIC:
        m = rx.search(txt)
        if m:
            errors.append(f"{p.relative_to(ROOT)}: public-hygiene leak `{m.group(0)}`")

if errors:
    for e in errors:
        print(f"[SIN] {e}", file=sys.stderr)
    sys.exit(1)
print("check_no_sins: OK (0 sins, 0 proof shortcuts, 0 public-hygiene leaks)")
