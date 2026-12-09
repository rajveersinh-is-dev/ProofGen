#!/usr/bin/env python3
"""Phase 52 verification suite.

1. Re-runs the Phase 51 verification suite (chains to Phase 17).
2. Structural checks on Phase52Adjoin.lean (2 adjoin-continuation
   theorems, no forbidden markers in code).

Exit code 0 iff every check passes.
"""
from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]

failures = 0
checks = 0


def check(cond: bool, label: str) -> None:
    global failures, checks
    checks += 1
    if not cond:
        failures += 1
        print(f"FAIL {label}", file=sys.stderr)


def strip_comments(src: str) -> str:
    src = re.sub(r"/-!.*?-/", "", src, flags=re.S)
    src = re.sub(r"/--.*?-/", "", src, flags=re.S)
    return "\n".join(l.split("--")[0] for l in src.splitlines())


def main() -> int:
    print("Phase 52 verification suite")
    p51 = ROOT / "research" / "phase51" / "computational" / "phase51_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p51)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase51 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase51 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase52Adjoin.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    names = re.findall(r"^theorem (mem_A_\S+)", src, flags=re.M)
    check(len(names) == 2, f"Phase52Adjoin.lean has 2 theorems (got {len(names)})")
    for nm in ("mem_A_82_55619730959085420534", "mem_A_94_32360547675460201794930"):
        check(nm in names, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase52Adjoin.lean (code lines)")

    print(f"  phase52 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
