#!/usr/bin/env python3
"""Phase 99 verification suite.

1. Re-runs the Phase 98 verification suite (chains to Phase 17).
2. Structural checks on Phase99Implication.lean
   (all theorem names present; no forbidden markers in code).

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
    print("Phase 99 verification suite")
    p98 = ROOT / "research" / "phase98" / "computational" / "phase98_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p98)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase98 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase98 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase99Implication.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase99Implication.lean (code lines)")

    print(f"  phase99 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['card_splitPrimesLe_le_primeCounting', 'card_splitPrimesLe_le_of_primeIdealsLe', 'card_splitPrimesLe_le_of_le_primeCounting', 'uniformSplit_of_uniformPrimeIdealUpper', 'A_six_infinite_of_uniform_abc_HTAD']


if __name__ == "__main__":
    sys.exit(main())
