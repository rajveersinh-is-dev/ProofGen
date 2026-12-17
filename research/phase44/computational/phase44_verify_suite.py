#!/usr/bin/env python3
"""Phase 44 verification suite.

1. Re-runs the Phase 43 verification suite (chains to Phase 17).
2. Structural checks on Phase44SplitDensity.lean.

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


def main() -> int:
    print("Phase 44 verification suite")
    p43 = ROOT / "research" / "phase43" / "computational" / "phase43_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p43)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase43 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase43 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase44SplitDensity.lean").read_text(encoding="utf-8")
    for name in ("def primeIdealsLe",
                 "theorem absNorm_prime_ge_two",
                 "def psiK",
                 "def PrimeIdealTheoremHyp",
                 "theorem psiK1_le_psiK",
                 "theorem card_primeIdealsLe_le",
                 "theorem psiK_le_psiK1_add",
                 "theorem psiK_le_two_mul_of_PIT"):
        check(name in src, f"Phase44SplitDensity.lean contains {name!r}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in src.splitlines()
                if re.search(rf"\b{bad}\b", ln.split("--")[0])]
        check(not hits, f"no {bad} in Phase44SplitDensity.lean (code lines)")

    print(f"  phase44 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
