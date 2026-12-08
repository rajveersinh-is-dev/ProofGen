#!/usr/bin/env python3
"""Phase 23 verification suite.

1. Re-runs the Phase 22 verification suite (chains to Phase 17).
2. Independently re-verifies the six A(-3) seeds by direct powmod.
3. Structural checks on Phase23HTAD.lean.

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
    print("Phase 23 verification suite")
    p22 = ROOT / "research" / "phase22" / "computational" / "phase22_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p22)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase22 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase22 suite exit 0")

    # Independent seed re-verification: n | 2^n + 3.
    for n in (5, 917, 3223, 62911, 326329, 395819):
        check(pow(2, n, n) == n - 3, f"seed {n}: 2^n mod n == n-3")
    # Reciprocal pair structure of the five composite seeds.
    for p, q in ((7, 131), (11, 293), (53, 1187), (59, 5531), (101, 3919)):
        check(pow(2, p, q) == q - 3 and pow(2, q, p) == p - 3,
              f"pair ({p},{q}) reciprocal")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase23HTAD.lean").read_text(encoding="utf-8")
    for name in ("def HTADFour", "def HTADTwo",
                 "theorem signedEquidHypFour_of_HTAD",
                 "theorem abs_nuFour_sub_mainTermFour_le_errFour",
                 "theorem HTADFour_of_isLittleO_err",
                 "theorem solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_HTADFour",
                 "theorem five_mem_A_neg_three",
                 "theorem mem_A_neg_three_395819"):
        check(name in src, f"Phase23HTAD.lean contains {name!r}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in src.splitlines()
                if re.search(rf"\b{bad}\b", ln.split("--")[0])]
        check(not hits, f"no {bad} in Phase23HTAD.lean (code lines)")

    print(f"  phase23 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
