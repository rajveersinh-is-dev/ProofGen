#!/usr/bin/env python3
"""Phase 24 verification suite.

1. Re-runs the Phase 23 verification suite (chains to Phase 17).
2. Independently re-verifies the two A(36) seeds by direct powmod.
3. Structural checks on Phase24AvgChar.lean.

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
    print("Phase 24 verification suite")
    p23 = ROOT / "research" / "phase23" / "computational" / "phase23_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p23)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase23 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase23 suite exit 0")

    for n in (1738, 21338):
        check(pow(2, n, n) == 36 % n, f"seed {n}: 2^n mod n == 36")
    for p, q in ((11, 79), (47, 227)):
        check(pow(4, p, q) == 36 % q and pow(4, q, p) == 36 % p,
              f"pair ({p},{q}) reciprocal mod")
        check(pow(2, 2 * p * q, 2 * p * q) == 36 % (2 * p * q),
              f"pair ({p},{q}) gives 2pq in A(36)")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase24AvgChar.lean").read_text(encoding="utf-8")
    for name in ("theorem nuFour_sub_mainTermFour_eq",
                 "theorem cast_nuSumFour_sub_mainFour_eq",
                 "theorem HTADFour_iff_AvgCharHypFour",
                 "theorem HTADTwo_iff_AvgCharHypTwo",
                 "theorem AvgCharHypFour_of_isLittleO_err",
                 "theorem mem_A_36_21338"):
        check(name in src, f"Phase24AvgChar.lean contains {name!r}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in src.splitlines()
                if re.search(rf"\b{bad}\b", ln.split("--")[0])]
        check(not hits, f"no {bad} in Phase24AvgChar.lean (code lines)")

    print(f"  phase24 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
