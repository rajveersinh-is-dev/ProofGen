#!/usr/bin/env python3
"""Phase 73 verification suite.

1. Re-runs the Phase 72 verification suite (chains to Phase 17).
2. Structural checks on Phase73ArithComplete.lean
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
    print("Phase 73 verification suite")
    p72 = ROOT / "research" / "phase72" / "computational" / "phase72_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p72)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase72 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase72 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase73ArithComplete.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase73ArithComplete.lean (code lines)")

    print(f"  phase73 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['dep1Arith_eq_quarticArith', 'dvd_of_quarticArith', 'exists_sq_algebraMap_of_dvd', 'exists_sq_or_neg_iff_quarticArith', 'even_div_iff_factorization_lt', 'exists_pow_four_eq_iff_of_sq_eq', 'exists_pow_four_or_mul_iff_of_pow_four', 'exists_sq_iff_of_eq_mul_sq', 'algebraMap_four_pow_eq_sq', 'exists_pow_four_algebraMap_four_pow_of_even', 'exists_sq_algebraMap_pow_iff_dvd', 'exists_sq_neg_algebraMap_pow_iff_dvd', 'exists_sq_algebraMap_div_pow_two_iff_dvd', 'exists_sq_neg_algebraMap_div_pow_two_iff_dvd', 'exists_sq_div_pow_two_iff_both', 'exists_pow_four_algebraMap_pow_iff_quarticArith', 'dep1_iff_quarticArith_of_even_odd', 'dep2_iff_dvd_or_dvd_of_even_odd', 'dep2_of_even', 'dep1_iff_dvd_of_odd_even', 'dep2_iff_dvd_of_odd_odd', 'dep1_iff_quarticArith_or_of_odd_odd', 'finrank_KMN_eq_arithComplete', 'finrank_KMN_eq_arithComplete_of_factorization_two_eq_two']


if __name__ == "__main__":
    sys.exit(main())
