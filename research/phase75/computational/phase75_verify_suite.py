#!/usr/bin/env python3
"""Phase 75 verification suite.

1. Re-runs the Phase 74 verification suite (chains to Phase 17).
2. Structural checks on Phase75Delta.lean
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
    print("Phase 75 verification suite")
    p74 = ROOT / "research" / "phase74" / "computational" / "phase74_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p74)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase74 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase74 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase75Delta.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase75Delta.lean (code lines)")

    print(f"  phase75 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['hr_of_HrAll', 'HrAll_of_HrOne', 'd2SecondArith_pos', 'd2arith_pos', 'oddPartN_pos', 'finC_apply_of_ne_zero', 'arithC_apply_of_ne_zero', 'arithC_pos_of_ne_zero', 'arithC_le_inv_base', 'd2arith_of_odd', 'd2arith_prime_prime_of_odd', 'arithC_one_one', 'finC_eq_arithC_of_sqf', 'finC_density_components', 'sectorSplitDensityFour_finC', 'prod_ne_zero_of_prime', 'squarefree_prod_of_prime', 'prime_not_dvd_lcm_of_not_dvd', 'prime_not_dvd_prod_of_forall_ne', 'lcm_prime_mul_left_eq', 'lcm_prime_mul_right_eq', 'lcm_prime_mul_both_eq', 'gcd_prime_mul_left_cancel', 'gcd_prime_mul_right_cancel', 'oddPartN_mul_prime', 'totient_two_mul_prime', 'arithDenom_mul_left_prime', 'arithDenom_mul_right_prime', 'arithDenom_mul_both_prime', 'arithC_mul_left_prime', 'arithC_mul_right_prime', 'arithC_mul_both_prime', 'localFactor_spec', 'deltaSumOver_insert_prime', 'deltaSumOver_union_prod', 'one_sub_sum_le_prod_one_sub', 'sum_Icc_three_div_sq_le', 'primeSetUpTo_eq_union', 'disjoint_primeSetUpTo_primesBetween', 'mem_primesBetween_prime', 'sum_one_sub_localFactor_le', 'prod_localFactor_ge_half', 'finDeltaSum_eq_deltaSumOver', 'deltaPosFour_of_deltaTailHypFour', 'sectorSplitHypFour_of_deltaTailHypFour', 'sectorSplitHypFour_of_hrOne_deltaTailHypFour', 'prime_dvd_natAbs_of_dvd_sqfInt_natAbs', 'not_prime_dvd_quadDisc_sqfInt', 'not_prime_dvd_natAbs_pow_mul_pow_two', 'dvd_two_mul_prime_iff', 'disc_dvd_two_mul_prime_iff', 'sqfInt_pow_mul_exp_prime', 'sqfInt_mul_pow_two_exp_prime', 'quarticArith_prime_mul_iff', 'div_prime_mul_self', 'div_prime_mul_of_dvd', 'not_prime_dvd_natAbs_pow', 'disc_dvd_two_mul_prime_iff_self', 'd2arith_prime_mul_left', 'd2arith_prime_mul_right', 'd2arith_prime_mul_both', 'd2InvAtPrime_of_not_dvd', 'deltaTailHypFour_of_deltaBasePosFour', 'sectorSplitHypFour_of_deltaBasePosFour', 'sectorSplitHypFour_of_hrOne_deltaBasePosFour']


if __name__ == "__main__":
    sys.exit(main())
