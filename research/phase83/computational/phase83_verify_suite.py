#!/usr/bin/env python3
"""Phase 83 verification suite.

1. Re-runs the Phase 82 verification suite (chains to Phase 17).
2. Structural checks on Phase83TwoPartGeneral.lean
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
    print("Phase 83 verification suite")
    p82 = ROOT / "research" / "phase82" / "computational" / "phase82_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p82)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase82 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase82 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase83TwoPartGeneral.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase83TwoPartGeneral.lean (code lines)")

    print(f"  phase83 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['sqfRat_ne_zero', 'sqfInt_sqfRat', 'squarefree_sqfRat', 'sqfRat_intCast', 'exists_sqfRat_decomp', 'eq_sqfRat_of_decomp', 'sqfRat_mul_sq', 'sqfRat_neg', 'sqfRat_pow_two', 'exists_sq_fcyc_iff_sqfRat', 'exists_pow_two_pow_succ_eq_sq_iff', 'exists_pow_two_pow_of_succ', 'sqfRat_neg_one', 'exists_pow_mem_cycloAdj_of_fcyc', 'ttest83_iff', 'exists_pow_four_rat_iff_pow2Arith', 'sqfRat_eq_pm_one_of_exists_pow_two_pow', 'exists_add_mul_of_mem_adjoin_of_sq_mem', 'eq_zero_of_add_mul_eq_zero_of_not_mem', 'not_isSquare_two_rat83', 'false_of_rat_sq_sub_sq_eq_one', 'false_of_sq_eq_one_add_I_of_mem_quadI', 'false_of_sq_mul_one_add_I_eq_one_sub_I_of_mem_quadI', 'false_of_sq_eq_one_sub_I_of_mem_quadI', 'not_exists_sq_eq_one_add_mem_cycloAdj', 'not_exists_sq_eq_one_add_mem_fcyc83', 'sqfRat_sq', 'exists_two_mul_sq_eq_abs_of_sq_eq_rat_mul_I', 'natAbs_eq_one_of_sqfInt_sixteen_mul_eq_one', 'natAbs_eq_two_of_sqfInt_eight_mul_eq_one', 'natAbs_eq_one_or_two_of_quadDisc_dvd_eight', 'false_of_sq_eq_pm_I_of_mem_quadI', 'linearIndependent_pow_three_of_sq_eq_pm_I', 'finrank_ge_of_linearIndependent_mem', 'isPrimitiveRoot_of_sq_eq_pm_I', 'adjoin_prim8_eq', 'natAbs_eq_one_or_two_of_mem_adjoin_prim8', 'mem_adjoin_prim8_of_natAbs_eq_one_or_two', 'eight_le_finrank_of_mem', 'natAbs_eq_one_or_two_of_sq_eq_rat_mul_I', 'sqfRat_natAbs_eq_one_or_two_of_pow_eight_neg_sq_cycloAdj', 'exists_pow_eight_rat_iff_powThreeArith83', 'exists_pow_eight_two_pow_iff', 'sInf_ord_one_eq_of_factorization_two_eq_three', 'powThreeCond83_iff', 'sInf_ord_two_rel_eq_of_factorization_two_eq_three', 'd2arithGeneral_eq_d2arith_of_factorization_two_eq_one', 'd2arithGeneral_eq_d2arith_of_factorization_two_eq_two', 'finrank_twoStep_eq_arith_general', 'finrank_twoStep_eq_d2arithGeneral_of_factorization_two_le_two', 'finrank_KMN_eq_arithComplete_general']


if __name__ == "__main__":
    sys.exit(main())
