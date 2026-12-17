#!/usr/bin/env python3
"""Phase 71 verification suite.

1. Re-runs the Phase 70 verification suite (chains to Phase 17).
2. Structural checks on Phase71SquareTests.lean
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
    print("Phase 71 verification suite")
    p70 = ROOT / "research" / "phase70" / "computational" / "phase70_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p70)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase70 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase70 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase71SquareTests.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase71SquareTests.lean (code lines)")

    print(f"  phase71 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['quadDisc_eq_self_of_mod_four_eq_one', 'quadDisc_eq_four_mul_of_mod_four_ne_one', 'dvd_quadDisc_of_dvd', 'prim_four_sq_eq_neg_one', 'chi4_int_modEq_nat', 'chi4_int_sq', 'chi4_int_eq_one_or_neg_one', 'exists_sq_eq_chi4_mul_prime_mem_cycloAdj', 'exists_sq_eq_neg_one_mem_cycloAdj', 'exists_sq_eq_two_mem_cycloAdj', 'mem_cycloAdj_of_pow', 'Nat.dvd_of_squarefree_of_prime_dvd', 'squarefree_natAbs_of_squarefree', 'natAbs_quadDisc_dvd_of_conditions', 'exists_sq_mem_cycloAdj_of_conditions', 'exists_sq_mem_cycloAdj_of_natAbs_dvd', 'quadDisc_isFundamentalDiscr', 'not_isSquare_intCast_rat_of_squarefree', 'not_isSquare_quadDisc_rat', 'forall_sq_ne_of_not_isSquare', 'discr_quadraticAlgebra_rat', 'rat_cast_ne_of_sq_eq', 'discr_adjoin_sqrt_of_root', 'discr_adjoin_sqrt', 'numberField_adjoin_singleton_of_isIntegral', 'not_dvd_discr_of_mem_cycloAdj', 'sqfNat_ne_zero', 'factorization_sqfNat', 'sqfNat_squarefree', 'exists_sq_mul_sqfNat', 'sqfNat_sqfNat', 'sqfInt_natAbs', 'sqfInt_ne_zero', 'sqfInt_squarefree', 'squarefree_sqfInt', 'exists_sq_mul_sqfInt', 'sqfInt_eq_self_of_natAbs_squarefree', 'sqfInt_sqfInt', 'sqfInt_neg', 'sqfNat_mul_sq', 'sqfInt_mul_sq', 'sqfInt_pow_of_odd', 'quadDisc_natAbs', 'prime_dvd_quadDisc_natAbs_iff', 'four_dvd_quadDisc_iff', 'eight_dvd_quadDisc_iff', 'quadDisc_one', 'quadDisc_neg_one', 'quadDisc_two', 'quadDisc_neg_two', 'isIntegral_rat_of_sq_eq_intCast', 'not_dvd_quadDisc_of_mem_cycloAdj', 'dvd_of_prime_dvd_quadDisc_of_mem_cycloAdj', 'cycloAdj_pow_two_pow_factorization_two_eq', 'four_dvd_of_mem_cycloAdj_of_odd', 'eight_dvd_of_mem_cycloAdj_of_even', 'natAbs_quadDisc_dvd_of_mem_cycloAdj', 'exists_sq_mem_cycloAdj_iff', 'coe_mem_cycloAdj_zetaC_of_mem_fcyc', 'exists_fcyc_val_eq_of_mem_cycloAdj', 'exists_sq_fcyc_iff_mem_cycloAdj', 'exists_sq_fcyc_iff_natAbs_quadDisc_dvd', 'dvd_two_mul_lcm_of_dvd_quadDisc_of_exists_sq_fcyc', 'exists_sq_fcyc_iff_natAbs_quadDisc_sqfInt_dvd', 'exists_sq_fcyc_iff_of_rat_rep', 'squarefree_int_of_natAbs', 'squarefree_neg_one_int', 'squarefree_two_int', 'squarefree_neg_two_int', 'exists_sq_neg_one_fcyc_iff', 'exists_sq_two_fcyc_iff', 'exists_sq_neg_two_fcyc_iff', 'not_exists_sq_two_fcyc', 'not_exists_sq_neg_two_fcyc', 'not_exists_sq_neg_one_fcyc_of_odd', 'exists_sq_pow_iff_of_odd_field', 'dep1_iff_exists_sq_sqrt_or_neg', 'undecided_regime_dep1', 'finrank_KMN_eq_arith', 'twoPartSqNecessity_proved', 'exists_sq_fcyc_iff_natAbs_quadDisc_sqfInt_dvd_uncond', 'finrank_KMN_eq_arith_uncond']


if __name__ == "__main__":
    sys.exit(main())
