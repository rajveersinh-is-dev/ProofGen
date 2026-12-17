#!/usr/bin/env python3
"""Phase 76 verification suite.

1. Re-runs the Phase 75 verification suite (chains to Phase 17).
2. Structural checks on Phase76Capstone.lean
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
    print("Phase 76 verification suite")
    p75 = ROOT / "research" / "phase75" / "computational" / "phase75_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p75)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase75 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase75 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase76Capstone.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase76Capstone.lean (code lines)")

    print(f"  phase76 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['squarefree_three_nat', 'squarefree_six_nat', 'sqfInt_six_val', 'sqfInt_three_val', 'sqfInt_twelve_val', 'sqfInt_48_val', 'sqfInt_216_val', 'sqfInt_432_val', 'sqfInt_24_val', 'discNatAbs_six_val', 'discNatAbs_neg_six_val', 'discNatAbs_twelve_val', 'discNatAbs_48_val', 'discNatAbs_216_val', 'discNatAbs_432_val', 'discNatAbs_neg_twelve_val', 'discNatAbs_neg_48_val', 'discNatAbs_neg_216_val', 'discNatAbs_neg_432_val', 'not_quarticArith_six', 'not_quarticArith_24', 'factorization_two_two_val', 'factorization_two_four_val', 'factorization_two_six_val', 'factorization_two_twelve_val', 'factorization_two_three_val', 'multiplicity_two_two_val', 'multiplicity_two_four_val', 'multiplicity_two_six_val', 'multiplicity_two_twelve_val', 'oddPartN_one_val', 'oddPartN_two_val', 'oddPartN_three_val', 'oddPartN_six_val', 'totient_two_val', 'totient_four_val', 'totient_six_val', 'totient_twelve_val', 'd2arith_six_1_1', 'd2arith_six_1_2', 'd2arith_six_1_3', 'd2arith_six_1_6', 'd2arith_six_2_1', 'd2arith_six_2_2', 'd2arith_six_2_3', 'd2arith_six_2_6', 'd2arith_six_3_1', 'd2arith_six_3_2', 'd2arith_six_3_3', 'd2arith_six_3_6', 'd2arith_six_6_1', 'd2arith_six_6_2', 'd2arith_six_6_3', 'd2arith_six_6_6', 'arithC_six_1_1', 'arithC_six_1_2', 'arithC_six_1_3', 'arithC_six_1_6', 'arithC_six_2_1', 'arithC_six_2_2', 'arithC_six_2_3', 'arithC_six_2_6', 'arithC_six_3_1', 'arithC_six_3_2', 'arithC_six_3_3', 'arithC_six_3_6', 'arithC_six_6_1', 'arithC_six_6_2', 'arithC_six_6_3', 'arithC_six_6_6', 'deltaSumOver_six_two_three', 'primeSetUpTo_six_eq', 'deltaSumOver_six_primeSetUpTo_six', 'deltaBasePosFour_six', 'padicValRat_three_six', 'hrOne_six', 'sectorSplitHypFour_six_of_forall_primeIdealTheoremHyp_KMN', 'A_six_infinite_of_primeIdealTheoremHyp_UB_abc', 'squarefree_ten_nat', 'sqfInt_ten_val', 'sqfInt_five_val', 'sqfInt_twenty_val', 'sqfInt_320_val', 'sqfInt_100000_val', 'sqfInt_200000_val', 'sqfInt_40_val', 'discNatAbs_ten_val', 'discNatAbs_neg_ten_val', 'discNatAbs_twenty_val', 'discNatAbs_320_val', 'discNatAbs_100000_val', 'discNatAbs_200000_val', 'discNatAbs_neg_twenty_val', 'discNatAbs_neg_320_val', 'discNatAbs_neg_100000_val', 'discNatAbs_neg_200000_val', 'not_quarticArith_ten', 'not_quarticArith_40', 'factorization_two_ten_val', 'factorization_two_twenty_val', 'factorization_two_five_val', 'multiplicity_two_ten_val', 'multiplicity_two_twenty_val', 'oddPartN_five_val', 'oddPartN_ten_val', 'totient_ten_val', 'totient_twenty_val', 'd2arith_ten_1_1', 'd2arith_ten_1_2', 'd2arith_ten_1_5', 'd2arith_ten_1_10', 'd2arith_ten_2_1', 'd2arith_ten_2_2', 'd2arith_ten_2_5', 'd2arith_ten_2_10', 'd2arith_ten_5_1', 'd2arith_ten_5_2', 'd2arith_ten_5_5', 'd2arith_ten_5_10', 'd2arith_ten_10_1', 'd2arith_ten_10_2', 'd2arith_ten_10_5', 'd2arith_ten_10_10', 'arithC_ten_1_1', 'arithC_ten_1_2', 'arithC_ten_1_5', 'arithC_ten_1_10', 'arithC_ten_2_1', 'arithC_ten_2_2', 'arithC_ten_2_5', 'arithC_ten_2_10', 'arithC_ten_5_1', 'arithC_ten_5_2', 'arithC_ten_5_5', 'arithC_ten_5_10', 'arithC_ten_10_1', 'arithC_ten_10_2', 'arithC_ten_10_5', 'arithC_ten_10_10', 'deltaSumOver_ten_two_five', 'primeSetUpTo_ten_eq', 'deltaSumOver_ten_primeSetUpTo_ten', 'deltaBasePosFour_ten', 'padicValRat_five_ten', 'hrOne_ten', 'sectorSplitHypFour_ten_of_forall_primeIdealTheoremHyp_KMN', 'A_ten_infinite_of_primeIdealTheoremHyp_UB_abc']


if __name__ == "__main__":
    sys.exit(main())
