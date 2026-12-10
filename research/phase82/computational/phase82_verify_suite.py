#!/usr/bin/env python3
"""Phase 82 verification suite.

1. Re-runs the Phase 81 verification suite (chains to Phase 17).
2. Structural checks on Phase82MoreK.lean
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
    print("Phase 82 verification suite")
    p81 = ROOT / "research" / "phase81" / "computational" / "phase81_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p81)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase81 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase81 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase82MoreK.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase82MoreK.lean (code lines)")

    print(f"  phase82 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['HrAll_of_val_mem', 'padicValRat_three_two', 'padicValRat_three_three', 'padicValRat_three_five', 'padicValRat_three_neg_one', 'padicValRat_three_eighteen', 'padicValRat_three_thirtysix', 'padicValRat_three_neg_six', 'padicValRat_three_thirty', 'hrAll_eighteen', 'hrAll_thirtysix', 'hrAll_neg_six', 'hrAll_thirty', 'sqfInt_one_82', 'sqfInt_two_82', 'sqfInt_three_82', 'sqfInt_six_82', 'squarefree_fifteen_nat_82', 'squarefree_thirty_nat_82', 'sqfInt_fifteen_82', 'sqfInt_thirty_82', 'sqfInt_neg_one_82', 'sqfInt_neg_two_82', 'sqfInt_neg_three_82', 'sqfInt_neg_six_82', 'sqfInt_neg_fifteen_82', 'sqfInt_neg_thirty_82', 'sqfInt82_120', 'sqfInt82_neg_24', 'sqfInt82_neg_28697814000000000000000', 'discNatAbs82_neg_28697814000000000000000', 'sqfInt82_neg_14348907000000000000000', 'discNatAbs82_neg_14348907000000000000000', 'sqfInt82_neg_194400000', 'discNatAbs82_neg_194400000', 'sqfInt82_neg_48600000', 'discNatAbs82_neg_48600000', 'sqfInt82_neg_24300000', 'discNatAbs82_neg_24300000', 'sqfInt82_neg_983040', 'discNatAbs82_neg_983040', 'sqfInt82_neg_864000', 'discNatAbs82_neg_864000', 'sqfInt82_neg_93312', 'discNatAbs82_neg_93312', 'sqfInt82_neg_54000', 'discNatAbs82_neg_54000', 'sqfInt82_neg_46656', 'discNatAbs82_neg_46656', 'sqfInt82_neg_27000', 'discNatAbs82_neg_27000', 'sqfInt82_neg_11664', 'discNatAbs82_neg_11664', 'sqfInt82_neg_5832', 'discNatAbs82_neg_5832', 'sqfInt82_neg_960', 'discNatAbs82_neg_960', 'sqfInt82_neg_288', 'discNatAbs82_neg_288', 'sqfInt82_neg_240', 'discNatAbs82_neg_240', 'sqfInt82_neg_144', 'discNatAbs82_neg_144', 'sqfInt82_neg_72', 'discNatAbs82_neg_72', 'sqfInt82_neg_60', 'discNatAbs82_neg_60', 'sqfInt82_neg_36', 'discNatAbs82_neg_36', 'discNatAbs82_neg_30', 'sqfInt82_neg_18', 'discNatAbs82_neg_18', 'sqfInt82_18', 'discNatAbs82_18', 'discNatAbs82_30', 'sqfInt82_36', 'discNatAbs82_36', 'sqfInt82_60', 'discNatAbs82_60', 'sqfInt82_72', 'discNatAbs82_72', 'sqfInt82_144', 'discNatAbs82_144', 'sqfInt82_240', 'discNatAbs82_240', 'sqfInt82_288', 'discNatAbs82_288', 'sqfInt82_960', 'discNatAbs82_960', 'sqfInt82_5832', 'discNatAbs82_5832', 'sqfInt82_11664', 'discNatAbs82_11664', 'sqfInt82_27000', 'discNatAbs82_27000', 'sqfInt82_46656', 'discNatAbs82_46656', 'sqfInt82_54000', 'discNatAbs82_54000', 'sqfInt82_93312', 'discNatAbs82_93312', 'sqfInt82_864000', 'discNatAbs82_864000', 'sqfInt82_983040', 'discNatAbs82_983040', 'sqfInt82_24300000', 'discNatAbs82_24300000', 'sqfInt82_48600000', 'discNatAbs82_48600000', 'sqfInt82_194400000', 'discNatAbs82_194400000', 'sqfInt82_14348907000000000000000', 'discNatAbs82_14348907000000000000000', 'sqfInt82_28697814000000000000000', 'discNatAbs82_28697814000000000000000', 'factorization_two_fifteen_82', 'factorization_two_thirty_82', 'factorization_two_sixty_82', 'multiplicity_two_thirty_82', 'multiplicity_two_sixty_82', 'oddPartN_fifteen_82', 'oddPartN_thirty_82', 'totient_thirty_82', 'totient_sixty_82', 'not_quarticArith_eighteen', 'not_quarticArith_72_82', 'd2arith_eighteen_1_1', 'd2arith_eighteen_1_2', 'd2arith_eighteen_1_3', 'd2arith_eighteen_1_6', 'd2arith_eighteen_2_1', 'd2arith_eighteen_2_2', 'd2arith_eighteen_2_3', 'd2arith_eighteen_2_6', 'd2arith_eighteen_3_1', 'd2arith_eighteen_3_2', 'd2arith_eighteen_3_3', 'd2arith_eighteen_3_6', 'd2arith_eighteen_6_1', 'd2arith_eighteen_6_2', 'd2arith_eighteen_6_3', 'd2arith_eighteen_6_6', 'arithC_eighteen_1_1', 'arithC_eighteen_1_2', 'arithC_eighteen_1_3', 'arithC_eighteen_1_6', 'arithC_eighteen_2_1', 'arithC_eighteen_2_2', 'arithC_eighteen_2_3', 'arithC_eighteen_2_6', 'arithC_eighteen_3_1', 'arithC_eighteen_3_2', 'arithC_eighteen_3_3', 'arithC_eighteen_3_6', 'arithC_eighteen_6_1', 'arithC_eighteen_6_2', 'arithC_eighteen_6_3', 'arithC_eighteen_6_6', 'deltaSumOver_eighteen_two_three', 'deltaSumOver_eighteen_primeSetUpTo_ten', 'deltaSumOver_eighteen_primeSetUpTo_eighteen', 'deltaBasePosFour_eighteen', 'sectorSplitHypFour_eighteen_of_forall_primeIdealTheoremHyp_KMN', 'A_eighteen_infinite_of_idealCountingHyp_UBAvg_abc', 'not_quarticArith_36_at_2_82', 'not_quarticArith_36_at_6_82', 'not_quarticArith_144_at_2_82', 'quarticArith_144_at_6_82', 'd2arith_thirtysix_1_1', 'd2arith_thirtysix_1_2', 'd2arith_thirtysix_1_3', 'd2arith_thirtysix_1_6', 'd2arith_thirtysix_2_1', 'd2arith_thirtysix_2_2', 'd2arith_thirtysix_2_3', 'd2arith_thirtysix_2_6', 'd2arith_thirtysix_3_1', 'd2arith_thirtysix_3_2', 'd2arith_thirtysix_3_3', 'd2arith_thirtysix_3_6', 'd2arith_thirtysix_6_1', 'd2arith_thirtysix_6_2', 'd2arith_thirtysix_6_3', 'd2arith_thirtysix_6_6', 'arithC_thirtysix_1_1', 'arithC_thirtysix_1_2', 'arithC_thirtysix_1_3', 'arithC_thirtysix_1_6', 'arithC_thirtysix_2_1', 'arithC_thirtysix_2_2', 'arithC_thirtysix_2_3', 'arithC_thirtysix_2_6', 'arithC_thirtysix_3_1', 'arithC_thirtysix_3_2', 'arithC_thirtysix_3_3', 'arithC_thirtysix_3_6', 'arithC_thirtysix_6_1', 'arithC_thirtysix_6_2', 'arithC_thirtysix_6_3', 'arithC_thirtysix_6_6', 'deltaSumOver_thirtysix_two_three', 'deltaSumOver_thirtysix_primeSetUpTo_ten', 'deltaSumOver_thirtysix_primeSetUpTo_thirtysix', 'deltaBasePosFour_thirtysix', 'sectorSplitHypFour_thirtysix_of_forall_primeIdealTheoremHyp_KMN', 'A_thirtysix_infinite_of_idealCountingHyp_UBAvg_abc', 'not_quarticArith_neg_six_82', 'not_quarticArith_neg_24_82', 'd2arith_neg_six_1_1', 'd2arith_neg_six_1_2', 'd2arith_neg_six_1_3', 'd2arith_neg_six_1_6', 'd2arith_neg_six_2_1', 'd2arith_neg_six_2_2', 'd2arith_neg_six_2_3', 'd2arith_neg_six_2_6', 'd2arith_neg_six_3_1', 'd2arith_neg_six_3_2', 'd2arith_neg_six_3_3', 'd2arith_neg_six_3_6', 'd2arith_neg_six_6_1', 'd2arith_neg_six_6_2', 'd2arith_neg_six_6_3', 'd2arith_neg_six_6_6', 'arithC_neg_six_1_1', 'arithC_neg_six_1_2', 'arithC_neg_six_1_3', 'arithC_neg_six_1_6', 'arithC_neg_six_2_1', 'arithC_neg_six_2_2', 'arithC_neg_six_2_3', 'arithC_neg_six_2_6', 'arithC_neg_six_3_1', 'arithC_neg_six_3_2', 'arithC_neg_six_3_3', 'arithC_neg_six_3_6', 'arithC_neg_six_6_1', 'arithC_neg_six_6_2', 'arithC_neg_six_6_3', 'arithC_neg_six_6_6', 'deltaSumOver_neg_six_two_three', 'deltaSumOver_neg_six_primeSetUpTo_ten', 'deltaSumOver_neg_six_primeSetUpTo_six', 'deltaBasePosFour_neg_six', 'sectorSplitHypFour_neg_six_of_forall_primeIdealTheoremHyp_KMN', 'A_neg_six_infinite_of_idealCountingHyp_UBAvg_abc', 'not_quarticArith_thirty', 'not_quarticArith_120_82', 'd2arith_thirty_1_1', 'd2arith_thirty_1_2', 'd2arith_thirty_1_3', 'd2arith_thirty_1_6', 'd2arith_thirty_1_5', 'd2arith_thirty_1_10', 'd2arith_thirty_1_15', 'd2arith_thirty_1_30', 'd2arith_thirty_2_1', 'd2arith_thirty_2_2', 'd2arith_thirty_2_3', 'd2arith_thirty_2_6', 'd2arith_thirty_2_5', 'd2arith_thirty_2_10', 'd2arith_thirty_2_15', 'd2arith_thirty_2_30', 'd2arith_thirty_3_1', 'd2arith_thirty_3_2', 'd2arith_thirty_3_3', 'd2arith_thirty_3_6', 'd2arith_thirty_3_5', 'd2arith_thirty_3_10', 'd2arith_thirty_3_15', 'd2arith_thirty_3_30', 'd2arith_thirty_6_1', 'd2arith_thirty_6_2', 'd2arith_thirty_6_3', 'd2arith_thirty_6_6', 'd2arith_thirty_6_5', 'd2arith_thirty_6_10', 'd2arith_thirty_6_15', 'd2arith_thirty_6_30', 'd2arith_thirty_5_1', 'd2arith_thirty_5_2', 'd2arith_thirty_5_3', 'd2arith_thirty_5_6', 'd2arith_thirty_5_5', 'd2arith_thirty_5_10', 'd2arith_thirty_5_15', 'd2arith_thirty_5_30', 'd2arith_thirty_10_1', 'd2arith_thirty_10_2', 'd2arith_thirty_10_3', 'd2arith_thirty_10_6', 'd2arith_thirty_10_5', 'd2arith_thirty_10_10', 'd2arith_thirty_10_15', 'd2arith_thirty_10_30', 'd2arith_thirty_15_1', 'd2arith_thirty_15_2', 'd2arith_thirty_15_3', 'd2arith_thirty_15_6', 'd2arith_thirty_15_5', 'd2arith_thirty_15_10', 'd2arith_thirty_15_15', 'd2arith_thirty_15_30', 'd2arith_thirty_30_1', 'd2arith_thirty_30_2', 'd2arith_thirty_30_3', 'd2arith_thirty_30_6', 'd2arith_thirty_30_5', 'd2arith_thirty_30_10', 'd2arith_thirty_30_15', 'd2arith_thirty_30_30', 'arithC_thirty_1_1', 'arithC_thirty_1_2', 'arithC_thirty_1_3', 'arithC_thirty_1_6', 'arithC_thirty_1_5', 'arithC_thirty_1_10', 'arithC_thirty_1_15', 'arithC_thirty_1_30', 'arithC_thirty_2_1', 'arithC_thirty_2_2', 'arithC_thirty_2_3', 'arithC_thirty_2_6', 'arithC_thirty_2_5', 'arithC_thirty_2_10', 'arithC_thirty_2_15', 'arithC_thirty_2_30', 'arithC_thirty_3_1', 'arithC_thirty_3_2', 'arithC_thirty_3_3', 'arithC_thirty_3_6', 'arithC_thirty_3_5', 'arithC_thirty_3_10', 'arithC_thirty_3_15', 'arithC_thirty_3_30', 'arithC_thirty_6_1', 'arithC_thirty_6_2', 'arithC_thirty_6_3', 'arithC_thirty_6_6', 'arithC_thirty_6_5', 'arithC_thirty_6_10', 'arithC_thirty_6_15', 'arithC_thirty_6_30', 'arithC_thirty_5_1', 'arithC_thirty_5_2', 'arithC_thirty_5_3', 'arithC_thirty_5_6', 'arithC_thirty_5_5', 'arithC_thirty_5_10', 'arithC_thirty_5_15', 'arithC_thirty_5_30', 'arithC_thirty_10_1', 'arithC_thirty_10_2', 'arithC_thirty_10_3', 'arithC_thirty_10_6', 'arithC_thirty_10_5', 'arithC_thirty_10_10', 'arithC_thirty_10_15', 'arithC_thirty_10_30', 'arithC_thirty_15_1', 'arithC_thirty_15_2', 'arithC_thirty_15_3', 'arithC_thirty_15_6', 'arithC_thirty_15_5', 'arithC_thirty_15_10', 'arithC_thirty_15_15', 'arithC_thirty_15_30', 'arithC_thirty_30_1', 'arithC_thirty_30_2', 'arithC_thirty_30_3', 'arithC_thirty_30_6', 'arithC_thirty_30_5', 'arithC_thirty_30_10', 'arithC_thirty_30_15', 'arithC_thirty_30_30', 'deltaSumOver_thirty_two_three_five', 'deltaSumOver_thirty_primeSetUpTo_ten', 'deltaSumOver_thirty_primeSetUpTo_thirty', 'deltaBasePosFour_thirty', 'sectorSplitHypFour_thirty_of_forall_primeIdealTheoremHyp_KMN', 'A_thirty_infinite_of_idealCountingHyp_UBAvg_abc']


if __name__ == "__main__":
    sys.exit(main())
