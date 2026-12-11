#!/usr/bin/env python3
"""Phase 138 verification suite.

1. Re-runs the Phase 137 verification suite (chains to Phase 17).
2. Structural checks on Phase138SignedMoment.lean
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
    src = re.sub(r"/--.*? -/", "", src, flags=re.S)
    return "\n".join(l.split("--")[0] for l in src.splitlines())


def main() -> int:
    print("Phase 138 verification suite")
    p105 = ROOT / "research" / "phase137" / "computational" / "phase137_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase137 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase137 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase138SignedMoment.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase138SignedMoment.lean (code lines)")

    print(f"  phase138 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['mem_admGroupFour_iff', 'mainFour_nonneg138', 'charSecondMomentTermFour_eq', 'weightedTermFour_le_pairsCardFour', 'weightedCharSecondMomentFour_le_pairsSumFour', 'norm_err_sq_le_weightedTermFour', 'defectSqFour_le_weightedCharSecondMomentFour', 'norm_AvgCharSumFour_sq_le_card_mul_defectSqFour', 'norm_AvgCharSumFour_sq_le_weightedCharSecondMomentFour', 'signedEquidFour_of_eventually_norm_AvgCharSum_le', 'signedEquidFour_of_secondMomentHypFour', 'signedEquidFour_of_defectSq_le_of_eventual', 'signedEquidFour_of_defectSq_isLittleO_mainSq_div_card', 'signedEquidFour_of_pairsSecondMomentHypFour', 'norm_sum_sq_eq_card_mul_sum_norm_sq_const', 'omegaFour_le_pairsCardFour', 'sum_omegaFour_le_pairsSumFour', 'mainFour_le_sum_omegaFour', 'mainFour_le_pairsSumFour', 'card_le_mainFour_div_four_of_pairs_bound', 'group_double_sum_eq_coeff_sum', 'group_double_sum_eq_sum_Icc', 'group_coeff_largeSieve_le']


if __name__ == "__main__":
    sys.exit(main())
