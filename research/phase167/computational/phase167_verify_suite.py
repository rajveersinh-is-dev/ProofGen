#!/usr/bin/env python3
"""Phase 167 verification suite.

1. Re-runs the Phase 166 verification suite (chains to Phase 17).
2. Structural checks on Phase167SecondMoment.lean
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
    print("Phase 167 verification suite")
    p105 = ROOT / "research" / "phase166" / "computational" / "phase166_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase166 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase166 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase167SecondMoment.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase167SecondMoment.lean (code lines)")

    print(f"  phase167 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['weightedTermFour167_eq_diagAdj_add_offDiagWeighted', 'offDiagWeightedTermFour_nonneg167', 'offDiagWeightedFour_nonneg167', 'weightedCharSecondMomentFour_eq_diagAdj_add_offDiagWeighted167', 'diagAdjTermFour_le167', 'diagAdjFour_le167', 'offDiagWeightedTermFour_le167', 'offDiagWeightedFour_le167', 'pairsSumFour_eq_omegaSum_add_offDiagCount167', 'weightedCharSecondMomentFour_le167', 'correctedSecondMomentBoundFour_proved167', 'offDiagFour_nonneg167', 'unweightedCharSecondMomentFour_eq167', 'unweightedCharSecondMomentFour_le167', 'parseval_real167', 'pairsCardFour_eq_sum_classCount_sq167', 'sum_classCountFour_eq167', 'pairsCardFour_eq_omega_add_offClass167', 'offClassFour_nonneg167', 'weightedTermFour_nonneg167', 'half_mainTerm_le_weightedTerm167', 'sum_mainTerm_half_le_weighted167', 'two_le_totient_ordFour_of_gt167', 'not_card_mul_weighted_le_of_forall_good167', 'not_secondMomentHypFour_of_eventually_forall_good167']


if __name__ == "__main__":
    sys.exit(main())
