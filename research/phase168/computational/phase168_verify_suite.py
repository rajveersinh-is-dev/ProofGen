#!/usr/bin/env python3
"""Phase 168 verification suite.

1. Re-runs the Phase 167 verification suite (chains to Phase 17).
2. Structural checks on Phase168TerminalRepair.lean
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
    print("Phase 168 verification suite")
    p105 = ROOT / "research" / "phase167" / "computational" / "phase167_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase167 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase167 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase168TerminalRepair.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase168TerminalRepair.lean (code lines)")

    print(f"  phase168 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['signedEquidHypFour_iff_weakHalf168', 'weakSigned168_of_nonpos', 'tendsto_nuSumFour_of_tendsto_mainFour_of_weakSigned168', 'weakSigned168_of_normSq_le', 'norm_AvgCharSumFour_sq_le_card_mul_pairsSubMain168', 'weakSigned168_of_card_mul_pairsSubMain_le', 'half_mainFour_le_pairsSubMain168', 'sq_mainFour_le_card_mul_pairsSubMain168', 'sq_mainFour_le_card_mul_weighted168', 'not_card_mul_pairsSubMain_le_of_forall_good168', 'not_card_mul_weighted_le_of_forall_good168', 'not_card_mul_weighted_le_of_good_subset168', 'mainTermFour_le_half_iff168', 'lt_four_pow_ordFour168', 'ordFour_le168', 'pow_succ_le_natAbs_four_pow_sub168', 'omegaFour_le_log168', 'cast_nuSumFour_sub_mainFour_eq_double168', 'sum_conductor_signedChar_eq168', 'sum_all_signedChar_eq_sum_conductor168', 'group_signed_double_eq_coeff168', 'A_infinite_of_UBAvg_abcPow10_weakSigned168', 'A_infinite_of_terminal_weak168', 'A_six_infinite_terminal_weak168', 'A_ten_infinite_terminal_weak168']


if __name__ == "__main__":
    sys.exit(main())
