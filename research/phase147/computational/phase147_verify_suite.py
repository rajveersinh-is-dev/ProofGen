#!/usr/bin/env python3
"""Phase 147 verification suite.

1. Re-runs the Phase 146 verification suite (chains to Phase 17).
2. Structural checks on Phase147DeltaParam2.lean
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
    print("Phase 147 verification suite")
    p105 = ROOT / "research" / "phase146" / "computational" / "phase146_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase146 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase146 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase147DeltaParam2.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase147DeltaParam2.lean (code lines)")

    print(f"  phase147 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['two_pow147_two_mul', 'two_pow147_two_mul_add_one', 'sqfInt147_even_k', 'sqfInt147_even_coeff6', 'sqfInt147_even_coeff24', 'sqfInt147_even_coeff12', 'sqfInt147_even_coeff54cube', 'sqfInt147_even_coeff216cube', 'sqfInt147_even_coeff27cube', 'sqfInt147_even_mon2k', 'sqfInt147_even_mon4k', 'sqfInt147_even_mon8k', 'sqfInt147_even_k_mul_two', 'sqfInt147_even_k_mul_two_pow_one', 'sqfInt147_even_k_mul_two_pow_three', 'sqfInt147_even_k_mul_eight', 'sqfInt147_even_four_k', 'sqfInt147_even_k_cube_mul_two', 'sqfInt147_even_k_cube_mul_two_pow_one', 'sqfInt147_even_k_cube_mul_two_pow_three', 'sqfInt147_even_k_cube_mul_eight', 'sqfInt147_even_k_cube', 'sqfInt147_odd_k', 'sqfInt147_odd_coeff6', 'sqfInt147_odd_coeff24', 'sqfInt147_odd_coeff12', 'sqfInt147_odd_coeff54cube', 'sqfInt147_odd_coeff216cube', 'sqfInt147_odd_coeff27cube', 'sqfInt147_odd_mon2k', 'sqfInt147_odd_mon4k', 'sqfInt147_odd_mon8k', 'sqfInt147_odd_k_mul_two', 'sqfInt147_odd_k_mul_two_pow_one', 'sqfInt147_odd_k_mul_two_pow_three', 'sqfInt147_odd_k_mul_eight', 'sqfInt147_odd_four_k', 'sqfInt147_odd_k_cube_mul_two', 'sqfInt147_odd_k_cube_mul_two_pow_one', 'sqfInt147_odd_k_cube_mul_two_pow_three', 'sqfInt147_odd_k_cube_mul_eight', 'sqfInt147_odd_k_cube', 'disc147_even_k', 'disc147_even_neg_k', 'disc147_even_coeff6', 'disc147_even_neg_coeff6', 'disc147_even_coeff24', 'disc147_even_neg_coeff24', 'disc147_even_coeff12', 'disc147_even_neg_coeff12', 'disc147_even_coeff54cube', 'disc147_even_neg_coeff54cube', 'disc147_even_coeff216cube', 'disc147_even_neg_coeff216cube', 'disc147_even_coeff27cube', 'disc147_even_neg_coeff27cube', 'disc147_even_mon2k', 'disc147_even_neg_mon2k', 'disc147_even_mon4k', 'disc147_even_neg_mon4k', 'disc147_even_mon8k', 'disc147_even_neg_mon8k', 'disc147_even_k_mul_two', 'disc147_even_neg_k_mul_two', 'disc147_even_k_mul_two_pow_one', 'disc147_even_neg_k_mul_two_pow_one', 'disc147_even_k_mul_two_pow_three', 'disc147_even_neg_k_mul_two_pow_three', 'disc147_even_k_mul_eight', 'disc147_even_neg_k_mul_eight', 'disc147_even_four_k', 'disc147_even_neg_four_k', 'disc147_even_k_cube_mul_two', 'disc147_even_neg_k_cube_mul_two', 'disc147_even_k_cube_mul_two_pow_one', 'disc147_even_neg_k_cube_mul_two_pow_one', 'disc147_even_k_cube_mul_two_pow_three', 'disc147_even_neg_k_cube_mul_two_pow_three', 'disc147_even_k_cube_mul_eight', 'disc147_even_neg_k_cube_mul_eight', 'disc147_even_k_cube', 'disc147_even_neg_k_cube', 'disc147_odd_k', 'disc147_odd_neg_k', 'disc147_odd_coeff6', 'disc147_odd_neg_coeff6', 'disc147_odd_coeff24', 'disc147_odd_neg_coeff24', 'disc147_odd_coeff12', 'disc147_odd_neg_coeff12', 'disc147_odd_coeff54cube', 'disc147_odd_neg_coeff54cube', 'disc147_odd_coeff216cube', 'disc147_odd_neg_coeff216cube', 'disc147_odd_coeff27cube', 'disc147_odd_neg_coeff27cube', 'disc147_odd_mon2k', 'disc147_odd_neg_mon2k', 'disc147_odd_mon4k', 'disc147_odd_neg_mon4k', 'disc147_odd_mon8k', 'disc147_odd_neg_mon8k', 'disc147_odd_k_mul_two', 'disc147_odd_neg_k_mul_two', 'disc147_odd_k_mul_two_pow_one', 'disc147_odd_neg_k_mul_two_pow_one', 'disc147_odd_k_mul_two_pow_three', 'disc147_odd_neg_k_mul_two_pow_three', 'disc147_odd_k_mul_eight', 'disc147_odd_neg_k_mul_eight', 'disc147_odd_four_k', 'disc147_odd_neg_four_k', 'disc147_odd_k_cube_mul_two', 'disc147_odd_neg_k_cube_mul_two', 'disc147_odd_k_cube_mul_two_pow_one', 'disc147_odd_neg_k_cube_mul_two_pow_one', 'disc147_odd_k_cube_mul_two_pow_three', 'disc147_odd_neg_k_cube_mul_two_pow_three', 'disc147_odd_k_cube_mul_eight', 'disc147_odd_neg_k_cube_mul_eight', 'disc147_odd_k_cube', 'disc147_odd_neg_k_cube', 'not_quarticArith147_even_k', 'not_quarticArith147_even_four_k', 'not_quarticArith147_odd_k', 'not_quarticArith147_odd_four_k', 'd2arith147_even_1_1', 'd2arith147_even_1_2', 'd2arith147_even_1_3', 'd2arith147_even_1_6', 'd2arith147_even_2_1', 'd2arith147_even_2_2', 'd2arith147_even_2_3', 'd2arith147_even_2_6', 'd2arith147_even_3_1', 'd2arith147_even_3_2', 'd2arith147_even_3_3', 'd2arith147_even_3_6', 'd2arith147_even_6_1', 'd2arith147_even_6_2', 'd2arith147_even_6_3', 'd2arith147_even_6_6', 'd2arith147_odd_1_1', 'd2arith147_odd_1_2', 'd2arith147_odd_1_3', 'd2arith147_odd_1_6', 'd2arith147_odd_2_1', 'd2arith147_odd_2_2', 'd2arith147_odd_2_3', 'd2arith147_odd_2_6', 'd2arith147_odd_3_1', 'd2arith147_odd_3_2', 'd2arith147_odd_3_3', 'd2arith147_odd_3_6', 'd2arith147_odd_6_1', 'd2arith147_odd_6_2', 'd2arith147_odd_6_3', 'd2arith147_odd_6_6', 'arithC147_even_1_1', 'arithC147_even_1_2', 'arithC147_even_1_3', 'arithC147_even_1_6', 'arithC147_even_2_1', 'arithC147_even_2_2', 'arithC147_even_2_3', 'arithC147_even_2_6', 'arithC147_even_3_1', 'arithC147_even_3_2', 'arithC147_even_3_3', 'arithC147_even_3_6', 'arithC147_even_6_1', 'arithC147_even_6_2', 'arithC147_even_6_3', 'arithC147_even_6_6', 'arithC147_odd_1_1', 'arithC147_odd_1_2', 'arithC147_odd_1_3', 'arithC147_odd_1_6', 'arithC147_odd_2_1', 'arithC147_odd_2_2', 'arithC147_odd_2_3', 'arithC147_odd_2_6', 'arithC147_odd_3_1', 'arithC147_odd_3_2', 'arithC147_odd_3_3', 'arithC147_odd_3_6', 'arithC147_odd_6_1', 'arithC147_odd_6_2', 'arithC147_odd_6_3', 'arithC147_odd_6_6', 'deltaSumOver147_even_two_three', 'deltaSumOver147_odd_two_three', 'not_prime_dvd147_two_pow_mul_three', 'deltaBasePosFour147_of_base_pos', 'deltaBasePosFour147_even', 'deltaBasePosFour147_odd', 'deltaBasePosFour147', 'deltaSumOver147_of_even', 'deltaSumOver147_of_odd', 'sqfInt147_two_pow_mul_three_of_even', 'sqfInt147_two_pow_mul_three_of_odd', 'hrAll147_two_pow_mul_three', 'even_two_pow_mul_three147', 'A_two_pow_mul_three_infinite_of_averagedChebotarev_abcPow10_signed', 'A_two_pow_mul_three_infinite_terminal', 'A_two_pow_mul_three_infinite_terminal_of_pairs']


if __name__ == "__main__":
    sys.exit(main())
