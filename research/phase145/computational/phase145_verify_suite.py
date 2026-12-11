#!/usr/bin/env python3
"""Phase 145 verification suite.

1. Re-runs the Phase 144 verification suite (chains to Phase 17).
2. Structural checks on Phase145DeltaParam.lean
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
    print("Phase 145 verification suite")
    p105 = ROOT / "research" / "phase144" / "computational" / "phase144_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase144 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase144 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase145DeltaParam.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase145DeltaParam.lean (code lines)")

    print(f"  phase145 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['squarefree145_nat_6', 'sqfInt145_base_3', 'sqfInt145_base_6', 'three_pow145_two_mul', 'three_pow145_two_mul_add_one', 'sqfInt145_even_k', 'sqfInt145_even_four', 'sqfInt145_even_sixteen', 'sqfInt145_even_sixtyfour_cube', 'sqfInt145_odd_k', 'sqfInt145_odd_four', 'sqfInt145_odd_sixteen', 'sqfInt145_odd_sixtyfour_cube', 'disc145_even_k', 'disc145_even_neg_k', 'disc145_even_four', 'disc145_even_neg_four', 'disc145_even_sixteen', 'disc145_even_neg_sixteen', 'disc145_even_sixtyfour_cube', 'disc145_even_neg_sixtyfour_cube', 'disc145_odd_k', 'disc145_odd_neg_k', 'disc145_odd_four', 'disc145_odd_neg_four', 'disc145_odd_sixteen', 'disc145_odd_neg_sixteen', 'disc145_odd_sixtyfour_cube', 'disc145_odd_neg_sixtyfour_cube', 'sqfInt145_even_four_k', 'sqfInt145_odd_four_k', 'not_quarticArith145_even_k', 'not_quarticArith145_even_four_k', 'not_quarticArith145_odd_k', 'not_quarticArith145_odd_four_k', 'factorization145_two_six', 'factorization145_two_twelve', 'multiplicity145_two_six', 'multiplicity145_two_twelve', 'sqfInt145_even_k_mul_two', 'sqfInt145_odd_k_mul_two', 'sqfInt145_even_k_mul_two_pow_three', 'sqfInt145_odd_k_mul_two_pow_three', 'sqfInt145_even_k_mul_eight', 'sqfInt145_odd_k_mul_eight', 'sqfInt145_even_k_cube_mul_two_pow_three', 'sqfInt145_odd_k_cube_mul_two_pow_three', 'sqfInt145_even_k_cube_mul_eight', 'sqfInt145_odd_k_cube_mul_eight', 'disc145_even_k_mul_two', 'disc145_even_neg_k_mul_two', 'disc145_odd_k_mul_two', 'disc145_odd_neg_k_mul_two', 'disc145_even_k_mul_two_pow_three', 'disc145_even_neg_k_mul_two_pow_three', 'disc145_odd_k_mul_two_pow_three', 'disc145_odd_neg_k_mul_two_pow_three', 'disc145_even_k_mul_eight', 'disc145_even_neg_k_mul_eight', 'disc145_odd_k_mul_eight', 'disc145_odd_neg_k_mul_eight', 'disc145_even_k_cube_mul_two_pow_three', 'disc145_even_neg_k_cube_mul_two_pow_three', 'disc145_odd_k_cube_mul_two_pow_three', 'disc145_odd_neg_k_cube_mul_two_pow_three', 'disc145_even_k_cube_mul_eight', 'disc145_even_neg_k_cube_mul_eight', 'disc145_odd_k_cube_mul_eight', 'disc145_odd_neg_k_cube_mul_eight', 'sqfInt145_even_k_cube_mul_two', 'sqfInt145_odd_k_cube_mul_two', 'sqfInt145_even_k_cube_mul_two_pow_one', 'sqfInt145_odd_k_cube_mul_two_pow_one', 'disc145_even_k_cube', 'disc145_even_neg_k_cube', 'disc145_odd_k_cube', 'disc145_odd_neg_k_cube', 'disc145_even_k_cube_mul_two', 'disc145_even_neg_k_cube_mul_two', 'disc145_odd_k_cube_mul_two', 'disc145_odd_neg_k_cube_mul_two', 'disc145_even_k_cube_mul_two_pow_one', 'disc145_even_neg_k_cube_mul_two_pow_one', 'disc145_odd_k_cube_mul_two_pow_one', 'disc145_odd_neg_k_cube_mul_two_pow_one', 'd2arith145_even_1_1', 'd2arith145_even_1_2', 'd2arith145_even_1_3', 'd2arith145_even_1_6', 'd2arith145_even_2_1', 'd2arith145_even_2_2', 'd2arith145_even_2_3', 'd2arith145_even_2_6', 'd2arith145_even_3_1', 'd2arith145_even_3_2', 'd2arith145_even_3_3', 'd2arith145_even_3_6', 'd2arith145_even_6_1', 'd2arith145_even_6_2', 'd2arith145_even_6_3', 'd2arith145_even_6_6', 'd2arith145_odd_1_1', 'd2arith145_odd_1_2', 'd2arith145_odd_1_3', 'd2arith145_odd_1_6', 'd2arith145_odd_2_1', 'd2arith145_odd_2_2', 'd2arith145_odd_2_3', 'd2arith145_odd_2_6', 'd2arith145_odd_3_1', 'd2arith145_odd_3_2', 'd2arith145_odd_3_3', 'd2arith145_odd_3_6', 'd2arith145_odd_6_1', 'd2arith145_odd_6_2', 'd2arith145_odd_6_3', 'd2arith145_odd_6_6', 'arithC145_even_1_1', 'arithC145_even_1_2', 'arithC145_even_1_3', 'arithC145_even_1_6', 'arithC145_even_2_1', 'arithC145_even_2_2', 'arithC145_even_2_3', 'arithC145_even_2_6', 'arithC145_even_3_1', 'arithC145_even_3_2', 'arithC145_even_3_3', 'arithC145_even_3_6', 'arithC145_even_6_1', 'arithC145_even_6_2', 'arithC145_even_6_3', 'arithC145_even_6_6', 'arithC145_odd_1_1', 'arithC145_odd_1_2', 'arithC145_odd_1_3', 'arithC145_odd_1_6', 'arithC145_odd_2_1', 'arithC145_odd_2_2', 'arithC145_odd_2_3', 'arithC145_odd_2_6', 'arithC145_odd_3_1', 'arithC145_odd_3_2', 'arithC145_odd_3_3', 'arithC145_odd_3_6', 'arithC145_odd_6_1', 'arithC145_odd_6_2', 'arithC145_odd_6_3', 'arithC145_odd_6_6', 'deltaSumOver145_even_two_three', 'deltaSumOver145_odd_two_three', 'not_prime_dvd145_two_mul_three_pow', 'deltaBasePosFour145_of_base_pos', 'deltaBasePosFour145_even', 'deltaBasePosFour145_odd', 'deltaBasePosFour145', 'deltaSumOver145_of_even', 'deltaSumOver145_of_odd', 'sqfInt145_two_mul_three_pow_of_even', 'sqfInt145_two_mul_three_pow_of_odd', 'hrAll145_two_mul_three_pow_pow_two', 'A_two_mul_three_pow_infinite_of_averagedChebotarev_abcPow10_signed', 'A_two_mul_three_pow_pow_two_infinite_of_averagedChebotarev_abcPow10_signed']


if __name__ == "__main__":
    sys.exit(main())
