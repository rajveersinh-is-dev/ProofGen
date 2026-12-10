#!/usr/bin/env python3
"""Phase 85 verification suite.

1. Re-runs the Phase 84 verification suite (chains to Phase 17).
2. Structural checks on Phase85TwoPartAll.lean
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
    print("Phase 85 verification suite")
    p84 = ROOT / "research" / "phase84" / "computational" / "phase84_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p84)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase84 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase84 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase85TwoPartAll.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase85TwoPartAll.lean (code lines)")

    print(f"  phase85 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['powTwoArith85_zero', 'powTwoArith85_one', 'prim_two_pow_succ_pow_eq_neg_one85', 'exists_prim_root_pow_two_fcyc85', 'sqfRat_neg_sq85', 'exists_pow_four_neg_sq_iff85', 'false_of_sq_eq_rat_mul_prim8_mem_cycloAdj85', 'eight_dvd_of_pow_eight_neg_sq_mem_cycloAdj85', 'exists_pow_eight_neg_rpow_four_iff85', 'exists_pow_eight_neg_sq_iff85', 'powTwoArith85_succ_succ', 'negSq85_two_neg', 'negSq85_three_neg', 'exists_pow_two_pow_rat_iff_powTwoArith85', 'powTwoArith85_two_iff_pow2Arith83', 'powTwoArith85_three_iff_powThreeArith84_of_factorization_two_eq_three', 'finrank_KMN_eq_arithComplete_all', 'd2arithAll_eq_d2arith_of_factorization_two_le_two', 'd2arithAll_eq_d2arithThree84_of_factorization_two_eq_three']


if __name__ == "__main__":
    sys.exit(main())
