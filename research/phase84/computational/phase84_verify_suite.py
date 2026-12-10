#!/usr/bin/env python3
"""Phase 84 verification suite.

1. Re-runs the Phase 83 verification suite (chains to Phase 17).
2. Structural checks on Phase84NegSq.lean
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
    print("Phase 84 verification suite")
    p83 = ROOT / "research" / "phase83" / "computational" / "phase83_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p83)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase83 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase83 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase84NegSq.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase84NegSq.lean (code lines)")

    print(f"  phase84 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['quadDisc_dvd_of_sq_mem_cycloAdj84', 'not_sq_eq_two_mem_cycloAdj84', 'not_sq_eq_neg_one_mem_cycloAdj84', 'false_of_sq_eq_mem_cycloAdj_sq_two', 'false_of_pow_eight_neg_sq_mem_cycloAdj', 'not_exists_pow_eight_neg_sq_fcyc84', 'sqfRat_zero84', 'dvd_eight_and_not_dvd_sixteen_of_factorization_two_eq_three84', 'powThreeNegSq83_iff_false84', 'powThreeArith84_iff_powThreeArith83', 'exists_pow_eight_rat_iff_powThreeArith84', 'powThreeCond84_iff_powThreeCond83', 'powThreeCond84_iff', 'sInf_ord_two_rel_eq_of_factorization_two_eq_three84', 'd2arithGeneral_eq_d2arithThree84_of_factorization_two_eq_three', 'finrank_KMN_eq_arithComplete_general_s2three']


if __name__ == "__main__":
    sys.exit(main())
