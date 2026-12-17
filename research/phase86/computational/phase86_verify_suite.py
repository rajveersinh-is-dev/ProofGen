#!/usr/bin/env python3
"""Phase 86 verification suite.

1. Re-runs the Phase 85 verification suite (chains to Phase 17).
2. Structural checks on Phase86LevelResiduals.lean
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
    print("Phase 86 verification suite")
    p85 = ROOT / "research" / "phase85" / "computational" / "phase85_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p85)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase85 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase85 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase86LevelResiduals.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase86LevelResiduals.lean (code lines)")

    print(f"  phase86 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['coeffPair86_mem86', 'coeffPair86_repr86', 'coeffPair86_D_eq_zero86', 'mem_adjoin_pow_top86', 'two_pow_dvd_of_isPrimitiveRoot_mem_cycloAdj86', 'not_two_dvd_of_odd86', 'isPrimitiveRoot_eight_of_pow_four_eq_neg_one86', 'false_of_pow_two_pow_neg_rpow_four_mem_cycloAdj86', 'false_of_pow_eight_neg_sq_two_mem_cycloAdj86', 'isPrimitiveRoot_two_pow_of_pow_eq_neg_one86', 'two_pow_dvd_of_pow_two_pow_neg_sq_mem_cycloAdj86', 'pow_two_pow_neg_sq_iff86_cycloAdj', 'exists_pow_two_pow_neg_sq_iff86', 'not_exists_pow_eight_neg_sq_of_sqfNatAbs_eq_two86', 'powTwoArith86_zero', 'powTwoArith86_one', 'powTwoArith86_succ_succ', 'exists_pow_two_pow_rat_iff_powTwoArith86', 'powTwoArith86_two_iff_pow2Arith83', 'powTwoArith86_three_iff_powThreeArith84_of_factorization_two_eq_three', 'powTwoArith86_iff_powTwoArith85', 'finrank_KMN_eq_arithComplete_final', 'd2arithAll86_eq_d2arithAll']


if __name__ == "__main__":
    sys.exit(main())
