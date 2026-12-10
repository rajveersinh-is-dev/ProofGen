#!/usr/bin/env python3
"""Phase 77 verification suite.

1. Re-runs the Phase 76 verification suite (chains to Phase 17).
2. Structural checks on Phase77WienerIkehara.lean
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
    print("Phase 77 verification suite")
    p76 = ROOT / "research" / "phase76" / "computational" / "phase76_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p76)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase76 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase76 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase77WienerIkehara.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase77WienerIkehara.lean (code lines)")

    print(f"  phase77 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['LambdaK_nonneg', 'LambdaK_eq_sum_primeLe', 'sum_Icc_indicator_eq', 'psiK_eq_sum_LambdaK', 'LambdaK_le_finrank_mul_vonMangoldt', 'sum_range_LambdaK_le', 'norm_absNorm_cpow_heightOne', 'lseriesSummable_idealCount', 'abscissaOfAbsConv_idealCount_le_one', 'differentiableAt_dedekindZeta', 'dedekindZeta_ne_zero_of_one_lt_re', 'LambdaK_zero', 'LambdaK_one', 'one_sub_absNorm_cpow_ne_zero', 'summable_absNorm_cpow_heightOne', 'LambdaK_eq_sum_filter', 'primePowNorm_ge_two', 'tsum_fiber_primePowTerm', 'summable_primePowTerm', 'lseries_LambdaKOverLog_eq', 'exp_lseries_LambdaKOverLog_eq', 'logMul_LambdaKOverLog', 'lseriesSummable_LambdaK', 'abscissaOfAbsConv_LambdaK_le_one', 'primeIdealTheoremHyp_of_continuation_nonvanishing_logderiv', 'primeIdealTheoremHyp_KMN_of_continuation_nonvanishing_logderiv', 'zetaKLogDerivHyp_proved', 'primeIdealTheoremHyp_of_continuation_nonvanishing', 'primeIdealTheoremHyp_KMN_of_continuation_nonvanishing']


if __name__ == "__main__":
    sys.exit(main())
