#!/usr/bin/env python3
"""Phase 149 verification suite.

1. Re-runs the Phase 148 verification suite (chains to Phase 17).
2. Structural checks on Phase149Mertens.lean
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
    print("Phase 149 verification suite")
    p105 = ROOT / "research" / "phase148" / "computational" / "phase148_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase148 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase148 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase149Mertens.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase149Mertens.lean (code lines)")

    print(f"  phase149 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['not_squarefree_zero', 'sqfInd_apply', 'sqfInd_nonneg', 'sqfInd_le_one', 'sqfInd_zero', 'muReal_zero', 'muReal_eq_zero_of_not_squarefree', 'sqfInd_eq_one_of_muReal_ne_zero', 'abs_muReal_le_one', 'muPlus_nonneg', 'muMinus_nonneg', 'muPlus_le_one', 'muMinus_le_one', 'muPlus_sub_muMinus', 'muPlus_zero', 'muMinus_zero', 'mertensReal_eq_mertensSum', 'norm_mertensSum_eq_abs_mertensReal', 'abs_mertensReal_le', 'sum_divisors_moebius_int', 'sum_moebius_floor_eq_one', 'sum_muReal_floor_eq_one', 'psi_natCast_eq_sum_Icc', 'sum_muReal_log_floor_eq_neg_psi', 'sqfIndC_zero', 'sqfIndC_mul_of_coprime', 'sqfIndC_eq_coe_sqfInd', 'tsum_term_sqfIndC_prime_pow', 'LSeries_sqfIndC', 'LSeries_muC', 'two_mul_re_ge_two', 'invZeta2_ne_zero', 'differentiableAt_invZeta2', 'continuousAt_invZeta2', 'continuousOn_zetaSubPole', 'continuousOn_slopeInvZeta2', 'tendsto_inv_riemannZeta_nhdsNE_one', 'continuousOn_invZeta', 'continuousOn_invZeta2', 'continuousOn_mertensGplus', 'continuousOn_mertensGminus', 'summable_norm_term_sqfIndC', 'LSeriesSummable_sqfIndC', 'LSeries_muPlus', 'LSeries_muMinus', 'eqOn_mertensGplus', 'eqOn_mertensGminus', 'sum_range_muPlus_le', 'sum_range_muMinus_le', 'tendsto_muPlus_sum_div', 'tendsto_muMinus_sum_div', 'tendsto_mertensReal_div_atTop', 'mertensReal_abs_le_epsilon', 'mertensSum_norm_le_epsilon', 'typeII_central_bound_epsilon', 'cast_div_le_succ_div', 'sum_Icc_one_cast_id', 'typeII_splitSum_le', 'typeII_central_bound_epsilon_merged']


if __name__ == "__main__":
    sys.exit(main())
