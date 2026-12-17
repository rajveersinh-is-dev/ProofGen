#!/usr/bin/env python3
"""Phase 163 verification suite.

1. Re-runs the Phase 162 verification suite (chains to Phase 17).
2. Structural checks on Phase163Perron.lean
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
    print("Phase 163 verification suite")
    p105 = ROOT / "research" / "phase162" / "computational" / "phase162_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase162 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase162 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase163Perron.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase163Perron.lean (code lines)")

    print(f"  phase163 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['ofReal_cpow_exp163', 'norm_ofReal_cpow163', 'inv_add_mul_I_eq163', 'hasDerivAt_arctan_div163', 'hasDerivAt_half_log_sq_add163', 'hasDerivAt_antiderivVertical163', 'integral_inv_add_mul_I163', 'kernel163_one', 'norm_kernel163_one_sub_half', 'kernel163_one_le_half', 'norm_kernel_integrand163', 'continuous_kernel_integrand_path163', 'integral_rpow_exp163', 'integral_rpow_le_of_lt_one163', 'integral_rpow_le_of_one_lt163', 'norm_integral_horizontal163', 'norm_integral_vertical163', 'mul_exp_neg_le_one163', 'norm_integral_vertical_right163', 'norm_kernel163_of_lt_one', 'inv_add_mul_I_general163', 'hasDerivAt_half_log_add_sq163', 'integral_inv_horizontal163', 'integral_inv_vertical_general163', 'boundary_inv_rect163', 'dslope_cpow163', 'differentiable_dslope_cpow163', 'integral_kernel_eq_add163', 'boundary_kernel_rect163', 'integral_kernel_left_eq_neg163', 'norm_kernel163_sub_one_of_gt', 'norm_kernel163_sub_indicator', 'norm_muC163_le_one', 'muC163_zero', 'hasSum_muC163', 'norm_term_muC163_le', 'ofReal_cpow_div163', 'perronIntegrand_eq_tsum163', 'continuous_F163', 'integrable_F163', 'integral_norm_F163_le', 'summable_integral_norm_F163', 'perron_integral_eq_tsum163', 'target163_eq_zero_of_not_mem', 'summable_target163', 'tsum_target163', 'norm_err163_le', 'bound163_nonneg', 'summable_tail_bound163', 'summable_bound163', 'sum_inv_Icc_one_le163', 'sum_inv_Icc_one_nonneg163', 'sum_gA163', 'sum_gB163', 'sum_gD163', 'sum_gC163', 'sum_bound163_fin_le', 'tsum_tail_bound163_le', 'tsum_bound163_le', 'perron_corrected163', 'mertensReal_three', 'muReal_three', 'not_perronHyp157', 'mertensReal_abs_le_contourErr163', 'exists_mertensReal_abs_le_div_log_rpow_v3_163', 'exists_mertensReal_abs_le_div_log_rpow_v3_corrected163']


if __name__ == "__main__":
    sys.exit(main())
