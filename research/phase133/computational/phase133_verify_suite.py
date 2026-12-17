#!/usr/bin/env python3
"""Phase 133 verification suite.

1. Re-runs the Phase 132 verification suite (chains to Phase 17).
2. Structural checks on Phase133Hilbert.lean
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
    print("Phase 133 verification suite")
    p105 = ROOT / "research" / "phase132" / "computational" / "phase132_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase132 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase132 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase133Hilbert.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase133Hilbert.lean (code lines)")

    print(f"  phase133 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['two_mul_abs_le_abs_sin_pi_mul', 'norm_one_sub_exp2pi', 'normSq_one_sub_mul_exp2pi', 'sum_inv_sq_Icc_le_two', 'errCot_neg', 'abs_errCot_le_one_of_pos', 'abs_errCot_le_one', 'card_le_of_spaced_circle', 'sum_bucket_le', 'norm_bilin_le', 'rhoOf_pos', 'rhoOf_lt_one', 'one_sub_rhoOf', 'rhoOf_ge_half', 'one_sub_rhoOf_le', 'two_thirds_le_one_sub_rhoOf', 'one_sub_rhoOf_sq_le', 'exp2pi_re', 'exp2pi_im', 'exp2pi_neg_eq_inv', 'cotPi_zero', 'sRho_zero', 'dRho_zero', 'cotPi_neg', 'sRho_neg', 'dRho_neg', 'circDisp_comm_neg', 'cotPi_cast', 'two_sRho_cast', 'two_dRho_cast', 'abs_dRho_le', 'poissonK_zero', 'poissonK_nonneg', 'poissonK_neg', 'poissonK_le', 'expSum_norm_sq_cast', 'conj_exp2pi_eq_inv', 'one_sub_ne_zero_of_norm_lt_one', 'summable_pow_succ', 'tsum_pow_succ', 'two_sRho_eq_tsum', 'poissonK_cast_series', 'abs_sin_pi_sub_eq_abs_sin_pi_circDisp', 'expSum_norm_sq_le', 'norm_rho_mul_exp2pi_lt_one', 'norm_rho_mul_exp2pi_inv_lt_one', 'pow_mul_exp2pi_circDisp', 'pow_mul_exp2pi_circDisp_inv', 'abs_sin_pi_mul_le_of_circDisp', 'summable_finset_sum_fun', 'poisson_row_le', 'tsum_expSum_le', 'norm_sRho_bilin_le', 'norm_dRho_bilin_le', 'hilbert_cot_le', 'errCot_zero', 'hilbert_circDisp_le', 'cotPi_add_one', 'cotPi_sub_one', 'card_le_of_spaced_line', 'hilbert_signed_le_line', 'norm_twistB', 'twistB_mul_conj', 'dual_additive_sharp', 'additive_sharp_le', 'additive_farey_sharp', 'largeSieve_prim_sharp']


if __name__ == "__main__":
    sys.exit(main())
