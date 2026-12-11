#!/usr/bin/env python3
"""Phase 153 verification suite.

1. Re-runs the Phase 152 verification suite (chains to Phase 17).
2. Structural checks on Phase153MiddleStrip.lean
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
    print("Phase 153 verification suite")
    p105 = ROOT / "research" / "phase152" / "computational" / "phase152_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase152 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase152 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase153MiddleStrip.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase153MiddleStrip.lean (code lines)")

    print(f"  phase153 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['norm_cpow_neg_sub_le', 'norm_cpow_neg_deriv_sub_le', 'rpow_neg_add_one_le', 'sum_Ico_succ_sub', 'sum_Ico_rpow_neg_add_one_le', 'norm_sum_range_neg_one_pow_le', 'norm_two_cpow_one_sub', 'one_third_le_norm_one_sub_two_cpow', 'one_sixth_le_norm_one_sub_two_cpow', 'norm_cpow_neg_second_sub_le', 'norm_eta_term', 'norm_eta_term_sub_le', 'norm_eta_term_second_sub_le', 'sum_range_neg_one_pow_succ', 'norm_sum_Ico_eta_le', 'norm_etaPartial_le', 'tendsto_etaPartial', 'norm_dirichletEta_le', 'differentiableOn_dirichletEta', 'dirichletEta_eq_of_one_lt_re', 'dirichletEta_eq', 'norm_riemannZeta_le_of_eta', 'norm_riemannZeta_le_of_eta_mem', 'norm_riemannZeta_one_add_I_le_one_le', 'norm_riemannZeta_le_of_mem_one_le', 'norm_riemannZeta_I_mul_le_one_le', 'norm_Gamma_mul_cos_le_of_re_mem', 'norm_riemannZeta_le_of_mem_three_quarter', "stripBoundHyp'_proved", "norm_deriv_riemannZeta_le_of_strip'", "mvBoundHyp_of_stripBoundHyp'", "riemannZeta_ne_zero_of_stripBoundHyp'", 'riemannZeta_ne_zero_of_im_ge_two']


if __name__ == "__main__":
    sys.exit(main())
