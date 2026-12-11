#!/usr/bin/env python3
"""Phase 178 verification suite.

1. Re-runs the Phase 177 verification suite (chains to Phase 17).
2. Structural checks on Phase178PsiRateSharp.lean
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
    print("Phase 178 verification suite")
    p105 = ROOT / "research" / "phase177" / "computational" / "phase177_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase177 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase177 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase178PsiRateSharp.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase178PsiRateSharp.lean (code lines)")

    print(f"  phase178 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['tendsto_residue178', 'exists_sharpWidth173', 'logDerivBound_mono178', 'sharpSigma178_le_one', 'sharpSigma178_lt_one', 'sharpSigma178_ne_one', 'half_le_sharpSigma178', 'sharpSigma178_pos', 'sharpSigma178_width_pos', 'continuous_line178', 'line178_re', 'line178_im', 'line178_ne_zero', 'line178_ne_one', 'continuousAt_deriv_zeta178', 'continuousAt_logDeriv_zeta178', 'vertical_pointwise178', 'continuousOn_vertical178', 'vertical_integral_bound178', 'rpow_one_add_inv_log178', 'horizontal_pointwise178', 'continuousOn_horizontal178', 'horizontal_integral_one178', 'horizontal_integral_bound178', 'exp_decay_mul_pow_le178', 'eta178_pos', 'eta178_le_half', 'eta178_le_quarter', 'four_le_div_eta178', 'sharpHeight178_eq_exp', 'exists_height_conditions178', 'exists_psiSharpErr178_le', 'psiRate_of_sharp178']


if __name__ == "__main__":
    sys.exit(main())
