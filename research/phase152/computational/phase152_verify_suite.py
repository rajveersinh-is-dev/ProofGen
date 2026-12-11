#!/usr/bin/env python3
"""Phase 152 verification suite.

1. Re-runs the Phase 151 verification suite (chains to Phase 17).
2. Structural checks on Phase152GammaDecay.lean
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
    print("Phase 152 verification suite")
    p105 = ROOT / "research" / "phase151" / "computational" / "phase151_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase151 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase151 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase152GammaDecay.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase152GammaDecay.lean (code lines)")

    print(f"  phase152 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['gamma_add_nat_eq_mul_prod', 'realGamma_add_nat_eq_mul_prod', 'norm_Gamma_le_realGamma_mul_prod', 'realGamma_le_max_endpoint', 'realGamma_le_four_of_mem', 'norm_add_natCast_sq', 'div_norm_add_natCast_le_sqrt_half', 'norm_Gamma_le_exp_decay', 'exists_norm_Gamma_le_exp_decay', 'hasDerivAt_mul_log_add_arctan', 'integral_log_one_add_sq_div_sq', 'antitoneOn_log_one_add_sq_div_sq', 'sum_log_one_add_sq_ge', 'norm_Gamma_le_sharp_decay', 'norm_cos_pi_div_two_le', 'norm_Gamma_mul_cos_le', 'exists_norm_Gamma_le_sharp_decay', 'norm_riemannZeta_le_of_neg_one_le_re_le_zero']


if __name__ == "__main__":
    sys.exit(main())
