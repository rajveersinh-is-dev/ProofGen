#!/usr/bin/env python3
"""Phase 158 verification suite.

1. Re-runs the Phase 157 verification suite (chains to Phase 17).
2. Structural checks on Phase158SharpWidth.lean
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
    print("Phase 158 verification suite")
    p105 = ROOT / "research" / "phase157" / "computational" / "phase157_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase157 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase157 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase158SharpWidth.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase158SharpWidth.lean (code lines)")

    print(f"  phase158 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['add_two_mul_sqrt_add_two_mul_four_add_log_mul_exp_neg_sq_le', 'exists_norm_riemannZeta₁_zero_add_I_le_v2', 'exists_norm_riemannZeta₁_le_rpow_interp01_v2', 'exists_norm_riemannZeta_le_rpow_interp01_v2', 'exists_norm_riemannZeta_le_rpow_eighth_interp01_v2', 'exists_norm_deriv_riemannZeta_le_interp01_v2', 'mvBoundHyp_of_deriv_bound_interp01_v2', 'exists_riemannZeta_ne_zero_interp01_v2']


if __name__ == "__main__":
    sys.exit(main())
