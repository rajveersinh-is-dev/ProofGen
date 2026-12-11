#!/usr/bin/env python3
"""Phase 151 verification suite.

1. Re-runs the Phase 150 verification suite (chains to Phase 17).
2. Structural checks on Phase151ZeroFree.lean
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
    print("Phase 151 verification suite")
    p105 = ROOT / "research" / "phase150" / "computational" / "phase150_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase150 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase150 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase151ZeroFree.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase151ZeroFree.lean (code lines)")

    print(f"  phase151 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['norm_Gamma_le_realGamma', 'realGamma_le_two_of_mem_Icc', 'norm_riemannZeta_le_three_of_three_half_le_re', 'riemannZeta_norm_one_sub', 'le_norm_Gamma_mul_cos_I_sq', 'norm_riemannZeta_I_mul_le', 'norm_riemannZeta_le_log_of_mem', 'one_le_norm_riemannZeta_product', 'riemannZeta_ne_zero_of_MVBoundHyp', 'riemannZeta_ne_zero_of_MVBoundHyp_log_sq', 'norm_deriv_riemannZeta_le_of_strip', 'mvBoundHyp_of_stripBoundHyp', 'riemannZeta_ne_zero_of_stripBoundHyp']


if __name__ == "__main__":
    sys.exit(main())
