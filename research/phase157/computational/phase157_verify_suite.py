#!/usr/bin/env python3
"""Phase 157 verification suite.

1. Re-runs the Phase 156 verification suite (chains to Phase 17).
2. Structural checks on Phase157MertensRate.lean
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
    print("Phase 157 verification suite")
    p105 = ROOT / "research" / "phase156" / "computational" / "phase156_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase156 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase156 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase157MertensRate.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase157MertensRate.lean (code lines)")

    print(f"  phase157 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['D157_pos', 'D157_nonneg', 'log_abs_add_two_pos', 'width157_pos', 'delta157_le_width157', 'exists_riemannZeta_ne_zero_le_delta157', 'delta157_le_quarter', 'norm_inv_riemannZeta_le_two_div', 'invZeta_of_ne', 'invZeta_one', 'perronIntegrand157_one', 'norm_perronIntegrand157_eq', 'differentiableAt_perronIntegrand157', 'continuousAt_perronIntegrand157_one', 'continuousOn_perronIntegrand157_rect', 'norm_integral_perronIntegrand157_vertical_le', 'norm_integral_perronIntegrand157_horizontal_le', 'norm_integral_perronIntegrand157_c_le', 'mertensReal_abs_le_contourErr157', 'contourErr157_ge']


if __name__ == "__main__":
    sys.exit(main())
