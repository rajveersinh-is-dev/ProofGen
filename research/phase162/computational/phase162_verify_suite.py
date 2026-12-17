#!/usr/bin/env python3
"""Phase 162 verification suite.

1. Re-runs the Phase 161 verification suite (chains to Phase 17).
2. Structural checks on Phase162SmallIm.lean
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
    print("Phase 162 verification suite")
    p105 = ROOT / "research" / "phase161" / "computational" / "phase161_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase161 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase161 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase162SmallIm.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase162SmallIm.lean (code lines)")

    print(f"  phase162 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['exists_norm_riemannZeta₁_ge_of_mem_rectangle', 'exists_norm_deriv_riemannZeta₁_le_of_mem_rectangle', 'D159_ge_one', 'delta159_le_one_div_log', 'exists_T0_CG_mul_delta159_le', 'convex_rectangle_half', 'exists_T0_smallIm_rectangle_bound', 'exists_T0_smallIm_segment_bound', 'mertensReal_abs_le_contourErr162', 'exists_mertensReal_abs_le_div_log_rpow_v3', 'exists_mertensReal_abs_le_div_log_rpow_v3_of_perron']


if __name__ == "__main__":
    sys.exit(main())
