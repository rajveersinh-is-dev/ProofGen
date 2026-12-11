#!/usr/bin/env python3
"""Phase 159 verification suite.

1. Re-runs the Phase 158 verification suite (chains to Phase 17).
2. Structural checks on Phase159MertensRate2.lean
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
    print("Phase 159 verification suite")
    p105 = ROOT / "research" / "phase158" / "computational" / "phase158_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase158 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase158 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase159MertensRate2.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase159MertensRate2.lean (code lines)")

    print(f"  phase159 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['D159_pos', 'D159_nonneg', 'width159_pos', 'delta159_le_width159', 'exists_riemannZeta_ne_zero_le_delta159', 'delta159_le_quarter', 'mertensReal_abs_le_contourErr159', 'log_le_eps_inv_mul_rpow', 'four_add_log_le_mul_rpow', 'delta159_ge', 'delta159_mul_log_ge', 'KT159_le', 'exists_contourErr159_le_div_log_rpow', 'exists_mertensReal_abs_le_div_log_rpow']


if __name__ == "__main__":
    sys.exit(main())
