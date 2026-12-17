#!/usr/bin/env python3
"""Phase 160 verification suite.

1. Re-runs the Phase 159 verification suite (chains to Phase 17).
2. Structural checks on Phase160StripLower.lean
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
    print("Phase 160 verification suite")
    p105 = ROOT / "research" / "phase159" / "computational" / "phase159_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase159 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase159 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase160StripLower.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase160StripLower.lean (code lines)")

    print(f"  phase160 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['one_le_log_abs_add_two', 'one_le_D159', 'width159_le_quarter', 'norm_riemannZeta_add_two_I_le', 'width159_pow_three_div_le_norm_pow_four', 'norm_riemannZeta_one_add_width_add_I_le', 'width159_pow_three_div_le_norm_pow_four_strip', 'Q160_le', 'invZeta_norm_le_Q160', 'exists_riemannZeta_pow_four_ge_strip160', 'zetaInvBoundHyp160_proved']


if __name__ == "__main__":
    sys.exit(main())
