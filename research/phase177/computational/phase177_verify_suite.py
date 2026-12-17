#!/usr/bin/env python3
"""Phase 177 verification suite.

1. Re-runs the Phase 176 verification suite (chains to Phase 17).
2. Structural checks on Phase177SharpWidth.lean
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
    print("Phase 177 verification suite")
    p105 = ROOT / "research" / "phase176" / "computational" / "phase176_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase176 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase176 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase177SharpWidth.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase177SharpWidth.lean (code lines)")

    print(f"  phase177 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['three_four_one_trig_nonneg', 're_vonMangoldt_term', 'additive_three_four_one', 'riemannZeta₁_ne_zero_of_mem_Icc', 'exists_neg_logDeriv_zeta_le', 'delta177_pos', 'delta177_le_half', 'delta177_mul_lt', 'four_div_lt_three_div_add', 'riemannZeta_ne_zero_of_logDeriv_zeroPrincipalPart177', 'exists_riemannZeta_ne_zero_sharp177', 'norm_deriv_le_of_borelCaratheodory']


if __name__ == "__main__":
    sys.exit(main())
