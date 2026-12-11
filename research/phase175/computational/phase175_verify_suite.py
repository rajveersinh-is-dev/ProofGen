#!/usr/bin/env python3
"""Phase 175 verification suite.

1. Re-runs the Phase 174 verification suite (chains to Phase 17).
2. Structural checks on Phase175PiPsi.lean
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
    print("Phase 175 verification suite")
    p105 = ROOT / "research" / "phase174" / "computational" / "phase174_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase174 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase174 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase175PiPsi.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase175PiPsi.lean (code lines)")

    print(f"  phase175 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['log_two_ge_half175', 'log_ten_ge_two175', 'thetaAP_le_psiAP', 'psiAP_eq_thetaAP_add_ppCorr175', 'ppCorr175_nonneg', 'ppCorr175_le_sqrt_mul_log', 'piAP_eq_thetaAP_div_log_add_integral175', 'sum_Icc_zero_thetaAP175', 'lam_zero175', 'sum_Icc_zero_psiAP175', 'integral_one_div_mul_log_sq_le175', 'intervalIntegrable_abelStep175', 'thetaAP_nonneg']


if __name__ == "__main__":
    sys.exit(main())
