#!/usr/bin/env python3
"""Phase 173 verification suite.

1. Re-runs the Phase 172 verification suite (chains to Phase 17).
2. Structural checks on Phase173PsiRate.lean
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
    print("Phase 173 verification suite")
    p105 = ROOT / "research" / "phase172" / "computational" / "phase172_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase172 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase172 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase173PsiRate.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase173PsiRate.lean (code lines)")

    print(f"  phase173 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['lam_apply_zero173', 'lamC173_zero', 'norm_lamC173', 'psiChi_one_mod_one173', 'targetLam173_eq_zero_of_not_mem', 'summable_targetLam173', 'tsum_targetLam173', 'boundLam173_nonneg', 'norm_lamErr173_le', 'summable_lam_div_rpow173', 'summable_tail_boundLam173', 'summable_boundLam173', 'sum_boundLam173_fin_le', 'tsum_rpow_inv173', 'tsum_tail_boundLam173_le', 'tsum_boundLam173_le', 'delta159_le173', 'psiContourPerron173_nonneg', 'psiContourVert173_nonneg', 'psiContourErr173_lower173', 'lam_eq_sum_log_mul_mu173', 'psiNat173_eq_sum_mu173']


if __name__ == "__main__":
    sys.exit(main())
