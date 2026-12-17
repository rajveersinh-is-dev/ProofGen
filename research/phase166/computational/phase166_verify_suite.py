#!/usr/bin/env python3
"""Phase 166 verification suite.

1. Re-runs the Phase 165 verification suite (chains to Phase 17).
2. Structural checks on Phase166BV.lean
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
    print("Phase 166 verification suite")
    p105 = ROOT / "research" / "phase165" / "computational" / "phase165_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase165 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase165 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase166BV.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase166BV.lean (code lines)")

    print(f"  phase166 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['psiChiOf_vonMangoldt_eq166', 'sq_sum_filter_norm_div_totient_le166', 'primAbsSum166_sq_le166', 'primMeanSq166_le_unweighted166', 'primMeanSq166_psi_le_uncond166', 'primMeanSq166_typeI1_le_uncond166', 'primAbsSum166_sq_le_uncond166', 'primAbsSum166_sq_le_uncond_clean166', 'primMeanSq166_psi_le_three166', 'psiChiOf_eq_sum_filter_coprime166', 'bilinCharSum_filter_coprime166', 'mertensSum_norm_le_epsilon_fixed166', 'bvChi166_of_uniformVaughanPieceMeanHyp166', 'exists_bvChi166_of_uniformVaughanPieceMeanHyp166']


if __name__ == "__main__":
    sys.exit(main())
