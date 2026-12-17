#!/usr/bin/env python3
"""Phase 89 verification suite.

1. Re-runs the Phase 88 verification suite (chains to Phase 17).
2. Structural checks on Phase89TubeBound.lean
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
    src = re.sub(r"/--.*?-/", "", src, flags=re.S)
    return "\n".join(l.split("--")[0] for l in src.splitlines())


def main() -> int:
    print("Phase 89 verification suite")
    p88 = ROOT / "research" / "phase88" / "computational" / "phase88_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p88)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase88 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase88 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase89TubeBound.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase89TubeBound.lean (code lines)")

    print(f"  phase89 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['frontier_smul_set', 'smul_add_eq_smul_add_inv_smul', 'measureReal_smul_set', 'measureReal_frontier_smul_add_le_of_one_scale', 'smul_normLeOne', 'exists_measureReal_frontier_smul_normLeOne_add_le_of_hyp', 'exists_lipschitzOnWith_of_contDiff', 'mem_boxFace', 'convex_boxFace', 'isCompact_boxFace', 'volume_boxFace_image_add_closedBall_le', 'contDiff_expMapBasis', 'exists_lipschitzOnWith_expMapBasis', 'contDiff_expMapBasis_update_zero', 'exists_lipschitzOnWith_coneParam', 'normAtAllPlaces_image_frontier_subset', 'dist_normAtAllPlaces_le', 'volume_normAtAllPlaces_image_frontier_add_closedBall_le', 'normLeOneFrontierTubeHyp_of_isBounded', 'normLeOne_frontier_tube_bound']


if __name__ == "__main__":
    sys.exit(main())
