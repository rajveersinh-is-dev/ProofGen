#!/usr/bin/env python3
"""Phase 88 verification suite.

1. Re-runs the Phase 86 verification suite (chains to Phase 17).
2. Structural checks on Phase88LatticeCount.lean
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
    print("Phase 88 verification suite")
    p86 = ROOT / "research" / "phase86" / "computational" / "phase86_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p86)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase86 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase86 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase88LatticeCount.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase88LatticeCount.lean (code lines)")

    print(f"  phase88 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['mem_latticeErosion', 'exists_mem_frontier_segment', 'smul_mem_sub_self_of_convex', 'add_subset_self_union_frontier_add_sub', 'subset_latticeErosion_union_frontier_add_sub', 'finite_inter_addSubgroup', 'measure_iUnion_vadd_eq_natCard_mul', 'ncard_mul_measure_le_measure_add', 'measure_latticeErosion_le_ncard_mul', 'ncard_latticeErosion_neg_mul_measure_le', 'abs_ncard_mul_measureReal_sub_le', 'abs_ncard_smul_mul_measureReal_sub_le', 'convex_fundamentalDomain', 'zero_mem_fundamentalDomain', 'zlat_ncard_mul_measure_le_measure_add', 'zlat_measure_latticeErosion_le_ncard_mul', 'zlat_abs_ncard_mul_covolume_sub_le', 'zlat_abs_ncard_smul_mul_covolume_sub_le']


if __name__ == "__main__":
    sys.exit(main())
