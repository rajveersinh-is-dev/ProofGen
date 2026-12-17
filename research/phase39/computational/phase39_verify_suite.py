#!/usr/bin/env python3
"""Phase 39 verification suite.

1. Re-runs the Phase 38 verification suite (chains to Phase 17).
2. Structural checks on Phase39Density.lean.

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


def main() -> int:
    print("Phase 39 verification suite")
    p38 = ROOT / "research" / "phase38" / "computational" / "phase38_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p38)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase38 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase38 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase39Density.lean").read_text(encoding="utf-8")
    for name in ("def DensityHypFour",
                 "theorem primeCounting_bounds_eventually",
                 "theorem tendsto_sumInvPrimeFour_of_DensityHyp",
                 "theorem tendsto_divMainFour_of_DensityHyp",
                 "theorem exists_gt_of_DivEquid_of_DensityHyp"):
        check(name in src, f"Phase39Density.lean contains {name!r}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in src.splitlines()
                if re.search(rf"\b{bad}\b", ln.split("--")[0])]
        check(not hits, f"no {bad} in Phase39Density.lean (code lines)")

    print(f"  phase39 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
