#!/usr/bin/env python3
"""Phase 32 verification suite.

1. Re-runs the Phase 31 verification suite (chains to Phase 17).
2. Structural checks on Phase32TopBlock.lean.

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
    print("Phase 32 verification suite")
    p31 = ROOT / "research" / "phase31" / "computational" / "phase31_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p31)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase31 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase31 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase32TopBlock.lean").read_text(encoding="utf-8")
    for name in ("theorem small_add_topMovingFour",
                 "theorem smallMovingSumFour_sq_le",
                 "def SmallMovingBoundHypFour",
                 "theorem smallMovingSumFour_isLittleO_of_bound",
                 "theorem HTADFour_of_top_small",
                 "theorem solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_TopBlockHypFour"):
        check(name in src, f"Phase32TopBlock.lean contains {name!r}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in src.splitlines()
                if re.search(rf"\b{bad}\b", ln.split("--")[0])]
        check(not hits, f"no {bad} in Phase32TopBlock.lean (code lines)")

    print(f"  phase32 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
