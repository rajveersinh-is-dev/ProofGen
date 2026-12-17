#!/usr/bin/env python3
"""Phase 43 verification suite.

1. Re-runs the Phase 42 verification suite (chains to Phase 17).
2. Structural checks on Phase43Split.lean.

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
    print("Phase 43 verification suite")
    p42 = ROOT / "research" / "phase42" / "computational" / "phase42_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p42)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase42 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase42 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase43Split.lean").read_text(encoding="utf-8")
    for name in ("theorem radCondEquiv",
                 "theorem prod_one_sub_eq_sum_powerset",
                 "theorem finPassCard_eq_sum_split",
                 "def SectorSplitHypFour",
                 "theorem finPass_lower_bound_of_SectorSplitHypFour",
                 "def SectorChebUBHypFour",
                 "theorem SectorDensityHypFour_of_SectorChebUBHypFour"):
        check(name in src, f"Phase43Split.lean contains {name!r}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in src.splitlines()
                if re.search(rf"\b{bad}\b", ln.split("--")[0])]
        check(not hits, f"no {bad} in Phase43Split.lean (code lines)")

    print(f"  phase43 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
