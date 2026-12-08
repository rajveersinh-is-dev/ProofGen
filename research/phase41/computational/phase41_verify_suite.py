#!/usr/bin/env python3
"""Phase 41 verification suite.

1. Re-runs the Phase 40 verification suite (chains to Phase 17).
2. Structural checks on Phase41UB.lean.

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
    print("Phase 41 verification suite")
    p40 = ROOT / "research" / "phase40" / "computational" / "phase40_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p40)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase40 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase40 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase41UB.lean").read_text(encoding="utf-8")
    for name in ("theorem sum_divisors_moebius_eq",
                 "theorem moebius_indicator_eq",
                 "def levelCountFour",
                 "theorem sectorCard_eq_moebius",
                 "theorem finPass_card_le",
                 "def SectorUBHypFour",
                 "theorem SectorDensityHypFour_of_SectorUBHypFour",
                 "theorem tendsto_sumInvPrimeFour_of_SectorUBHyp"):
        check(name in src, f"Phase41UB.lean contains {name!r}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in src.splitlines()
                if re.search(rf"\b{bad}\b", ln.split("--")[0])]
        check(not hits, f"no {bad} in Phase41UB.lean (code lines)")

    print(f"  phase41 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
