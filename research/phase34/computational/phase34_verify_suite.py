#!/usr/bin/env python3
"""Phase 34 verification suite.

1. Re-runs the Phase 33 verification suite (chains to Phase 17).
2. Structural checks on Phase34TopChar.lean.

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
    print("Phase 34 verification suite")
    p33 = ROOT / "research" / "phase33" / "computational" / "phase33_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p33)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase33 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase33 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase34TopChar.lean").read_text(encoding="utf-8")
    for name in ("theorem ordFour_eq_half_of_gt",
                 "theorem cast_topMovingSumFour_eq",
                 "def UTCHypFour",
                 "theorem TopBlockHypFour_of_UTCHypFour",
                 "theorem solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_UTCHypFour"):
        check(name in src, f"Phase34TopChar.lean contains {name!r}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in src.splitlines()
                if re.search(rf"\b{bad}\b", ln.split("--")[0])]
        check(not hits, f"no {bad} in Phase34TopChar.lean (code lines)")

    print(f"  phase34 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
