#!/usr/bin/env python3
"""Phase 45 verification suite.

1. Re-runs the Phase 44 verification suite (chains to Phase 17).
2. Structural checks on Phase45Isolation.lean.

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
    print("Phase 45 verification suite")
    p44 = ROOT / "research" / "phase44" / "computational" / "phase44_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p44)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase44 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase44 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase45Isolation.lean").read_text(encoding="utf-8")
    for name in ("def splitCompletely",
                 "theorem card_fiber_eq_of_split",
                 "theorem psiFiber_eq_of_split",
                 "theorem psiFiber_eq_zero_of_nonsplit",
                 "theorem psiK_decomp_bound",
                 "theorem thetaSplit_div_tendsto_of_PIT",
                 "theorem tendsto_split_density"):
        check(name in src, f"Phase45Isolation.lean contains {name!r}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in src.splitlines()
                if re.search(rf"\b{bad}\b", ln.split("--")[0])]
        check(not hits, f"no {bad} in Phase45Isolation.lean (code lines)")

    print(f"  phase45 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
