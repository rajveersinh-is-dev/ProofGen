#!/usr/bin/env python3
"""Phase 19 verification suite.

1. Re-runs the Phase 18 verification suite (which re-runs Phase 17).
2. Numeric constant checks for the ABC argument: delta = 10*log(4) - 66/5 > 0,
   i.e. (6/5)*11 = 13.2 < 10*log(4).
3. Structural checks on ProofGen/Erdos479/Phase19ABC.lean: the main theorems
   exist by name and no sorry/admit/native_decide markers appear.

Exit code 0 iff every check passes.
"""
from __future__ import annotations

import math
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
    print("Phase 19 verification suite")
    p18 = ROOT / "research" / "phase18" / "computational" / "phase18_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p18)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase18 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase18 suite exit 0")

    # Numeric constants of the conditional ABC argument.
    delta = 10 * math.log(4) - 66 / 5
    check(delta > 0.66, f"delta = 10*log4 - 66/5 = {delta:.6f} > 0.66")
    check((6 / 5) * 11 < 10 * math.log(4), "(6/5)*11 < 10*log4")
    check(math.log(2) > 0.6931471803, "log2 > 0.6931471803 (Real.log_two_gt_d9)")

    # Structural checks on the Phase 19 Lean module.
    src = (ROOT / "ProofGen" / "Erdos479" / "Phase19ABC.lean").read_text(encoding="utf-8")
    for name in ("def AbcPow10", "theorem radical_four_pow",
                 "theorem radical_le_primorial_of_smooth",
                 "theorem exists_primorial_le_exp",
                 "theorem omegaFour_pos_eventually_of_abcPow10"):
        check(name in src, f"Phase19ABC.lean contains {name!r}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in src.splitlines()
                if re.search(rf"\b{bad}\b", ln.split("--")[0])]
        check(not hits, f"no {bad} in Phase19ABC.lean (code lines)")

    print(f"  phase19 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
