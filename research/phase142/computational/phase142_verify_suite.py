#!/usr/bin/env python3
"""Phase 142 verification suite.

1. Re-runs the Phase 141 verification suite (chains to Phase 17).
2. Structural checks on Phase142OddBang.lean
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
    print("Phase 142 verification suite")
    p105 = ROOT / "research" / "phase141" / "computational" / "phase141_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase141 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase141 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase142OddBang.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase142OddBang.lean (code lines)")

    print(f"  phase142 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['dvd_half_sub_one_of_orderOf_four_eq', 'two_mul_add_one_le_of_orderOf_four_eq', 'ne_add_one_of_orderOf_four_eq_of_two_le', 'not_dvd_cycloFourNatAbs_add_one_of_prime', 'omegaFour_pos_four_pow_of_primitive_square', 'omegaFour_pos_eventually_four_pow_of_odd', 'omegaFour_pos_eventually_four_pow', 'omegaFour_pos_eventually_four', 'tendsto_mainFour_four_pow_odd_of_tendsto_sumInvTotient']


if __name__ == "__main__":
    sys.exit(main())
