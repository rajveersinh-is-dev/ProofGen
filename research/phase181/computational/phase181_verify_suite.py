#!/usr/bin/env python3
"""Phase 181 verification suite.

1. Re-runs the Phase 180 verification suite (chains to Phase 17).
2. Structural checks on Phase181ZeroCount.lean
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
    print("Phase 181 verification suite")
    p105 = ROOT / "research" / "phase180" / "computational" / "phase180_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase180 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase180 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase181ZeroCount.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase181ZeroCount.lean (code lines)")

    print(f"  phase181 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['differentiable_riemannXi181', 'riemannXi181_eq_xi180_of_ne', 'riemannXi181_zero_iff', 'riemannXi181_two_ne_zero', 'exists_riemannXi181_bound_on_sphere', 'exists_sum_divisor_riemannXi181_le']


if __name__ == "__main__":
    sys.exit(main())
