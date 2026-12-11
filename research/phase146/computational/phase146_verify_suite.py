#!/usr/bin/env python3
"""Phase 146 verification suite.

1. Re-runs the Phase 145 verification suite (chains to Phase 17).
2. Structural checks on Phase146TerminalFam.lean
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
    print("Phase 146 verification suite")
    p105 = ROOT / "research" / "phase145" / "computational" / "phase145_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase145 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase145 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase146TerminalFam.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase146TerminalFam.lean (code lines)")

    print(f"  phase146 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['A_two_mul_three_pow_infinite_terminal_of_hrAll', 'A_two_mul_three_pow_pow_two_infinite_terminal', 'A_two_mul_three_pow_pow_two_infinite_terminal_of_pairs']


if __name__ == "__main__":
    sys.exit(main())
