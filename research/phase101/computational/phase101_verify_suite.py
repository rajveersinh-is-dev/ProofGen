#!/usr/bin/env python3
"""Phase 101 verification suite.

1. Re-runs the Phase 100 verification suite (chains to Phase 17).
2. Structural checks on Phase101MasterCorollaries.lean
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
    src = re.sub(r"/--.*?-/", "", src, flags=re.S)
    return "\n".join(l.split("--")[0] for l in src.splitlines())


def main() -> int:
    print("Phase 101 verification suite")
    p100 = ROOT / "research" / "phase100" / "computational" / "phase100_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p100)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase100 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase100 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase101MasterCorollaries.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase101MasterCorollaries.lean (code lines)")

    print(f"  phase101 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['A_eighteen_infinite_of_uniformSplit_abc_HTAD', 'A_thirtysix_infinite_of_uniformSplit_abc_HTAD', 'A_neg_six_infinite_of_uniformSplit_abc_HTAD', 'A_thirty_infinite_of_uniformSplit_abc_HTAD']


if __name__ == "__main__":
    sys.exit(main())
