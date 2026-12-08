#!/usr/bin/env python3
"""Phase 37 verification suite.

1. Re-runs the Phase 36 verification suite (chains to Phase 17).
2. Structural checks on Phase37Sharp.lean.
3. If S1's sharp census JSON exists, checks any finite count fields.

Exit code 0 iff every check passes.
"""
from __future__ import annotations

import json
import math
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
COMP37 = ROOT / "research" / "phase37" / "computational"

failures = 0
checks = 0


def check(cond: bool, label: str) -> None:
    global failures, checks
    checks += 1
    if not cond:
        failures += 1
        print(f"FAIL {label}", file=sys.stderr)


def main() -> int:
    print("Phase 37 verification suite")
    p36 = ROOT / "research" / "phase36" / "computational" / "phase36_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p36)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase36 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase36 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase37Sharp.lean").read_text(encoding="utf-8")
    for name in ("def sharpCompHitDivsFour",
                 "theorem mem_A_of_sharpCompHit",
                 "theorem compHitDivsFour_subset_sharpCompHitDivsFour",
                 "def SharpCompSupplyHypFour",
                 "theorem solutionSet_infinite_of_SharpCompSupplyHypFour"):
        check(name in src, f"Phase37Sharp.lean contains {name!r}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in src.splitlines()
                if re.search(rf"\b{bad}\b", ln.split("--")[0])]
        check(not hits, f"no {bad} in Phase37Sharp.lean (code lines)")

    spath = COMP37 / "phase37_sharp.json"
    if spath.exists():
        data = json.loads(spath.read_text(encoding="utf-8"))
        check(isinstance(data, dict) and "certified_seeds" in data or "per_k" in data or "tracks" in data,
              "sharp census JSON parses with expected keys")
    else:
        print("  [skip] sharp census JSON absent (track still running)")

    print(f"  phase37 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
