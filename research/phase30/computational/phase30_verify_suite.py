#!/usr/bin/env python3
"""Phase 30 verification suite.

1. Re-runs the Phase 29 verification suite (chains to Phase 17).
2. Structural checks on Phase30Split.lean.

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
    print("Phase 30 verification suite")
    p29 = ROOT / "research" / "phase29" / "computational" / "phase29_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p29)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase29 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase29 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase30Split.lean").read_text(encoding="utf-8")
    for name in ("theorem small_add_largeOrdFour",
                 "theorem smallOrdHypFour_of_tendsto_mainFour",
                 "theorem HTADFour_of_largeOrdHyp",
                 "theorem largeOrdHypFour_iff_HTAD",
                 "theorem signed_not_implies_HTAD_abstract"):
        check(name in src, f"Phase30Split.lean contains {name!r}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in src.splitlines()
                if re.search(rf"\b{bad}\b", ln.split("--")[0])]
        check(not hits, f"no {bad} in Phase30Split.lean (code lines)")

    print(f"  phase30 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
