#!/usr/bin/env python3
"""Phase 27 verification suite.

1. Re-runs the Phase 26 verification suite (chains to Phase 17).
2. Independently re-verifies the k=6 seed by direct powmod.
3. Structural checks on Phase27BM.lean.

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
    print("Phase 27 verification suite")
    p26 = ROOT / "research" / "phase26" / "computational" / "phase26_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p26)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase26 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase26 suite exit 0")

    check(pow(4, 211, 15667) == 6, "k=6 seed: 4^211 = 6 mod 15667")
    check(pow(4, 15667, 211) == 6, "k=6 seed: 4^15667 = 6 mod 211")
    check(pow(2, 6611474, 6611474) == 6, "k=6 seed: 2^n = 6 mod n")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase27BM.lean").read_text(encoding="utf-8")
    for name in ("def BMHypFour", "theorem bmSumFour_one_per_prime",
                 "theorem bmSumFour_one",
                 "theorem HTADFour_of_BMHypFour",
                 "theorem solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_BMHypFour",
                 "theorem mem_A_6_6611474"):
        check(name in src, f"Phase27BM.lean contains {name!r}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in src.splitlines()
                if re.search(rf"\b{bad}\b", ln.split("--")[0])]
        check(not hits, f"no {bad} in Phase27BM.lean (code lines)")

    print(f"  phase27 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
