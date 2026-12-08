#!/usr/bin/env python3
"""Phase 25 verification suite.

1. Re-runs the Phase 24 verification suite (chains to Phase 17).
2. Independently re-verifies the k=27 seed by direct powmod.
3. Structural checks on Phase25MV.lean.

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
    print("Phase 25 verification suite")
    p24 = ROOT / "research" / "phase24" / "computational" / "phase24_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p24)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase24 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase24 suite exit 0")

    check(pow(2, 5, 5) == 2, "prime seed 5 in A(27)")
    check(pow(2, 11213, 15601) == 27, "seed pair: 2^11213 = 27 mod 15601")
    check(pow(2, 15601, 11213) == 27, "seed pair: 2^15601 = 27 mod 11213")
    check(pow(2, 174934013, 174934013) == 27, "seed: 2^n = 27 mod n")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase25MV.lean").read_text(encoding="utf-8")
    for name in ("def AvgCharDoubleSumFour", "def MVHypFour",
                 "theorem avgCharSumFour_per_prime",
                 "theorem AvgCharSumFour_eq_double",
                 "theorem MVHypFour_iff_AvgCharHypFour",
                 "theorem mem_A_27_174934013"):
        check(name in src, f"Phase25MV.lean contains {name!r}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in src.splitlines()
                if re.search(rf"\b{bad}\b", ln.split("--")[0])]
        check(not hits, f"no {bad} in Phase25MV.lean (code lines)")

    print(f"  phase25 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
