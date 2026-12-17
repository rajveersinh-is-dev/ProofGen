#!/usr/bin/env python3
"""Phase 33 verification suite.

1. Re-runs the Phase 32 verification suite (chains to Phase 17).
2. Independently re-verifies chain-failure data spot-checks:
   seed 5,k=27 has no adjoins prime <=10^6 (2^5-27=5).
3. Structural checks on Phase33Adjoin.lean.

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


def primes_upto(n: int) -> list[int]:
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i :: i] = b"\x00" * ((n - i * i) // i + 1)
    return [i for i in range(n + 1) if sieve[i]]


def main() -> int:
    print("Phase 33 verification suite")
    p32 = ROOT / "research" / "phase32" / "computational" / "phase32_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p32)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase32 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase32 suite exit 0")

    # Spot-check: seed 5 in A(27) admits no adjoins prime <= 10^6
    # (only prime divisor of 2^5-27=5 is 5, which divides n).
    check(pow(2, 5, 5) == 27 % 5, "5 in A(27) powmod")
    adm = [p for p in primes_upto(10**6)
           if pow(2, 5, p) == 27 % p and pow(27, p, 5) == 27 % 5 and p != 5]
    check(adm == [], f"no adjoins prime <=10^6 at (27,5): found {adm[:3]}")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase33Adjoin.lean").read_text(encoding="utf-8")
    for name in ("def AdjoinableHyp", "def AdjoinableAboveHyp",
                 "theorem solutionSet_infinite_of_adjoinableHyp",
                 "theorem solutionSet_infinite_of_adjoinableAboveHyp",
                 "theorem solutionSet_infinite_27_of_adjoinableAboveHyp"):
        check(name in src, f"Phase33Adjoin.lean contains {name!r}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in src.splitlines()
                if re.search(rf"\b{bad}\b", ln.split("--")[0])]
        check(not hits, f"no {bad} in Phase33Adjoin.lean (code lines)")

    print(f"  phase33 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
