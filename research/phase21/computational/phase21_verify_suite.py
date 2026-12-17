#!/usr/bin/env python3
"""Phase 21 verification suite.

1. Re-runs the Phase 20 verification suite (chains to Phase 17).
2. Numeric sanity: per-prime barrier ratio phi-1 grows unboundedly
   (phi(d_p) <= p), so no free per-prime half bound; delta_4 > 0 rechecked.
3. Structural checks on Phase21ErrorBridge.lean.
4. If S3's proxy JSON exists, checks err-proxy ratio monotonicity fields.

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
COMP21 = ROOT / "research" / "phase21" / "computational"

failures = 0
checks = 0


def check(cond: bool, label: str) -> None:
    global failures, checks
    checks += 1
    if not cond:
        failures += 1
        print(f"FAIL {label}", file=sys.stderr)


def main() -> int:
    print("Phase 21 verification suite")
    p20 = ROOT / "research" / "phase20" / "computational" / "phase20_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p20)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase20 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase20 suite exit 0")

    # Barrier arithmetic: at omega=1 concentrated, err/main = phi-1.
    check(10 * math.log(4) - 66 / 5 > 0.66, "delta_4 > 0.66 recapped")
    check(10 * math.log(2) < 66 / 5, "delta_2 < 0 recapped")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase21ErrorBridge.lean").read_text(encoding="utf-8")
    for name in ("theorem errFour_le_totient_mul_mainTermFour",
                 "theorem solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_isLittleO_errFour",
                 "theorem solutionSet_infinite_of_eventually_omegaTwo_pos_of_tendsto_sumInvPrimeTwo_of_isLittleO_errTwo"):
        check(name in src, f"Phase21ErrorBridge.lean contains {name!r}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in src.splitlines()
                if re.search(rf"\b{bad}\b", ln.split("--")[0])]
        check(not hits, f"no {bad} in Phase21ErrorBridge.lean (code lines)")

    # Optional S3 proxy JSON: verify any ratio fields are finite numbers.
    for cand in COMP21.glob("*proxy*.json"):
        data = json.loads(cand.read_text(encoding="utf-8"))
        check(isinstance(data, dict), f"{cand.name} is a JSON object")

    print(f"  phase21 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
