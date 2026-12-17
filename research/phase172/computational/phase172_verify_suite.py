#!/usr/bin/env python3
"""Phase 172 verification suite.

1. Re-runs the Phase 171 verification suite (chains to Phase 17).
2. Structural checks on Phase172RemainderSplit.lean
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
    print("Phase 172 verification suite")
    p105 = ROOT / "research" / "phase171" / "computational" / "phase171_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase171 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase171 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase172RemainderSplit.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase172RemainderSplit.lean (code lines)")

    print(f"  phase172 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['kmnSummand172_eq', 'KMNCharRemainder169_of_APDev_Kummer172', 'totient_two_mul_prime172', 'primAbsSum166_levelCut_le172', 'A_infinite_of_APDev_Kummer_SignedEquid_abc172', 'A_six_infinite_of_APDev_Kummer_SignedEquid_abc172', 'A_ten_infinite_of_APDev_Kummer_SignedEquid_abc172', 'eventually_log_pow_le_sqrt172', 'apFinset169_card_le172', 'apDev172_le172', 'tailAPDev172_le', 'APDeviationHyp172_of_small172', 'KMNCharRemainder169_of_APDevSmall_Kummer172', 'A_infinite_of_APDevSmall_Kummer_SignedEquid_abc172', 'A_six_infinite_of_APDevSmall_Kummer_SignedEquid_abc172', 'A_ten_infinite_of_APDevSmall_Kummer_SignedEquid_abc172']


if __name__ == "__main__":
    sys.exit(main())
