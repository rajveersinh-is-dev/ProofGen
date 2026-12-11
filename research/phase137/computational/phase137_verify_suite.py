#!/usr/bin/env python3
"""Phase 137 verification suite.

1. Re-runs the Phase 136 verification suite (chains to Phase 17).
2. Structural checks on Phase137HrAllClass.lean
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
    print("Phase 137 verification suite")
    p105 = ROOT / "research" / "phase136" / "computational" / "phase136_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase136 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase136 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase137HrAllClass.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase137HrAllClass.lean (code lines)")

    print(f"  phase137 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['padicValRat_int_eq_natCast_valAt', 'padicValRat_int_eq_zero_of_not_dvd', 'not_hrAll_of_exists_dvd_all', 'not_hrAll_iff', 'hrAll_iff', 'mem_oddPrimeDivisors_iff', 'not_hrAll_iff_exists_dvd_valGcd', 'hrAll_iff_forall_not_dvd_valGcd', 'hrAll_iff_nonempty_and_forall_not_dvd_valGcd', 'hrAll_of_valGcd_eq_pow_two', 'not_hrAll_of_natAbs_eq_two_pow_mul_prime_pow', 'not_hrAll_108', 'not_hrAll_216', 'not_hrAll_250', 'not_hrAll_neg_54', 'hrAll_162', 'not_hrAll_of_natAbs_eq_two_pow', 'not_hrAll_one', 'not_hrAll_neg_one', 'not_hrAll_zero']


if __name__ == "__main__":
    sys.exit(main())
