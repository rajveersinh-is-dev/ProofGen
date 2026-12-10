#!/usr/bin/env python3
"""Phase 96 verification suite.

1. Re-runs the Phase 95 verification suite (chains to Phase 17).
2. Structural checks on Phase96Exceptions.lean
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
    print("Phase 96 verification suite")
    p95 = ROOT / "research" / "phase95" / "computational" / "phase95_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p95)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase95 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase95 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase96Exceptions.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase96Exceptions.lean (code lines)")

    print(f"  phase96 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['algebra_adjoin_eq_top_of_adjoin_eq_top', 'ramificationIdx_eq_one_of_pow_eq', 'ramificationIdx_under_fcyc_eq_one', 'not_int_dvd_discr_M4', 'not_int_dvd_discr_Mk', 'eq_two_or_eq_of_prime_dvd_two_mul', 'primeFactors_discr_M4_subset', 'primeFactors_discr_Mk_subset', 'card_pair_le_two', 'card_primeFactors_discr_M4_le', 'card_primeFactors_discr_Mk_le', 'E4_subset', 'Ek_subset', 'card_E4_le', 'card_Ek_le', 'E4_subset_of_conductorBound', 'Ek_subset_of_conductorBound', 'card_E4_add_card_Ek_le_of_conductorBound', 'exceptionBoundHypFour_of_conductorBound', 'UBAveragedHypFour_of_uniformPrimeIdealUpperHypFour', 'conductorBound_spec_mul']


if __name__ == "__main__":
    sys.exit(main())
