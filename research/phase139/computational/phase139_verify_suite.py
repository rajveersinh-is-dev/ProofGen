#!/usr/bin/env python3
"""Phase 139 verification suite.

1. Re-runs the Phase 138 verification suite (chains to Phase 17).
2. Structural checks on Phase139AbcBypass.lean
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
    print("Phase 139 verification suite")
    p105 = ROOT / "research" / "phase138" / "computational" / "phase138_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase138 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase138 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase139AbcBypass.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase139AbcBypass.lean (code lines)")

    print(f"  phase139 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['four_pow_sub_four_pow_eq', 'omegaFour_pos_of_prime_dvd_gt', 'omegaFour_pos_four_pow_of_prime_dvd_gt', 'dvd_sub_one_of_orderOf_four_eq', 'two_mul_add_one_le_of_orderOf_four_eq_ne', 'omegaFour_pos_four_pow_of_primitive_ne', 'cycloFourNatAbs_pos', 'isRoot_cyclotomic_zmod_of_prime_dvd', 'orderOf_four_eq_ordCompl_of_prime_dvd', 'orderOf_four_eq_of_prime_dvd_of_not_dvd', 'prod_cycloFourNatAbs_eq', 'factorization_four_pow_sub_one_eq_sum', 'three_pow_totient_lt_cycloFourNatAbs', 'cycloFourNatAbs_ne_one', 'exists_prime_dvd_cycloFourNatAbs', 'factorization_cycloFourNatAbs_le', 'two_pow_card_sub_one_le_prod_sub_one', 'le_two_mul_totient_sq', 'two_mul_sq_add_one_le_three_pow', 'le_three_pow_totient', 'exists_prime_dvd_cycloFourNatAbs_not_dvd', 'exists_primitive_prime_dvd_four_pow_sub_one', 'omegaFour_pos_eventually_four_pow_of_even', 'omegaFour_pos_eventually_sixteen', 'tendsto_mainFour_four_pow_even_of_tendsto_sumInvTotient']


if __name__ == "__main__":
    sys.exit(main())
