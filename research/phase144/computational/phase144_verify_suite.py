#!/usr/bin/env python3
"""Phase 144 verification suite.

1. Re-runs the Phase 143 verification suite (chains to Phase 17).
2. Structural checks on Phase144Base2Bang.lean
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
    print("Phase 144 verification suite")
    p105 = ROOT / "research" / "phase143" / "computational" / "phase143_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase143 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase143 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase144Base2Bang.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase144Base2Bang.lean (code lines)")

    print(f"  phase144 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['exists_primitive_prime_dvd_two_pow_sub_one_of_phi_gt', 'cyclotomic_eval_two_eq', 'one_lt_cycloBNatAbs_two', 'odd_cycloBNatAbs_two', 'ordCompl_lt_of_prime_dvd_cyclo_two', 'lt_of_prime_dvd_cyclo_two_and_dvd', 'eq_of_prime_dvd_cyclo_two_and_dvd', 'cyclotomic_eval_two_zmod', 'cyclo_two_modEq_prime_pow_mul', 'cycloBNatAbs_expand_dvd', 'cycloBNatAbs_expand_not_dvd', 'cycloBNatAbs_two_le_three_pow', 'sq_succ_le_two_mul_sq', 'three_mul_nine_pow_le_31_pow', 'three_mul_le_two_pow_sub_one', 'six_mul_le_two_pow_sub_one', 'three_mul_three_pow_le_seven_pow', 'six_mul_sq_mul_three_pow_le_seven_pow', 'cycloBNatAbs_prime_eq_sum', 'lt_cycloBNatAbs_two_twelve', 'lt_cycloBNatAbs_two_fifteen', 'lt_cycloBNatAbs_two_twentyone', 'lt_cycloBNatAbs_two_twentyfour', 'lt_cycloBNatAbs_two_thirty', 'lt_cycloBNatAbs_two_fortytwo', 'lt_cyclo_two_mul_three_of_totient_le_seven', 'lt_cycloBNatAbs_two_of_prime_dvd_mul', 'lt_cycloBNatAbs_two_of_prime_not_dvd_mul', 'lt_cycloBNatAbs_two_of_not_prime_pow', 'exists_primitive_prime_dvd_two_pow_sub_one', 'exists_primitive_prime_dvd_two_pow_sub_one_and_dvd_sub_one']


if __name__ == "__main__":
    sys.exit(main())
