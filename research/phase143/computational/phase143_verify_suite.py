#!/usr/bin/env python3
"""Phase 143 verification suite.

1. Re-runs the Phase 142 verification suite (chains to Phase 17).
2. Structural checks on Phase143GeneralBang.lean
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
    print("Phase 143 verification suite")
    p105 = ROOT / "research" / "phase142" / "computational" / "phase142_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase142 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase142 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase143GeneralBang.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase143GeneralBang.lean (code lines)")

    print(f"  phase143 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['cycloBNatAbs_pos', 'cycloBNatAbs_one', 'cycloBNatAbs_two', 'isRoot_cyclotomic_zmod_base_of_prime_dvd', 'orderOf_b_eq_ordCompl_of_prime_dvd', 'orderOf_b_eq_of_prime_dvd_of_not_dvd', 'not_dvd_base_of_prime_dvd_cycloB', 'prod_cycloBNatAbs_eq', 'factorization_pow_sub_one_eq_sum', 'sub_one_pow_totient_lt_cycloBNatAbs', 'cycloBNatAbs_two_pow', 'factorization_cycloBNatAbs_le_of_odd', 'factorization_cycloBNatAbs_two_le', 'factorization_cycloBNatAbs_le', 'two_mul_sq_le_two_pow_of_seven_le', 'le_two_pow_totient_or_eq_six', 'lt_cycloBNatAbs_of_three_le', 'cycloBNatAbs_prime_pow', 'le_two_pow_pred', 'lt_cycloBNatAbs_two_prime_pow', 'dvd_pow_sub_one_of_orderOf_eq', 'dvd_sub_one_of_orderOf_eq', 'add_one_le_of_orderOf_eq', 'exists_primitive_of_exists_prime_dvd_not_dvd', 'exists_prime_dvd_cycloBNatAbs_not_dvd_of_lt', 'exists_prime_dvd_cycloBNatAbs_not_dvd_of_one', 'exists_odd_prime_dvd_of_not_exists_pow_two', 'exists_prime_dvd_cycloBNatAbs_not_dvd_of_two', 'cycloBNatAbs_three_six', 'cycloBNatAbs_two_six', 'orderOf_three_zmod_seven', 'exists_primitive_prime_dvd_pow_sub_one_of_three_le', 'exists_primitive_prime_dvd_pow_sub_one_and_dvd_sub_one_of_three_le', 'exists_primitive_prime_dvd_two_pow_sub_one_of_prime_pow']


if __name__ == "__main__":
    sys.exit(main())
