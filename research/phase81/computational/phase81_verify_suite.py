#!/usr/bin/env python3
"""Phase 81 verification suite.

1. Re-runs the Phase 80 verification suite (chains to Phase 17).
2. Structural checks on Phase81GeneralMN.lean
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
    print("Phase 81 verification suite")
    p80 = ROOT / "research" / "phase80" / "computational" / "phase80_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p80)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase80 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase80 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase81GeneralMN.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase81GeneralMN.lean (code lines)")

    print(f"  phase81 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['exists_pow_rat_iff_forall_dvd_of_odd', 'exists_pow_prime_pow_eq_of_cyclotomic', 'exists_pow_prime_pow_cyclotomic_iff', 'exists_pow_eq_mul_pow_of_mem_adjoin_pow', 'finrank_adjoin_pair_pow', 'finrank_step_odd_prime_pow', 'prod_odd_primeFactors_erase_two_pow_eq', 'gcd_two_mul_lcm_exponents_general', 'finrank_adjoin_pair_pow_descent', 'finrank_fcyc_KMN_eq_general', 'finrank_twoStep_general', 'finrank_KMN_eq_general', 'finrank_twoStep_eq_d2arith_of_factorization_two_eq_one', 'finrank_twoStep_eq_d2arith_of_factorization_two_eq_two', 'finrank_KMN_eq_d2arith_general']


if __name__ == "__main__":
    sys.exit(main())
