#!/usr/bin/env python3
"""Phase 69 verification suite.

1. Re-runs the Phase 68 verification suite (chains to Phase 17).
2. Structural checks on Phase69OddProduct.lean
   (assembly theorems present; no forbidden markers in code).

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
    print("Phase 69 verification suite")
    p68 = ROOT / "research" / "phase68" / "computational" / "phase68_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p68)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase68 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase68 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase69OddProduct.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in ("finrank_adjoin_radical_dvd", "exists_sum_mul_eq_gcd",
               "prod_odd_primeFactors_erase_two_eq",
               "gcd_two_mul_lcm_exponents_eq_one", "finrank_two_step_dvd_pow_two",
               "adjoin_fcyc_alphaK_betaK_eq_top", "finrank_fcyc_KMN_eq_d2_mul_odd_prod"):
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase69OddProduct.lean (code lines)")

    print(f"  phase69 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
