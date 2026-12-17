#!/usr/bin/env python3
"""Phase 70 verification suite.

1. Re-runs the Phase 69 verification suite (chains to Phase 17).
2. Structural checks on Phase70TwoPart.lean
   (two-part theorems present; no forbidden markers in code).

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
    print("Phase 70 verification suite")
    p69 = ROOT / "research" / "phase69" / "computational" / "phase69_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p69)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase69 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase69 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase70TwoPart.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in ("exists_pow_four_eq_sq_iff", "finrank_adjoin_radical_pow_four",
               "exists_sq_algebraMap_iff_of_mul_sq", "exists_sq_algebraMap_pow_iff_of_odd",
               "exists_sq_algebraMap_pow_of_even", "finrank_adjoin_pair_sq",
               "exists_pow_four_eq_of_mem_adjoin_sq", "finrank_adjoin_pair_four",
               "not_exists_pow_four_mul_algebraMap_of_not_exists_sq",
               "exists_pow_four_algebraMap_four_pow_iff",
               "finrank_two_step_eq_of_factorization_two_eq_one",
               "finrank_two_step_eq_of_factorization_two_eq_two",
               "finrank_two_step_eq_two_of_not_exists_sq",
               "factorization_two_mul_lcm_cases",
               "finrank_KMN_eq_twoPart_closed",
               "finrank_KMN_eq_twoPart_closed_of_not_exists_sq"):
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase70TwoPart.lean (code lines)")

    print(f"  phase70 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
