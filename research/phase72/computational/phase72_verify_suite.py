#!/usr/bin/env python3
"""Phase 72 verification suite.

1. Re-runs the Phase 71 verification suite (chains to Phase 17).
2. Structural checks on Phase72Quartic.lean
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
    print("Phase 72 verification suite")
    p71 = ROOT / "research" / "phase71" / "computational" / "phase71_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p71)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase71 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase71 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase72Quartic.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase72Quartic.lean (code lines)")

    print(f"  phase72 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['exists_rat_add_rat_mul_I_of_mem_quadI', 'rat_eq_zero_of_add_mul_I_eq_zero', 'false_of_sq_eq_intCast_of_mem_quadI', 'exists_add_mul_of_mem_quadI_adjoin', 'coe_mem_adjoin_of_mem_adjoin_cycloAdj', 'exists_gal_neg_of_sq_eq_mem_cycloAdj', 'linearIndependent_one_I_s_Is', 'four_le_finrank_adjoin_I_s', 'false_of_pow_four_mem_cycloAdj_of_sqfInt_ne_pm_one', 'sq_div_sq_of_sq_eq', 'exists_sq_sqrt_or_neg_cycloAdj_iff', 'not_exists_sq_sqrt_or_neg_cycloAdj_of_sqfInt_ne', 'not_dep1Arith_of_sqfInt_ne_pm_one', 'exists_sq_sqrt_or_neg_fcyc_iff', 'dep1_iff_dep1Arith_undecided', 'finrank_KMN_eq_arith_dep1Arith_uncond', 'finrank_KMN_eq_arith_dep1Arith_uncond_of_sqfInt_ne', 'dep1Arith_iff_of_sqfInt_eq_one', 'dep1Arith_iff_of_sqfInt_eq_neg_one']


if __name__ == "__main__":
    sys.exit(main())
