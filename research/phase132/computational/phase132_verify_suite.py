#!/usr/bin/env python3
"""Phase 132 verification suite.

1. Re-runs the Phase 131b verification suite (chains to Phase 17).
2. Structural checks on Phase132SharpSieve.lean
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
    print("Phase 132 verification suite")
    p105 = ROOT / "research" / "phase131b" / "computational" / "phase131b_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase131b suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase131b suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase132SharpSieve.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase132SharpSieve.lean (code lines)")

    print(f"  phase132 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['norm_exp2pi', 'exp2pi_add', 'exp2pi_period_int', 'exp2pi_nat_mul', 'conj_exp2pi', 'circDisp_mem', 'abs_circDisp_le_half', 'abs_circDisp_eq_circDist', 'circDist_comm', 'exists_int_sub_circDisp', 'exp2pi_sub_eq_exp2pi_circDisp', 'circDisp_self', 'circDisp_sub_eq', 'four_mul_abs_le_norm_exp2pi_sub_one', 'norm_sum_exp2pi_le', 'norm_sum_mul_sq_le', 'hilbertWeight_self', 'hilbertWeight_nonneg', 'hilbertWeight_comm', 'sum_hilbertWeight_le', 'schur_bound', 'dual_additive_le', 'additive_le', 'fareyLam_mem', 'farey_coprime', 'farey_inj', 'farey_spacing', 'additive_farey_le', 'parseval_zmod', 'stdAddChar_mul_natCast_eq_exp2pi', 'norm_sum_char_eq', 'sum_primitive_le_additive', 'sum_filter_unit_additiveFourier_eq', 'largeSieve_prim_log']


if __name__ == "__main__":
    sys.exit(main())
