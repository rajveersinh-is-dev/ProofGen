#!/usr/bin/env python3
"""Phase 148 verification suite.

1. Re-runs the Phase 147 verification suite (chains to Phase 17).
2. Structural checks on Phase148CentralTypeII.lean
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
    print("Phase 148 verification suite")
    p105 = ROOT / "research" / "phase147" / "computational" / "phase147_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase147 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase147 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase148CentralTypeII.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase148CentralTypeII.lean (code lines)")

    print(f"  phase148 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['norm_sq_sum_pair_expand', 'typeII_double_expansion', 'primKernelMod_eq_zero_of_not_coprime', 'primKernelMod_eq_moebius', 'sum_Icc_divisors_eq_sum_Icc_div', 'primKernel_eq_mertens', 'norm_mertensSum_le', 'norm_primKernel_le', 'norm_primKernel_le_mertens', 'congPairSum_eq_sum_sq_fibre', 'card_filter_mul_cast_le', 'congPairSum_le_of_coprime', 'card_filter_cast_Icc_le', 'typeII_bound_of_kernel_bound', 'typeII_central_bound_of_mertens_input', 'typeII_central_bound_of_coprime_support', 'typeII_central_bound_of_coprime_support_merged']


if __name__ == "__main__":
    sys.exit(main())
