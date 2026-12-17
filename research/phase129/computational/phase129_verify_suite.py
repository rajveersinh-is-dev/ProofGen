#!/usr/bin/env python3
"""Phase 129 verification suite.

1. Re-runs the Phase 128 verification suite (chains to Phase 17).
2. Structural checks on Phase129TailCount.lean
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
    print("Phase 129 verification suite")
    p105 = ROOT / "research" / "phase128" / "computational" / "phase128_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase128 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase128 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase129TailCount.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase129TailCount.lean (code lines)")

    print(f"  phase129 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['prime_dvd_natAbs_cyclotomic_eval_of_orderOf_eq', 'natAbs_cyclotomic_eval_le_of_two_le', 'cyclotomic_eval_ne_zero_of_two_le', 'card_primeFactors_natAbs_cyclotomic_eval_le', 'card_filter_orderOf_eq_le_cyclotomic', 'card_filter_orderOf_eq_four_le', 'card_smallOrderSetFour_le_cyclotomic', 'card_smallOrderSetFour_le_cyclotomic_sq', 'card_smallOrderSetFour_four_le', 'card_E4prime_le_two', 'splitPrimesLe_M4_sdiff_subset_smallOrder', 'card_splitPrimesLe_M4_le', 'card_splitPrimesLe_M4_le_sq', 'card_splitPrimesLe_M4_le_two_of_lt', 'eq_of_split_conditions_of_sqrt_lt', 'sum_card_le_smallOrderSetFour_of_sqrt_log_lt', 'sum_splitPrimesLe_M4_sdiff_le', 'sum_splitPrimesLe_Mk_sdiff_le', 'bad4SetFour_subset_splitPrimesLe_M4_sdiff', 'badkSetFour_subset_splitPrimesLe_Mk_sdiff', 'smallOrderSetFour_tail_card_le_eps', 'tailSum_splitPrimesLe_M4_le_eps', 'tailSum_splitPrimesLe_Mk_le_eps', 'tailSum_badFour_le_eps']


if __name__ == "__main__":
    sys.exit(main())
