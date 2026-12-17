#!/usr/bin/env python3
"""Phase 140 verification suite.

1. Re-runs the Phase 139 verification suite (chains to Phase 17).
2. Structural checks on Phase140Delta162.lean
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
    print("Phase 140 verification suite")
    p105 = ROOT / "research" / "phase139" / "computational" / "phase139_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase139 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase139 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase140Delta162.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase140Delta162.lean (code lines)")

    print(f"  phase140 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['squarefree140_hundredsixtytwo_nat_2', 'sqfInt140_hundredsixtytwo_base_1', 'sqfInt140_hundredsixtytwo_base_2', 'sqfInt140_hundredsixtytwo_self', 'sqfInt140_hundredsixtytwo_four', 'sqfInt140_hundredsixtytwo_162', 'sqfInt140_hundredsixtytwo_neg_162', 'sqfInt140_hundredsixtytwo_324', 'sqfInt140_hundredsixtytwo_neg_324', 'sqfInt140_hundredsixtytwo_1296', 'sqfInt140_hundredsixtytwo_neg_1296', 'sqfInt140_hundredsixtytwo_4251528', 'sqfInt140_hundredsixtytwo_neg_4251528', 'sqfInt140_hundredsixtytwo_8503056', 'sqfInt140_hundredsixtytwo_neg_8503056', 'disc140_hundredsixtytwo_162', 'disc140_hundredsixtytwo_324', 'disc140_hundredsixtytwo_1296', 'disc140_hundredsixtytwo_4251528', 'disc140_hundredsixtytwo_8503056', 'disc140_hundredsixtytwo_neg_162', 'disc140_hundredsixtytwo_neg_324', 'disc140_hundredsixtytwo_neg_1296', 'disc140_hundredsixtytwo_neg_4251528', 'disc140_hundredsixtytwo_neg_8503056', 'not_quarticArith140_hundredsixtytwo', 'not_quarticArith140_hundredsixtytwo_four', 'factorization140_hundredsixtytwo_3', 'factorization140_hundredsixtytwo_6', 'factorization140_hundredsixtytwo_12', 'multiplicity140_hundredsixtytwo_6', 'multiplicity140_hundredsixtytwo_12', 'oddPart140_hundredsixtytwo_3', 'oddPart140_hundredsixtytwo_6', 'totient140_hundredsixtytwo_6', 'totient140_hundredsixtytwo_12', 'd2arith_hundredsixtytwo_1_1', 'd2arith_hundredsixtytwo_1_2', 'd2arith_hundredsixtytwo_1_3', 'd2arith_hundredsixtytwo_1_6', 'd2arith_hundredsixtytwo_2_1', 'd2arith_hundredsixtytwo_2_2', 'd2arith_hundredsixtytwo_2_3', 'd2arith_hundredsixtytwo_2_6', 'd2arith_hundredsixtytwo_3_1', 'd2arith_hundredsixtytwo_3_2', 'd2arith_hundredsixtytwo_3_3', 'd2arith_hundredsixtytwo_3_6', 'd2arith_hundredsixtytwo_6_1', 'd2arith_hundredsixtytwo_6_2', 'd2arith_hundredsixtytwo_6_3', 'd2arith_hundredsixtytwo_6_6', 'arithC_hundredsixtytwo_1_1', 'arithC_hundredsixtytwo_1_2', 'arithC_hundredsixtytwo_1_3', 'arithC_hundredsixtytwo_1_6', 'arithC_hundredsixtytwo_2_1', 'arithC_hundredsixtytwo_2_2', 'arithC_hundredsixtytwo_2_3', 'arithC_hundredsixtytwo_2_6', 'arithC_hundredsixtytwo_3_1', 'arithC_hundredsixtytwo_3_2', 'arithC_hundredsixtytwo_3_3', 'arithC_hundredsixtytwo_3_6', 'arithC_hundredsixtytwo_6_1', 'arithC_hundredsixtytwo_6_2', 'arithC_hundredsixtytwo_6_3', 'arithC_hundredsixtytwo_6_6', 'deltaSumOver_hundredsixtytwo_two_three', 'primeSetUpTo_hundredsixtytwo_eq', 'deltaSumOver_hundredsixtytwo_primeSetUpTo_162', 'deltaBasePosFour_hundredsixtytwo', 'A_hundredsixtytwo_infinite_of_uniformSplit_abc_HTAD', 'A_hundredsixtytwo_infinite_of_uniformSplitPlusOne_abcPow10_signed', 'A_hundredsixtytwo_infinite_of_averagedChebotarev_abcPow10_signed']


if __name__ == "__main__":
    sys.exit(main())
