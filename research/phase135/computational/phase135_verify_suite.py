#!/usr/bin/env python3
"""Phase 135 verification suite.

1. Re-runs the Phase 134 verification suite (chains to Phase 17).
2. Structural checks on Phase135BrunTitchmarsh.lean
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
    print("Phase 135 verification suite")
    p105 = ROOT / "research" / "phase134" / "computational" / "phase134_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase134 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase134 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase135BrunTitchmarsh.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase135BrunTitchmarsh.lean (code lines)")

    print(f"  phase135 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['log_four_le_two135', 'sum_vonMangoldt_Icc_le', 'sum_vonMangoldt_sq_Icc_le', 'sum_prim_psiChi_norm_sq_le', 'truncAF_apply', 'vaughan_identity', 'vaughan_identity_apply', 'psiChi_vaughan', 'psiAP_nonneg', 'psiChi_norm_le', 'psiAP_eq_sum_char', 'isPrimitive_of_ne_one_prime', 'filter_isPrimitive_prime', 'psiAP_le_prime', 'psiAP_le_sum_vonMangoldt', 'piAP_le_of_psiAP_le', 'piAP_le_prime', 'piAP_le_trivial', 'vaughanTypeI1_abs_le', 'sum_prim_vaughanTypeI1_le']


if __name__ == "__main__":
    sys.exit(main())
