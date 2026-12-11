#!/usr/bin/env python3
"""Phase 174 verification suite.

1. Re-runs the Phase 173 verification suite (chains to Phase 17).
2. Structural checks on Phase174ConductorGroup.lean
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
    print("Phase 174 verification suite")
    p105 = ROOT / "research" / "phase173" / "computational" / "phase173_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase173 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase173 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase174ConductorGroup.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase174ConductorGroup.lean (code lines)")

    print(f"  phase174 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['psiChi_changeLevel_eq_sub_correction174', 'minFac_mem_primeFactors174', 'factorization_mem_Icc_log174', 'norm_correction_le_sum_vonMangoldt174', 'sum_vonMangoldt_filter_not_coprime_le174', 'correction_norm_le174', 'filter_IsPrimePow_minFac_eq_image174', 'correction_eq_primePowers174', 'psiChi_changeLevel_eq_sub_primePowers174', 'liftChar174_eq', 'sum_eq_sum_primitive_of_lift174', 'sum_psiChi_eq_sum_primitive174', 'sum_card_primitive_eq_totient174', 'psiAP_one_eq_avg_sum_char174', 'psiAP_eq_grouped174', 'psiAP_eq_grouped_correction174', 'sum_primitive_correction_split174', 'psiAP_sub_primitive_eq_neg_correction174', 'norm_sum_primitive_correction_le174', 'primeFactors_two_mul_prime_card_le174', 'psiAP_two_mul_prime_eq_grouped174', 'psiAP_two_mul_prime_correction_norm_le174']


if __name__ == "__main__":
    sys.exit(main())
