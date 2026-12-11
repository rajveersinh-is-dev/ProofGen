#!/usr/bin/env python3
"""Phase 169 verification suite.

1. Re-runs the Phase 168 verification suite (chains to Phase 17).
2. Structural checks on Phase169AvgCheb.lean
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
    print("Phase 169 verification suite")
    p105 = ROOT / "research" / "phase168" / "computational" / "phase168_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase168 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase168 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase169AvgCheb.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase169AvgCheb.lean (code lines)")

    print(f"  phase169 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['exists_powResidueVal169', 'powResidueVal169_spec', 'splitIndicator169', 'mem_apFinset169', "four_intCast_ne_zero_of_not_mem_E4'", 'mem_Ekprime_of_prime_dvd169', "k_intCast_ne_zero_of_not_mem_Ek'", 'elemCard_filter_cast169', 'sum_range_two_mul_eq169', 'sum_range_two_mul_eq_zero169', 'kummerCharSum169_zero', 'kummerCharSum169_four_at_ℓ', 'splitPrimesLe_M4_sdiff_eq169', 'splitPrimesLe_Mk_sdiff_eq169', 'elemSplit_M4_complex169', 'elemSplit_Mk_complex169', 'abs_deviation_le169', 'main4_eq169', 'maink_eq169', 'abs_splitM4_sub_main169', 'abs_splitMk_sub_main169', 'mem_levelRange169', 'abs_split_pair_le169', 'card_levelRange169_le', 'sum_exc_le169', 'corrected169_of_KMNCharRemainder169', 'UBAveragedHypFour_of_corrected169', 'not_corrected_and_original169', 'UBAveragedHypFour_of_KMNCharRemainder169', 'not_AveragedChebotarevHypFour_of_KMNCharRemainder169']


if __name__ == "__main__":
    sys.exit(main())
