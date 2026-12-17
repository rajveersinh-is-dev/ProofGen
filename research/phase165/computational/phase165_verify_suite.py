#!/usr/bin/env python3
"""Phase 165 verification suite.

1. Re-runs the Phase 164 verification suite (chains to Phase 17).
2. Structural checks on Phase165PsiMean.lean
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
    print("Phase 165 verification suite")
    p105 = ROOT / "research" / "phase164" / "computational" / "phase164_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase164 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase164 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase165PsiMean.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase165PsiMean.lean (code lines)")

    print(f"  phase165 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['sum_erase_char_mul_conj_prime165', 'sum_erase_char_mul_conj_eq_zero165', 'primKernelMod_prime165', 'norm_primKernelMod_prime_le165', 'sum_erase_norm_sq_le165', 'sum_erase_psiChiOf_norm_sq_le165', 'sum_erase_psiChi_norm_sq_le165', 'sum_erase_psiChi_norm_sq_le_sq165', 'sum_erase_vaughanTypeI1_norm_sq_le165', 'sum_erase_bilin_norm_sq_le165', 'sum_erase_bilin_dyadic_le165', 'sum_erase_bilin_vaughanCore_le165', 'bilinCharSum_filter_coprime_prime165', 'sum_erase_psiChi_norm_sq_le_three165', 'psiAP_le_of_uniformPsiMeanHyp165Log165', 'psiAP_le_of_uniformPsiMeanHyp165LogSq165', 'piAP_le_of_uniformPsiMeanHyp165Log165', 'uniformBT_prime_of_uniformPsiMeanHyp165Log165_ex', 'piAP_le_prime_sq_le165']


if __name__ == "__main__":
    sys.exit(main())
