#!/usr/bin/env python3
"""Phase 97 verification suite.

1. Re-runs the Phase 96 verification suite (chains to Phase 17).
2. Structural checks on Phase97ExplicitConductor.lean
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
    print("Phase 97 verification suite")
    p96 = ROOT / "research" / "phase96" / "computational" / "phase96_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p96)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase96 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase96 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase97ExplicitConductor.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase97ExplicitConductor.lean (code lines)")

    print(f"  phase97 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['exists_explicit_conductor', 'discrConductorM4_spec', 'discrConductorM4_primeControl', 'discrConductorMk_spec', 'discrConductorMk_primeControl', "excInt4'_ne_zero", "excIntk'_ne_zero", "splitCompletely_M4_iff'", "splitCompletely_Mk_iff'", "card_bad4SetFour'_le", "card_badkSetFour'_le", 'primeFactors_norm_discrConductorM4_subset', 'primeFactors_norm_discrConductorMk_subset', "E4'_subset", "Ek'_subset", "card_E4'_le", "card_Ek'_le", "card_E4'_add_card_Ek'_le", "exceptionBoundHypFour'_proved", "UBAveragedHypFour_of_uniformPrimeIdealUpperHypFour'", "A_six_infinite_of_uniform_abc_HTAD'"]


if __name__ == "__main__":
    sys.exit(main())
