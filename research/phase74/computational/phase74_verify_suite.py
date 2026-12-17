#!/usr/bin/env python3
"""Phase 74 verification suite.

1. Re-runs the Phase 73 verification suite (chains to Phase 17).
2. Structural checks on Phase74SectorDensity.lean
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
    print("Phase 74 verification suite")
    p73 = ROOT / "research" / "phase73" / "computational" / "phase73_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p73)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase73 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase73 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase74SectorDensity.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase74SectorDensity.lean (code lines)")

    print(f"  phase74 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['tendsto_split_density_KMN', 'algebraNorm_ringOfIntegers_ne_zero', 'exists_abs_levelCountFour_sub_split_card_le', 'tendsto_levelCountFour_div_primeCounting', 'levelCountFour_eq_zero_of_m_eq_zero', 'levelCountFour_eq_zero_of_n_eq_zero', 'sectorDensityUniform_ratio_of_forall_primeIdealTheoremHyp_KMN', 'sectorDensityUniform_of_forall_primeIdealTheoremHyp_KMN']


if __name__ == "__main__":
    sys.exit(main())
