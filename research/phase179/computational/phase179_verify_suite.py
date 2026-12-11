#!/usr/bin/env python3
"""Phase 179 verification suite.

1. Re-runs the Phase 178 verification suite (chains to Phase 17).
2. Structural checks on Phase179PerronRect.lean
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
    print("Phase 179 verification suite")
    p105 = ROOT / "research" / "phase178" / "computational" / "phase178_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p105)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase178 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase178 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase179PerronRect.lean").read_text(encoding="utf-8")
    code = strip_comments(src)
    for nm in NAMES:
        check(nm in src, f"contains {nm}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in code.splitlines() if re.search(rf"\b{bad}\b", ln)]
        check(not hits, f"no {bad} in Phase179PerronRect.lean (code lines)")

    print(f"  phase179 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


NAMES = ['hasSum_lamC179', 'perronIntegrand_eq_tsum179', 'continuous_F179', 'integrable_F179', 'integral_norm_F179_le', 'summable_integral_norm_F179', 'perron_integral_eq_tsum179', 'perron_corrected179', 'boundary_inv_rect_general179', 'boundary_inv_shift179', 'G179_of_ne', 'continuousAt_perronIntegrand178', 'continuousAt_G179_of_ne', 'differentiableAt_G179_of_ne', 'continuousAt_G179_one', 'continuousOn_G179', 'integral_G179_edge', 'boundary_perronIntegrand179', 'norm_perron_edge179', 'perronRectAux179', 'psiRate_of_sharp179']


if __name__ == "__main__":
    sys.exit(main())
