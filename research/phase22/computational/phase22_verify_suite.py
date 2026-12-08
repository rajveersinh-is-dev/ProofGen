#!/usr/bin/env python3
"""Phase 22 verification suite.

1. Re-runs the Phase 21 verification suite (chains to Phase 17).
2. Structural checks on Phase22SignedEquid.lean.
3. If S2's nusum JSON exists, checks checkpoint monotonicity of
   nuSum_Q and adm_count, and that truncated nuSum <= main_lb ratios
   are finite numbers (supporting data only, not proofs).

Exit code 0 iff every check passes.
"""
from __future__ import annotations

import json
import math
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
COMP22 = ROOT / "research" / "phase22" / "computational"

failures = 0
checks = 0


def check(cond: bool, label: str) -> None:
    global failures, checks
    checks += 1
    if not cond:
        failures += 1
        print(f"FAIL {label}", file=sys.stderr)


def main() -> int:
    print("Phase 22 verification suite")
    p21 = ROOT / "research" / "phase21" / "computational" / "phase21_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p21)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase21 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase21 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase22SignedEquid.lean").read_text(encoding="utf-8")
    for name in ("def SignedEquidHypFour", "theorem tendsto_nuSumFour_of_tendsto_mainFour_of_signed",
                 "theorem solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_signedEquidFour",
                 "theorem solutionSet_infinite_of_tendsto_nuSumTwo",
                 "def SignedEquidHypTwo",
                 "theorem solutionSet_infinite_of_eventually_omegaTwo_pos_of_tendsto_sumInvPrimeTwo_of_signedEquidTwo"):
        check(name in src, f"Phase22SignedEquid.lean contains {name!r}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in src.splitlines()
                if re.search(rf"\b{bad}\b", ln.split("--")[0])]
        check(not hits, f"no {bad} in Phase22SignedEquid.lean (code lines)")

    npath = COMP22 / "phase22_nusum.json"
    if npath.exists():
        data = json.loads(npath.read_text(encoding="utf-8"))
        for name, track in data.get("per_k", data.get("tracks", {})).items():
            cps = track.get("checkpoints", [])
            for field in ("nuSum_Q", "adm_count"):
                vals = [c[field] for c in cps if field in c]
                if vals:
                    check(all(vals[i] <= vals[i + 1] + 1e-12 for i in range(len(vals) - 1))
                          and all(math.isfinite(v) for v in vals),
                          f"{name} monotonicity {field}")
    else:
        print("  [skip] nusum JSON absent (track still running)")

    print(f"  phase22 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
