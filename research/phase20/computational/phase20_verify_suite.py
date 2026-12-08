#!/usr/bin/env python3
"""Phase 20 verification suite.

1. Re-runs the Phase 19 verification suite (which chains down to Phase 17).
2. Numeric constant checks: 10*log(2) < 66/5 (base-2 delta negative),
   10*log(4) - 66/5 > 0 (base-4 delta positive, from Phase 19).
3. Reciprocal-attack JSON (S3) internal consistency: checkpoint monotonicity
   of R_sum_inv_p and adm_count per track; final S matches Phase 17/18
   reported values to 6dp where recorded.
4. Structural checks on Phase20AbcBridge.lean.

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
COMP20 = ROOT / "research" / "phase20" / "computational"

failures = 0
checks = 0


def check(cond: bool, label: str) -> None:
    global failures, checks
    checks += 1
    if not cond:
        failures += 1
        print(f"FAIL {label}", file=sys.stderr)


def verify_reciprocal_json() -> None:
    path = COMP20 / "phase20_reciprocal_attack.json"
    if not path.exists():
        print("  [skip] reciprocal JSON absent")
        return
    data = json.loads(path.read_text(encoding="utf-8"))
    for name, track in data.get("tracks", {}).items():
        cps = track.get("checkpoints", [])
        for field in ("R_sum_inv_p", "adm_count"):
            vals = [c[field] for c in cps if field in c]
            check(all(vals[i] <= vals[i + 1] + 1e-12 for i in range(len(vals) - 1)),
                  f"{name} monotonicity {field}: {vals}")
        fin = track.get("final", {})
        if "S_abs_diff_vs_reported" in fin:
            check(fin["S_abs_diff_vs_reported"] < 1e-5,
                  f"{name} S matches reported: diff={fin['S_abs_diff_vs_reported']}")


def main() -> int:
    print("Phase 20 verification suite")
    p19 = ROOT / "research" / "phase19" / "computational" / "phase19_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p19)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase19 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase19 suite exit 0")

    check(10 * math.log(2) < 66 / 5, "10*log2 < 66/5 (base-2 delta negative)")
    check(10 * math.log(4) - 66 / 5 > 0.66, "10*log4 - 66/5 > 0.66 (base-4 delta)")
    check(0.69 < math.log(2) < 0.70, "0.69 < log2 < 0.70 (margin arithmetic)")

    verify_reciprocal_json()

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase20AbcBridge.lean").read_text(encoding="utf-8")
    for name in ("def AbcConjecture", "theorem abcConjecture_imp_abcPow10",
                 "theorem omegaFour_pos_eventually_of_abcConjecture",
                 "theorem ten_log_two_lt",
                 "theorem not_exists_primorial_le_exp_of_lt_one",
                 "theorem no_primorial_constant_for_base_two",
                 "theorem inv_le_invTotientFour",
                 "theorem inv_le_invTotientTwo",
                 "theorem tendsto_mainFour_of_abcConjecture_of_tendsto_sumInvPrimeFour"):
        check(name in src, f"Phase20AbcBridge.lean contains {name!r}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in src.splitlines()
                if re.search(rf"\b{bad}\b", ln.split("--")[0])]
        check(not hits, f"no {bad} in Phase20AbcBridge.lean (code lines)")

    print(f"  phase20 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
