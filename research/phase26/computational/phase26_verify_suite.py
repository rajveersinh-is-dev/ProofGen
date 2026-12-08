#!/usr/bin/env python3
"""Phase 26 verification suite.

1. Re-runs the Phase 25 verification suite (chains to Phase 17).
2. Structural checks on Phase26LSQ.lean.
3. If S2's offdiag JSON exists, checks checkpoint monotonicity fields.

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
COMP26 = ROOT / "research" / "phase26" / "computational"

failures = 0
checks = 0


def check(cond: bool, label: str) -> None:
    global failures, checks
    checks += 1
    if not cond:
        failures += 1
        print(f"FAIL {label}", file=sys.stderr)


def main() -> int:
    print("Phase 26 verification suite")
    p25 = ROOT / "research" / "phase25" / "computational" / "phase25_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p25)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase25 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase25 suite exit 0")

    src = (ROOT / "ProofGen" / "Erdos479" / "Phase26LSQ.lean").read_text(encoding="utf-8")
    for name in ("theorem parseval_sum_norm_sq_four",
                 "theorem parseval_sum_norm_sq_two",
                 "def OffDiagFour", "def LSQHypFour",
                 "theorem norm_sum_sq_le_card_mul_sum_norm_sq",
                 "theorem defectSqFour_le",
                 "theorem norm_AvgCharSumFour_sq_le"):
        check(name in src, f"Phase26LSQ.lean contains {name!r}")
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler"):
        hits = [ln for ln in src.splitlines()
                if re.search(rf"\b{bad}\b", ln.split("--")[0])]
        check(not hits, f"no {bad} in Phase26LSQ.lean (code lines)")

    opath = COMP26 / "phase26_offdiag.json"
    if opath.exists():
        data = json.loads(opath.read_text(encoding="utf-8"))
        for name, track in data.get("per_k", data.get("tracks", {})).items():
            cps = track.get("checkpoints", [])
            for field in ("OffDiag_Q", "Main_Q", "adm_count"):
                vals = [c[field] for c in cps if field in c]
                if vals:
                    check(all(vals[i] <= vals[i + 1] + 1e-9 for i in range(len(vals) - 1))
                          and all(math.isfinite(v) for v in vals),
                          f"{name} monotonicity {field}")
    else:
        print("  [skip] offdiag JSON absent (track still running)")

    print(f"  phase26 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
