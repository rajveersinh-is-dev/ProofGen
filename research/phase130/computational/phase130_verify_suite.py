#!/usr/bin/env python3
"""Phase 130 verification suite (evidence-only phase; no Lean changes).

1. Re-runs the Phase 131b verification suite (chains to Phase 17;
   Phase 130 is evidence-only and was executed out of order).
2. Runs signed_equid130_recompute.py (explorer's independent JSON
   recomputation: products, omega/nu, checkpoints, gate).
3. Structural checks on signed_equid130.json.

Exit code 0 iff every check passes. Validates data integrity only;
Gate G130 verdict is INCONCLUSIVE x3 (see evidence report).
"""
from __future__ import annotations

import json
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


def main() -> int:
    print("Phase 130 verification suite")
    p131b = ROOT / "research" / "phase131b" / "computational" / "phase131b_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p131b)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase131b suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase131b suite exit 0")

    rec = ROOT / "research" / "phase130" / "computational" / "signed_equid130_recompute.py"
    proc2 = subprocess.run([sys.executable, str(rec)], capture_output=True, text=True)
    tail2 = [line for line in proc2.stdout.splitlines() if line.strip()][-3:]
    print("  recompute:", " | ".join(tail2), f"(exit {proc2.returncode})")
    check(proc2.returncode == 0, "signed_equid130 recompute exit 0")

    data = json.loads((ROOT / "research" / "phase130" / "computational" / "signed_equid130.json").read_text(encoding="utf-8"))
    check("per_k" in data, "json per_k present")
    for kval in (6, 10, 18):
        rec_k = data["per_k"].get(str(kval))
        check(rec_k is not None, f"k={kval} present")
        if rec_k is None:
            continue
        summ = rec_k.get("summary", {})
        check(summ.get("included_count", 0) >= 1, f"k={kval} included>=1")
        check(summ.get("excluded_count", 0) >= 1, f"k={kval} exclusions recorded")

    md = (ROOT / "research" / "phase130" / "computational" / "PHASE130_SIGNED_EQUID_EVIDENCE.md").read_text(encoding="utf-8")
    check("INCONCLUSIVE" in md, "evidence md states INCONCLUSIVE verdicts")

    print(f"  phase130 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
