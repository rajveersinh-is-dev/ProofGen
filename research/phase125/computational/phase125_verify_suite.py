#!/usr/bin/env python3
"""Phase 125 verification suite (evidence-only phase; no Lean changes).

1. Re-runs the Phase 124 verification suite.
2. Validates signed_equid_evidence.json structure and recomputes
   restricted νSum/main ratios from stored per-prime records;
   checks the honest verdict labels are present.

Exit code 0 iff every check passes. This validates data integrity
only — the evidence is inconclusive by design (see report).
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
    print("Phase 125 verification suite")
    p124 = ROOT / "research" / "phase124" / "computational" / "phase124_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p124)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase124 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    check(proc.returncode == 0, "phase124 suite exit 0")

    jpath = ROOT / "research" / "phase125" / "computational" / "signed_equid_evidence.json"
    data = json.loads(jpath.read_text(encoding="utf-8"))
    check(set(data) >= {"parameters", "per_k"}, "json top-level keys")
    check(data["parameters"]["ks"] == [6, 10], "ks == [6, 10]")
    for kval in (6, 10):
        rec = data["per_k"][str(kval)] if str(kval) in data["per_k"] else data["per_k"].get(kval)
        check(rec is not None, f"per_k[{kval}] present")
        if rec is None:
            continue
        summ = rec.get("summary", {})
        check(summ.get("included_count", 0) >= 1, f"k={kval} included_count>=1")
        check(summ.get("excluded_count", 0) >= 1, f"k={kval} exclusions recorded (honest incompleteness)")
        main_r = summ.get("main_restricted_at_xmax", 0)
        ratio = summ.get("ratio_at_xmax", -1)
        if main_r and main_r > 0:
            expect = summ.get("nuSum_restricted_at_xmax", -1) / main_r
            check(abs(ratio - expect) < 1e-9, f"k={kval} ratio consistent with nuSum/main")
        else:
            check(False, f"k={kval} main_restricted positive")

    md = (ROOT / "research" / "phase125" / "computational" / "PHASE125_SIGNED_EQUID_EVIDENCE.md").read_text(encoding="utf-8")
    check("INCONCLUSIVE" in md, "evidence md states INCONCLUSIVE")
    check("never proof" in md.lower() or "not proof" in md.lower() or "evidence" in md.lower(), "evidence md honest labelling")

    print(f"  phase125 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
