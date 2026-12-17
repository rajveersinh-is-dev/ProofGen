#!/usr/bin/env python3
"""Phase 16 verification suite.

1. Re-runs the Phase 15 verification suite.
2. Nested tower: re-validates every seed solution and every validated descendant
   recorded in phase16_nested_tower.json exactly (pow(2, n, n) == k % n).
3. k=-3 census (Phase 15 extension): re-checks every record's exact-membership
   flag and the sharp => exact consistency where gcd(p, M) = 1.
4. HD' divergence: if phase16_hd_divergence.json exists, checks monotonicity of
   the checkpoint series (S, main_complete, main_trial_lower, adm_count).

Exit code 0 iff every check passes.
"""
from __future__ import annotations

import json
import math
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
COMP16 = ROOT / "research" / "phase16" / "computational"
COMP15 = ROOT / "research" / "phase15" / "computational"

failures = 0
checks = 0


def check_in_A(k: int, n: int, label: str) -> None:
    global failures, checks
    checks += 1
    if n <= 0 or pow(2, n, n) != k % n:
        failures += 1
        print(f"FAIL {label}: k={k} n={n}", file=sys.stderr)


def verify_nested() -> None:
    path = COMP16 / "phase16_nested_tower.json"
    if not path.exists():
        print("  [skip] nested tower JSON absent")
        return
    data = json.loads(path.read_text(encoding="utf-8"))
    for ks, seeds in data.get("seed_solutions_le_seed_max", {}).items():
        for n in seeds:
            check_in_A(int(ks), int(n), "nested seed")
    for section in ("bfs_strict", "bfs_non_strict_nesting_sensitivity"):
        for ks, block in data.get(section, {}).items():
            for rec in block.get("hit_records", []):
                if rec.get("descendant_validated_in_Ak"):
                    check_in_A(int(ks), int(rec["descendant_n"]), f"nested {section}")


def verify_census15() -> None:
    path = COMP15 / "phase15_k_neg_three_census.json"
    if not path.exists():
        print("  [skip] phase15 census JSON absent")
        return
    data = json.loads(path.read_text(encoding="utf-8"))
    for rec in data.get("records", []):
        p = int(rec["p"])
        M = int(rec["M"])
        n = int(rec["n"])
        global failures, checks
        checks += 1
        exact = pow(2, n, n) == (-3) % n
        if n != p * M or exact != bool(rec.get("exact_membership")):
            failures += 1
            print(f"FAIL census15 record: {rec}", file=sys.stderr)
        if rec.get("sharp") is True and math.gcd(p, M) == 1 and not exact:
            failures += 1
            print(f"FAIL census15 sharp-but-not-exact: {rec}", file=sys.stderr)


def verify_hd() -> None:
    path = COMP16 / "phase16_hd_divergence.json"
    if not path.exists():
        print("  [skip] HD divergence JSON absent (track still running)")
        return
    data = json.loads(path.read_text(encoding="utf-8"))
    global failures, checks
    for ks, block in data.get("per_k", {}).items():
        cps = block.get("checkpoints", [])
        for field in ("S", "main_complete", "main_trial_lower", "adm_count"):
            vals = [c[field] for c in cps if field in c]
            checks += 1
            if any(vals[i] > vals[i + 1] + 1e-12 for i in range(len(vals) - 1)):
                failures += 1
                print(f"FAIL HD monotonicity k={ks} field={field}: {vals}", file=sys.stderr)


def main() -> int:
    print("Phase 16 verification suite")
    p15 = COMP15 / "phase15_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p15)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase15 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        return 1
    verify_nested()
    verify_census15()
    verify_hd()
    print(f"  phase16 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
