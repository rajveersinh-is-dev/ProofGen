#!/usr/bin/env python3
"""Phase 15 verification suite.

1. Re-runs the Phase 14 verification suite.
2. Re-validates every distinct coherent-pool witness (complete-E and overall)
   from phase15_coherent_search.json exactly.
3. Re-validates every exact_membership record of the k=-3 census and checks
   sharp => exact whenever gcd(p, M) = 1 and sharp is not None.

Exit code 0 iff every check passes.
"""
from __future__ import annotations

import json
import math
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
COMP15 = ROOT / "research" / "phase15" / "computational"


def main() -> int:
    print("Phase 15 verification suite")
    p14 = ROOT / "research" / "phase14" / "computational" / "phase14_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p14)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase14 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        return 1

    failures = 0
    checks = 0

    coh_path = COMP15 / "phase15_coherent_search.json"
    if coh_path.exists():
        data = json.loads(coh_path.read_text(encoding="utf-8"))
        for row in data.get("per_k", []):
            k = int(row["k"])
            vals: set[int] = set()
            for section in ("complete_E_only", "overall_including_incomplete_E"):
                vals.update(int(x) for x in row.get(section, {}).get("distinct_validated_n", []))
            for n in sorted(vals):
                checks += 1
                if pow(2, n, n) != k % n:
                    failures += 1
                    print(f"FAIL coherent witness k={k} n={n}", file=sys.stderr)
        print(f"  coherent distinct witnesses checked: {checks}")
    else:
        print("  [skip] coherent search JSON absent")

    cen_path = COMP15 / "phase15_k_neg_three_census.json"
    cen_checks = 0
    if cen_path.exists():
        data = json.loads(cen_path.read_text(encoding="utf-8"))
        for rec in data.get("records", []):
            p = int(rec["p"])
            M = int(rec["M"])
            n = int(rec["n"])
            if n != p * M:
                failures += 1
                print(f"FAIL census n != p*M: {rec}", file=sys.stderr)
                continue
            exact = pow(2, n, n) == (-3) % n
            cen_checks += 1
            if exact != bool(rec.get("exact_membership")):
                failures += 1
                print(f"FAIL census exact flag: {rec}", file=sys.stderr)
            if rec.get("sharp") is True and math.gcd(p, M) == 1 and not exact:
                failures += 1
                print(f"FAIL census sharp but not exact: {rec}", file=sys.stderr)
        print(f"  k=-3 census records checked: {cen_checks}")
    else:
        print("  [skip] k=-3 census JSON absent")

    print(f"  phase15 records checked: {checks + cen_checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
