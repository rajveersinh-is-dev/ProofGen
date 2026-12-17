#!/usr/bin/env python3
"""Phase 14 verification suite.

1. Re-runs the Phase 13 verification suite (Phase 11/12/13 witnesses).
2. Re-validates every recorded maximum coherent witness of the Phase 14 search
   with the exact check pow(2, n, n) == k % n.

Exit code 0 iff every check passes.
"""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]


def main() -> int:
    print("Phase 14 verification suite")
    p13 = ROOT / "research" / "phase13" / "computational" / "phase13_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p13)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase13 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        return 1

    path = ROOT / "research" / "phase14" / "computational" / "phase14_coherent_search.json"
    data = json.loads(path.read_text(encoding="utf-8"))
    failures = 0
    checks = 0
    for row in data.get("per_k", []):
        k = int(row["k"])
        n = int(row["max_n"])
        checks += 1
        if n <= 0 or pow(2, n, n) != k % n:
            failures += 1
            print(f"FAIL max coherent witness: {row}", file=sys.stderr)
    print(f"  phase14 max coherent witnesses checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
