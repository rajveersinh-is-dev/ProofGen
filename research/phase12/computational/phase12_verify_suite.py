#!/usr/bin/env python3
"""Phase 12 verification suite.

Re-validates every witness recorded by the Phase 11 and Phase 12 probes with an
independent exact check ``pow(2, n, n) == k % n`` (i.e. ``n in A(k)``).
Run from anywhere; paths are resolved relative to the repository root.

Exit code 0 iff every recorded witness validates.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
COMP11 = ROOT / "research" / "phase11" / "computational"
COMP12 = ROOT / "research" / "phase12" / "computational"

failures: list[tuple[str, dict]] = []
checks = 0


def check(label: str, k: int, n: int, rec: dict) -> None:
    global checks
    checks += 1
    if n <= 0 or pow(2, n, n) != k % n:
        failures.append((label, rec))


def in_A(k: int, n: int) -> bool:
    return n > 0 and pow(2, n, n) == k % n


def verify_phase11(name: str) -> int:
    path = COMP11 / name
    if not path.exists():
        print(f"  [skip] {name} not present")
        return 0
    data = json.loads(path.read_text(encoding="utf-8"))
    count = 0
    for hit in data.get("hits", []):
        check(f"phase11/{name}", int(hit["k"]), int(hit["n"]), hit)
        count += 1
    print(f"  {name}: {count} recorded hits checked")
    return count


def verify_phase12_spectrum() -> int:
    path = COMP12 / "phase12_spectrum_subgroup.json"
    if not path.exists():
        print("  [skip] phase12_spectrum_subgroup.json not present")
        return 0
    data = json.loads(path.read_text(encoding="utf-8"))
    count = 0
    for rec in data.get("validated", []):
        k = int(rec["k"])
        n_factor = 2 if rec.get("track") == "even" else 1
        n = n_factor * int(rec["p"]) * int(rec["M"])
        check("phase12/spectrum", k, n, rec)
        count += 1
    print(f"  phase12_spectrum_subgroup.json: {count} validated composite witnesses checked")
    return count


def verify_phase12_preseed() -> int:
    path = COMP12 / "phase12_preseed_chains.json"
    if not path.exists():
        print("  [skip] phase12_preseed_chains.json not present")
        return 0
    data = json.loads(path.read_text(encoding="utf-8"))
    count = 0
    for per_k in data.get("per_k", []):
        k = int(per_k["k"])
        chain = per_k.get("longest") or {}
        if chain.get("validated"):
            M = int(chain["final_M"])
            check("phase12/preseed", k, M, {"k": k, "M": M, "chain": chain})
            count += 1
    print(f"  phase12_preseed_chains.json: {count} longest-chain endpoints checked")
    return count


def main() -> int:
    print("Phase 12 verification suite")
    total = 0
    for name in ("phase11_spectrum_results.json",
                 "phase11_spectrum_results_50k.json",
                 "phase11_spectrum_results_150k.json"):
        total += verify_phase11(name)
    total += verify_phase12_spectrum()
    total += verify_phase12_preseed()

    print(f"\ntotal witnesses checked: {total}")
    print(f"failures: {len(failures)}")
    if failures:
        for label, rec in failures:
            print(f"  FAIL {label}: {json.dumps(rec)[:300]}", file=sys.stderr)
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
