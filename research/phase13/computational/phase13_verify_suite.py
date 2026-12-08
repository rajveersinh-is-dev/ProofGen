#!/usr/bin/env python3
"""Phase 13 verification suite.

1. Re-runs the Phase 12 verification suite (Phase 11/12 witnesses).
2. Walks every JSON under research/phase13/computational/ and re-validates any
   record carrying integer fields ``k`` and ``n`` with the exact check
   ``pow(2, n, n) == k % n``.

Exit code 0 iff every check passes.
"""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
COMP13 = ROOT / "research" / "phase13" / "computational"

failures = 0
checks = 0


def walk(obj, source: str) -> None:
    global failures, checks
    if isinstance(obj, dict):
        k = obj.get("k")
        n = obj.get("n")
        if isinstance(k, int) and isinstance(n, int):
            checks += 1
            if n <= 0 or pow(2, n, n) != k % n:
                failures += 1
                print(f"FAIL {source}: k={k} n={n}", file=sys.stderr)
        for value in obj.values():
            walk(value, source)
    elif isinstance(obj, list):
        for value in obj:
            walk(value, source)


def verify_signed_pairs() -> int:
    path = COMP13 / "phase13_signed_pairs.json"
    if not path.exists():
        print("  [skip] phase13_signed_pairs.json not present")
        return 0
    global failures, checks
    data = json.loads(path.read_text(encoding="utf-8"))
    count = 0
    for rec in data.get("pairs", []):
        p, q, c = int(rec["p"]), int(rec["q"]), int(rec["c"])
        s, t = int(rec["s"]), int(rec["t"])
        checks += 1
        divisibilities = pow(2, p, q) == (s * c) % q and pow(2, q, p) == (t * c) % p
        n = p * q
        in_c2 = pow(2, n, n) == (c * c) % n
        in_c = pow(2, n, n) == c % n
        flags_ok = (in_c2 == rec.get("pq_in_A_c2", in_c2)
                    and in_c == rec.get("pq_in_A_c", in_c))
        if not (divisibilities and flags_ok):
            failures += 1
            print(f"FAIL signed pair: {rec}", file=sys.stderr)
        count += 1
    print(f"  phase12/signed pairs: {count} records checked")
    return count


COHERENT_TRIPLES = [
    # (k, n) witnesses reported by the S4 mechanism audit (twisted coherent triples).
    (18, 18995),   # 5 * 29 * 131
    (23, 555),     # 3 * 5 * 37
    (29, 777),     # 3 * 7 * 37
    (7, 3830879),
]


def verify_coherent_triples() -> int:
    global failures, checks
    count = 0
    for k, n in COHERENT_TRIPLES:
        checks += 1
        if pow(2, n, n) != k % n:
            failures += 1
            print(f"FAIL coherent triple: k={k} n={n}", file=sys.stderr)
        count += 1
    print(f"  S4 coherent triples: {count} records checked")
    return count


def main() -> int:
    print("Phase 13 verification suite")
    phase12 = ROOT / "research" / "phase12" / "computational" / "phase12_verify_suite.py"
    proc = subprocess.run([sys.executable, str(phase12)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-3:]
    print("  phase12 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        return 1

    json_files = sorted(COMP13.rglob("*.json")) if COMP13.exists() else []
    for path in json_files:
        walk(json.loads(path.read_text(encoding="utf-8")), path.name)
        print(f"  scanned {path.name}")
    verify_signed_pairs()
    verify_coherent_triples()

    print(f"\nphase13 witness records checked: {checks}")
    print(f"failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
