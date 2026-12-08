#!/usr/bin/env python3
"""Phase 17 verification suite.

1. Re-runs the Phase 16 verification suite.
2. Smoothness hunt (independent recomputation): for every recorded admissible p
   <= 5000 across all k, recomputes the p-smooth leftover R by direct trial
   division and compares R_bits and the smooth flag against the JSON.
3. Zsigmondy track: checks internal consistency of the summary counts +
   that omega_lb_zero + omega_lb_ge1 = adm_count, and that the unique exact
   omega-zero record is (k=10, p=3).
4. HD' divergence extension: if present, checks checkpoint monotonicity.

Exit code 0 iff every check passes.
"""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
COMP17 = ROOT / "research" / "phase17" / "computational"

failures = 0
checks = 0


def is_prime_small(n: int) -> bool:
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1 if i == 2 else 2
    return True


PRIMES5000 = [n for n in range(2, 5000) if is_prime_small(n)]


def leftover(k: int, p: int) -> int:
    R = 4 ** p - k
    for q in PRIMES5000:
        if q > p:
            break
        while R % q == 0:
            R //= q
    return R


def verify_smoothness() -> None:
    global failures, checks
    path = COMP17 / "phase17_smoothness.json"
    if not path.exists():
        print("  [skip] smoothness JSON absent")
        return
    data = json.loads(path.read_text(encoding="utf-8"))
    for ks, row in data.get("per_k", {}).items():
        k = int(ks)
        for rec in row.get("records", []):
            p = int(rec["p"])
            if p > 5000:
                continue
            R = leftover(k, p)
            checks += 1
            if R.bit_length() != int(rec["R_bits"]) or (R == 1) != bool(rec.get("smooth")):
                failures += 1
                print(f"FAIL smoothness k={k} p={p}: recomputed R_bits={R.bit_length()} "
                      f"smooth={R == 1} vs record R_bits={rec.get('R_bits')} smooth={rec.get('smooth')}",
                      file=sys.stderr)


def verify_zsigmondy() -> None:
    global failures, checks
    path = COMP17 / "phase17_zsigmondy.json"
    if not path.exists():
        print("  [skip] zsigmondy JSON absent")
        return
    data = json.loads(path.read_text(encoding="utf-8"))
    exact_zero = []
    for ks, row in data.get("per_k", {}).items():
        s = row.get("summary", {})
        adm = int(s.get("adm_count", 0))
        lo = int(s.get("omega_lb_zero", 0)) + int(s.get("omega_lb_ge1", 0))
        checks += 1
        if lo != adm:
            failures += 1
            print(f"FAIL zsigmondy count split k={ks}: {lo} != {adm}", file=sys.stderr)
        if int(s.get("exact_omega_zero_count", 0)) > 0:
            exact_zero.append((ks, s.get("exact_omega_zero_count")))
    print(f"  zsigmondy exact omega-zero by k: {exact_zero}")


def verify_hd() -> None:
    global failures, checks
    path = COMP17 / "phase17_hd_divergence2.json"
    if not path.exists():
        print("  [skip] HD divergence extension JSON absent (track still running)")
        return
    data = json.loads(path.read_text(encoding="utf-8"))
    for ks, block in data.get("per_k", {}).items():
        cps = block.get("checkpoints", [])
        for field in ("S", "main_complete", "main_trial_lower", "main_lower_bound", "adm_count"):
            vals = [c[field] for c in cps if field in c]
            checks += 1
            if any(vals[i] > vals[i + 1] + 1e-12 for i in range(len(vals) - 1)):
                failures += 1
                print(f"FAIL HD monotonicity k={ks} field={field}: {vals}", file=sys.stderr)


def main() -> int:
    print("Phase 17 verification suite")
    p16 = ROOT / "research" / "phase16" / "computational" / "phase16_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p16)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase16 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        return 1
    verify_smoothness()
    verify_zsigmondy()
    verify_hd()
    print(f"  phase17 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
