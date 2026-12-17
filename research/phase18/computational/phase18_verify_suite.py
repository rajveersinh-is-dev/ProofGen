#!/usr/bin/env python3
"""Phase 18 verification suite.

1. Re-runs the Phase 17 verification suite.
2. Base-2 smoothness hunt: independently recomputes the p-smooth leftover for
   every recorded admissibleTwoPrimes p <= 5000 across all k (direct trial
   division) and compares |R| bit-length and the smooth flag.  Smoothness is
   |R| == 1 (handles the negative case k=11, p=3: 2^3-11 = -3).
3. Primitive-divisor track: checks summary internal consistency
   (adm_count split, exact omega-zero records).
4. HD' divergence (base 2): if phase18_hd_divergence_two.json exists, checks
   checkpoint monotonicity of S / Main_lb / adm_count per k.

Exit code 0 iff every check passes.
"""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
COMP18 = ROOT / "research" / "phase18" / "computational"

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


def leftover_two(k: int, p: int) -> int:
    R = 2 ** p - k
    for q in PRIMES5000:
        if q > p:
            break
        while R % q == 0:
            R //= q
    return R


def verify_smoothness_two() -> None:
    global failures, checks
    path = COMP18 / "phase18_smoothness_two.json"
    if not path.exists():
        print("  [skip] smoothness-two JSON absent")
        return
    data = json.loads(path.read_text(encoding="utf-8"))
    n = 0
    for ks, row in data.get("per_k", {}).items():
        k = int(ks)
        for rec in row.get("records", []):
            p = int(rec["p"])
            if p > 5000:
                continue
            R = leftover_two(k, p)
            checks += 1
            n += 1
            is_smooth = abs(R) == 1
            if R.bit_length() != int(rec["R_bits"]) or is_smooth != bool(rec.get("smooth")):
                failures += 1
                print(f"FAIL smoothness-two k={k} p={p}: R_bits={R.bit_length()} "
                      f"smooth={is_smooth} vs record R_bits={rec.get('R_bits')} "
                      f"smooth={rec.get('smooth')}", file=sys.stderr)
    print(f"  smoothness-two records rechecked (p<=5000): {n}")


def verify_primitive() -> None:
    global failures, checks
    path = COMP18 / "phase18_primitive.json"
    if not path.exists():
        print("  [skip] primitive JSON absent")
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
            print(f"FAIL primitive count split k={ks}: {lo} != {adm}", file=sys.stderr)
        if int(s.get("exact_omega_zero_count", 0)) > 0:
            exact_zero.append((ks, s.get("exact_omega_zero_count")))
    print(f"  primitive exact omega-zero by k: {exact_zero}")


def verify_hd_two() -> None:
    global failures, checks
    path = COMP18 / "phase18_hd_divergence_two.json"
    if not path.exists():
        print("  [skip] HD divergence (base-2) JSON absent (track still running)")
        return
    data = json.loads(path.read_text(encoding="utf-8"))
    for ks, block in data.get("per_k", {}).items():
        cps = block.get("checkpoints", [])
        for field in ("S", "main_lower_bound", "main_trial_lower", "adm_count"):
            vals = [c[field] for c in cps if field in c]
            checks += 1
            if any(vals[i] > vals[i + 1] + 1e-12 for i in range(len(vals) - 1)):
                failures += 1
                print(f"FAIL HD-two monotonicity k={ks} field={field}: {vals}", file=sys.stderr)


def main() -> int:
    print("Phase 18 verification suite")
    p17 = ROOT / "research" / "phase17" / "computational" / "phase17_verify_suite.py"
    proc = subprocess.run([sys.executable, str(p17)], capture_output=True, text=True)
    tail = [line for line in proc.stdout.splitlines() if line.strip()][-1:]
    print("  phase17 suite:", " | ".join(tail), f"(exit {proc.returncode})")
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        return 1
    verify_smoothness_two()
    verify_primitive()
    verify_hd_two()
    print(f"  phase18 records checked: {checks}")
    print(f"  failures: {failures}")
    if failures:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
