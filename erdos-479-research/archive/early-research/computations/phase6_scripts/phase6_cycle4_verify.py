#!/usr/bin/env python3
"""Cycle 4-5 computational verification of all candidate Phase 6 theorems."""
import json
import math
from pathlib import Path
from phase6_probes import factorize, mult_order, is_prime, find_A_solutions

OUT_DIR = Path(__file__).resolve().parent.parent / "phase6_results"


def vp(n: int, p: int) -> int:
    if n == 0:
        return 0
    n = abs(n)
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def verify_neg_power_transfer() -> dict:
    checked = 0
    mismatches = 0
    examples = []
    for c in range(-12, 13):
        if c == 0:
            continue
        t_list = find_A_solutions(c, 80)
        for t in t_list:
            for m in range(1, 25):
                checked += 1
                lhs = ((pow(2, m * t, m * t) - (-(c ** m))) % (m * t)) == 0
                is_pow2 = (t & (t - 1)) == 0
                cond_even = (m % 2 != 0) or (c % 2 == 0)
                cond_odd = True
                fac_m = factorize(m)
                for p in fac_m:
                    if p == 2:
                        continue
                    if c % p == 0:
                        cond_odd = False
                        break
                    val = (pow(2, t, p) * pow(c % p, p - 2, p)) % p
                    ord_val = mult_order(val, p)
                    if ord_val // math.gcd(ord_val, m) != 2:
                        cond_odd = False
                        break
                rhs = is_pow2 and cond_even and cond_odd
                if lhs != rhs:
                    mismatches += 1
                elif lhs and t >= 1 and m > 1 and len(examples) < 12:
                    examples.append({"c": c, "t": t, "m": m, "mt": m * t, "target": -(c ** m)})
    return {"checked": checked, "mismatches": mismatches, "examples": examples}


def verify_mod6_5_three_pow_transfer() -> dict:
    checked = 0
    failures = 0
    for c in range(-50, 51):
        if c % 6 != 5:
            continue
        for t in find_A_solutions(c, 500):
            for r in range(1, 4):
                m = 3 ** r
                checked += 1
                n = m * t
                target = pow(c, m)
                if (pow(2, n, n) - (target % n)) % n != 0:
                    failures += 1
    return {"checked": checked, "failures": failures}


def verify_padic_val_law() -> dict:
    checked = 0
    failures = 0
    eq_failures = 0
    for k in range(-25, 26):
        if k in (-1, 0, 1):
            continue
        for n in find_A_solutions(k, 10000):
            if n <= 1:
                continue
            for p, vn in factorize(n).items():
                if p == 2:
                    continue
                checked += 1
                h = mult_order(2, p)
                e = mult_order(k % p, p)
                alpha = vp(2 ** h - 1, p)
                beta = vp(k ** e - 1, p)
                mn = min(alpha + vn, beta)
                if (pow(2, n, p ** mn) - (k % (p ** mn))) % (p ** mn) != 0:
                    failures += 1
                if (2 ** n != k) and (alpha + vn != beta):
                    v_diff = vp(2 ** n - k, p)
                    if v_diff != mn:
                        eq_failures += 1
    return {"checked": checked, "failures": failures, "strict_eq_failures": eq_failures}


def verify_density3_and_omega2() -> dict:
    checked = 0
    failures = 0
    for k in range(-300, 301):
        if k in (1, 2):
            continue
        fac = factorize(abs(2 - k))
        omega = len(fac)
        if omega >= 3 or (omega == 2 and (k % 2 == 0 or k % 6 == 5)):
            checked += 1
            # Check existence of >= 3 solutions > 1
            sols = set(p for p in fac)
            if k % 2 == 0:
                if abs(4 - k) > 0:
                    for r in factorize(abs(4 - k)):
                        if r != 2:
                            sols.add(2 * r)
                if (4 - k) % 4 == 0:
                    sols.add(4)
            elif k % 6 == 5:
                if abs(8 - k) > 0:
                    for r in factorize(abs(8 - k)):
                        if r != 3:
                            sols.add(3 * r)
                if (8 - k) % 9 == 0:
                    sols.add(9)
            valid = [n for n in sols if n > 1 and (pow(2, n, n) - (k % n)) % n == 0]
            if len(valid) < 3:
                failures += 1
    return {"checked": checked, "failures": failures}


def verify_gap_families_and_487() -> dict:
    checks = {}
    # 85 in A(2 - 5^m) for m % 16 == 12
    f1 = [m for m in range(1, 200) if m % 16 == 12]
    checks["85_in_2_sub_5pow"] = all((pow(2, 85, 85) - (2 - pow(5, m, 85))) % 85 == 0 for m in f1)
    # 365 in A(2 + 5^m) for m % 72 == 15
    f2 = [m for m in range(1, 250) if m % 72 == 15]
    checks["365_in_2_add_5pow"] = all((pow(2, 365, 365) - (2 + pow(5, m, 365))) % 365 == 0 for m in f2)
    # 133 in A(2 - 7^m) for m % 3 == 1
    f3 = [m for m in range(1, 100) if m % 3 == 1]
    checks["133_in_2_sub_7pow"] = all((pow(2, 133, 133) - (2 - pow(7, m, 133))) % 133 == 0 for m in f3)
    # 487 in W_10^* and no solution mod 487
    ord487_2 = mult_order(2, 487)
    ord487_10 = mult_order(10, 487)
    w487 = (pow(10, ord487_10, 487 * 487) == 1)
    reach487 = any(pow(2, r, 487) == 10 for r in range(ord487_2))
    checks["487_ord2"] = ord487_2
    checks["487_ord10"] = ord487_10
    checks["487_in_W10_star"] = w487
    checks["487_10_in_pow2_subgroup"] = reach487
    return checks


def main() -> None:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    report = {
        "neg_power_transfer": verify_neg_power_transfer(),
        "mod6_5_three_pow_transfer": verify_mod6_5_three_pow_transfer(),
        "padic_val_law": verify_padic_val_law(),
        "density3_and_omega2": verify_density3_and_omega2(),
        "gap_families_and_487": verify_gap_families_and_487(),
    }
    (OUT_DIR / "cycle4_verify.json").write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
