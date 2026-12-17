#!/usr/bin/env python3
"""Deterministic verification tests for all Phase 7 mathematical claims.

Runs assertions on finite bounded domains; exits 0 iff all checks pass.
"""
import json
import math
from pathlib import Path


def factorize(n: int) -> dict[int, int]:
    f: dict[int, int] = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def odd_part(n: int) -> int:
    while n % 2 == 0:
        n //= 2
    return n


def ord_mod(a: int, m: int) -> int:
    if m <= 1:
        return 1
    fac = factorize(m)
    phi = 1
    for p, e in fac.items():
        phi *= (p - 1) * (p ** (e - 1))
    d = phi
    for p in factorize(phi):
        while d % p == 0 and pow(a, d // p, m) == 1:
            d //= p
    return d


def outside_order_index(n: int) -> int:
    op = odd_part(n)
    if op == 1:
        return 1
    lam = 1
    for p in factorize(op):
        lam = lam // math.gcd(lam, ord_mod(2, p)) * ord_mod(2, p)
    return lam // math.gcd(lam, n)


def in_A(k: int, n: int) -> bool:
    return n > 0 and (pow(2, n, n) - k) % n == 0


def main() -> None:
    counts = {}

    # 1. Verify legendre_two_mul_k_eq_one_of_odd_dvd_mem_A across odd k in [-49, 51], n <= 5000
    c_leg = 0
    for k in range(-49, 52, 2):
        for n in range(1, 5001):
            if in_A(k, n):
                assert n % 2 == 1
                for p in factorize(n):
                    if p != 2:
                        assert pow((2 * k) % p, (p - 1) // 2, p) == 1
                        c_leg += 1
    counts["legendre_odd_k_checks"] = c_leg

    # 2. Verify gap_coprime_six_mem_A for k % 6 in {1, 3}, |k| <= 100, n <= 5000
    c_gap6 = 0
    for k in range(-99, 102):
        if k % 6 in (1, 3):
            for n in range(1, 5001):
                if in_A(k, n):
                    assert math.gcd(n, 6) == 1
                    c_gap6 += 1
    counts["gap_coprime_six_checks"] = c_gap6

    # 3. Verify 3-witness gap progressions: m % 144 == 28 and m % 592 == 36
    c_144 = 0
    for j in range(10):
        m = 28 + 144 * j
        k = 2 - 5 ** m
        assert k % 6 == 1
        for n in (5, 85, 185):
            assert in_A(k, n)
        c_144 += 1
    counts["three_sols_mod_144_checked"] = c_144

    c_592 = 0
    for j in range(8):
        m = 36 + 592 * j
        k = 2 + 5 ** m
        assert k % 6 == 3
        for n in (5, 85, 745):
            assert in_A(k, n)
        c_592 += 1
    counts["three_sols_mod_592_checked"] = c_592

    # 4. Verify generalized quad-chain transfer (c % 6 == 5) & even order transfer
    c_quad = 0
    for c in [-19, -13, -7, -1, 5, 11, 17, 23, 29, 41]:
        t_sols = [t for t in range(1, 5001) if in_A(c, t)]
        for m in [3, 9, 21, 63, 147, 171, 903]:
            primes_ne3 = [q for q in factorize(m) if q != 3]
            if all(c % q != 0 and m % ((q - 1) // 2) == 0 and pow((2 * c) % q, (q - 1) // 2, q) == 1
                   for q in primes_ne3):
                for t in t_sols:
                    assert in_A(c ** m, m * t)
                    c_quad += 1
    counts["quad_chain_transfer_checks"] = c_quad

    c_even = 0
    for c in [2, 4, 6, 8, 10, 12, 16, 148]:
        t_sols = [t for t in range(1, 3001) if in_A(c, t)]
        for m in [2, 6, 12, 1314]:
            odd_p = [p for p in factorize(m) if p != 2]
            if all(c % p != 0 and m % ord_mod(2, p) == 0 and m % ord_mod(c, p) == 0 for p in odd_p):
                for t in t_sols:
                    assert in_A(c ** m, m * t)
                    c_even += 1
    counts["even_order_transfer_checks"] = c_even

    # 5. Verify negative transfer finiteness bound: t in A(c) and m*t in A(-c^m) -> t <= |c|
    c_neg = 0
    for c in range(-20, 21):
        if c == 0:
            continue
        for m in [1, 2, 3, 4, 5]:
            for t in range(1, 2001):
                if in_A(c, t) and in_A(-(c ** m), m * t):
                    assert t <= abs(c) and (t & (t - 1)) == 0
                    c_neg += 1
    counts["neg_transfer_bounded_checks"] = c_neg

    # 6. Verify odd_gt_one_exists_lt_aligned: 0 < Q % ord_Q(2) < Q for odd Q > 1
    c_lt = 0
    for Q in range(3, 5001, 2):
        d = ord_mod(2, Q)
        s = Q % d
        assert 0 < s < Q
        c_lt += 1
    counts["odd_gt_one_lt_aligned_checks"] = c_lt

    # 7. Verify mem_A_neg_two_of_odd_eq_one up to 50000
    odd_neg2 = [n for n in range(1, 50_001, 2) if in_A(-2, n)]
    assert odd_neg2 == [1]
    counts["odd_mem_A_neg_two_le_50k"] = len(odd_neg2)

    # 8. Verify ExcessChain length bound by X(n) for sample solutions
    c_exc = 0
    for k in range(-15, 25):
        if k == 1:
            continue
        for n in range(2, 2001):
            if in_A(k, n):
                X = outside_order_index(n)
                op = odd_part(n)
                primes = sorted(factorize(op).keys())
                n_fac = factorize(n)
                for q in primes:
                    for p in primes:
                        if factorize(ord_mod(2, p)).get(q, 0) > n_fac.get(q, 0):
                            assert q < p and (p - 1) % q == 0 and X % q == 0
                            c_exc += 1
    counts["excess_edge_checks"] = c_exc

    out_path = Path("erdos-479-research/research/phase7/computational/phase7_verify_suite.json")
    out_path.write_text(json.dumps(counts, indent=2), encoding="utf-8")
    print(json.dumps(counts, indent=2))


if __name__ == "__main__":
    main()
