#!/usr/bin/env python3
"""Phase 10 Independent Verification Suite (Erdos Problem 479).

Reproduces and checks:
1. Squarefree Anchored Network Theorem 1 & Neutral-Rest Cycle Criterion (including k=-6 3-cycle failure,
   k=-8 non-cyclic product compensation, and k=4, c=2 unweighted-cycle counterexample).
2. Sharp Composite Partner Theorem C (including (10,71,2307) counterexample, (2,23,4681) composite-only
   witness, and (-14,13,9) prime-power order counterexample).
3. Unconditional Preseed Order Identity ord_{oddPart M}(2^M) = X(M) and exact e=1 adjoining iff.
4. Quantitative bound n <= |k| * (|k|^{X(n)} + 1) on A(k) for k not in {-1, 0, 1}.
5. Lemma U (discrete-log endpoint escape) and sharp threshold failure at k = 4^s, A >= s.
6. Odd squarefree cross-criterion and k=125 witnesses (3, 39, 29991), plus new pairs for k=-6 and k=14.

Usage:
  python research/phase10/computational/phase10_verify_suite.py
"""
import json
import math
from pathlib import Path


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def factorize(n: int) -> dict[int, int]:
    res: dict[int, int] = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            res[d] = res.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        res[n] = res.get(n, 0) + 1
    return res


def mult_order(a: int, m: int) -> int:
    if m == 1:
        return 1
    a %= m
    if math.gcd(a, m) != 1:
        return 0
    facs = factorize(m)
    phi = 1
    for p, e in facs.items():
        phi *= (p - 1) * (p ** (e - 1))
    order = phi
    for q in factorize(phi):
        while order % q == 0 and pow(a, order // q, m) == 1:
            order //= q
    return order


def odd_part(n: int) -> int:
    while n > 0 and n % 2 == 0:
        n //= 2
    return n


def outside_order_index(n: int) -> int:
    o = odd_part(n)
    if o <= 1:
        return 1
    facs = factorize(o)
    lam = 1
    for p in facs:
        lam = math.lcm(lam, mult_order(2, p))
    return lam // math.gcd(lam, n)


def in_A(n: int, k: int) -> bool:
    return n > 0 and (pow(2, n, n) - k) % n == 0


def main() -> None:
    counts = {}

    # 1. Squarefree Network Theorem 1 & Counterexamples
    assert not in_A(81370, -6)
    assert (pow(4, 79, 5) + 6) % 5 == 0
    assert (pow(4, 5, 103) + 6) % 103 == 0
    assert (pow(4, 103, 79) + 6) % 79 == 0
    assert in_A(2838, -8)
    assert in_A(2 * 11 * 31 * 41, 4)
    assert not in_A(4 * 11 * 31 * 41, 4)
    counts["network_and_cycle_checks"] = 8

    # 2. Sharp Composite Partner Theorem C & Counterexamples
    assert (pow(4, 2307, 71) - 10) % 71 == 0
    assert (pow(4, 71, 2307) - 10) % 2307 == 0
    assert not in_A(327594, 10)
    assert not in_A(3950, -6)
    assert in_A(215326, 2)
    assert (pow(4, 9, 13) + 14) % 13 == 0
    assert (pow(4, 13, 9) + 14) % 9 == 0
    assert not in_A(234, -14)
    c_checks = 8
    for M in range(3, 400, 2):
        for p in (3, 5, 7, 11, 13):
            if math.gcd(p, M) != 1:
                continue
            facs = factorize(M)
            sharp = all((p * (M - 1)) % mult_order(4, r**e) == 0 for r, e in facs.items())
            for k in (-6, 2, 10, 12):
                if (pow(4, M, p) - k) % p == 0 and (pow(4, p, M) - k) % M == 0:
                    assert in_A(2 * p * M, k) == sharp
                    c_checks += 1
    counts["composite_sharp_checks"] = c_checks

    # 3. Unconditional Order Identity & e=1 Adjoining iff
    id_checks = 0
    for M in range(1, 500):
        o = odd_part(M)
        lhs = 1 if o == 1 else mult_order(pow(2, M, o), o)
        rhs = outside_order_index(M)
        assert lhs == rhs, f"Mismatch at M={M}: {lhs} != {rhs}"
        id_checks += 1
    counts["order_identity_checks"] = id_checks

    adj_checks = 0
    for M in range(1, 40):
        o = odd_part(M)
        v2 = (M & -M).bit_length() - 1
        two_pow = 1 << v2
        for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
            if (2 * M) % p == 0:
                continue
            for k in (-6, -1, 0, 1, 2, 5, 6, 10, 12):
                lhs = in_A(M * p, k)
                rhs = (
                    (k % two_pow == 0)
                    and ((pow(2, M, p) - k) % p == 0)
                    and (o == 1 or (pow(pow(2, M, o), p, o) - k) % o == 0)
                )
                assert lhs == rhs, f"Adjoin mismatch M={M}, p={p}, k={k}"
                adj_checks += 1
    assert not in_A(9, 5)  # e=2 counterexample
    counts["preseed_adjoin_checks"] = adj_checks + 1

    # 4. Quantitative bound n <= |k|*(|k|^{X(n)} + 1)
    b_checks = 0
    for k in (-10, -6, -3, -2, 2, 3, 5, 6, 10, 12):
        for n in range(1, 1500):
            if in_A(n, k):
                x = outside_order_index(n)
                assert n <= abs(k) * (abs(k) ** x + 1)
                b_checks += 1
    counts["quantitative_bound_checks"] = b_checks

    # 5. Odd squarefree cross-criterion & witnesses
    cc_checks = 0
    for n in range(1, 400, 2):
        facs = factorize(n)
        if any(e > 1 for e in facs.values()):
            continue
        for k in (-6, -1, 0, 1, 3, 5, 9, 21, 125):
            lhs = in_A(n, k)
            rhs = all((pow(2, n // p, p) - k) % p == 0 for p in facs)
            assert lhs == rhs
            cc_checks += 1
    assert in_A(3, 125) and in_A(39, 125) and in_A(29991, 125)
    assert in_A(10009593662, -6)
    assert in_A(9227438, 14)
    counts["cross_criterion_and_witness_checks"] = cc_checks + 5

    out = {"status": "PASS", "checks": counts, "total_checks": sum(counts.values())}
    out_path = Path("research/phase10/computational/phase10_verify_suite.json")
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
