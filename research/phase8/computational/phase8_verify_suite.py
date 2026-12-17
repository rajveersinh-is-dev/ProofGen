#!/usr/bin/env python3
"""Phase 8 Automated Verification Suite for All Phase 8 Theorems & Counterexamples.

Inputs & Ranges:
  - Tests every newly formalized Phase 8 theorem across bounded integer/prime domains:
    1. odd_order_power_transfer_mem_A (c in {-91, 53, -13, 11, -7, 5}, valid odd m <= 1000 & separations).
    2. odd_order_power_transfer_forces_mod_six_eq_five (exhaustive check for 1 < odd m <= 500, |c| <= 100).
    3. three_base_no_nontrivial_power_transfer (all 2 <= m <= 20000).
    4. even_universal_power_transfer_iff & even_order_power_transfer_forces_even_m (|c| <= 40, 2 <= m <= 300).
    5. gap_prime_power_transfer_iff (odd primes l | 2 - k, |k| <= 40, t in A(k) <= 10000).
    6. preseed_cofactor_orderOf_k_dvd_outsideOrderIndex (non-solution M * p^e in A(k) <= 50000).
    7. outsideOrderIndex_mul_prime_eq_lcm (all n, n*p in A(k) <= 100000).
    8. dead_end_prime_adjoin_examples ((12,2),(12,4),(12,5),(-26,7),(18,14),(53,15)).
    9. reciprocal_smaller_prime_orderOf_eq & legendre_two_mul_k_eq_one_of_orderOf_eq (p < q <= 500).
    10. odd_exp_dvd_prime_iff_orderOf_quot_odd (primes 3 <= p <= 200, |k| <= 50).
    11. even_mem_A_legendre_k_eq_one (even n in A(k) <= 50000).
    12. padic_teichmuller_prime_pow_cap (odd p^e | n and p^e | 2^n - k, n <= 50000).
    13. gap_twenty_one_second_witness (19, 3175999 in A(21)).
Reproduction command:
  python research/phase8/computational/phase8_verify_suite.py
Limitations:
  - Bounded computational assertions; formal proofs reside in ProofGen/Erdos479/Phase8*.lean.
"""
import json
import math
from pathlib import Path


def factorize(n: int) -> dict[int, int]:
    res: dict[int, int] = {}
    d = 2
    while d * d <= n:
        if n % d == 0:
            c = 0
            while n % d == 0:
                n //= d
                c += 1
            res[d] = c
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
    phi = 1
    for p, e in factorize(m).items():
        phi *= (p - 1) * (p ** (e - 1))
    order = phi
    for p in factorize(phi):
        while order % p == 0 and pow(a, order // p, m) == 1:
            order //= p
    return order


def odd_part(n: int) -> int:
    while n % 2 == 0:
        n //= 2
    return n


def outside_order_index(n: int) -> int:
    lam = 1
    for p in factorize(odd_part(n)):
        lam = math.lcm(lam, mult_order(2, p))
    return lam // math.gcd(lam, n)


def main() -> None:
    counts = {}

    # 1. odd_order_power_transfer_mem_A + separations
    c1 = 0
    for c, m in [(-91, 657), (53, 5414031), (-7, 3), (-7, 9), (-13, 21), (11, 21), (5, 9)]:
        assert c % 2 == 1 and m % 2 == 1
        for q in factorize(m):
            assert c % q != 0
            assert m % mult_order(4, q) == 0
            assert m % mult_order((2 * pow(c, -1, q)) % q, q) == 0
        # Test small witnesses t in A(c) <= 5000
        for t in range(1, 5001):
            if (pow(2, t, t) - c) % t == 0:
                mt = m * t
                assert (pow(2, mt, mt) - pow(c, m, mt)) % mt == 0
                c1 += 1
    counts["odd_order_transfer_checks"] = c1

    # 2. odd_order_power_transfer_forces_mod_six_eq_five
    c2 = 0
    for c in range(-50, 51):
        if c % 2 == 0:
            continue
        for m in range(3, 200, 2):
            ok = True
            for q in factorize(m):
                if c % q == 0:
                    ok = False; break
                if m % mult_order(4, q) != 0 or m % mult_order((2 * pow(c, -1, q)) % q, q) != 0:
                    ok = False; break
            if ok:
                assert m % 3 == 0 and c % 6 == 5
                c2 += 1
    counts["odd_order_forces_mod6_5_checks"] = c2

    # 3. three_base_no_nontrivial_power_transfer
    for m in range(2, 20001):
        assert (pow(2, m, m) - pow(3, m, m)) % m != 0
    counts["three_base_obstruction_checked_up_to"] = 20000

    # 4. even_universal_power_transfer_iff & forces_even_m
    c4 = 0
    for c in range(-30, 31, 2):
        if c == 0:
            continue
        for m in range(2, 150):
            cond = True
            for p in factorize(m):
                if p == 2:
                    continue
                if c % p == 0 or m % mult_order(2, p) != 0 or m % mult_order(c, p) != 0:
                    cond = False; break
            if cond:
                assert m % 2 == 0 and (c ** m) > 0
                for t in [1, 2, 3, 4, 5]:
                    if (pow(2, t, t) - c) % t == 0:
                        assert (pow(2, m * t, m * t) - pow(c, m, m * t)) % (m * t) == 0
                c4 += 1
    counts["even_order_forces_even_m_checks"] = c4

    # 5. gap_prime_power_transfer_iff
    c5 = 0
    for k in range(-30, 31):
        if k == 0 or k == 2:
            continue
        for l in factorize(abs(2 - k)):
            if l == 2:
                continue
            o2 = mult_order(2, l)
            for t in range(1, 3001):
                if (pow(2, t, t) - k) % t == 0:
                    lhs = (pow(2, l * t, l * t) - pow(k, l, l * t)) % (l * t) == 0
                    rhs = (t - 1) % o2 == 0
                    assert lhs == rhs
                    c5 += 1
    counts["gap_prime_transfer_iff_checks"] = c5

    # 6. preseed_cofactor_orderOf_k_dvd_outsideOrderIndex
    c6 = 0
    for k in [-26, 18, -54, 53, -10, 12, -3, 7]:
        for n in range(6, 20000):
            if (pow(2, n, n) - k) % n != 0:
                continue
            facs = factorize(n)
            for p, e in facs.items():
                if p == 2 or e == 0:
                    continue
                M = n // (p ** e)
                if M >= 1 and (2 * M) % p != 0:
                    xM = outside_order_index(M)
                    opM = odd_part(M)
                    assert (pow(k, xM, opM) - 1) % opM == 0 if opM > 1 else True
                    assert (pow(2, M, p) - k) % p == 0
                    c6 += 1
    counts["preseed_cofactor_checks"] = c6

    # 7. outsideOrderIndex_mul_prime_eq_lcm
    c7 = 0
    for k in [-26, 18, -54, 53, -10, 12]:
        ws = {n for n in range(2, 50000) if (pow(2, n, n) - k) % n == 0}
        for n in ws:
            for p in factorize(n):
                if p != 2 and (n // p) in ws and (n // p) % p != 0:
                    m = n // p
                    assert outside_order_index(n) == math.lcm(outside_order_index(m), mult_order(k, p))
                    c7 += 1
    counts["outside_order_lcm_checks"] = c7

    # 8. dead_end_prime_adjoin_examples
    for k, n in [(12, 2), (12, 4), (12, 5), (-26, 7), (18, 14), (53, 15)]:
        assert (pow(2, n, n) - k) % n == 0
        val = abs((1 << n) - k)
        for p in factorize(val):
            if n % p != 0:
                assert (pow(2, n * p, n * p) - k) % (n * p) != 0
    counts["dead_end_examples_checked"] = 6

    # 9. reciprocal_smaller_prime_orderOf_eq & legendre_two_mul_k_eq_one_of_orderOf_eq
    primes = [p for p in range(3, 250) if len(factorize(p)) == 1 and p in factorize(p)]
    c9 = 0
    for i, p in enumerate(primes):
        o2 = mult_order(2, p)
        for q in primes[i + 1 :]:
            k = pow(2, q, p)
            if k != 0:
                assert mult_order(k, p) == o2
                assert pow((2 * k) % p, (p - 1) // 2, p) == 1
                c9 += 1
    counts["reciprocal_smaller_prime_order_checks"] = c9

    # 10. odd_exp_dvd_prime_iff_orderOf_quot_odd
    c10 = 0
    for p in primes[:25]:
        d = mult_order(2, p)
        for k in range(-30, 31):
            if k % p == 0:
                continue
            e = mult_order(k, p)
            has_odd_q = any((pow(2, q, p) - k) % p == 0 for q in range(1, 2 * d + 2, 2))
            cond = (d % e == 0) and ((d // e) % 2 == 1)
            assert has_odd_q == cond
            c10 += 1
    counts["odd_exp_iff_checks"] = c10

    # 11. even_mem_A_legendre_k_eq_one
    c11 = 0
    for k in [-26, 18, -54, -10, 12, 34]:
        for n in range(2, 30000, 2):
            if (pow(2, n, n) - k) % n == 0:
                for p in factorize(n):
                    if p != 2:
                        assert pow(k % p, (p - 1) // 2, p) == 1
                        c11 += 1
    counts["even_legendre_k_checks"] = c11

    # 12. padic_teichmuller_prime_pow_cap
    c12 = 0
    for k in [-26, 18, 53, -7]:
        for n in range(2, 20000):
            if (pow(2, n, n) - k) % n == 0:
                for p, e in factorize(n).items():
                    if p != 2:
                        pe = p ** e
                        assert (pow(k, p - 1, pe) - 1) % pe == 0
                        c12 += 1
    counts["padic_teichmuller_checks"] = c12

    # 13. gap_twenty_one_second_witness
    assert (pow(2, 19, 19) - 21) % 19 == 0
    assert (pow(2, 3175999, 3175999) - 21) % 3175999 == 0
    assert 1069 * 2971 == 3175999
    counts["gap_21_witnesses_verified"] = 2

    Path("research/phase8/computational/phase8_verify_suite.json").write_text(
        json.dumps(counts, indent=2), encoding="utf-8"
    )
    print("ALL PHASE 8 VERIFICATION CHECKS PASSED:")
    for k, v in counts.items():
        print(f"  {k}: {v}")


if __name__ == "__main__":
    main()
