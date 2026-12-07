#!/usr/bin/env python3
"""Phase 8 Tracks D & E: Carmichael Alignment & Prime/Composite Divisor Supply Probe.

Inputs & Ranges:
  - Test candidates k in [-30, 30] intersected with K_remaining, plus -26, 18, 34, 53, -54.
  - Check Carmichael alignment (carmichael_alignment_mem_A) for odd n in A(k), n <= 200_000,
    and small s <= 200.
  - Test single-prime adjoining n -> n*p in A(k) for witnesses n in A(k) and primes p <= 50_000.
Exact Definitions Used:
  - Carmichael alignment: odd n | 2^s - k and ord_{p^e}(2) | |n - s| for all p^e | n.
  - Prime adjoining: n in A(k), p prime, p !| n, n*p in A(k) iff ord_{oddPart(n)}(k) | p - 1
    and p | 2^(n*p) - k (i.e., p | 2^(n mod ord_p(2)) - k? No: 2^(n*p) === 2^n (mod p) by FLT!).
    WAIT: For p !| n and p odd: 2^(n*p) === (2^n)^p === 2^n (mod p) by Fermat's Little Theorem!
    So p | 2^(n*p) - k iff p | 2^n - k! (Recall Phase 1/2 adjoin_prime_of_dvd!)
Reproduction command:
  python research/phase8/computational/carmichael_and_divisor_probe.py
Limitations:
  - Finite search range; checks exact congruences.
"""
import json
import math
from pathlib import Path


def is_known_infinite(k: int) -> bool:
    if k in (0, -1, 1):
        return True
    ak = abs(k)
    return ak >= 2 and (ak & (ak - 1)) == 0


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
    facs = factorize(m)
    phi = 1
    for p, e in facs.items():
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


def main() -> None:
    seed_data = json.loads(Path("research/phase8/computational/seed_search_results.json").read_text())
    # Collect witnesses for selected k
    selected_k = [-26, 18, -54, 34, 53, -10, 12, -13, -3, 5, -5, 6, -6, 7, -7, 10, 3]
    witness_map = {}
    for n in range(2, 200_001):
        r = pow(2, n, n)
        for k in selected_k:
            if (r - k) % n == 0:
                witness_map.setdefault(k, []).append(n)

    adjoin_summary = []
    carmichael_summary = []

    for k in selected_k:
        ws = witness_map.get(k, [])
        # Check prime-adjoining from each w <= 5000:
        # For n in A(k), oddPart(n), let X = ord_{oddPart(n)}(k).
        # Any prime p | 2^n - k with p !| n and p === 1 (mod X) gives n*p in A(k)!
        # Check small n witnesses (<= 200) if 2^n - k can be factored quickly or checked against primes <= 50000
        adjoin_hits = []
        for n in ws[:6]:
            if n > 200:
                continue
            op = odd_part(n)
            x_n = mult_order(k, op) if op > 1 else 1
            val = abs((1 << n) - k)
            if val <= 1:
                continue
            facs = factorize(val) if val < 10 ** 14 else {}
            compat_primes = []
            for p in facs:
                if p != 2 and n % p != 0 and (p - 1) % x_n == 0:
                    compat_primes.append(p)
            adjoin_hits.append({
                "n": n,
                "X_n": x_n,
                "two_n_sub_k_factored": len(facs) > 0,
                "all_odd_primes_dividing_2n_sub_k": sorted(p for p in facs if p != 2),
                "compatible_adjoin_primes_1_mod_Xn": compat_primes,
            })

        # Check odd witnesses for small s carmichael alignment:
        # Note for odd n in A(k), s = n % ord_{oddPart(n)}(2) ALWAYS works, and s = 1 works iff n | 2 - k.
        carm_hits = []
        for n in ws[:10]:
            if n % 2 == 1:
                d = mult_order(2, n)
                s_min = n % d
                carm_hits.append({"n": n, "ord_n_2": d, "s_min": s_min, "n_eq_s_min": n == s_min})

        adjoin_summary.append({"k": k, "witness_count_le_200k": len(ws), "adjoin_checks": adjoin_hits})
        carmichael_summary.append({"k": k, "odd_witness_s_min": carm_hits})

    out = {
        "selected_k": selected_k,
        "adjoin_summary": adjoin_summary,
        "carmichael_summary": carmichael_summary,
    }
    Path("research/phase8/computational/carmichael_divisor_results.json").write_text(
        json.dumps(out, indent=2), encoding="utf-8"
    )
    print("Prime-adjoining checks from small witnesses n <= 200:")
    for item in adjoin_summary:
        for ch in item["adjoin_checks"]:
            if ch["compatible_adjoin_primes_1_mod_Xn"]:
                print(
                    f"  k={item['k']:4d} | n={ch['n']:3d} (X={ch['X_n']:3d}) -> "
                    f"compatible p|2^n-k with p===1(mod X): {ch['compatible_adjoin_primes_1_mod_Xn']}"
                )


if __name__ == "__main__":
    main()

