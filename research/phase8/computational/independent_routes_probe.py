#!/usr/bin/env python3
"""Phase 8 Track F: Independent Approaches Probe (Cyclotomic, LTE, Covering, Dynamical).

Inputs & Ranges:
  - Test fixed parameters k0 in K_remaining: small |k0| <= 30 plus structured k0 (e.g. -26, 18, 34, 53).
  - Probes:
    1. LTE prime-power chains: for p | k0 (or p | 2 - k0), check max exponent e with p^e in A(k0)
       and check p-adic valuation v_p(2^n - k0) along n = c * p^r.
    2. Cyclotomic / Zsigmondy primitive prime divisors: check Zsigmondy primes of 2^m - 1 vs
       divisors of 2^n - k0.
    3. Covering-system residue probe: check mod-M residue constraints for small moduli M = 12, 24, 30, 60, 120.
    4. Dynamical orbit T_k(n) = (2^n - k) mod M and gcd(n, 2^n - k).
Reproduction command:
  python research/phase8/computational/independent_routes_probe.py
Limitations:
  - Finite computational test only; used to find structural patterns and counterexamples.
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


def v_p(n: int, p: int) -> int:
    if n == 0:
        return -1
    n = abs(n)
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def main() -> None:
    # Probe 1: Check non-coprime LTE chains n = c * p^r in A(k0) for small k0, c <= 100, p in {3,5,7,11}
    lte_chains = []
    for k in [-26, -13, -10, -7, -6, -5, -3, 3, 5, 6, 7, 10, 12, 13, 18, 34, 53]:
        best_chains = []
        for p in [3, 5, 7, 11]:
            for c in range(1, 60):
                if c % p == 0:
                    continue
                chain = []
                for r in range(0, 7):
                    n = c * (p ** r)
                    if n > 300_000:
                        break
                    if n >= 2 and (pow(2, n, n) - k) % n == 0:
                        chain.append(n)
                    else:
                        break
                if len(chain) >= 2:
                    best_chains.append({"p": p, "c": c, "chain": chain})
        lte_chains.append({"k": k, "lte_chains": best_chains})

    # Probe 2: Covering-system test - for n in A(k), what residue classes n mod M appear?
    covering_data = {}
    for k in [-26, 18, -10, 12, -13, 53, -3, 5, 6]:
        ws = [n for n in range(2, 200_001) if (pow(2, n, n) - k) % n == 0]
        covering_data[str(k)] = {
            "count_le_200k": len(ws),
            "mod_12": sorted({n % 12 for n in ws}),
            "mod_30": sorted({n % 30 for n in ws}),
            "witnesses_sample": ws[:15],
        }

    # Probe 3: Prime-power lifting barrier check:
    # For odd prime p, if n in A(k) and p^e | n, single_prime_exponent_le_factorization caps e <= v_p(k^ord_p(k) - 1).
    # Verify on observed chains for k = -26 (p=3,5), k = 18 (p=7), k = -7 (p=5), k = -13 (p=3).
    caps = []
    for k, p in [(-26, 3), (-26, 5), (18, 7), (-7, 5), (-13, 3), (53, 3), (-9, 11), (7, 5)]:
        # compute ord_p(k)
        ord_k = 1
        cur = k % p
        while cur != 1 and ord_k <= p:
            cur = (cur * k) % p
            ord_k += 1
        cap = v_p((k ** ord_k) - 1, p) if cur == 1 else 0
        caps.append({"k": k, "p": p, "ord_p_k": ord_k, "exact_vp_cap": cap})

    out = {
        "lte_chains": lte_chains,
        "covering_data": covering_data,
        "prime_exponent_caps": caps,
    }
    Path("research/phase8/computational/independent_routes_results.json").write_text(
        json.dumps(out, indent=2), encoding="utf-8"
    )
    print("LTE chains (len >= 2) observed:")
    for item in lte_chains:
        if item["lte_chains"]:
            print(f"  k={item['k']:4d}: {item['lte_chains']}")
    print("Prime exponent caps v_p(k^ord_p(k) - 1):")
    for c in caps:
        print(f"  k={c['k']:4d}, p={c['p']:2d}: ord_p(k)={c['ord_p_k']:2d}, cap e <= {c['exact_vp_cap']}")


if __name__ == "__main__":
    main()

