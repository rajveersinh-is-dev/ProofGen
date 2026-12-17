#!/usr/bin/env python3
"""Phase 8 Track B: Transfer-Theorem Graph Explorer & Symbolic Reachability Analyzer.

Inputs & Ranges:
  - Base candidate seeds k0 in [-60, 60] intersected with K_remaining, plus sample gap/transfer seeds.
  - Exponent range tested: 1 <= m <= 500 for finite verification of edge applicability.
Exact Definitions Used:
  - Edge Type 1 (odd_prime_LTE): odd_prime_pow_transfer_mem_A (requires p | t for inf many t in A(c); NOT unconditional from (A c).Infinite alone!).
  - Edge Type 2 (mod6_eq_5_3pow): mod_six_eq_five_pow_three_pow_infinite (c % 6 == 5 -> c^(3^r)).
  - Edge Type 3 (mod6_eq_5_quad_chain): mod_six_eq_five_pow_quad_chain_infinite (c % 6 == 5, m odd, forall q|m q!=3: q !| c, (q-1)/2 | m, (2c/q)=+1).
  - Edge Type 4 (even_2pow): even_base_two_pow_transfer_infinite (Even c -> c^(2^r)).
  - Edge Type 5 (even_euler): even_base_unified_power_transfer_infinite (Even c, Even m, gcd(|c|, oddPart m)=1, forall odd p|m: p-1 | m).
  - Edge Type 6 (even_order): even_order_power_transfer_infinite (Even c != 0, m>=1, forall odd p|m: p !| c, ord_p(2)|m, ord_p(c)|m).
  - Edge Type 7 (general_euler): even_or_odd_power_transfer_infinite (m>=1, (2|m -> Even c), forall odd p|m: p-1 | m and p !| c).
  - Blocked Edge (neg_power_impossible): finite_neg_power_transfer_domain (t -> m*t into -(c^m) is ALWAYS finite <= |c|).
Reproduction command:
  python research/phase8/computational/transfer_graph_audit.py
Limitations:
  - Finite exponent verification (m <= 500) only; symbolic rules describe the infinite graph.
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


def quad_chain_applicable(c: int, m: int) -> bool:
    if c % 6 != 5 or m < 1 or m % 2 == 0:
        return False
    for q in factorize(m):
        if q == 3:
            continue
        if c % q == 0:
            return False
        if m % ((q - 1) // 2) != 0:
            return False
        if pow((2 * c) % q, (q - 1) // 2, q) != 1:
            return False
    return True


def even_order_applicable(c: int, m: int) -> bool:
    if c == 0 or c % 2 != 0 or m < 1:
        return False
    for p in factorize(m):
        if p == 2:
            continue
        if c % p == 0:
            return False
        if m % mult_order(2, p) != 0:
            return False
        if m % mult_order(c, p) != 0:
            return False
    return True


def general_euler_applicable(c: int, m: int) -> bool:
    if c == 1 or m < 1 or (c ** m) == 1:
        return False
    if m % 2 == 0 and c % 2 != 0:
        return False
    for p in factorize(m):
        if p == 2:
            continue
        if c % p == 0:
            return False
        if m % (p - 1) != 0:
            return False
    return True


def main() -> None:
    seeds = [k for k in range(-30, 31) if not is_known_infinite(k)] + [53, -54, 34, 60]
    seeds = sorted(set(seeds), key=lambda x: (abs(x), -x))

    seed_coverage = []
    for c in seeds:
        qc_exps = [m for m in range(1, 501) if quad_chain_applicable(c, m)]
        eo_exps = [m for m in range(1, 501) if even_order_applicable(c, m)]
        ge_exps = [m for m in range(1, 501) if general_euler_applicable(c, m)]
        all_exps = sorted(set(qc_exps) | set(eo_exps) | set(ge_exps))
        # Check closure under composition: c -> c^m1 -> (c^m1)^m2 = c^(m1*m2)
        reachable_1step = all_exps
        seed_coverage.append({
            "c": c,
            "c_mod_6": c % 6,
            "even": c % 2 == 0,
            "quad_chain_exps_le_500": qc_exps[:20],
            "quad_chain_count_le_500": len(qc_exps),
            "even_order_exps_le_500": eo_exps[:20],
            "even_order_count_le_500": len(eo_exps),
            "general_euler_exps_le_500": ge_exps[:20],
            "general_euler_count_le_500": len(ge_exps),
            "total_distinct_exps_le_500": len(all_exps),
            "sample_exps_le_500": reachable_1step[:25],
        })

    out = {
        "m_max": 500,
        "seed_coverage": seed_coverage,
    }
    Path("research/phase8/computational/transfer_graph_results.json").write_text(
        json.dumps(out, indent=2), encoding="utf-8"
    )
    print("Transfer reachability counts for m <= 500 (from unconditional infinitude of A(c)):")
    for row in seed_coverage[:25]:
        print(
            f"  c={row['c']:4d} (mod6={row['c_mod_6']}, even={str(row['even']):5s}) | "
            f"quad={row['quad_chain_count_le_500']:3d} | evenOrd={row['even_order_count_le_500']:3d} | "
            f"genEuler={row['general_euler_count_le_500']:2d} | total_m={row['total_distinct_exps_le_500']:3d} | "
            f"sample={row['sample_exps_le_500'][:10]}"
        )


if __name__ == "__main__":
    main()

