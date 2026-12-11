#!/usr/bin/env python3
"""Phase 4 Cycle 2 exact verification probes:
1. Verify witnesses discovered in Cycle 1 (k=9, k=12, k=-5, k=14, k=6).
2. Test Cycle 1 Theorem 2.1 alignment index c_p = ord_p(2) / gcd(ord_p(2), Q-1) across multi-prime solutions.
3. Verify even-base 2^r-power transfer t in A(c) -> 2^r * t in A(c^(2^r)).
4. Probe longer chains for k=14 (from 61610) and k=-5 (from 1484413).
"""
import json
import math

OUT_PATH = "erdos-479-research/research/computations/phase4_results/cycle2_probes.json"

def factorize(n):
    res = {}
    d = 2
    while d * d <= n:
        if n % d == 0:
            c = 0
            while n % d == 0:
                n //= d
                c += 1
            res[d] = c
        d += 1
    if n > 1:
        res[n] = 1
    return res

def mult_order(a, m):
    if m == 1:
        return 1
    if math.gcd(a, m) != 1:
        return None
    a %= m
    fac = factorize(m)
    phi = m
    phi_fac = {}
    for p, e in fac.items():
        phi = (phi // p) * (p - 1)
        if e > 1:
            phi_fac[p] = phi_fac.get(p, 0) + (e - 1)
        for q, qe in factorize(p - 1).items():
            phi_fac[q] = phi_fac.get(q, 0) + qe
    d = phi
    for p in phi_fac:
        while d % p == 0 and pow(a, d // p, m) == 1:
            d //= p
    return d

def odd_part(n):
    while n % 2 == 0:
        n //= 2
    return n

def check_mem_A(k, n):
    return n >= 1 and (pow(2, n, n) - (k % n)) % n == 0

def main():
    out = {}

    # 1. Exact verification of Cycle 1 witnesses
    witnesses = [
        (-5, 7 * 19 * 11161),          # 1484413
        (-5, 7 * 53 * 1823),           # 676333
        (9, 7 * 17 * 4768425569),      # 567442642711
        (12, 5 * 23 * 35059),          # 4031785
        (12, 2 * 239 * 263),           # 125714
        (12, 4 * 23 * 1823),           # 167716
        (14, 2 * 5 * 61 * 101),        # 61610
        (14, 2 * 5 * 107 * 439),       # 469730
        (6, 2 * 211 * 15667),          # 6611474
        (10, 2 * 13 * 641),            # 16666
    ]
    w_results = []
    for k, n in witnesses:
        op = odd_part(n)
        fac = factorize(n)
        ok = check_mem_A(k, n)
        c_ps = {}
        for p in fac:
            if p != 2:
                dp = mult_order(2, p)
                cp = dp // math.gcd(dp, op - 1)
                c_ps[str(p)] = {
                    "ord_2": dp,
                    "ord_k": mult_order(k, p),
                    "c_p_S_empty": cp,
                }
        w_results.append({
            "k": k,
            "n": n,
            "in_A": ok,
            "fac": fac,
            "ord_odd_k": mult_order(k, op),
            "ord_odd_2": mult_order(2, op),
            "prime_details": c_ps,
        })
    out["witnesses"] = w_results

    # 2. Verify even-base 2^r-power transfer
    transfers = []
    for c, n in [(6, 2), (6, 10669), (-6, 2), (-6, 10), (-6, 1030), (10, 16666), (12, 4), (12, 5), (14, 61610)]:
        for r in [1, 2, 3]:
            lhs = check_mem_A(c, n)
            rhs = check_mem_A(c ** (2 ** r), (2 ** r) * n)
            transfers.append({"c": c, "n": n, "r": r, "n_in_Ac": lhs, "2r_n_in_Ac2r": rhs})
            assert lhs and rhs
    out["even_base_transfers_all_passed"] = len(transfers)

    # 3. Search small coprime Q extensions from (14, 61610) and (-5, 1484413)
    chain_probes = {}
    for k, n, qlim in [(14, 61610, 1000000), (-5, 1484413, 1000000), (14, 469730, 1000000)]:
        op = odd_part(n)
        d0 = mult_order(k, op)
        hits = []
        q = 1 + d0
        while q <= qlim:
            if math.gcd(n, q) == 1 and check_mem_A(k, n * q):
                hits.append((q, factorize(q)))
                if len(hits) >= 3:
                    break
            q += d0
        chain_probes[f"k={k},n={n}"] = {"d0": d0, "qlim": qlim, "hits": hits}
    out["chain_probes"] = chain_probes

    with open(OUT_PATH, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print("Wrote", OUT_PATH)

if __name__ == "__main__":
    main()
