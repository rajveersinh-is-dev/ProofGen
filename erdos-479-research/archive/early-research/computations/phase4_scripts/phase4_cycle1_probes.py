#!/usr/bin/env python3
"""Phase 4 Cycle 1 exact arithmetic probes for H_adjoin, dead-ends, and multi-prime structure."""
import json
import math
from collections import defaultdict

OUT_PATH = "erdos-479-research/research/computations/phase4_results/cycle1_probes.json"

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
    # Compute phi(m) via factorization
    fac = factorize(m)
    phi = m
    for p in fac:
        phi = (phi // p) * (p - 1)
    phi_fac = {}
    for p, e in fac.items():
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

def check_A(k, limit=500000):
    sols = []
    for n in range(2, limit + 1):
        if (pow(2, n, n) - (k % n)) % n == 0:
            sols.append(n)
    return sols

def analyze_adjoin_from_seed(k, n, q_limit=200000):
    """Find smallest coprime Q > 1 with n*Q in A(k)."""
    op = odd_part(n)
    ord_k = mult_order(k, op) if op > 1 else 1
    # Need Q == 1 (mod ord_k) and gcd(n, Q) == 1
    # Check Q = 1 + t * ord_k
    hits = []
    q = 1 + ord_k if ord_k > 1 else 2
    step = ord_k if ord_k > 1 else 1
    while q <= q_limit:
        if math.gcd(n, q) == 1:
            # Need q | 2^(n*q) - k
            if (pow(2, n * q, q) - (k % q)) % q == 0:
                # Since ord_k | q - 1, k^q == k (mod n) holds iff 2-part works (guaranteed for n in A(k))
                if (pow(2, n * q, n * q) - (k % (n * q))) % (n * q) == 0:
                    hits.append((q, factorize(q)))
                    if len(hits) >= 5:
                        break
        q += step
    return {"k": k, "n": n, "oddPart": op, "ord_odd_k": ord_k, "hits_up_to": q_limit, "hits": hits}

def check_non_coprime_extension(k, n, max_p=5000):
    """Check if n*p in A(k) for p | n (Wieferich-like)."""
    fac = factorize(n)
    hits = []
    for p, e in fac.items():
        if p == 2:
            if k % (2 ** (e + 1)) == 0:
                if (pow(2, 2 * n, 2 * n) - (k % (2 * n))) % (2 * n) == 0:
                    hits.append((2, e + 1))
        else:
            # Need p^(e+1) | k^(p-1) - 1
            if (pow(k, p - 1, p ** (e + 1)) - 1) % (p ** (e + 1)) == 0:
                if (pow(2, n * p, n * p) - (k % (n * p))) % (n * p) == 0:
                    hits.append((p, e + 1))
    return hits

def main():
    report = {}
    # 1. Scan A(k) up to 300,000 for representative K_remaining
    ks = [3, -3, 5, -5, 6, -6, 7, -7, 9, -9, 10, -10, 11, 12, -12, 13, 14, 15, -15]
    scans = {}
    for k in ks:
        sols = check_A(k, 300000)
        details = []
        for n in sols[:8]:
            fac = factorize(n)
            op = odd_part(n)
            details.append({
                "n": n,
                "fac": fac,
                "omegaO": len([p for p in fac if p != 2]),
                "ord_odd_k": mult_order(k, op) if op > 1 else 1,
                "ord_odd_2": mult_order(2, op) if op > 1 else 1,
                "non_coprime_ext": check_non_coprime_extension(k, n),
            })
        scans[str(k)] = {"count_le_300k": len(sols), "first_sols": sols[:15], "details": details}
    report["scans"] = scans

    # 2. Check H_adjoin on concrete seeds up to Q = 500,000
    seed_tests = [
        (5, 3), (-3, 5), (6, 2), (-6, 2), (7, 5), (9, 7), (10, 2), (12, 4), (12, 5),
        (-5, 7), (-5, 133), (14, 2), (14, 6), (15, 13)
    ]
    adjoin_results = []
    for k, n in seed_tests:
        if (pow(2, n, n) - (k % n)) % n == 0:
            adjoin_results.append(analyze_adjoin_from_seed(k, n, q_limit=500000))
    # Also check n = 946 in A(-2)
    adjoin_results.append(analyze_adjoin_from_seed(-2, 946, q_limit=500000))
    report["adjoin_seed_tests"] = adjoin_results

    # 3. Check chains starting from smallest n > 1 in A(k)
    chains = {}
    for k in [3, -3, 5, -5, 6, -6, 7, 9, 10, 12]:
        sols = scans[str(k)]["first_sols"]
        if sols:
            n0 = sols[0]
            res1 = analyze_adjoin_from_seed(k, n0, q_limit=500000)
            chain = [n0]
            if res1["hits"]:
                q1 = res1["hits"][0][0]
                n1 = n0 * q1
                chain.append(n1)
                res2 = analyze_adjoin_from_seed(k, n1, q_limit=500000)
                if res2["hits"]:
                    q2 = res2["hits"][0][0]
                    n2 = n1 * q2
                    chain.append(n2)
            chains[str(k)] = chain
    report["chains"] = chains

    with open(OUT_PATH, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
    print("Wrote", OUT_PATH)

if __name__ == "__main__":
    main()
