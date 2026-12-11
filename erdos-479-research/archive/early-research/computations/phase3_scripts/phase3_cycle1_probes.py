#!/usr/bin/env python3
"""Targeted Phase 3 Cycle 1 exact arithmetic probes."""
import json
import math
import os
from collections import defaultdict

OUT_PATH = "erdos-479-research/research/computations/phase3_results/cycle1_probes.json"
os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)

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
        d += 1 if d == 2 else 2
    if n > 1:
        res[n] = 1
    return res

def mult_order(a, m):
    if math.gcd(a, m) != 1:
        return None
    phi = m
    for p in factorize(m):
        phi = phi // p * (p - 1)
    d = phi
    for p in factorize(phi):
        while d % p == 0 and pow(a, d // p, m) == 1:
            d //= p
    return d

def is_prime(n):
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True

# 1. Verify A_{=2}(2^{2^s}) Aurifeuillean family for s=1,2,3 and small prime l>=7
aurif_checks = []
for l in [7, 11, 13]:
    k_exp = (l + 1) // 2
    L = (1 << l) - (1 << k_exp) + 1
    R = (1 << l) + (1 << k_exp) + 1
    fL = factorize(L)
    fR = factorize(R)
    p = next(pr for pr in fL if pr != 5)
    q = next(pr for pr in fR if pr != 5)
    for s in [0, 1, 2, 3]:
        k = 1 << (1 << s)
        n = (1 << s) * p * q
        ok = (pow(2, n, n) == k % n)
        aurif_checks.append({
            "l": l, "s": s, "k": k, "p": p, "q": q,
            "ord_p": mult_order(2, p), "ord_q": mult_order(2, q),
            "n_in_A_k": ok
        })

# 2. Dissect bypass witnesses and search for 2-prime bypasses Q = p1 * p2 from small seeds
def analyze_seed_bypasses(k, n_seed, p_limit=5000):
    primes = [p for p in range(3, p_limit + 1, 2) if is_prime(p) and n_seed % p != 0]
    # Check single-prime extensions first
    single_primes = [p for p in primes if pow(2, n_seed * p, n_seed * p) == k % (n_seed * p)]
    # Look for p1 with k^{p1} mod n_seed != ... wait: we need p1 | 2^{n*p2} - k and p2 | 2^{n*p1} - k
    # Compute candidates: for each p1 <= 500, factor 2^{n_seed * p1} - k? Too big when n_seed*p1 large!
    # Instead, if p1 | 2^{n*p2} - k, then 2^{n*p2} == k (mod p1), which gives a residue class for p2 mod ord_{p1}(2)!
    #Wait: for small n_seed, check p1 in primes[:60], compute d1 = ord_{p1}(2), find r1 s.t. 2^{n_seed * r1} == k (mod p1).
    # Or directly check pairs (p1, p2) with p1 < p2 <= 800 where p1 | 2^{n_seed*p2} - k and p2 | 2^{n_seed*p1} - k and k^{p1*p2} == k (mod n_seed).
    small_primes = [p for p in primes if p <= 800]
    # Precompute for each p in small_primes the set of residues r mod ord_p(2) with 2^{n_seed*r} == k (mod p)
    res_info = {}
    for p in small_primes:
        if p == 2:
            continue
        d = mult_order(2, p)
        valid_r = set()
        val = 1
        step = pow(2, n_seed, p)
        kp = k % p
        for r in range(d):
            if val == kp:
                valid_r.add(r)
            val = (val * step) % p
        if valid_r:
            res_info[p] = (d, valid_r)
    bypasses = []
    p_list = sorted(res_info.keys())
    for i, p1 in enumerate(p_list):
        d1, r1s = res_info[p1]
        for p2 in p_list[i+1:]:
            d2, r2s = res_info[p2]
            if (p2 % d1) in r1s and (p1 % d2) in r2s:
                Q = p1 * p2
                if pow(k, Q, n_seed) == k % n_seed:
                    bypasses.append({
                        "p1": p1, "p2": p2, "d1": d1, "d2": d2,
                        "k_p1_mod_n": pow(k, p1, n_seed) == k % n_seed,
                        "k_p2_mod_n": pow(k, p2, n_seed) == k % n_seed,
                        "p1_single": p1 in single_primes,
                        "p2_single": p2 in single_primes,
                    })
                    if len(bypasses) >= 10:
                        return single_primes[:10], bypasses
    return single_primes[:10], bypasses

seed_cases = [
    (3, 1), (5, 3), (6, 2), (7, 5), (9, 7), (10, 2), (12, 4), (-3, 5), (-4, 4), (-6, 2)
]
bypass_results = {}
for k, n_seed in seed_cases:
    sp, bp = analyze_seed_bypasses(k, n_seed)
    bypass_results[f"k={k},n={n_seed}"] = {
        "single_primes_le_5000": sp,
        "two_prime_bypasses_le_800": bp,
    }

# 3. Check 2nd-step extensions from 16666 in A(10), 167716 in A(12), 19147 in A(5), 10669 in A(6)
# Note: for n = 16666, 2^{16666 * p2} - 10 mod p1 works cleanly via modular exponentiation!
second_step = {}
for k, n_seed in [(10, 16666), (12, 167716), (5, 19147), (6, 10669), (9, 2228071)]:
    sp, bp = analyze_seed_bypasses(k, n_seed, p_limit=2000)
    second_step[f"k={k},n={n_seed}"] = {
        "single_primes_le_2000": sp,
        "two_prime_bypasses_le_800": bp,
    }

# 4. Scan small k in {-3, -4, 3, 5, 6, 9, 10, 12} up to N=500000 for solutions with omega_o <= 2 or prime power e >= 2
# Reuse fast pow(2, n, n) scan up to 200,000 for omega_o distribution
omega_dist = {}
for k in [-4, -3, 3, 5, 6, 9, 10, 12]:
    sols = []
    for n in range(2, 300001):
        if pow(2, n, n) == k % n:
            fac = factorize(n)
            odd_fac = {p: e for p, e in fac.items() if p != 2}
            sols.append({
                "n": n, "fac": fac,
                "omega_o": len(odd_fac),
                "has_odd_pow_ge_2": any(e >= 2 for e in odd_fac.values()),
                "ords": {p: mult_order(2, p) for p in odd_fac}
            })
    omega_dist[str(k)] = sols

out = {
    "aurifeuillean_2_pow_2_pow_s": aurif_checks,
    "seed_bypasses": bypass_results,
    "second_step_bypasses": second_step,
    "solutions_le_300k": omega_dist,
}
with open(OUT_PATH, "w", encoding="utf-8") as f:
    json.dump(out, f, indent=2)
print("Saved", OUT_PATH)
print("Aurif all ok:", all(x["n_in_A_k"] for x in aurif_checks))
for key, val in bypass_results.items():
    print(key, "single:", val["single_primes_le_5000"][:5], "2-prime:", len(val["two_prime_bypasses_le_800"]))
for key, val in second_step.items():
    print("2nd", key, "single:", val["single_primes_le_2000"][:5], "2-prime:", len(val["two_prime_bypasses_le_800"]))
for k, sols in omega_dist.items():
    print(f"k={k} sols<=300k:", [(s["n"], s["fac"], s["ords"]) for s in sols])
