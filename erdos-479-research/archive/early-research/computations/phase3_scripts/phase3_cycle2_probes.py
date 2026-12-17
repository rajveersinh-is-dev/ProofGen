#!/usr/bin/env python3
"""Cycle 2 exact checks: prime-power iff verification, k=2^15 / k=-2 w_o=2 checks, and 5000-prime bypass search."""
import json
import math
import os

OUT_PATH = "erdos-479-research/research/computations/phase3_results/cycle2_probes.json"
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

# 1. Exhaustive verification of prime-power iff:
# For odd prime p, e >= 1, M >= 1, k in Z:
# p^e | 2^{M * p^e} - k  <==>  (p | 2^M - k) AND (p^e | k^{p-1} - 1)
pp_mismatches = []
for p in [3, 5, 7, 11, 13]:
    for e in [1, 2, 3]:
        pe = p ** e
        for M in range(1, 10):
            for k in range(-30, 31):
                lhs = (pow(2, M * pe, pe) - k) % pe == 0
                rhs = ((pow(2, M, p) - k) % p == 0) and ((pow(k, p - 1, pe) - 1) % pe == 0)
                if lhs != rhs:
                    pp_mismatches.append((p, e, M, k, lhs, rhs))

# 2. Check k = -2, 2^15, 2^6, 2^9 up to N=400,000 for w_o = 2 solutions and factorizations
special_w2 = {}
for label, k in [("-2", -2), ("2^15", 1 << 15), ("2^6", 1 << 6), ("2^9", 1 << 9)]:
    hits = []
    for n in range(2, 400001):
        if pow(2, n, n) == k % n:
            fac = factorize(n)
            odd_fac = {p: e for p, e in fac.items() if p != 2}
            if len(odd_fac) == 2:
                hits.append({
                    "n": n, "fac": fac,
                    "ords": {p: mult_order(2, p) for p in odd_fac}
                })
    special_w2[label] = hits[:20]

# Also factor 383846 and 3757426 for k = -2
neg2_big = {}
for n in [66, 946, 383846, 3757426]:
    fac = factorize(n)
    neg2_big[str(n)] = {
        "in_A_neg2": pow(2, n, n) == (-2) % n,
        "fac": fac,
        "ords": {p: mult_order(2, p) for p in fac if p != 2}
    }

# 3. Search 2-prime bypasses Q = p1 * p2 with p1 < p2 <= 4000 from seeds
primes_4000 = [p for p in range(3, 4001, 2) if is_prime(p)]

def search_bypasses(k, n_seed):
    res_info = {}
    for p in primes_4000:
        if n_seed % p == 0:
            continue
        d = mult_order(2, p)
        step = pow(2, n_seed, p)
        kp = k % p
        valid_r = set()
        val = 1
        for r in range(d):
            if val == kp:
                valid_r.add(r)
            val = (val * step) % p
        if valid_r:
            res_info[p] = (d, valid_r)
    bypasses = []
    plist = sorted(res_info.keys())
    for i, p1 in enumerate(plist):
        d1, r1s = res_info[p1]
        for p2 in plist[i+1:]:
            d2, r2s = res_info[p2]
            if (p2 % d1) in r1s and (p1 % d2) in r2s:
                Q = p1 * p2
                if pow(k, Q, n_seed) == k % n_seed:
                    bypasses.append((p1, p2, d1, d2))
                    if len(bypasses) >= 8:
                        return bypasses
    return bypasses

bypass_4000 = {}
for k, n_seed in [(3, 1), (5, 3), (6, 2), (7, 5), (9, 7), (10, 2), (10, 18), (10, 16666), (12, 4), (12, 167716), (-3, 5)]:
    bypass_4000[f"k={k},n={n_seed}"] = search_bypasses(k, n_seed)

out = {
    "prime_power_iff_mismatches": pp_mismatches,
    "neg2_big_w2": neg2_big,
    "special_w2_le_400k": special_w2,
    "bypass_le_4000": bypass_4000,
}
with open(OUT_PATH, "w", encoding="utf-8") as f:
    json.dump(out, f, indent=2)
print("pp_mismatches:", len(pp_mismatches))
print("neg2_big:", neg2_big)
for label, hits in special_w2.items():
    print(label, "count<=400k:", len(hits), "sample:", [(h["n"], h["fac"], h["ords"]) for h in hits[:5]])
for key, bps in bypass_4000.items():
    print("bypass<=4000", key, ":", bps)
