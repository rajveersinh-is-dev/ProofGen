#!/usr/bin/env python3
"""
Phase 2 Computational Check 2:
- Inspect omega_o(n) <= 1 and omega_o(n) == 2 solutions up to 2,000,000
- Verify Track A1 exception set {0, -1} union {2^(2^a)} vs other k
- Check 3^m * p families in A(-1)
- Factorize two-prime solutions n = 2^a * p^b * q^c for k = -2, -3, -4, -8, 3, 5, 6, 7, 8, 9, 10, 12
"""
import json, math, os, time
from collections import defaultdict

N_MAX = 2_000_000

def build_spf(n_max):
    spf = list(range(n_max + 1))
    for i in range(2, int(math.isqrt(n_max)) + 1):
        if spf[i] == i:
            for j in range(i * i, n_max + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf

def factor(n, spf):
    facs = {}
    x = n
    while x > 1:
        p = spf[x]
        facs[p] = facs.get(p, 0) + 1
        x //= p
    return facs

def main():
    t0 = time.time()
    spf = build_spf(N_MAX)
    ks = [-10, -8, -6, -5, -4, -3, -2, -1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 20, 24]
    w1_sols = defaultdict(list)
    w2_sols = defaultdict(list)

    for n in range(1, N_MAX + 1):
        r = pow(2, n, n)
        for k in ks:
            if (r - k) % n == 0:
                facs = factor(n, spf)
                odd_ps = sorted(p for p in facs if p % 2 == 1)
                if len(odd_ps) <= 1:
                    w1_sols[k].append((n, facs))
                elif len(odd_ps) == 2:
                    w2_sols[k].append((n, facs))

    print(f"Scanned [1, {N_MAX}] in {time.time()-t0:.2f}s")
    print("\n=== Track A1: omega_o(n) <= 1 ===")
    for k in ks:
        ex = [(n, dict(f)) for n, f in w1_sols[k][:8]]
        print(f"k={k:3d}: count={len(w1_sols[k]):6d} first={ex[:5]}")

    print("\n=== Track A2: omega_o(n) == 2 (excluding k=2,4,16 huge counts) ===")
    for k in ks:
        if k in {2, 4, 16}:
            print(f"k={k:3d}: count={len(w2_sols[k]):6d} first={[(n, dict(f)) for n, f in w2_sols[k][:5]]}")
        else:
            ex = [(n, dict(f)) for n, f in w2_sols[k][:10]]
            print(f"k={k:3d}: count={len(w2_sols[k]):6d} ex={ex}")

    # Check 3^m * p in A(-1) for p in {19, 683, ...} (primes dividing 2^(3^m) + 1)
    print("\n=== Checking 3^m * p in A(-1) ===")
    for m0, p in [(2, 19), (2, 73), (3, 87211), (1, 3)]:
        # check 2^(3^m * p) + 1 mod (3^m * p)
        hits = []
        for m in range(1, 12):
            n = (3**m) * p
            if (pow(2, n, n) + 1) % n == 0:
                hits.append(m)
        print(f"p={p}: m with 3^m*{p} in A(-1) (m<=11): {hits}")

    os.makedirs("erdos-479-research/research/computations/phase2_results", exist_ok=True)
    with open("erdos-479-research/research/computations/phase2_results/w1_w2_scan_2m.json", "w") as f:
        json.dump({
            "n_max": N_MAX,
            "w1": {str(k): [(n, f) for n, f in w1_sols[k][:25]] + [{"total": len(w1_sols[k])}] for k in ks},
            "w2": {str(k): [(n, f) for n, f in w2_sols[k][:25]] + [{"total": len(w2_sols[k])}] for k in ks},
        }, f, indent=2)

if __name__ == "__main__":
    main()
