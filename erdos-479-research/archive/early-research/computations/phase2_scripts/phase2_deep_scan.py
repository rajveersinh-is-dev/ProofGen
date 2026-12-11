#!/usr/bin/env python3
"""
Phase 2 Deep Scan:
1. Check n in [1, 10,000,000] for omega_o(n) <= 2 growth across key k values.
2. Check Wieferich-like exponents b >= 2 for p >= 5 across solutions.
3. Search for coupled divisibility invariants (a*n + b) | (2^n - d) across A(k) for k in [-20, 20] \ {1}.
"""
import json, math, os, time
from collections import defaultdict

N_MAX = 10_000_000

def build_spf(n_max):
    spf = bytearray(n_max + 1)
    # Using int array is ~40MB for 10M, totally fine on 16GB RAM
    spf = list(range(n_max + 1))
    for i in range(2, int(math.isqrt(n_max)) + 1):
        if spf[i] == i:
            spf[i*i : n_max+1 : i] = [i] * len(range(i*i, n_max+1, i))
    return spf

def main():
    t0 = time.time()
    # Focus on open k + -2, -4, -8, 12 to see omega_o <= 2 trajectory up to 10M
    ks = [-10, -8, -6, -5, -4, -3, -2, 3, 5, 6, 7, 9, 10, 12]
    spf = build_spf(N_MAX)
    print(f"Built SPF up to {N_MAX} in {time.time()-t0:.2f}s")

    sols = defaultdict(list)
    # Fast scan: only need n where pow(2, n, n) matches some k mod n?
    # Better: compute r = pow(2, n, n) ONCE per n, check all k in ks with small tuple loop
    t1 = time.time()
    ks_tuple = tuple(ks)
    for n in range(1, N_MAX + 1):
        r = pow(2, n, n)
        for k in ks_tuple:
            if r == k % n:
                # factor n
                x = n
                facs = {}
                while x > 1:
                    p = spf[x]
                    facs[p] = facs.get(p, 0) + 1
                    x //= p
                w_o = sum(1 for p in facs if p != 2)
                sols[k].append((n, w_o, facs))

    print(f"Scanned 1..{N_MAX} for {len(ks)} values of k in {time.time()-t1:.2f}s")
    out = {}
    for k in ks:
        by_w = defaultdict(list)
        w2_higher_pows = []
        for n, w_o, facs in sols[k]:
            by_w[w_o].append(n)
            if w_o <= 2:
                hp = {p: e for p, e in facs.items() if p != 2 and e >= 2}
                if hp:
                    w2_higher_pows.append((n, facs))
        out[str(k)] = {
            "total_le_10M": len(sols[k]),
            "counts_by_w_o": {str(w): len(v) for w, v in sorted(by_w.items())},
            "w2_all": [(n, sols_f) for n, w, sols_f in sols[k] if w == 2],
            "w_le_2_with_odd_prime_pow": w2_higher_pows,
        }
        print(f"k={k:3d}: total={len(sols[k]):3d} by_w={dict(sorted((w, len(v)) for w, v in by_w.items()))} w2={by_w[2]}")
        if w2_higher_pows:
            print(f"      higher odd p-powers in w<=2: {w2_higher_pows}")

    os.makedirs("erdos-479-research/research/computations/phase2_results", exist_ok=True)
    with open("erdos-479-research/research/computations/phase2_results/deep_scan_10m.json", "w") as f:
        json.dump(out, f, indent=2)

if __name__ == "__main__":
    main()
