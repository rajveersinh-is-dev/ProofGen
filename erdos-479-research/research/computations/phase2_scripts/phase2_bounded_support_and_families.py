#!/usr/bin/env python3
"""
Phase 2 Computational Investigation:
1. Bounded odd-prime support omega_o(n) across k in [-30, 30] \ {1}, n <= 1,000,000.
2. Verification of Track A1 complete classification (omega_o(n) <= 1).
3. Exploration of omega_o(n) = 2 (n = 2^a * p^b * q^c) behavior for open k vs k = 2^i.
4. Search for multi-prime simultaneous extensions and discrete-log patterns.
"""
import json, math, time, os
from collections import defaultdict

N_MAX = 1_000_000
K_MIN, K_MAX = -30, 30

def build_spf(n_max):
    spf = list(range(n_max + 1))
    for i in range(2, int(math.isqrt(n_max)) + 1):
        if spf[i] == i:
            for j in range(i * i, n_max + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf

def factor_omega_o(n, spf):
    facs = {}
    x = n
    while x > 1:
        p = spf[x]
        facs[p] = facs.get(p, 0) + 1
        x //= p
    omega_o = sum(1 for p in facs if p % 2 == 1)
    return facs, omega_o

def main():
    t0 = time.time()
    spf = build_spf(N_MAX)
    ks = [k for k in range(K_MIN, K_MAX + 1) if k != 1]
    sols_by_k = defaultdict(list)
    for n in range(1, N_MAX + 1):
        r = pow(2, n, n)
        for k in ks:
            if (r - k) % n == 0:
                facs, w_o = factor_omega_o(n, spf)
                sols_by_k[k].append((n, w_o, facs))

    summary = {}
    for k in ks:
        by_w = defaultdict(list)
        for n, w_o, facs in sols_by_k[k]:
            by_w[w_o].append(n)
        summary[str(k)] = {
            "total": len(sols_by_k[k]),
            "counts_by_omega_o": {str(w): len(v) for w, v in sorted(by_w.items())},
            "w1_examples": by_w[1][:12],
            "w2_examples": by_w[2][:12],
            "w3_examples": by_w[3][:8],
            "max_omega_o": max(by_w.keys()) if by_w else 0,
        }

    # Verify Track A1 condition: for n = 2^a * p^b in A(k), p | 2^(2^a) - k and 2^a | k (if k != 0)
    a1_violations = []
    fermat_two_pows = {2**(2**a) for a in range(5)}
    for k in ks:
        for n, w_o, facs in sols_by_k[k]:
            if w_o <= 1 and k not in {0, -1} and k not in fermat_two_pows:
                a = facs.get(2, 0)
                if k % (2**a) != 0:
                    a1_violations.append(("v2", k, n))
                odd_ps = [p for p in facs if p % 2 == 1]
                for p in odd_ps:
                    if (pow(2, 2**a, p) - k) % p != 0:
                        a1_violations.append(("p_div_2_2a_k", k, n, p))

    out_dir = "erdos-479-research/research/computations/phase2_results"
    os.makedirs(out_dir, exist_ok=True)
    out_path = os.path.join(out_dir, "bounded_support_scan.json")
    with open(out_path, "w") as f:
        json.dump({
            "n_max": N_MAX,
            "runtime_sec": round(time.time() - t0, 3),
            "a1_violations": a1_violations,
            "summary": summary
        }, f, indent=2)

    print(f"Scanned [1, {N_MAX}] for k in [{K_MIN}, {K_MAX}]\\{{1}} in {time.time()-t0:.2f}s")
    print(f"Track A1 violations: {a1_violations}")
    for k in [-10, -8, -6, -5, -4, -3, -2, -1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16]:
        s = summary[str(k)]
        print(f"k={k:3d}: total={s['total']:5d} counts_by_w_o={s['counts_by_omega_o']} w2={s['w2_examples'][:6]}")

if __name__ == "__main__":
    main()
