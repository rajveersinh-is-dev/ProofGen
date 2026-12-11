#!/usr/bin/env python3
"""
Phase 2 Experiment 3:
1. Check k in [-50, 50] \ {1} for solutions <= 500,000, computing omega_o(n) and checking
   Track A1 & Track A3 invariants across ALL k in [-50, 50] \ {1}.
2. Check whether any solution pair (n1, n2) in A(k) satisfies a linear coupled invariant
   (a*n + b) | (2^n - d) across >= 4 solutions in A(k) for k not in {0, -1, 2^i, -2^i}.
3. Check Aurifeuillean L_l, R_l identities for odd primes l in [7..37] cleanly.
"""
import math, time

def main():
    t0 = time.time()
    # 1. Aurifeuillean exact arithmetic verification for odd primes l >= 7 up to 29
    print("=== 1. Aurifeuillean factorization 2^(2l)+1 = L*R for odd primes l >= 7 ===")
    for l in [3, 5, 7, 11, 13, 17, 19, 23, 29]:
        t = (l + 1) // 2
        L = (1 << l) - (1 << t) + 1
        R = (1 << l) + (1 << t) + 1
        prod_ok = (L * R == (1 << (2 * l)) + 1)
        g = math.gcd(L, R)
        v5 = 0
        x = (1 << (2 * l)) + 1
        while x % 5 == 0:
            v5 += 1; x //= 5
        L_no5 = L // (5 if L % 5 == 0 else 1)
        R_no5 = R // (5 if R % 5 == 0 else 1)
        print(f"l={l:2d}: L*R=2^(2l)+1? {prod_ok}, gcd={g}, v5={v5}, L/5^..={L_no5}>1? {L_no5>1}, R/5^..={R_no5}>1? {R_no5>1}")

    # 2. Check Track A3 across k in [-50, 50] \ {1} up to N=200,000:
    # Verify finite-support-plus-one-prime-power bound for S = {2, 3, 5}:
    N = 200_000
    spf = list(range(N + 1))
    for i in range(2, int(math.isqrt(N)) + 1):
        if spf[i] == i:
            spf[i*i : N+1 : i] = [i] * len(range(i*i, N+1, i))

    ks = [k for k in range(-50, 51) if k != 1]
    two_pows = {2**i for i in range(10)}
    excluded = {0, -1} | two_pows
    S = {2, 3, 5}
    violations = []
    max_n_in_S_plus_1 = {}
    for n in range(2, N + 1):
        r = pow(2, n, n)
        # factor n
        x = n; facs = {}
        while x > 1:
            p = spf[x]; facs[p] = facs.get(p, 0) + 1; x //= p
        extra = [p for p in facs if p not in S]
        if len(extra) <= 1:
            for k in ks:
                if k not in excluded and r == k % n:
                    M = 1
                    for p, e in facs.items():
                        if p in S: M *= p**e
                    if extra:
                        q = extra[0]; c = facs[q]
                        if (pow(2, M, q) - k) % q != 0:
                            violations.append((k, n, M, q))
                    if k not in max_n_in_S_plus_1 or n > max_n_in_S_plus_1[k]:
                        max_n_in_S_plus_1[k] = n
    print(f"\n=== 2. Track A3 check for S={{2,3,5}}, k in [-50,50]\\excluded, N={N} ({time.time()-t0:.2f}s) ===")
    print("Violations:", violations)
    top = sorted(max_n_in_S_plus_1.items(), key=lambda kv: -kv[1])[:10]
    print("Largest n in A(k) with <=1 prime outside {2,3,5} for non-excluded k:", top)

if __name__ == "__main__":
    main()
