#!/usr/bin/env python3
"""
Phase 2 Computational Experiments:
1. Check Track B multi-prime adjoining: n in A(k), Q = p_1*p_2, gcd(n, Q)=1, n*Q in A(k) where NEITHER n*p_1 nor n*p_2 is in A(k).
2. Check Aurifeuillean 2-prime solutions pq in A(2) via 2^(2l)+1 = A*B (l odd prime >= 5).
3. Check track A2: inspect v_p(k^(p-1)-1) for all omega_o(n)=2 solutions up to 2,000,000 and search p*q in A(k) for k in {3,-3,5,6,-6,10,12}.
"""
import json, math, os

def is_prime(n):
    if n < 2: return False
    if n < 4: return True
    if n % 2 == 0 or n % 3 == 0: return False
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0: return False
        i += 6
    return True

def ord_mod(a, m):
    if math.gcd(a, m) != 1: return None
    o = 1
    x = a % m
    while x != 1:
        x = (x * a) % m
        o += 1
    return o

def check_multiprime():
    print("=== 1. Multi-Prime Bypass Test (nQ in A(k) without np1 or np2 in A(k)) ===")
    with open("erdos-479-research/research/computations/phase2_results/w1_w2_scan_2m.json") as f:
        data = json.load(f)
    # Test small seeds n in A(k) for open k, check pairs (p1, p2) up to 2000 or dividing 2^(n*p) - ...
    # Actually directly scan all solutions from baseline/2M scan: is n_big = n_small * Q where gcd(n_small, Q)=1?
    # Better: find ALL n in A(k) up to 500,000 for k in [-20, 20] \ {1} and look for divisibility chains n1 | n2!
    N = 500_000
    ks = [k for k in range(-20, 21) if k not in {0, 1, 2, -1, 4, 8, 16}]
    sols = {k: [] for k in ks}
    for n in range(2, N + 1):
        r = pow(2, n, n)
        for k in ks:
            if (r - k) % n == 0:
                sols[k].append(n)
    bypasses = []
    for k in ks:
        sset = set(sols[k])
        for i, n1 in enumerate(sols[k]):
            for n2 in sols[k][i+1:]:
                if n2 % n1 == 0:
                    Q = n2 // n1
                    # factor Q
                    x = Q
                    ps = set()
                    d = 2
                    while d * d <= x:
                        while x % d == 0:
                            ps.add(d); x //= d
                        d += 1
                    if x > 1: ps.add(x)
                    single_hits = [p for p in ps if (n1 * p) in sset]
                    print(f"Chain k={k:3d}: {n1} -> {n2} (Q={Q}, primes(Q)={sorted(ps)}, single_in_A={single_hits})")
                    if len(ps) >= 2 and not single_hits:
                        bypasses.append((k, n1, n2, sorted(ps)))
    print("Multi-prime strict bypasses found (n1->n1*Q, gcd=1 or general, no n1*p in A):", bypasses)

def check_aurifeuillean_w2_for_k2():
    print("\n=== 2. Aurifeuillean 2-prime pairs p*q in A(2) ===")
    # For odd prime l >= 5: 2^(2l) + 1 = L * R where L = 2^l - 2^((l+1)//2) + 1, R = 2^l + 2^((l+1)//2) + 1
    # Check small factors of L and R: any prime p | L with ord_p(2) = 4l and q | R with ord_q(2) = 4l
    for l in [5, 7, 11, 13, 17, 19]:
        t = (l + 1) // 2
        L = (1 << l) - (1 << t) + 1
        R = (1 << l) + (1 << t) + 1
        # factor L and R minimally
        def prim_primes_4l(X):
            ps = []
            x = X
            for d in range(2, min(100000, int(math.isqrt(x)) + 1)):
                if x % d == 0:
                    if ord_mod(2, d) == 4 * l:
                        ps.append(d)
                    while x % d == 0: x //= d
            if x > 1 and is_prime(x) and ord_mod(2, x) == 4 * l:
                ps.append(x)
            return ps
        pL = prim_primes_4l(L)
        pR = prim_primes_4l(R)
        ok = False
        if pL and pR:
            p, q = pL[0], pR[0]
            ok = (pow(2, p * q, p * q) == 2)
        print(f"l={l:2d}: L={L}, R={R}, prim(L)={pL}, prim(R)={pR}, pq_in_A2={ok}")

if __name__ == "__main__":
    check_multiprime()
    check_aurifeuillean_w2_for_k2()
