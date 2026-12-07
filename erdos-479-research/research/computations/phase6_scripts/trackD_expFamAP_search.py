#!/usr/bin/env python3
"""Track D: search for ExpFamAP witnesses.

For fixed k,s let N=oddpart(|2^s-k|). Enumerate divisors Q of N and test
alignment  Q = s (mod ord_{p^e}(2)) for the exact e=v_p(Q) for every p|Q
(sufficient: smaller e' have ord_{p^e'} | ord_{p^e}).
Then scan AP parameters (D,s0) and report maximal initial run of t all
satisfied with Q > 2^t.
"""
import math, random, sys, json
from collections import defaultdict

sys.setrecursionlimit(10000)
random.seed(12345)

def is_prob_prime(n):
    if n < 2: return False
    small = [2,3,5,7,11,13,17,19,23,29,31,37]
    for p in small:
        if n % p == 0: return n == p
    d = n-1; r = 0
    while d % 2 == 0: d//=2; r+=1
    # deterministic bases for <2^128 (test a set, ample here)
    for a in [2,3,5,7,11,13,17,19,23,29,31,37]:
        x = pow(a, d, n)
        if x in (1, n-1): continue
        for _ in range(r-1):
            x = x*x % n
            if x == n-1: break
        else: return False
    return True

def pollard(n):
    if n % 2 == 0: return 2
    if n % 3 == 0: return 3
    while True:
        x = random.randrange(2, n); y = x; c = random.randrange(1, n); d = 1
        while d == 1:
            x = (pow(x,2,n)+c) % n
            y = (pow(y,2,n)+c) % n; y = (pow(y,2,n)+c) % n
            d = math.gcd(abs(x-y), n)
        if d != n: return d

def factor(n, out):
    if n == 1: return
    if is_prob_prime(n): out.append(n); return
    d = pollard(n); factor(d, out); factor(n//d, out)

def factor_dict(n):
    if n <= 1: return {}
    out = []; factor(n, out)
    d = {}
    for p in out: d[p] = d.get(p,0)+1
    return d

ord_cache = {}
def ord_two_mod_prime_pow(p, e):
    key = (p,e)
    if key in ord_cache: return ord_cache[key]
    mod = p**e
    if mod == 2: r = 1
    else:
        phi = mod//p*(p-1)
        d = phi
        for q, eq in factor_dict(phi).items():
            for _ in range(eq):
                if pow(2, d//q, mod) == 1 % mod: d//=q
                else: break
        r = d
    ord_cache[key] = r
    return r

def oddpart(n):
    while n % 2 == 0 and n > 0: n//=2
    return n

def good_divisors(k, s):
    """Return list of (Q, omega, is_prime_power) aligned odd divisors of 2^s-k, Q>1 sorted."""
    if k != 0 and (1 << s) == k: return None  # 2^s-k=0: every Q divides 0, degenerate
    n = abs((1<<s)-k)
    n = oddpart(n)
    if n <= 1: return []
    fac = factor_dict(n)
    primes = sorted(fac)
    # ord for each (p,e<=v_p(n))
    ords = {p: [ord_two_mod_prime_pow(p,e) for e in range(fac[p]+1)] for p in primes}
    res = []
    # enumerate divisors recursively
    divs = [(1, [])]  # (Q, list of (p,e))
    for p in primes:
        new = []
        pe = 1
        cur = divs[:]
        for e in range(1, fac[p]+1):
            pe *= p
            for (Q, lst) in cur:
                new.append((Q*pe, lst+[(p,e)]))
        divs += new
    for (Q,lst) in divs:
        if Q <= 1: continue
        if all(Q % ords[p][e] == s % ords[p][e] for (p,e) in lst):
            res.append((Q, len(lst)))
    res.sort()
    return res

def main():
    ks = [int(x) for x in (sys.argv[1].split(',') if len(sys.argv)>1 else ['-1','2','-2','3','4','5','6','7','8','-4'])]
    Smax = int(sys.argv[2]) if len(sys.argv)>2 else 80
    Dmax = int(sys.argv[3]) if len(sys.argv)>3 else 12
    s0max = int(sys.argv[4]) if len(sys.argv)>4 else 20
    Tneed = int(sys.argv[5]) if len(sys.argv)>5 else 12
    out = {}
    for k in ks:
        # good[k][s] = max good Q (or None), and count
        info = {}
        for s in range(0, Smax+1):
            g = good_divisors(k,s)
            if g is None: info[s] = ('zero', None, 0)
            else:
                mx = max((Q for Q,_ in g), default=None)
                info[s] = (mx.bit_length()-1 if mx else None, mx, len(g))  # floor log2 approx
        out[str(k)] = {str(s): info[s] for s in info}
        print(f"k={k} good-count per s (s:maxlog2Q):", {s:info[s][0] for s in range(0,Smax+1,5)}, flush=True)
        # scan APs: t=0.. while s0+D*t<=Smax; record initial consecutive successes
        best = []
        for D in range(1, Dmax+1):
            for s0 in range(0, s0max+1):
                run = 0; t = 0
                while s0 + D*t <= Smax:
                    s = s0 + D*t
                    v = info[s]
                    if v[1] is None or not (v[1] > (1<<t)):
                        break
                    run += 1; t += 1
                if run >= 4: best.append((run, D, s0))
        best.sort(reverse=True)
        print(f"  best AP runs (run,D,s0) top:", best[:10], flush=True)
        out[str(k)]['best'] = best[:20]
    print(json.dumps({kk: vv.get('best') for kk,vv in out.items()}, indent=1))

if __name__ == '__main__':
    main()
