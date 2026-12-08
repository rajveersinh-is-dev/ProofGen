"""
Phase 10 - Programme B (Direct-Seed Researcher, even parameters).

Probes the structure of A(k) = {n >= 1 : n | 2^n - k} for even k in K_remaining,
with the Phase 6 diagnostic X(n) = outsideOrderIndex n.

What it does:
  1. Scans n <= N once, computing r_n = 2^n mod n, and records every n with
     n | 2^n - k for each candidate even k.
  2. For every witness: factorization, X(n), per-prime order data, and the exact
     "mutual divisibility" certificate p | 2^(n/p) - k for each odd p | n.
  3. For witnesses with n <= 80, searches prime divisors p of 2^n - k with
     p = 1 mod X(n) (the exact prime-adjoining step).
  4. Tests the squaring transfer  a in A(u), a odd  =>  2a in A(u^2).
  5. Reports max X(n) and distinct odd primes per k.

Only the Python standard library is used.
"""

import json
import math
import sys

N_MAX = int(sys.argv[1]) if len(sys.argv) > 1 else 300_000
K_LIST = [6, 10, 12, 14, 18, 20, 22, 24, 26, 28, 30, 34, 36, 38, 40, 42, 46, 50,
          100, -6, -10, -12, -14, -18, -20, -22, -26, -30, -34, -36, -38, -42, -50]
ADJOIN_N_LIMIT = 80

# ---------- factorization utilities (Miller-Rabin + Pollard rho) ----------

_MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)

def is_prime(n):
    if n < 2:
        return False
    for p in _MR_BASES:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in _MR_BASES:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True

def _pollard(n):
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    c = 1
    while True:
        f = lambda x: (x * x + c) % n
        x, y, d = 2, 2, 1
        while d == 1:
            x = f(x)
            y = f(f(y))
            d = math.gcd(abs(x - y), n)
        if d != n:
            return d
        c += 1

def factor(n):
    """Full prime factorization as a dict, for n small enough for rho."""
    f = {}
    stack = [n]
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if is_prime(m):
            f[m] = f.get(m, 0) + 1
            continue
        d = _pollard(m)
        stack.append(d)
        stack.append(m // d)
    return f

def factor_small(n):
    """Trial-division factorization, fine for n <= ~10^8."""
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f

def euler_phi(n):
    res = n
    for p in factor_small(n):
        res -= res // p
    return res

def mult_order(a, m):
    """Multiplicative order of a mod m (requires gcd(a,m)=1)."""
    if m == 1:
        return 1
    a %= m
    if math.gcd(a, m) != 1:
        return None
    d = euler_phi(m)
    for p in factor_small(d):
        while d % p == 0 and pow(a, d // p, m) == 1:
            d //= p
    return d

def outside_order_index(n):
    """L(n)/gcd(L(n), n), L(n) = lcm_{odd p | n} ord_p(2)."""
    L = 1
    for p in factor_small(n):
        if p != 2:
            L = math.lcm(L, mult_order(2, p))
    return L // math.gcd(L, n)

def a_set(k, nmax):
    return {n for n in range(1, nmax + 1) if pow(2, n, n) == k % n}

def main():
    witnesses = {k: [] for k in K_LIST}
    for n in range(1, N_MAX + 1):
        r = pow(2, n, n)
        for k in K_LIST:
            if (r - k) % n == 0:
                witnesses[k].append(n)

    out = {"n_max": N_MAX, "k_list": K_LIST, "per_k": {}}
    for k in K_LIST:
        ws = witnesses[k]
        entry = {"count": len(ws), "witnesses": ws[:80], "max_X": 0, "max_X_at": None,
                 "distinct_odd_primes": [], "adjoin_successful_witnesses": [], "details": []}
        odd_primes = set()
        for n in ws:
            X = outside_order_index(n)
            if X > entry["max_X"]:
                entry["max_X"] = X
                entry["max_X_at"] = n
            fac = factor_small(n)
            odd_primes.update(p for p in fac if p != 2)
            certs = []
            for p in fac:
                if p != 2:
                    certs.append({"p": p, "e": fac[p],
                                  "p_dvd_2_pow_n_over_p_sub_k": (pow(2, n // p, p) - k) % p == 0,
                                  "ord_p_2": mult_order(2, p),
                                  "ord_p_k": mult_order(k % p, p) if math.gcd(k, p) == 1 else None})
            adjoin = []
            if n <= ADJOIN_N_LIMIT and 2 ** n != k:
                val = abs(2 ** n - k)
                for p in factor(val):
                    if p != 2 and (p - 1) % X == 0 and n % p != 0:
                        adjoin.append(p)
                if adjoin:
                    entry["adjoin_successful_witnesses"].append({"n": n, "primes": adjoin})
            entry["details"].append({"n": n, "factors": {str(p): e for p, e in fac.items()},
                                     "X": X, "certs": certs, "adjoin_primes_1_mod_X": adjoin})
        entry["distinct_odd_primes"] = sorted(odd_primes)
        entry["num_distinct_odd_primes"] = len(odd_primes)
        out["per_k"][str(k)] = entry

    # squaring transfer: a in A(u), a odd  =>  2a in A(u^2)
    square_test = []
    for u in [6, 10, 12, 14, 18, -6, -10, -12, 36, 100]:
        A_u = set(witnesses[u]) if u in witnesses else a_set(u, N_MAX)
        k2 = u * u
        if k2 in witnesses:
            A_k2 = set(witnesses[k2])
        else:
            A_k2 = a_set(k2, N_MAX)
        predicted = {2 * a for a in A_u if a % 2 == 1 and 2 * a <= N_MAX}
        square_test.append({"u": u, "k2": k2, "A_u_size": len(A_u),
                            "predicted_size": len(predicted),
                            "predicted_subset_actual": predicted <= A_k2,
                            "predicted_not_actual": sorted(predicted - A_k2)[:10],
                            "A_k2_size": len(A_k2),
                            "A_k2_witnesses": sorted(A_k2)[:30]})
    out["square_transfer"] = square_test

    with open("direct_seed_even_probe_results.json", "w", encoding="utf-8") as f:
        json.dump(out, f, indent=1)
    print(json.dumps({str(k): {"count": v["count"], "witnesses": v["witnesses"][:20],
                               "max_X": v["max_X"], "max_X_at": v["max_X_at"],
                               "num_odd_primes": v["num_distinct_odd_primes"],
                               "adjoin": v["adjoin_successful_witnesses"][:5]}
                      for k, v in out["per_k"].items()}, indent=1))
    print(json.dumps(out["square_transfer"], indent=1))

if __name__ == "__main__":
    main()
