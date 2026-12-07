#!/usr/bin/env python3
"""Phase 5 Cycle 2 Deep Probes:
1. Check W_k^* = {p odd prime : p^2 | k^(ord_p(k)) - 1} for small k and p <= 10000.
2. Check how often 2^n - k ∈ A(k) (one-step shift N = S_k(n)) occurs for k in [-30, 30] and n <= 30.
3. Verify Λ(n), U(n), X(n) on all n ∈ A(k) ∩ [2, 200_000] for k in [-25, 25].
"""
import json
import math
from pathlib import Path


def factorize(n: int) -> dict[int, int]:
    fac: dict[int, int] = {}
    x = abs(n)
    d = 2
    while d * d <= x:
        while x % d == 0:
            fac[d] = fac.get(d, 0) + 1
            x //= d
        d += 1 if d == 2 else 2
    if x > 1:
        fac[x] = fac.get(x, 0) + 1
    return fac


def ord_mod(a: int, m: int) -> int:
    if m <= 1 or math.gcd(a, m) != 1:
        return 1
    fac_m = factorize(m)
    phi = m
    for p in fac_m:
        phi = (phi // p) * (p - 1)
    d = phi
    for p in factorize(phi):
        while d % p == 0 and pow(a, d // p, m) == 1:
            d //= p
    return d


def main() -> None:
    # 1. Sieve primes <= 5000 and find W_k^* primes for k in {-5, -3, 3, 5, 6, 7, 10, 12}
    is_p = [True] * 5001
    is_p[0] = is_p[1] = False
    for i in range(2, 72):
        if is_p[i]:
            for j in range(i * i, 5001, i):
                is_p[j] = False
    primes = [p for p in range(3, 5001) if is_p[p]]

    wk_star = {}
    for k in [-5, -3, 3, 5, 6, 7, 10, 12]:
        hits = []
        for p in primes:
            if k % p == 0:
                continue
            d = ord_mod(k % p, p)
            if pow(k, d, p * p) == 1:
                hits.append((p, d))
        wk_star[str(k)] = hits

    # 2. Check one-step shift N = 2^n - k in A(k) for k in [-30, 30], 1 <= n <= 24
    shift_hits = []
    for k in range(-30, 31):
        if k in (-1, 0, 1) or (abs(k) & (abs(k) - 1)) == 0:
            continue
        for n in range(1, 25):
            N = (1 << n) - k
            if N > 1 and (pow(2, N, N) - k) % N == 0:
                shift_hits.append({"k": k, "n": n, "N": N, "in_A_n": ((1 << n) - k) % n == 0})

    # 3. Compute Λ(n), U(n), X(n) on A(k) ∩ [2, 200000] for k in {-24, -19, -17, 10, 14, 17, 43}
    lam_profiles = {}
    for k in [-24, -19, -17, 10, 14, 17, 43]:
        entries = []
        for n in range(2, 200001):
            if (pow(2, n, n) - k) % n == 0:
                m = n
                while m % 2 == 0:
                    m //= 2
                if m == 1:
                    continue
                fm = factorize(m)
                lam = 1
                for p in fm:
                    lam = math.lcm(lam, ord_mod(2, p))
                ord_m = ord_mod(2, m)
                U = ord_m // lam
                X = lam // math.gcd(lam, n)
                entries.append({"n": n, "m": m, "lam": lam, "U": U, "X": X, "ord_m_k": ord_mod(k % m, m)})
        lam_profiles[str(k)] = entries[:15]

    out = {
        "wk_star_primes_le_5000": wk_star,
        "shift_hits_n_le_24": shift_hits,
        "lam_profiles_sample": lam_profiles,
    }
    Path("erdos-479-research/research/computations/phase5_results/cycle2_deep_probes.json").write_text(
        json.dumps(out, indent=2), encoding="utf-8"
    )
    print("W_k^* <= 5000:", wk_star)
    print("Shift hits (N = 2^n - k in A(k), n<=24):", shift_hits)


if __name__ == "__main__":
    main()
