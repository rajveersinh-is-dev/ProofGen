"""Explore prime-adjoining chains and prime-power valuations in A(k)."""

import json
import math
import time


def factorize(n: int) -> dict[int, int]:
    factors: dict[int, int] = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            factors[d] = factors.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        factors[n] = factors.get(n, 0) + 1
    return factors


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    # Deterministic Miller-Rabin for n < 3.317e24
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            break
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def check_prime_adjoin_candidates(n: int, k: int, max_p_search: int = 200_000) -> list[int]:
    """Find small primes p < max_p_search with p not | n, p | 2^n - k, k^p == k (mod n)."""
    found = []
    if n <= 1:
        return found
    for p in range(2, max_p_search):
        if n % p == 0:
            continue
        if (pow(2, n, p) - k) % p != 0:
            continue
        if (pow(k, p, n) - k) % n != 0:
            continue
        if is_prime(p):
            found.append(p)
            if len(found) >= 5:
                break
    return found


def main() -> None:
    N_MAX = 500_000
    ks = [-10, -9, -7, -6, -5, -4, -3, 3, 5, 6, 7, 9, 10, 12]
    sols: dict[int, list[int]] = {k: [] for k in ks}
    t0 = time.time()
    for n in range(1, N_MAX + 1):
        r = pow(2, n, n)
        for k in ks:
            if (r - k) % n == 0:
                sols[k].append(n)
    elapsed = time.time() - t0

    report = {"N_MAX": N_MAX, "elapsed_sec": round(elapsed, 3), "k_data": {}}
    for k in ks:
        max_vp = {}
        adjoin_hits = []
        for n in sols[k]:
            fac = factorize(n)
            for p, e in fac.items():
                if e > max_vp.get(p, 0):
                    max_vp[p] = e
        # Check prime-adjoin candidates for the first few solutions n > 1
        for n in sols[k][1:5]:
            ps = check_prime_adjoin_candidates(n, k, max_p_search=100_000)
            adjoin_hits.append({"n": n, "adjoinable_primes_lt_100k": ps})
            # Verify each hit directly: np in A(k)
            for p in ps:
                m = n * p
                assert (pow(2, m, m) - k) % m == 0, f"Failed for k={k}, n={n}, p={p}"
        high_powers = {str(p): e for p, e in max_vp.items() if e >= 2}
        report["k_data"][str(k)] = {
            "count": len(sols[k]),
            "solutions_sample": sols[k][:12],
            "prime_powers_ge2": high_powers,
            "adjoin_hits": adjoin_hits,
        }
        print(f"k={k:3d}: count={len(sols[k]):3d}, high_p_pow={high_powers}, adjoin={adjoin_hits[:2]}")

    with open("erdos-479-research/research/computations/results/explore_patterns.json", "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)


if __name__ == "__main__":
    main()
