r"""Deterministic baseline search for A(k) = {n >= 1 : 2^n == k (mod n)}.

Uses exact Python integer arithmetic and modular exponentiation pow(2, n, n).
Outputs results for k in [-30, 30] \ {1} up to N_MAX, plus prime factorizations
of found solutions and multiplicative orders where feasible.
"""

import json
import math
import os
import platform
import sys
import time


def factorize(n: int) -> dict[int, int]:
    """Exact trial division factorization for moderate integers (n <= 10^10)."""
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


def mult_order(a: int, m: int) -> int | None:
    """Exact multiplicative order of a mod m when gcd(a, m) == 1."""
    if m <= 1:
        return 1
    if math.gcd(a, m) != 1:
        return None
    # Factor m to compute phi(m), then divide out prime factors of phi(m)
    fac_m = factorize(m)
    phi = 1
    for p, e in fac_m.items():
        phi *= (p - 1) * (p ** (e - 1))
    order = phi
    for p in factorize(phi):
        while order % p == 0 and pow(a, order // p, m) == 1:
            order //= p
    return order


def main() -> None:
    N_MAX = 200_000
    ks = [k for k in range(-30, 31) if k != 1]
    solutions: dict[int, list[int]] = {k: [] for k in ks}

    t0 = time.time()
    for n in range(1, N_MAX + 1):
        r = pow(2, n, n)
        for k in ks:
            if (r - k) % n == 0:
                solutions[k].append(n)
    elapsed = time.time() - t0

    summary = {}
    for k in ks:
        sols = solutions[k]
        sample = []
        for n in sols[:12]:
            fac = factorize(n)
            sample.append({
                "n": n,
                "factors": fac,
                "ord_n_2": mult_order(2, n),
                "ord_n_k": mult_order(k % n, n) if n > 1 else 1,
                "gcd_k_n": math.gcd(abs(k), n),
            })
        summary[str(k)] = {
            "count_up_to_N": len(sols),
            "first_terms": sols[:15],
            "sample_details": sample,
        }

    out = {
        "metadata": {
            "python_version": sys.version,
            "platform": platform.platform(),
            "N_MAX": N_MAX,
            "k_range": "[-30, 30] \\ {1}",
            "elapsed_sec": round(elapsed, 3),
        },
        "results": summary,
    }
    out_path = "erdos-479-research/research/computations/results/baseline_scan.json"
    os.makedirs(os.path.dirname(out_path), exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)

    print(f"Scanned n in [1, {N_MAX}] in {elapsed:.2f}s")
    no_gt1 = [k for k in ks if len(solutions[k]) <= 1]
    print("k with no solution 1 < n <= 200000:", no_gt1)
    for k in [-10, -5, -4, -3, -2, -1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12]:
        print(f"k={k:3d}: count={len(solutions[k]):5d}, first={solutions[k][:8]}")


if __name__ == "__main__":
    main()
