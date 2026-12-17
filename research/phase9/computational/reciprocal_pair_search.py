#!/usr/bin/env python3
"""Phase 9 Track A & Computational Reconnaissance: Even Anchored & Odd Reciprocal-Pair Search.

Searches and records:
  1. Anchored even reciprocal pairs (p, q) for fixed even k in K_remaining:
       p != q odd primes, p | 4^q - k, q | 4^p - k  (so 2*p*q in A(k)).
  2. Odd reciprocal pairs (p, q) for comparison / gap parameters:
       p != q odd primes, p | 2^q - k, q | 2^p - k  (so p*q in A(k)).
  3. Order-theoretic invariants for every hit (ord_p(4), ord_p(k), subgroup membership k in <4> mod p,
     discrete-log residue e_p = log_4(k) mod ord_p(4), and gcd(e_p, ord_p(4))).
  4. Independent check of known witnesses (16666 in A(10), 167716 in A(12), 3175999 in A(21))
     and expanded search for remaining single-witness gap values.

Usage:
  python research/phase9/computational/reciprocal_pair_search.py --p-max 5000
"""
import argparse
import json
import math
from pathlib import Path


def is_known_infinite(k: int) -> bool:
    if k in (0, -1, 1):
        return True
    ak = abs(k)
    return ak >= 2 and (ak & (ak - 1)) == 0


def sieve_odd_primes(n: int) -> list[int]:
    is_p = [True] * (n + 1)
    is_p[0] = is_p[1] = False
    for i in range(2, int(n ** 0.5) + 1):
        if is_p[i]:
            for j in range(i * i, n + 1, i):
                is_p[j] = False
    return [p for p in range(3, n + 1) if is_p[p]]


def factorize(n: int) -> dict[int, int]:
    res: dict[int, int] = {}
    d = 2
    while d * d <= n:
        if n % d == 0:
            c = 0
            while n % d == 0:
                n //= d
                c += 1
            res[d] = c
        d += 1 if d == 2 else 2
    if n > 1:
        res[n] = res.get(n, 0) + 1
    return res


def mult_order(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    order = p - 1
    for q in factorize(p - 1):
        while order % q == 0 and pow(a, order // q, p) == 1:
            order //= q
    return order


def discrete_log_base(base: int, target: int, p: int, ord_base: int) -> int | None:
    """Exact BSGS discrete log x in [0, ord_base - 1] with base^x === target (mod p)."""
    target %= p
    base %= p
    if target == 0:
        return None
    m = int(math.isqrt(ord_base)) + 1
    table: dict[int, int] = {}
    cur = 1
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur = (cur * base) % p
    inv_m = pow(pow(base, m, p), p - 2, p)
    gamma = target
    for i in range(m + 1):
        if gamma in table:
            ans = i * m + table[gamma]
            if ans < ord_base:
                return ans
        gamma = (gamma * inv_m) % p
    return None


def analyze_even_anchored_pairs(k: int, primes: list[int]) -> dict:
    """Find all distinct odd prime pairs p < q <= P_MAX with p | 4^q - k and q | 4^p - k."""
    edges: dict[int, list[int]] = {p: [] for p in primes}
    # For each modulus r in primes, compute x_r = log_4(k) mod ord_r(4) once, then filter p == x_r (mod ord_r(4))!
    # Wait: if r | k, 4^x === 0 (mod r) has no solution, so check k % r != 0.
    mod_info: dict[int, tuple[int, int]] = {}
    for r in primes:
        if k % r == 0:
            continue
        ord4 = mult_order(4, r)
        e_r = discrete_log_base(4, k, r, ord4)
        if e_r is None:
            continue
        mod_info[r] = (ord4, e_r)
        # Every x in primes with x % ord4 == e_r satisfies r | 4^x - k (if x != r)
        for x in primes:
            if x != r and x % ord4 == e_r:
                edges[x].append(r)

    pairs = []
    max_p = 0
    for p, qs in edges.items():
        for q in qs:
            if p < q and p in edges[q]:
                ord4_p, e_p = mod_info[p]
                ord4_q, e_q = mod_info[q]
                ordk_p = mult_order(k, p)
                ordk_q = mult_order(k, q)
                assert (pow(4, q, p) - k) % p == 0
                assert (pow(4, p, q) - k) % q == 0
                n = 2 * p * q
                assert (pow(2, n, n) - k) % n == 0
                max_p = max(max_p, q)
                pairs.append({
                    "p": p,
                    "q": q,
                    "n_2pq": n,
                    "ord4_p": ord4_p,
                    "ordk_p": ordk_p,
                    "e_p": e_p,
                    "gcd_ep_ord4p": math.gcd(e_p, ord4_p),
                    "ord4_q": ord4_q,
                    "ordk_q": ordk_q,
                    "e_q": e_q,
                    "p_mod_ord4q": p % ord4_q,
                    "q_mod_ord4p": q % ord4_p,
                    "p_minus_1_over_ord4p": (p - 1) // ord4_p,
                    "q_minus_1_over_ord4q": (q - 1) // ord4_q,
                })
    return {
        "k": k,
        "even_anchored_pair_count": len(pairs),
        "max_prime_in_pairs": max_p,
        "subgroup_primes_count": len(mod_info),
        "pairs": pairs,
    }


def analyze_odd_reciprocal_pairs(k: int, primes: list[int]) -> dict:
    """Find all distinct odd prime pairs p < q <= P_MAX with p | 2^q - k and q | 2^p - k."""
    edges: dict[int, list[int]] = {p: [] for p in primes}
    mod_info: dict[int, tuple[int, int]] = {}
    for r in primes:
        if k % r == 0:
            continue
        ord2 = mult_order(2, r)
        e_r = discrete_log_base(2, k, r, ord2)
        if e_r is None:
            continue
        mod_info[r] = (ord2, e_r)
        for x in primes:
            if x != r and x % ord2 == e_r:
                edges[x].append(r)

    pairs = []
    max_p = 0
    for p, qs in edges.items():
        for q in qs:
            if p < q and p in edges[q]:
                ord2_p, e_p = mod_info[p]
                ord2_q, e_q = mod_info[q]
                assert (pow(2, q, p) - k) % p == 0
                assert (pow(2, p, q) - k) % q == 0
                n = p * q
                assert (pow(2, n, n) - k) % n == 0
                max_p = max(max_p, q)
                pairs.append({
                    "p": p,
                    "q": q,
                    "n_pq": n,
                    "ord2_p": ord2_p,
                    "e_p": e_p,
                    "ord2_q": ord2_q,
                    "e_q": e_q,
                })
    return {
        "k": k,
        "odd_reciprocal_pair_count": len(pairs),
        "max_prime_in_pairs": max_p,
        "pairs": pairs,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--p-max", type=int, default=5000)
    parser.add_argument("--out", default="research/phase9/computational/reciprocal_pair_results.json")
    args = parser.parse_args()

    primes = sieve_odd_primes(args.p_max)

    even_candidates = [6, -6, 10, -10, 12, -12, 14, -14, 18, -18, 20, -20, 22, -22, 24, -24, 26, -26, 28, -28, 30, -30, 34, -34, 36, -36, 42, -42, 50, -52, -54, -56]
    even_candidates = [k for k in even_candidates if not is_known_infinite(k)]

    odd_candidates = [3, -3, 5, -5, 7, -7, 9, -9, -11, -13, 15, 21, 27, -29, 33, -39, 53, 73, -91]
    odd_candidates = [k for k in odd_candidates if not is_known_infinite(k)]

    even_results = [analyze_even_anchored_pairs(k, primes) for k in even_candidates]
    odd_results = [analyze_odd_reciprocal_pairs(k, primes) for k in odd_candidates]

    # Verify reported witnesses
    witnesses = {
        "16666_in_A10": {"k": 10, "n": 16666, "factors": factorize(16666), "in_A": (pow(2, 16666, 16666) - 10) % 16666 == 0},
        "167716_in_A12": {"k": 12, "n": 167716, "factors": factorize(167716), "in_A": (pow(2, 167716, 167716) - 12) % 167716 == 0},
        "3175999_in_A21": {"k": 21, "n": 3175999, "factors": factorize(3175999), "in_A": (pow(2, 3175999, 3175999) - 21) % 3175999 == 0},
    }
    for w in witnesses.values():
        assert w["in_A"], f"Witness failed: {w}"

    out = {
        "p_max": args.p_max,
        "num_odd_primes": len(primes),
        "even_candidates_count": len(even_candidates),
        "odd_candidates_count": len(odd_candidates),
        "even_anchored_results": even_results,
        "odd_reciprocal_results": odd_results,
        "verified_witnesses": witnesses,
    }
    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")

    print(f"Even anchored search (p, q <= {args.p_max}, {len(primes)} odd primes, {len(even_candidates)} even k):")
    for r in even_results:
        if r["even_anchored_pair_count"] > 0:
            sample = [(x["p"], x["q"], x["n_2pq"]) for x in r["pairs"][:5]]
            print(f"  k={r['k']:4d}: {r['even_anchored_pair_count']:3d} pairs (max_q={r['max_prime_in_pairs']}) -> {sample}")
    print("Odd reciprocal search summary (non-empty):")
    for r in odd_results:
        if r["odd_reciprocal_pair_count"] > 0:
            sample = [(x["p"], x["q"], x["n_pq"]) for x in r["pairs"][:4]]
            print(f"  k={r['k']:4d}: {r['odd_reciprocal_pair_count']:3d} pairs (max_q={r['max_prime_in_pairs']}) -> {sample}")
    print("Witness checks:", {name: w["factors"] for name, w in witnesses.items()})


if __name__ == "__main__":
    main()
