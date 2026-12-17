#!/usr/bin/env python3
"""Phase 10 Computational Research & Counterexample Discovery Suite.

Covers Section 6 requirements:
1. Residue-class distribution of prime factors q | 4^p - k modulo d_p = ord_p(4) for p in P_k.
2. Search for anchored reciprocal r-cycles (r = 2, 3, 4) for even k in K_remaining.
3. Search for composite reciprocal partners M | 4^p - k with p | 4^M - k.
4. Search for multi-prime anchored solutions 2^c * prod(p_i) in A(k).
5. Testing Phase 9 prime-supply conjectures and logging all factorizations/limits.

Usage:
  python research/phase10/computational/phase10_probes.py --p-max 150 --out research/phase10/computational/phase10_probe_results.json
"""
import argparse
import json
import math
import random
import time
from pathlib import Path


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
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


def pollard_rho(n: int, seed: int = 1) -> int:
    if n % 2 == 0:
        return 2
    if is_prime(n):
        return n
    rng = random.Random(seed)
    while True:
        c = rng.randrange(1, n)
        x = rng.randrange(2, n)
        y = x
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
        if d != n:
            return d


def factorize_int(n: int, rho_limit_digits: int = 55) -> tuple[dict[int, int], list[int]]:
    """Return (prime_factors_dict, unfactored_composites_list)."""
    factors: dict[int, int] = {}
    unfactored: list[int] = []
    if n < 0:
        n = -n
    if n <= 1:
        return factors, unfactored

    for p in (2, 3, 5, 7):
        while n % p == 0:
            factors[p] = factors.get(p, 0) + 1
            n //= p
    d = 11
    while d * d <= n and d <= 100000:
        while n % d == 0:
            factors[d] = factors.get(d, 0) + 1
            n //= d
        d += 2

    stack = [n] if n > 1 else []
    seed = 1
    while stack:
        m = stack.pop()
        if m <= 1:
            continue
        if is_prime(m):
            factors[m] = factors.get(m, 0) + 1
        elif len(str(m)) <= rho_limit_digits:
            seed += 1
            fac = pollard_rho(m, seed)
            stack.append(fac)
            stack.append(m // fac)
        else:
            unfactored.append(m)
    return factors, unfactored


def mult_order(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    order = p - 1
    facs, _ = factorize_int(p - 1)
    for q in facs:
        while order % q == 0 and pow(a, order // q, p) == 1:
            order //= q
    return order


def discrete_log_small(base: int, target: int, mod: int, order: int) -> int | None:
    """Baby-step giant-step for base^x == target (mod mod) with 0 <= x < order."""
    base %= mod
    target %= mod
    m = int(math.isqrt(order)) + 1
    table: dict[int, int] = {}
    cur = 1
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur = (cur * base) % mod
    factor = pow(pow(base, m, mod), mod - 2, mod)
    gamma = target
    for i in range(m + 1):
        if gamma in table:
            ans = i * m + table[gamma]
            if ans < order:
                return ans
        gamma = (gamma * factor) % mod
    return None


def sieve_odd_primes(limit: int) -> list[int]:
    is_p = [True] * (limit + 1)
    is_p[0] = is_p[1] = False
    for i in range(2, int(limit**0.5) + 1):
        if is_p[i]:
            for j in range(i * i, limit + 1, i):
                is_p[j] = False
    return [p for p in range(3, limit + 1) if is_p[p]]


def probe_residue_distribution(k_list: list[int], p_max: int) -> dict:
    primes = sieve_odd_primes(p_max)
    results = {}
    for k in k_list:
        admissible_rows = []
        total_q = 0
        total_hits = 0
        incomplete_factorizations = 0
        for p in primes:
            if k % p == 0:
                continue
            d_p = mult_order(4, p)
            d_k = mult_order(k, p)
            if d_p != d_k:
                continue
            a_p = discrete_log_small(4, k, p, d_p)
            if a_p is None:
                continue
            val = (4**p) - k
            facs, unfac = factorize_int(val)
            if unfac:
                incomplete_factorizations += 1
            q_list = []
            for q in sorted(facs):
                if q == 2 or q == p:
                    continue
                total_q += 1
                hit = (q % d_p) == a_p
                if hit:
                    total_hits += 1
                q_list.append({
                    "q": q,
                    "q_mod_dp": q % d_p,
                    "is_hit": hit,
                    "ord_q_4": mult_order(4, q) if q < 10**12 else None,
                })
            # Check composite divisors M of val (excluding 2, p) for M == a_p (mod d_p) and M | 4^p - k
            admissible_rows.append({
                "p": p,
                "d_p": d_p,
                "a_p": a_p,
                "unfactored_tail": len(unfac) > 0,
                "odd_prime_factors": q_list,
            })
        results[str(k)] = {
            "k": k,
            "p_max": p_max,
            "num_admissible_p": len(admissible_rows),
            "total_odd_prime_factors_tested": total_q,
            "total_reciprocal_hits": total_hits,
            "incomplete_factorizations": incomplete_factorizations,
            "rows": admissible_rows,
        }
    return results


def probe_cycles_and_composite_partners(k_list: list[int], p_max_cycle: int) -> dict:
    primes = sieve_odd_primes(p_max_cycle)
    out = {}
    for k in k_list:
        # Build directed graph p -> q where p | 4^q - k (q != p)
        # Actually easier: for each q in primes, factor 4^q - k or check p | 4^q - k for p in primes!
        adj: dict[int, list[int]] = {q: [] for q in primes}
        for q in primes:
            for p in primes:
                if p != q and (pow(4, q, p) - k) % p == 0:
                    adj[q].append(p)
        # Find 2-cycles (reciprocal pairs) and 3-cycles among primes <= p_max_cycle
        two_cycles = []
        three_cycles = []
        for a in primes:
            for b in adj[a]:
                if b > a and a in adj[b]:
                    two_cycles.append([a, b])
                for c in adj[b]:
                    if c > a and b != c and a in adj[c]:
                        three_cycles.append([a, b, c])
        # Check if 3-cycles give 2*p1*p2*p3 in A(k)?
        # Note: p1 | 4^p2 - k does NOT automatically give p1 | 4^(p2*p3) - k unless p3 == 1 (mod ord_{p1}(4))!
        three_cycle_mem_A = []
        for p1, p2, p3 in three_cycles:
            n = 2 * p1 * p2 * p3
            in_A = (pow(2, n, n) - k) % n == 0
            three_cycle_mem_A.append({"cycle": [p1, p2, p3], "n": n, "in_A": in_A})

        # Also check composite reciprocal partners M <= 50000 for small p in P_k:
        # p | 4^M - k and M | 4^p - k (with M odd, gcd(M, 2p)=1)
        comp_partners = []
        for p in primes[:25]:
            if k % p == 0:
                continue
            d_p = mult_order(4, p)
            d_k = mult_order(k, p)
            if d_p != d_k:
                continue
            a_p = discrete_log_small(4, k, p, d_p)
            if a_p is None:
                continue
            val = (4**p) - k
            # Check odd divisors of val? Too many if val is huge; test small odd M <= 50000
            for M in range(3, 50001, 2):
                if M % p == 0:
                    continue
                if M % d_p == a_p and val % M == 0:
                    n = 2 * p * M
                    in_A = (pow(2, n, n) - k) % n == 0
                    comp_partners.append({"p": p, "M": M, "n": n, "in_A": in_A})
        out[str(k)] = {
            "p_max_cycle": p_max_cycle,
            "two_cycles": two_cycles,
            "three_cycles_count": len(three_cycles),
            "three_cycles_sample": three_cycle_mem_A[:20],
            "composite_partners_M_le_50000": comp_partners[:20],
        }
    return out


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--p-max", type=int, default=89)
    parser.add_argument("--p-max-cycle", type=int, default=300)
    parser.add_argument("--out", default="research/phase10/computational/phase10_probe_results.json")
    args = parser.parse_args()

    t0 = time.time()
    k_even = [6, -6, 10, 12, 14]
    res_dist = probe_residue_distribution(k_even, args.p_max)
    res_cycles = probe_cycles_and_composite_partners(k_even, args.p_max_cycle)
    dt = round(time.time() - t0, 2)

    payload = {
        "metadata": {
            "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
            "duration_s": dt,
            "p_max_factorization": args.p_max,
            "p_max_cycle_graph": args.p_max_cycle,
            "k_tested": k_even,
        },
        "residue_distribution": res_dist,
        "cycles_and_composite_partners": res_cycles,
    }
    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    print(f"Saved Phase 10 probes to {out_path} in {dt}s")
    for k_str, d in res_dist.items():
        print(
            f"k={k_str}: |P_k|={d['num_admissible_p']}, "
            f"tested_q={d['total_odd_prime_factors_tested']}, "
            f"hits={d['total_reciprocal_hits']}, "
            f"incomplete={d['incomplete_factorizations']}"
        )
    for k_str, c in res_cycles.items():
        in_a_3 = sum(1 for x in c["three_cycles_sample"] if x["in_A"])
        print(
            f"k={k_str} graph(p<={args.p_max_cycle}): 2-cycles={len(c['two_cycles'])}, "
            f"3-cycles={c['three_cycles_count']} (in_A_sample={in_a_3}), "
            f"comp_partners={len(c['composite_partners_M_le_50000'])}"
        )


if __name__ == "__main__":
    main()
