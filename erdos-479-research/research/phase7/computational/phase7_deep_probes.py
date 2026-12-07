#!/usr/bin/env python3
"""Phase 7 Deep Computational Probes across Tracks A, B, C, D, E.

Deterministic and bounded exploration. Never claimed as a proof of infinitude.
"""
import json
import math
from pathlib import Path


def factorize(n: int) -> dict[int, int]:
    f: dict[int, int] = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def odd_part(n: int) -> int:
    while n % 2 == 0:
        n //= 2
    return n


def ord_mod(a: int, m: int) -> int | None:
    if m <= 1:
        return 1
    if math.gcd(a, m) != 1:
        return None
    # Factor phi(m) via prime factors of m
    fac = factorize(m)
    phi = 1
    for p, e in fac.items():
        phi *= (p - 1) * (p ** (e - 1))
    d = phi
    for p in factorize(phi):
        while d % p == 0 and pow(a, d // p, m) == 1:
            d //= p
    return d


def lcm(a: int, b: int) -> int:
    return a // math.gcd(a, b) * b


def in_A(k: int, n: int) -> bool:
    if n <= 0:
        return False
    if n == 1:
        return True
    return (pow(2, n, n) - k) % n == 0


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def is_k_remaining(k: int) -> bool:
    if k in (-1, 0, 1):
        return False
    ak = abs(k)
    return (ak & (ak - 1)) != 0


def outside_order_index(n: int) -> int:
    op = odd_part(n)
    if op == 1:
        return 1
    lam = 1
    for p in factorize(op):
        lam = lcm(lam, ord_mod(2, p))
    return lam // math.gcd(lam, n)


def max_excess_chain_len(C: int, n: int) -> tuple[int, list[tuple[int, int]]]:
    op = odd_part(n)
    if op == 1:
        return 0, []
    primes = sorted(factorize(op).keys())
    n_fac = factorize(n)
    C_fac = factorize(C)
    edges = []
    ords = {p: ord_mod(2, p) for p in primes}
    ord_facs = {p: factorize(ords[p]) for p in primes}
    adj: dict[int, list[int]] = {p: [] for p in primes}
    for q in primes:
        for p in primes:
            if ord_facs[p].get(q, 0) > C_fac.get(q, 0) + n_fac.get(q, 0):
                adj[q].append(p)
                edges.append((q, p))
    if not primes:
        return 0, []
    # Longest simple or bounded path (note: excess edge q->p can have cycles? check!)
    # Use DFS up to len(primes)+2 to detect cycles or max simple path
    best = 1
    def dfs(u: int, visited: set[int], depth: int) -> int:
        res = depth
        for v in adj[u]:
            if v in visited:
                return 10**6  # cycle!
            res = max(res, dfs(v, visited | {v}, depth + 1))
        return res
    for q in primes:
        best = max(best, dfs(q, {q}, 1))
    return best, edges


def main() -> None:
    out: dict = {}

    # 1. Track A/D: Odd solutions in A(k) for even k and small k_remaining up to 100000
    N_MAX = 100_000
    track_ad = {}
    for k in list(range(-16, 25)):
        if k == 1:
            continue
        sols = [n for n in range(1, N_MAX + 1) if in_A(k, n)]
        odd_sols = [n for n in sols if n % 2 == 1]
        even_sols = [n for n in sols if n % 2 == 0]
        x_vals = [outside_order_index(n) for n in sols]
        track_ad[str(k)] = {
            "remaining": is_k_remaining(k),
            "count_le_100k": len(sols),
            "odd_count": len(odd_sols),
            "even_count": len(even_sols),
            "odd_sample": odd_sols[:10],
            "even_sample": even_sols[:10],
            "max_X": max(x_vals) if x_vals else 0,
            "sols_sample": sols[:15],
        }
    out["track_ad_summary"] = track_ad

    # 2. Track B: Prime-power gap k = 2 ± p^e (p >= 5, e >= 1) up to |k| <= 500
    gap_cases = []
    N_GAP = 150_000
    for k in range(-300, 305):
        if not is_k_remaining(k):
            continue
        d = abs(2 - k)
        fac = factorize(d)
        if len(fac) == 1:
            p, e = next(iter(fac.items()))
            if p >= 5:
                sols = [n for n in range(2, N_GAP + 1) if in_A(k, n)]
                gap_cases.append({
                    "k": k,
                    "sign": "+" if k > 2 else "-",
                    "p": p,
                    "e": e,
                    "k_mod_6": k % 6,
                    "sols_gt1_le_150k": sols[:12],
                    "count_gt1": len(sols),
                    "X_vals": [outside_order_index(n) for n in sols[:12]],
                })
    few_sol_gaps = [g for g in gap_cases if g["count_gt1"] < 2]
    out["track_b_gap_total_checked"] = len(gap_cases)
    out["track_b_gap_lt2_sols_le_150k"] = few_sol_gaps

    # Check k = 3, 11, 21, 73, 123 specifically up to 300,000
    sporadic = {}
    for k in [3, 7, 11, 13, 19, 21, 23, 25, 27, 29, 31, 73, 123]:
        sols = [n for n in range(2, 300_001) if in_A(k, n)]
        sporadic[str(k)] = {
            "2_minus_k_fac": factorize(abs(2 - k)),
            "k_mod_6": k % 6,
            "sols_gt1_le_300k": sols,
        }
    out["track_b_sporadic"] = sporadic

    # 3. Track B Power Transfer generalization tests:
    # Test c == 5 (mod 6) with q == 3 (mod 4), (2c/q) = 1, (q-1)/2 | m
    transfer_tests = []
    for c in [5, 11, 17, 23, 29, -1, -7, -13, -19]:
        # find primes q <= 200 with q == 3 mod 4, q nmid c, (2c/q) == 1
        good_q = []
        for q in range(7, 200):
            if is_prime(q) and q % 4 == 3 and c % q != 0:
                if pow((2 * c) % q, (q - 1) // 2, q) == 1:
                    good_q.append(q)
        # Test q = 7 (if good) with m = 3*7 = 21, q = 19 (if good) with m = 9*19 = 171,
        # q = 43 (if good) with m = 21*43 = 903
        t_sols = [t for t in range(1, 20_001) if in_A(c, t)]
        tested_m = []
        for q in good_q:
            # check if all prime factors of (q-1)//2 are in {3} or good_q
            half_fac = factorize((q - 1) // 2)
            if all(r == 3 or r in good_q for r in half_fac):
                m = q * ((q - 1) // 2)
                if m <= 2000:
                    ok = all(in_A(c ** m, m * t) for t in t_sols)
                    tested_m.append({"q": q, "m": m, "t_count": len(t_sols), "all_transferred": ok})
        transfer_tests.append({"c": c, "good_q_le_200": good_q[:10], "tested_m": tested_m})
    out["track_b_new_transfer_tests"] = transfer_tests

    # Test negative transfer counterexamples: for c in {3, 5, 6, 7, 10, 12, 14}, does t=2^s occur?
    neg_tests = []
    for c in [2, 3, 4, 5, 6, 7, 10, 12, 14, 15, 20]:
        t_sols = [t for t in range(1, 50_001) if in_A(c, t)]
        pow2_sols = [t for t in t_sols if (t & (t - 1)) == 0]
        # also check m*t in A(-(c^m)) for m=2,3,5
        m_hits = {}
        for m in [2, 3, 5]:
            hits = [m * t for t in t_sols if in_A(-(c ** m), m * t)]
            m_hits[str(m)] = hits
        neg_tests.append({"c": c, "t_count_le_50k": len(t_sols), "pow2_t_in_Ac": pow2_sols, "mt_in_neg_cm": m_hits})
    out["track_b_neg_transfer_probe"] = neg_tests

    # 4. Track C: Check ExcessChain inside A(k) for d = 2, C = 1..6
    excess_hits = []
    for k in range(-20, 25):
        if not is_k_remaining(k):
            continue
        for n in range(2, N_MAX + 1):
            if not in_A(k, n):
                continue
            op = odd_part(n)
            if op <= 1:
                continue
            ord2_op = ord_mod(2, op)
            hlen, edges = max_excess_chain_len(1, n)
            if hlen >= 2:
                # check smallest d such that ord2_op | n^d
                d_min = None
                for d_try in range(1, 5):
                    if (n ** d_try) % ord2_op == 0:
                        d_min = d_try
                        break
                excess_hits.append({
                    "k": k, "n": n, "fac": factorize(n),
                    "ord2_oddPart": ord2_op, "X": outside_order_index(n),
                    "chain_len": hlen, "edges": edges, "min_d_C1": d_min,
                })
    out["track_c_excess_chain_ge2_count"] = len(excess_hits)
    out["track_c_excess_chain_ge2_samples"] = excess_hits[:25]

    # 5. Track E: Reciprocal prime pairs (p, q) with q | 2^p - k and p | 2^q - k (p, q <= 5000)
    primes_5k = [p for p in range(3, 5000) if is_prime(p)]
    pair_hits = {}
    for k in [-7, -5, -3, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 21]:
        hits = []
        for i, p in enumerate(primes_5k):
            val_p = pow(2, p, 1)  # unused
            for q in primes_5k[i + 1:]:
                if (pow(2, p, q) - k) % q == 0 and (pow(2, q, p) - k) % p == 0:
                    hits.append((p, q))
                    if len(hits) >= 10:
                        break
            if len(hits) >= 10:
                break
        pair_hits[str(k)] = hits
    out["track_e_reciprocal_prime_pairs_le_5k"] = pair_hits

    out_path = Path("erdos-479-research/research/phase7/computational/phase7_deep_probes.json")
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Wrote {out_path}")
    print("track_b_gap_total_checked:", out["track_b_gap_total_checked"])
    print("track_b_gap_lt2_sols_le_150k:", len(few_sol_gaps), [g["k"] for g in few_sol_gaps[:20]])
    print("track_c_excess_chain_ge2_count:", out["track_c_excess_chain_ge2_count"])
    print("track_e_reciprocal_prime_pairs:", {k: len(v) for k, v in pair_hits.items()})


if __name__ == "__main__":
    main()
