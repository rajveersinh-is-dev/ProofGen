#!/usr/bin/env python3
"""Phase 8 Track A: Candidate Seed Search, Exact Outside-Order-Index, and Scoring.

Inputs & Ranges:
  - Fixed parameter universe: k in [-60, 60] intersected with K_remaining, plus selected larger
    transfer/gap targets (e.g., 73, 85, 123, -125, 125).
  - Witness scan range: 2 <= n <= N_MAX (default N_MAX = 400_000).
Exact Definitions Used:
  - A(k) = {n >= 1 : n | 2^n - k}. (Also n = 1 is in A(k) for all k; nontrivial means n > 1.)
  - oddPart(n) = n / 2^{v_2(n)}.
  - Lambda(n) = lcm_{p | oddPart(n)} ord_p(2).
  - X(n) = outsideOrderIndex(n) = Lambda(n) / gcd(Lambda(n), n)  [equals ord_{oddPart(n)}(k) for n in A(k)].
  - U(n) = liftingExcess(n) = ord_{oddPart(n)}(2) / Lambda(n).
Assumptions:
  - Purely exact integer arithmetic; no external libraries required.
Reproduction command:
  python research/phase8/computational/seed_search_and_score.py --n-max 400000 --k-max 60
Limitations:
  - Finite scan up to N_MAX only; high witness counts or X(n) growth are observational heuristics,
    never proofs of infinitude.
"""
import argparse
import json
import math
from collections import defaultdict
from pathlib import Path


def is_known_infinite(k: int) -> bool:
    if k in (0, -1, 1):
        return True
    ak = abs(k)
    return ak >= 2 and (ak & (ak - 1)) == 0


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


def mult_order(a: int, m: int) -> int:
    if m == 1:
        return 1
    a %= m
    if math.gcd(a, m) != 1:
        return 0
    facs = factorize(m)
    phi = 1
    for p, e in facs.items():
        phi *= (p - 1) * (p ** (e - 1))
    order = phi
    for p in factorize(phi):
        while order % p == 0 and pow(a, order // p, m) == 1:
            order //= p
    return order


def odd_part(n: int) -> int:
    while n % 2 == 0:
        n //= 2
    return n


def analyze_witness(n: int, k: int) -> dict:
    facs = factorize(n)
    op = odd_part(n)
    odd_primes = sorted(p for p in facs if p != 2)
    lam = 1
    ord2_primes = {}
    ordk_primes = {}
    for p in odd_primes:
        o2 = mult_order(2, p)
        ord2_primes[p] = o2
        lam = math.lcm(lam, o2)
        if k % p != 0:
            ordk_primes[p] = mult_order(k, p)
        else:
            ordk_primes[p] = 0
    x_n = lam // math.gcd(lam, n)
    ord2_op = mult_order(2, op) if op > 1 else 1
    u_n = ord2_op // lam if lam > 0 else 1
    return {
        "n": n,
        "factors": facs,
        "odd_part": op,
        "omega_odd": len(odd_primes),
        "lambda": lam,
        "outside_order_index": x_n,
        "lifting_excess": u_n,
        "ord2_primes": ord2_primes,
        "ordk_primes": ordk_primes,
    }


def transfer_compatibility(k: int) -> dict:
    classes = []
    if k % 6 == 5:
        classes.append("mod_six_eq_5_quad_chain (reaches k^(3^r * prod q_i^a_i) for (2k/q)=+1, (q-1)/2 | m)")
    if k % 2 == 0 and k != 0:
        classes.append("even_base_2pow_and_order_transfer (reaches k^(2^r) and k^m when ord_p(2), ord_p(k) | m)")
    classes.append("odd_prime_LTE_transfer (conditional on p | t in A(k), reaches k^(p^r))")
    if k % 6 in (1, 3):
        classes.append("gap_coprime_six (all n in A(k) have gcd(n,6)=1)")
    return {
        "k_mod_6": k % 6,
        "even": k % 2 == 0,
        "two_sub_k_factors": factorize(abs(2 - k)) if k != 2 else {},
        "applicable_transfers": classes,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--n-max", type=int, default=400_000)
    parser.add_argument("--k-max", type=int, default=60)
    parser.add_argument("--out", default="research/phase8/computational/seed_search_results.json")
    args = parser.parse_args()

    candidates = [k for k in range(-args.k_max, args.k_max + 1) if not is_known_infinite(k)]
    for extra in (73, 85, 123, 125, -125):
        if extra not in candidates and not is_known_infinite(extra):
            candidates.append(extra)
    cand_set = set(candidates)

    witnesses: dict[int, list[int]] = defaultdict(list)
    for n in range(2, args.n_max + 1):
        r = pow(2, n, n)
        # k == r (mod n) => k = r + q * n
        # Find q such that r + q*n in [-k_max, k_max] or extra
        q_min = (-args.k_max - r) // n - 1
        q_max = (args.k_max - r) // n + 1
        for q in range(q_min, q_max + 1):
            kv = r + q * n
            if kv in cand_set:
                witnesses[kv].append(n)
        for extra in (73, 85, 123, 125, -125):
            if (r - extra) % n == 0 and extra not in range(-args.k_max, args.k_max + 1):
                witnesses[extra].append(n)

    records = []
    for k in candidates:
        w_list = sorted(witnesses[k])
        analyzed = [analyze_witness(n, k) for n in w_list[:40]]
        all_x = [analyze_witness(n, k)["outside_order_index"] for n in w_list]
        max_x = max(all_x) if all_x else 0
        distinct_x = len(set(all_x))
        all_primes = sorted({p for n in w_list for p in factorize(n) if p != 2})
        tinfo = transfer_compatibility(k)
        # Heuristic score (strictly observational!)
        transfer_bonus = 20 if (k % 6 == 5 or k % 2 == 0) else 5
        gap_penalty = -10 if (k % 6 in (1, 3) and len(tinfo["two_sub_k_factors"]) == 1) else 0
        score = (
            3.0 * min(len(w_list), 25)
            + 5.0 * distinct_x
            + 2.0 * math.log2(max_x + 1)
            + 1.5 * len(all_primes)
            + transfer_bonus
            + gap_penalty
        )
        records.append({
            "k": k,
            "nontrivial_witnesses_le_nmax": len(w_list),
            "smallest_witnesses": w_list[:15],
            "max_outside_order_index": max_x,
            "distinct_outside_order_indices": distinct_x,
            "distinct_odd_primes_observed": len(all_primes),
            "sample_odd_primes": all_primes[:12],
            "sample_witness_analysis": analyzed[:8],
            "transfer_profile": tinfo,
            "heuristic_score": round(score, 2),
        })

    records.sort(key=lambda r: (-r["heuristic_score"], abs(r["k"])))
    summary = {
        "n_max": args.n_max,
        "k_max": args.k_max,
        "num_candidates": len(records),
        "top_25_candidates": records[:25],
        "fewest_witnesses_candidates": sorted(records, key=lambda r: (r["nontrivial_witnesses_le_nmax"], abs(r["k"])))[:20],
        "small_abs_candidates": [r for r in records if abs(r["k"]) <= 15],
    }
    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"Scanned n <= {args.n_max} across {len(records)} candidates. Top 12 by heuristic score:")
    for r in records[:12]:
        print(
            f"  k={r['k']:4d} | sols={r['nontrivial_witnesses_le_nmax']:3d} | "
            f"maxX={r['max_outside_order_index']:6d} | distX={r['distinct_outside_order_indices']:2d} | "
            f"mod6={r['transfer_profile']['k_mod_6']} | score={r['heuristic_score']:6.2f} | "
            f"w={r['smallest_witnesses'][:6]}"
        )


if __name__ == "__main__":
    main()

