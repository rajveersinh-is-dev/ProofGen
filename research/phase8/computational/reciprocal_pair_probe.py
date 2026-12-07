#!/usr/bin/env python3
"""Phase 8 Track C: Reciprocal-Prime Pair Search & Legendre Constraint Probe.

Inputs & Ranges:
  - Fixed k candidates: [-30, 30] intersected with K_remaining, plus 53, -54, 73, 123.
  - Prime range for reciprocal pairs (p, q): odd primes p, q <= P_MAX (default 5000).
Exact Definitions Used:
  - Reciprocal pair for k: distinct odd primes p, q such that q | 2^p - k and p | 2^q - k.
    (Note: if both hold, then 2^(pq) === 2^p === k (mod q) and 2^(pq) === 2^q === k (mod p),
    so p*q in A(k)! Cf. Phase 6 trackF_pair_mem_A.)
  - Legendre condition: ((2k) / p) = (2k)^((p-1)/2) mod p == 1.
Assumptions:
  - Checks whether Legendre ((2k)/p) = 1 is merely necessary or ever sufficient, and searches
    for counterexamples where ((2k)/p) = ((2k)/q) = 1 and q | 2^p - k yet p !| 2^q - k (or p*q not in A(k)).
Reproduction command:
  python research/phase8/computational/reciprocal_pair_probe.py --p-max 5000
Limitations:
  - Finite prime range p, q <= 5000; checks exact divisibility and Legendre symbols.
"""
import argparse
import json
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


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--p-max", type=int, default=3000)
    parser.add_argument("--out", default="research/phase8/computational/reciprocal_pair_results.json")
    args = parser.parse_args()

    primes = sieve_odd_primes(args.p_max)
    p_set = set(primes)
    # Precompute 2^p mod q for all p, q in primes? Better: for each q, compute pow(2, p, q) and store k === pow(2,p,q) mod q.
    # Actually for fixed small k list, checking (pow(2, p, q) - k) % q == 0 is very fast if we filter by k!
    ks = [k for k in range(-30, 31) if not is_known_infinite(k)] + [34, 53, -54, 73, 123]
    ks = sorted(set(ks), key=lambda x: (abs(x), -x))

    # For each k, find primes q | 2^p - k among p <= p_max, q <= p_max:
    # Even faster: iterate q in primes: compute period ord_q(2) and values 2^p mod q for p in primes!
    # If (2^p - k) % q == 0, record edge p -> q (meaning q | 2^p - k).
    results_by_k = []
    counterexamples = []
    for k in ks:
        # Check which primes q in primes satisfy ((2k)/q) == 1 (or 0)
        edges: dict[int, list[int]] = {p: [] for p in primes}
        leg_one_count = 0
        for q in primes:
            if (2 * k) % q == 0:
                continue
            if pow((2 * k) % q, (q - 1) // 2, q) != 1:
                continue
            leg_one_count += 1
            k_mod = k % q
            for p in primes:
                if p != q and pow(2, p, q) == k_mod:
                    edges[p].append(q)
        pairs = []
        one_way_with_leg = 0
        for p, qs in edges.items():
            for q in qs:
                one_way_with_leg += 1
                if p < q and p in edges[q]:
                    pairs.append((p, q, p * q))
                elif len(counterexamples) < 15 and p not in edges[q]:
                    # Both p and q satisfy Legendre(2k/r)=1, q | 2^p - k, yet p !| 2^q - k!
                    if (2 * k) % p != 0 and pow((2 * k) % p, (p - 1) // 2, p) == 1:
                        counterexamples.append({
                            "k": k, "p": p, "q": q,
                            "q_dvd_2p_sub_k": True,
                            "p_dvd_2q_sub_k": False,
                            "leg_2k_p": 1, "leg_2k_q": 1,
                            "pq_in_Ak": (pow(2, p * q, p * q) - k) % (p * q) == 0,
                        })
        results_by_k.append({
            "k": k,
            "primes_with_leg_eq_1": leg_one_count,
            "reciprocal_pairs_count": len(pairs),
            "reciprocal_pairs": pairs[:10],
        })

    nonempty = [r for r in results_by_k if r["reciprocal_pairs_count"] > 0]
    out = {
        "p_max": args.p_max,
        "num_primes": len(primes),
        "num_k_tested": len(ks),
        "k_with_reciprocal_pairs": nonempty,
        "legendre_sufficiency_counterexamples": counterexamples,
    }
    Path(args.out).write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Tested {len(ks)} k values across {len(primes)} odd primes <= {args.p_max}.")
    print(f"Found {len(nonempty)} k values with reciprocal pairs:")
    for r in nonempty:
        print(f"  k={r['k']:4d}: {r['reciprocal_pairs_count']} pairs -> {r['reciprocal_pairs'][:5]}")
    print(f"Counterexamples where ((2k)/p)=((2k)/q)=1 and q|2^p-k but p!|2^q-k: {len(counterexamples)} recorded.")


if __name__ == "__main__":
    main()

