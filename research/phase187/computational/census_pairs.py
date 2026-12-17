#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Phase 187 -- corrected bounded PAIR census for n = 2pq and n = pq.

EVIDENCE ONLY, NEVER PROOF.

This script deliberately does NOT factor 4^p-k (or 2^p-k) completely.
The Phase 125/130 census discarded p whenever that number was not fully
factored; but a hit needs only one prime divisor q in a specified residue
class, so that design was structurally blind to hits (e.g. k=6, p=211:
q=15667 is a hit, yet p=211 was excluded as unfactored).

Here, for every prime q <= QMAX we solve

    base^p == k (mod q),   base = 4 for n=2pq, base = 2 for n=pq,

which gives p modulo ord_q(base) by baby-step giant-step.  Every prime
p < q in that residue class automatically satisfies q | base^p-k.  We
then test the reciprocal condition p | base^q-k directly.  This enumerates
all pair hits with p < q <= QMAX without requiring any factorization.

For each k, H(X) counts pair hits with p <= X and E(X) is the truncated
heuristic expectation

    E(X) = sum_{p <= X, p not| k, k in <base> mod p} omega_p / ord_p(base),

where omega_p = #{prime q: p < q <= QMAX, q | base^p-k}.  We also report
the admissible-p version (ord_p(k)=ord_p(4), gcd(a_p,d_p)=1) and the
Phi(d_p) denominator used by SignedEquidHypFour's mainTermFour.

Bounds are the CLI constants below.  All arithmetic is exact Python int
arithmetic; no floating point enters a divisibility test.
"""
from __future__ import annotations

import argparse
import json
import math
import time
from pathlib import Path

# ---------------------------------------------------------------- bounds
QMAX = 100_000                 # every prime q is searched in (p, QMAX]
X_CHECKPOINTS = [1_000, 3_000, 10_000, 30_000, 100_000]
KS = [2, 3, 6, 10, 12, -2, -6, -10]
VARIANTS = [
    # (name, base, n-form, needs k even?)
    ("even_2pq", 4, "2pq", True),
    ("odd_pq", 2, "pq", False),
]
OUT_JSON = Path(__file__).with_name("census_pairs.json")


# ---------------------------------------------------------------- sieve
def prime_sieve(n: int) -> bytearray:
    """is_prime[0..n], 1-indexed truth values."""
    if n < 2:
        return bytearray(n + 1)
    s = bytearray(b"\x01") * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(n) + 1):
        if s[i]:
            start = i * i
            s[start:n + 1:i] = b"\x00" * (((n - start) // i) + 1)
    return s


def smallest_prime_factors(n: int) -> list[int]:
    spf = list(range(n + 1))
    if n >= 1:
        spf[0] = 0
        spf[1] = 1
    for i in range(2, math.isqrt(n) + 1):
        if spf[i] == i:
            for j in range(i * i, n + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def distinct_prime_factors(m: int, spf: list[int]) -> list[int]:
    out: list[int] = []
    while m > 1:
        r = spf[m]
        out.append(r)
        while m % r == 0:
            m //= r
    return out


def totient_table(n: int) -> list[int]:
    phi = list(range(n + 1))
    for i in range(2, n + 1):
        if phi[i] == i:  # i prime
            for j in range(i, n + 1, i):
                phi[j] -= phi[j] // i
    return phi


# ------------------------------------------------------- orders / dlog
def multiplicative_order(base: int, q: int, fac_qm1: list[int]) -> int:
    d = q - 1
    for r in fac_qm1:
        while d % r == 0 and pow(base, d // r, q) == 1:
            d //= r
    return d


def discrete_log(base: int, target: int, q: int, order: int) -> int | None:
    """x in [0, order) with base^x == target (mod q), or None.

    Deterministic baby-step giant-step; q is prime and order | q-1.
    """
    target %= q
    if order == 1:
        return 0 if target == 1 else None
    if order <= 64:
        x = 1
        for i in range(order):
            if x == target:
                return i
            x = x * base % q
        return None
    m = math.isqrt(order) + 1
    table: dict[int, int] = {}
    e = 1
    for j in range(m):
        if e not in table:
            table[e] = j
        e = e * base % q
    giant_inv = pow(pow(base, m, q), -1, q)
    gamma = target
    for i in range(m + 1):
        j = table.get(gamma)
        if j is not None:
            x = i * m + j
            if x < order and pow(base, x, q) == target:
                return x
        gamma = gamma * giant_inv % q
    return None


# ------------------------------------------------------------- census
def census_variant(k: int, base: int, nform: str, is_prime: bytearray,
                   primes: list[int], order_arr: list[int],
                   phi: list[int]) -> dict:
    """Enumerate all p<q<=QMAX with q|base^p-k; test p|base^q-k."""
    omega = [0] * (QMAX + 1)      # q-divisors of base^p-k, p<q<=QMAX
    a_p = [None] * (QMAX + 1)     # dlog_base(k) mod p, if it exists
    pair_by_p = [0] * (QMAX + 1)  # both congruence conditions
    adm_pair_by_p = [0] * (QMAX + 1)
    A_by_p = [0] * (QMAX + 1)     # direct n | 2^n-k membership
    adm_A_by_p = [0] * (QMAX + 1)

    q_processed = 0
    q_with_solution = 0
    candidate_pairs = 0
    reciprocal_hits = 0
    reciprocal_class_mismatch = 0
    A_hits: list[dict] = []
    pair_nonA_examples: list[dict] = []

    for q in primes:
        if q < 3:
            continue
        q_processed += 1
        d = order_arr[q]
        target = k % q
        if target == 0:
            continue
        # k must lie in the unique subgroup of order d.
        if pow(target, d, q) != 1:
            continue
        p0 = discrete_log(base, target, q, d)
        if p0 is None:
            raise RuntimeError(f"BSGS failed: base={base} k={k} q={q} d={d}")
        a_p[q] = p0
        q_with_solution += 1
        start = p0
        while start < 3:
            start += d
        for p in range(start, q, d):
            if not is_prime[p]:
                continue
            candidate_pairs += 1
            omega[p] += 1
            # q|base^p-k is automatic from p == p0 (mod d).
            if pow(base, q, p) != k % p:
                continue
            reciprocal_hits += 1
            pair_by_p[p] += 1
            d_p = order_arr[p]
            ap = a_p[p]
            if ap is None:
                raise RuntimeError(
                    f"reciprocal hit but no dlog at p: base={base} k={k} p={p} q={q}")
            if q % d_p != ap:
                reciprocal_class_mismatch += 1
            p_adm = (k % p != 0 and math.gcd(ap, d_p) == 1)
            if p_adm:
                adm_pair_by_p[p] += 1
            n = 2 * p * q if nform == "2pq" else p * q
            in_A = (pow(2, n, n) == k % n)
            if in_A:
                A_by_p[p] += 1
                if p_adm:
                    adm_A_by_p[p] += 1
                A_hits.append({
                    "p": p, "q": q, "n": n,
                    "p_admissible": bool(p_adm),
                    "d_p": d_p, "a_p": ap,
                    "q_mod_d_p": q % d_p,
                    "omega_p_at_QMAX_later": None,  # filled below
                })
            elif len(pair_nonA_examples) < 12:
                pair_nonA_examples.append({
                    "p": p, "q": q, "n": n,
                    "two_adic_obstruction": (nform == "2pq" and k % 2 == 1),
                })

    # Per-p records and truncated expectation sums.
    records: list[dict] = []
    for p in primes:
        if p < 3:
            continue
        d = order_arr[p]
        ap = a_p[p]
        in_sub = ap is not None
        adm = bool(p > 2 and k % p != 0 and in_sub and math.gcd(ap, d) == 1)
        records.append({
            "p": p,
            "d": d,
            "phi_d": phi[d],
            "a": ap,
            "in_subgroup": in_sub,
            "admissible": adm,
            "omega": omega[p],
        })

    def sums_at(X: int) -> dict:
        E_ord_elig = 0.0
        E_ord_adm = 0.0
        E_phi_adm = 0.0
        H_pair = 0
        H_A = 0
        H_adm_pair = 0
        H_adm_A = 0
        n_adm = 0
        n_elig = 0
        for r in records:
            if r["p"] > X:
                break
            if r["admissible"]:
                n_adm += 1
                E_ord_adm += r["omega"] / r["d"]
                E_phi_adm += r["omega"] / r["phi_d"]
            if r["p"] != 0 and k % r["p"] != 0 and r["in_subgroup"]:
                n_elig += 1
                E_ord_elig += r["omega"] / r["d"]
            H_pair += pair_by_p[r["p"]]
            H_A += A_by_p[r["p"]]
            H_adm_pair += adm_pair_by_p[r["p"]]
            H_adm_A += adm_A_by_p[r["p"]]
        return {
            "X": X,
            "eligible_p": n_elig,
            "admissible_p": n_adm,
            "H_pair": H_pair,
            "H_A": H_A,
            "H_adm_pair": H_adm_pair,
            "H_adm_A": H_adm_A,
            "E_ord_eligible": E_ord_elig,
            "E_ord_admissible": E_ord_adm,
            "E_phi_admissible": E_phi_adm,
            "ratio_H_A_over_E_ord_eligible":
                (H_A / E_ord_elig) if E_ord_elig else None,
            "ratio_H_A_over_E_phi_admissible":
                (H_A / E_phi_adm) if E_phi_adm else None,
            "ratio_H_adm_A_over_E_ord_admissible":
                (H_adm_A / E_ord_adm) if E_ord_adm else None,
            "ratio_H_adm_A_over_E_phi_admissible":
                (H_adm_A / E_phi_adm) if E_phi_adm else None,
            "half_E_ord_eligible_met":
                (H_A >= 0.5 * E_ord_elig) if E_ord_elig else None,
            "half_E_phi_admissible_met":
                (H_A >= 0.5 * E_phi_adm) if E_phi_adm else None,
        }

    checkpoints = [sums_at(X) for X in X_CHECKPOINTS if X <= QMAX]
    if not checkpoints or checkpoints[-1]["X"] != QMAX:
        checkpoints.append(sums_at(QMAX))

    # Backfill omega at QMAX for listed A hits.
    omega_by_p = {r["p"]: r["omega"] for r in records}
    for h in A_hits:
        h["omega_p_at_QMAX_later"] = omega_by_p[h["p"]]

    return {
        "k": k,
        "base": base,
        "n_form": nform,
        "QMAX": QMAX,
        "q_processed": q_processed,
        "q_with_k_in_subgroup": q_with_solution,
        "candidate_pairs_q_divides": candidate_pairs,
        "reciprocal_pair_hits": reciprocal_hits,
        "reciprocal_class_mismatches": reciprocal_class_mismatch,
        "A_hit_count": len(A_hits),
        "A_hits": A_hits,
        "pair_nonA_examples": pair_nonA_examples,
        "checkpoints": checkpoints,
        "records_saved": False,  # full per-p records are regenerable; keep JSON small
        "records_summary_at_QMAX": {
            "primes_p": len(records),
            "p_with_k_in_subgroup": sum(1 for r in records if r["in_subgroup"]),
            "admissible_p": sum(1 for r in records if r["admissible"]),
            "sum_omega": sum(r["omega"] for r in records),
            "sum_inv_d": sum(1.0 / r["d"] for r in records if r["in_subgroup"]),
            "sum_inv_phi_adm": sum(1.0 / r["phi_d"] for r in records if r["admissible"]),
        },
    }


# --------------------------------------------------------- direct checks
def check_witness(k: int, base: int, nform: str, p: int, q: int,
                  order_arr: list[int]) -> dict:
    d_p = order_arr[p]
    ap = discrete_log(base, k % p, p, d_p) if k % p else None
    n = 2 * p * q if nform == "2pq" else p * q
    return {
        "k": k, "form": nform, "p": p, "q": q, "n": n,
        "q_divides_base_p_minus_k": pow(base, p, q) == k % q,
        "p_divides_base_q_minus_k": pow(base, q, p) == k % p,
        "d_p": d_p, "a_p": ap,
        "q_mod_d_p": q % d_p,
        "class_condition": (ap is not None and q % d_p == ap),
        "n_in_A_direct": pow(2, n, n) == k % n,
    }


def main() -> int:
    global QMAX
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--qmax", type=int, default=QMAX)
    ap.add_argument("--out", type=Path, default=OUT_JSON)
    args = ap.parse_args()

    QMAX = args.qmax
    t0 = time.time()
    print(f"Phase187 corrected pair census: QMAX={QMAX} KS={KS} "
          f"checkpoints={X_CHECKPOINTS}", flush=True)

    is_prime = prime_sieve(QMAX)
    primes = [n for n in range(3, QMAX + 1) if is_prime[n]]
    spf = smallest_prime_factors(QMAX)
    phi = totient_table(QMAX)
    order2 = [0] * (QMAX + 1)
    order4 = [0] * (QMAX + 1)
    for q in primes:
        fac = distinct_prime_factors(q - 1, spf)
        order2[q] = multiplicative_order(2, q, fac)
        order4[q] = multiplicative_order(4, q, fac)
    print(f"precompute done: {len(primes)} odd primes <= {QMAX} "
          f"({time.time()-t0:.1f}s)", flush=True)

    variants_out: list[dict] = []
    for k in KS:
        for name, base, nform, needs_even in VARIANTS:
            if needs_even and k % 2 != 0:
                # Still run it: pair congruences can hold while n=2pq fails
                # the 2-adic condition.  Direct membership keeps them apart.
                pass
            t1 = time.time()
            order_arr = order4 if base == 4 else order2
            res = census_variant(k, base, nform, is_prime, primes,
                                 order_arr, phi)
            res["variant"] = name
            res["seconds"] = round(time.time() - t1, 3)
            variants_out.append(res)
            cp = res["checkpoints"][-1]
            print(f"k={k:>3} {name:>8}: q_sol={res['q_with_k_in_subgroup']:>5} "
                  f"cand={res['candidate_pairs_q_divides']:>7} "
                  f"pairH={cp['H_pair']:>5} AH={cp['H_A']:>4} "
                  f"E_ord={cp['E_ord_eligible']:.3f} "
                  f"E_phi_adm={cp['E_phi_admissible']:.3f} "
                  f"({res['seconds']}s)", flush=True)

    witnesses = [
        check_witness(6, 4, "2pq", 211, 15667, order4),
        check_witness(10, 4, "2pq", 13, 641, order4),
        check_witness(12, 4, "2pq", 239, 263, order4),
        check_witness(2, 2, "pq", 11, 31, order2),
    ]
    parity = {
        "n": 341, "n_factor": "11*31", "k": 2,
        "341_in_A2": pow(2, 341, 341) == 2 % 341,
        "682_in_A2": pow(2, 682, 682) == 2 % 682,
        "682_factor": "2*11*31",
        "pair_check_341": {
            "2^31_mod_11": pow(2, 31, 11), "2^11_mod_31": pow(2, 11, 31)},
        "pair_check_682": {
            "4^31_mod_11": pow(4, 31, 11), "4^11_mod_31": pow(4, 11, 31)},
    }
    n3 = 4_700_063_497
    a3 = {
        "n": n3, "k": 3,
        "factorization": "19*47*5263229",
        "is_pair_form_2pq_or_pq": False,
        "n_in_A3_direct": pow(2, n3, n3) == 3 % n3,
        "known_status": "OEIS A036236 smallest k=3 solution (supplied context)",
        "supplied_note": "censuses below 2e10 see no k=3 solution",
        "consistency_note": (
            "The supplied note is REFUTED for unrestricted A(3): this verified "
            "solution is 4.7e9 < 2e10.  It is only consistent with a census "
            "restricted to a shape that excludes 19*47*5263229 (for example "
            "pair form 2pq or pq).  This script makes no unrestricted census "
            "claim; its k=3 pair search is bounded by QMAX."
        ),
    }

    payload = {
        "phase": 187,
        "label": "EVIDENCE ONLY; bounded computation, never proof",
        "parameters": {
            "QMAX": QMAX,
            "KS": KS,
            "X_CHECKPOINTS": [X for X in X_CHECKPOINTS if X <= QMAX],
            "variants": [
                {"name": n, "base": b, "n_form": f} for n, b, f, _ in VARIANTS
            ],
            "criterion_even_2pq": (
                "n=2pq (p<q odd primes) in A(k) iff k even and "
                "4^q == k (mod p) and 4^p == k (mod q)"),
            "criterion_odd_pq": (
                "n=pq (p<q odd primes) in A(k) iff "
                "2^q == k (mod p) and 2^p == k (mod q)"),
            "expectation": (
                "truncated proxy E(X)=sum_{p<=X,p not|k,k in <base>} "
                "omega_p/ord_p(base), omega_p=#{q: p<q<=QMAX, q|base^p-k}; "
                "also admissible-p versions with 1/ord and 1/phi(ord)"),
        },
        "runtime_seconds": round(time.time() - t0, 3),
        "variants": variants_out,
        "witnesses": witnesses,
        "parity_341_vs_682": parity,
        "k3_known_solution": a3,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=1) + "\n", encoding="utf-8")

    # Compact console summary.
    print("\nWitness checks:", flush=True)
    for w in witnesses:
        print(f"  k={w['k']} {w['form']} ({w['p']},{w['q']}) n={w['n']}: "
              f"q|base^p-k={w['q_divides_base_p_minus_k']} "
              f"p|base^q-k={w['p_divides_base_q_minus_k']} "
              f"class={w['class_condition']} A={w['n_in_A_direct']}", flush=True)
    print(f"\n341 in A(2): {parity['341_in_A2']}; "
          f"682 in A(2): {parity['682_in_A2']}", flush=True)
    print(f"a(3)={n3} in A(3): {a3['n_in_A3_direct']} "
          f"(factor {a3['factorization']}, not pair form)", flush=True)
    print(f"written: {args.out} (runtime {payload['runtime_seconds']}s)", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
