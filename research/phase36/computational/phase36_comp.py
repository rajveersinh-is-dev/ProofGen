#!/usr/bin/env python3
"""Phase 36 (S1) composite-hit census, base 4, truncated. [COMPUTED truncated]

Composite supply (Phase 13 `carmichael_divisor_mem_A`,
ProofGen/Erdos479/Phase13FactorizedTarget.lean): for even k, admissible
prime p (admLeFour: ord_p(4) = ord_p(k), p does not divide k), if odd
squarefree M > 1, coprime to p, M | 4^p - k, M == a_p (mod d_p =
ord_p(4)), and for every prime r | M, r - 1 | M - 1 (Carmichael/Korselt),
then 2*p*M in A(k).  Prime hits (M = q prime) are the Phase 29 nu_p;
composite M (2+ prime factors) are new supply beyond prime hits.

This script reuses the Phase 29 / Phase 22 marking machinery
(research/phase29/computational/phase29_htad.py): for each odd prime
q <= QMAX, D = ord_q(4) and the solution a of 4^a == k (mod q) in <4>
give q | 4^p - k iff p == a (mod D), swept as an arithmetic progression
over admissible p <= XMAX.  From the resulting hit lists it forms, per
admissible p,

    B_Q(p) = {prime q : p < q <= Q, q | 4^p - k, q does not divide d_p}
             [COMPUTED truncated]

(the condition q -| d_p is in fact vacuous here: d_p | p-1, so
d_p <= p-1 < q; it is kept in the code for definitional fidelity) and
enumerates squarefree products M of subsets of B_Q(p) with

    |subset| <= 5 if omega_p^Q = |B_Q(p)| <= 10, else |subset| <= 4,

odd (automatic: q > p > 2), coprime to p (automatic: q != p), with the
Carmichael condition forall r in subset: r-1 | M-1, and
M == a_p (mod d_p).  It counts

    nu^comp_p(Q) = #{such M with >= 2 prime factors}   [COMPUTED truncated]
    nu^tot_p(Q)  = nu_p^Q (prime hits, Phase 29) + nu^comp_p(Q),

and reports sums over admissible p <= X at checkpoints X crossed with
Q stages {10^5, 10^6, 10^7} (capped by QMAX), the number of p with
nu^comp_p > 0, the number of such p with nu_p^Q = 0 ("new p" at the
same truncation Q), comparison scales sum_p 2^{omega_p^Q}/phi(d_p) and
sum_p #{Carmichael subsets}/phi(d_p), and the smallest composite hits
(p, M).  Every counted composite M is re-verified directly:
pow(4, p, q) == k % q for each prime factor q, the Carmichael and
congruence conditions by divisibility, and
pow(2, 2*p*M, 2*p*M) == k % (2*p*M) (the defining condition for
2*p*M in A(k), k > 0).

Truncation: [COMPUTED truncated].  Missing prime divisors q > Q (and
subsets of size above the limit) can only add further qualifying M, so
every nu^comp_p^Q counted here is <= the true nu^comp_p: these are
lower bounds.  Likewise omega_p^Q <= omega_p, nu_p^Q <= nu_p.
Classification "new p" (nu^comp_p^Q > 0 and nu_p^Q = 0) is at the same
truncation Q: a prime hit with q > Q at the same p is not excluded, so
the true-new-p count is <= the truncated-new-p count, while each
truncated composite hit itself is a genuine M with 2*p*M in A(k).

Two prime factors can never satisfy the Carmichael condition: for
distinct primes r, s, r*s-1 mod (r-1) is s-1 and mod (s-1) is r-1, so
r-1 | s-1 and s-1 | r-1 would force r = s.  The enumeration nevertheless
checks size-2 subsets explicitly (expected count 0), so composite hits
must have >= 3 prime factors (as for Carmichael numbers).

Cross-validation (nonzero exit on any failure):
  * admissible counts and S(X) = sum 1/phi(d_p) at every Phase 20
    checkpoint X <= XMAX vs research/phase20/computational/
    phase20_reciprocal_attack.json, for k in {36, 18, 10} (Phase 20 has
    no a=4, k=6 track; k=6 is validated by the small-p brute check);
  * independent brute-force admissibility (orders by direct cycle
    iteration) for all p <= 2000, all four k;
  * direct pow(4, p, q) enumeration for admissible p <= 500 over all
    odd primes q <= CROSSCHECK_Q (default 10^6) vs the marking sieve;
  * every marking hit q <= QMAX (all p) re-checked by pow(4, p, q).

Standard library only.  Defaults reproduce the delivered JSON:
k in {36, 18, 10, 6}, XMAX = 10^6, QMAX = 10^7.
"""
from __future__ import annotations

import argparse
import bisect
import itertools
import json
import math
import time
from pathlib import Path

KS: list[int] = [36, 18, 10, 6]
DEFAULT_XMAX = 1_000_000
DEFAULT_QMAX = 10 ** 7
DIRECT_D_LIMIT = 4096          # ord_q(4) below this: enumerate <4> directly
DEFAULT_CROSSCHECK_P_MAX = 500
DEFAULT_CROSSCHECK_Q = 1_000_000
BRUTE_ADM_P_MAX = 2000
CHECKPOINTS: list[int] = [1000, 10000, 50000, 100000, 200000, 500000, 1000000]
Q_STAGES: list[int] = [100000, 1000000, 10000000]
SMALL_OMEGA_MAX = 10           # omega <= this: subsets up to size 5 ...
LIMIT_SMALL = 5
LIMIT_LARGE = 4                # ... else subsets up to size 4
PHASE20_JSON = "phase20_reciprocal_attack.json"
TRUNC_LABEL = "[COMPUTED truncated]"
MAX_STORED_COMPOSITE_HITS = 2000
MAX_STORED_PRIME_HITS = 1000
MAX_STORED_CARM_ONLY = 200


# --------------------------------------------------------------------- sieve
def sieve_primes(n: int) -> list[int]:
    if n < 2:
        return []
    s = bytearray(b"\x01") * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(n) + 1):
        if s[i]:
            start = i * i
            s[start:n + 1:i] = b"\x00" * (((n - start) // i) + 1)
    return [i for i in range(2, n + 1) if s[i]]


# --------------------------------------------------------- small factoring
def factor_small(n: int, primes: list[int]) -> dict[int, int]:
    out: dict[int, int] = {}
    x = n
    for q in primes:
        if q * q > x:
            break
        if x % q == 0:
            c = 0
            while x % q == 0:
                x //= q
                c += 1
            out[q] = c
    if x > 1:
        out[x] = out.get(x, 0) + 1
    return out


def totient(n: int, primes: list[int]) -> int:
    if n <= 1:
        return 1
    result = n
    for q in factor_small(n, primes):
        result = result // q * (q - 1)
    return result


def order_mod_prime(a: int, p: int, fac_pminus1: dict[int, int]) -> int:
    """Multiplicative order of a modulo prime p, given factorization of p-1."""
    a %= p
    d = p - 1
    for q, e in fac_pminus1.items():
        for _ in range(e):
            if pow(a, d // q, p) == 1:
                d //= q
    return d


def bsgs(base: int, target: int, mod: int, d: int) -> int | None:
    """Smallest x in [0, d) with base^x == target (mod mod), or None."""
    base %= mod
    target %= mod
    if d == 1:
        return 0 if target == 1 else None
    m = math.isqrt(d) + 1
    table: dict[int, int] = {}
    val = 1
    for j in range(m):
        if val not in table:
            table[val] = j
        val = val * base % mod
    inv_factor = pow(pow(base, m, mod), mod - 2, mod)
    cur = target
    for i in range(m + 1):
        j = table.get(cur)
        if j is not None:
            x = i * m + j
            if x < d and pow(base, x, mod) == target:
                return x
        cur = cur * inv_factor % mod
    return None


# ------------------------------------------------------------- admissible set
def compute_admissible(xmax: int, primes_all: list[int], ks: list[int]):
    """Return (adm_by_k, failures, failure_notes); identical to Phase 17/22/29."""
    adm_by_k: dict[int, list[dict]] = {k: [] for k in ks}
    failures = 0
    notes: list[str] = []
    primes_le = [p for p in primes_all if p <= xmax]
    fac_pm1 = {p: factor_small(p - 1, primes_all) for p in primes_le if p > 2}
    ord4_by_p: dict[int, int] = {}
    for p in primes_le:
        if p <= 2:
            continue
        ord4_by_p[p] = order_mod_prime(4, p, fac_pm1[p])
    for k in ks:
        for p in primes_le:
            if p <= 2 or k % p == 0:
                continue
            d4 = ord4_by_p[p]
            dk = order_mod_prime(k % p, p, fac_pm1[p])
            if dk != d4:
                continue
            a = bsgs(4, k % p, p, d4)
            if a is None or pow(4, a, p) != k % p or math.gcd(a, d4) != 1:
                failures += 1
                notes.append(f"a_p verification failed k={k} p={p} a={a} d={d4}")
                continue
            adm_by_k[k].append({"p": p, "d": d4, "a": a, "phi": totient(d4, primes_all)})
    return adm_by_k, failures, notes


def brute_adm_small(adm_by_k, primes_all, ks, p_max):
    """Independent admissibility by direct cycle iteration for p <= p_max."""
    checked = {}
    mismatches = []
    for k in ks:
        brute = []
        for p in primes_all:
            if p > p_max:
                break
            if p <= 2 or k % p == 0:
                continue
            cur, d4 = 1 % p, p - 1
            for t in range(1, p):
                cur = cur * 4 % p
                if cur == 1:
                    d4 = t
                    break
            cur, dk = 1 % p, p - 1
            for t in range(1, p):
                cur = cur * (k % p) % p
                if cur == 1:
                    dk = t
                    break
            if dk != d4:
                continue
            cur, a_found = 1 % p, None
            for t in range(d4):
                if cur == k % p:
                    a_found = t
                    break
                cur = cur * 4 % p
            if a_found is None:
                mismatches.append({"k": k, "p": p, "issue": "no discrete log"})
                continue
            brute.append({"p": p, "d": d4, "a": a_found})
        sieve = [{"p": r["p"], "d": r["d"], "a": r["a"]}
                 for r in adm_by_k[k] if r["p"] <= p_max]
        checked[str(k)] = {"brute_count": len(brute), "sieve_count": len(sieve),
                           "match": brute == sieve}
        if brute != sieve:
            mismatches.append({"k": k, "brute_sample": brute[:5],
                               "sieve_sample": sieve[:5]})
    return {"p_max": p_max, "per_k": checked, "mismatches": mismatches}


# ------------------------------------------- fused DLP marking + AP sweep
def compute_dlp_and_hits(xmax: int, qmax: int, primes_all: list[int],
                         adm_by_k, ks):
    """hits[k][p] = sorted list of odd primes q <= qmax with q | 4^p - k.

    Copied from Phase 29 (single ascending-q pass, shared baby-step table
    when at least one k lies in <4> mod q)."""
    hits: dict[int, dict[int, list[int]]] = {
        k: {rec["p"]: [] for rec in adm_by_k[k]} for k in ks
    }
    adm_bool: dict[int, bytearray] = {}
    for k in ks:
        flags = bytearray(xmax + 1)
        for rec in adm_by_k[k]:
            flags[rec["p"]] = 1
        adm_bool[k] = flags
    primes_trial = [q for q in primes_all if 3 <= q <= qmax]
    stats = {"primes_processed": 0, "primes_with_solution": 0,
             "solution_pairs": 0, "total_hits": 0, "max_q_with_hit": 0}
    for qi, q in enumerate(primes_trial):
        if qi % 100000 == 0:
            print(f"  DLP+sweep: q index {qi}/{len(primes_trial)} (q={q})", flush=True)
        stats["primes_processed"] += 1
        D = order_mod_prime(4, q, factor_small(q - 1, primes_all))
        succ: list[tuple[int, int]] = []
        for k in ks:
            h = k % q
            if h != 0 and pow(h, D, q) == 1:
                succ.append((k, h))
        if not succ:
            continue
        solutions: dict[int, int] = {}
        if D <= DIRECT_D_LIMIT:
            table: dict[int, int] = {}
            val = 1
            for e in range(D):
                if val not in table:
                    table[val] = e
                val = val * 4 % q
            for k, h in succ:
                a = table.get(h)
                if a is not None:
                    solutions[k] = a
        else:
            m = math.isqrt(D) + 1
            baby: dict[int, int] = {}
            val = 1
            for j in range(m):
                if val not in baby:
                    baby[val] = j
                val = val * 4 % q
            inv_factor = pow(pow(4, m, q), q - 2, q)
            for k, h in succ:
                cur = h
                found = None
                for i in range(m + 1):
                    j = baby.get(cur)
                    if j is not None:
                        cand = i * m + j
                        if cand < D and pow(4, cand, q) == h:
                            found = cand
                            break
                    cur = cur * inv_factor % q
                if found is not None:
                    solutions[k] = found
        if not solutions:
            continue
        stats["primes_with_solution"] += 1
        stats["solution_pairs"] += len(solutions)
        for k, a in solutions.items():
            flags = adm_bool[k]
            hitdict = hits[k]
            start = a
            if start < 3:
                start += D * ((3 - start + D - 1) // D)
            cnt = 0
            for pcand in range(start, xmax + 1, D):
                if flags[pcand]:
                    hitdict[pcand].append(q)
                    cnt += 1
            if cnt:
                stats["total_hits"] += cnt
                if q > stats["max_q_with_hit"]:
                    stats["max_q_with_hit"] = q
    return hits, stats


# ------------------------------------------------------------ direct checks
def crosscheck_direct(adm_by_k, hits, xmax, ks, crosscheck_p_max, crosscheck_q,
                      primes_all):
    """Direct powmod enumeration for admissible p <= crosscheck_p_max,
    over odd primes q <= crosscheck_q, vs the marking sieve."""
    if crosscheck_p_max <= 0:
        return {"checked_pairs": 0, "hit_mismatches": []}
    odd_primes = [q for q in primes_all if 3 <= q <= crosscheck_q]
    checked = 0
    mismatches: list[dict] = []
    t_begin = time.time()
    for k in ks:
        for rec in adm_by_k[k]:
            p = rec["p"]
            if p > crosscheck_p_max or p > xmax:
                continue
            checked += 1
            if checked % 20 == 1:
                print(f"  direct cross-check pair {checked} (k={k}, p={p}, "
                      f"{time.time() - t_begin:.1f}s)", flush=True)
            direct = [q for q in odd_primes if pow(4, p, q) == k % q]
            sieve_hits = [q for q in hits[k][p] if q <= crosscheck_q]
            if direct != sieve_hits:
                mismatches.append({"k": k, "p": p,
                                   "sieve": sieve_hits, "direct": direct})
    return {"checked_pairs": checked, "hit_mismatches": mismatches,
            "crosscheck_q": crosscheck_q}


def hit_soundness_all(adm_by_k, hits, ks):
    """Every sieve hit (all p <= XMAX, q <= QMAX) satisfies pow(4,p,q)==k%q."""
    checked = 0
    mismatches = []
    for k in ks:
        for rec in adm_by_k[k]:
            p = rec["p"]
            for q in hits[k][p]:
                checked += 1
                if pow(4, p, q) != k % q:
                    mismatches.append({"k": k, "p": p, "q": q})
                    if len(mismatches) > 20:
                        return {"checked_hits": checked,
                                "mismatch_count_sample": mismatches}
    return {"checked_hits": checked, "mismatch_count_sample": mismatches}


def ratio(num, den):
    return (num / den) if den else None


# --------------------------------------------------------------------- main
def main() -> int:
    ap = argparse.ArgumentParser(description="Phase 36 composite-hit census (base 4, truncated).")
    ap.add_argument("--xmax", type=int, default=DEFAULT_XMAX)
    ap.add_argument("--qmax", type=int, default=DEFAULT_QMAX)
    ap.add_argument("--crosscheck-p-max", type=int, default=DEFAULT_CROSSCHECK_P_MAX)
    ap.add_argument("--crosscheck-q", type=int, default=DEFAULT_CROSSCHECK_Q)
    ap.add_argument("--out", type=Path, default=None)
    args = ap.parse_args()

    t0 = time.time()
    xmax, qmax = args.xmax, args.qmax
    crosscheck_q = min(args.crosscheck_q, qmax)
    checkpoints = [c for c in CHECKPOINTS if c <= xmax]
    if not checkpoints or checkpoints[-1] != xmax:
        checkpoints.append(xmax)
    q_stages = sorted({q for q in Q_STAGES if q <= qmax} | {qmax})
    ti_max = q_stages.index(qmax)
    out_path = args.out or (Path(__file__).resolve().parent / "phase36_comp.json")
    research_root = Path(__file__).resolve().parents[2]
    phase20_path = research_root / "phase20" / "computational" / PHASE20_JSON

    print(f"Phase 36 composite-hit census: k in {KS}, X_MAX={xmax}, QMAX={qmax}, "
          f"checkpoints={checkpoints}, Q stages={q_stages}, "
          f"crosscheck p<={args.crosscheck_p_max} q<={crosscheck_q}", flush=True)
    primes_all = sieve_primes(max(xmax, qmax))
    print(f"primes up to {max(xmax, qmax)}: {len(primes_all)} "
          f"({time.time() - t0:.1f}s)", flush=True)

    adm_by_k, adm_failures, adm_notes = compute_admissible(xmax, primes_all, KS)
    failures: list[str] = list(adm_notes)
    for k in KS:
        print(f"k={k}: admissible count <= {xmax}: {len(adm_by_k[k])} "
              f"({time.time() - t0:.1f}s)", flush=True)

    brute = brute_adm_small(adm_by_k, primes_all, KS, BRUTE_ADM_P_MAX)
    if brute["mismatches"]:
        failures.append(f"brute small-p admissibility mismatches: "
                        f"{len(brute['mismatches'])}")
    print(f"brute adm check p<={BRUTE_ADM_P_MAX}: {brute['per_k']} "
          f"({time.time() - t0:.1f}s)", flush=True)

    print("fused DLP precompute + trial sweep over q <= QMAX ...", flush=True)
    hits, dlp_stats = compute_dlp_and_hits(xmax, qmax, primes_all, adm_by_k, KS)
    print(f"DLP+sweep done: {dlp_stats} ({time.time() - t0:.1f}s)", flush=True)

    sound = hit_soundness_all(adm_by_k, hits, KS)
    if sound["mismatch_count_sample"]:
        failures.append(f"hit soundness mismatches: {sound['mismatch_count_sample'][:3]}")
    print(f"hit soundness: {sound['checked_hits']} hits checked, "
          f"{len(sound['mismatch_count_sample'])} mismatches "
          f"({time.time() - t0:.1f}s)", flush=True)

    print(f"cross-check vs direct powmod for p <= {args.crosscheck_p_max}, "
          f"q <= {crosscheck_q} ...", flush=True)
    cross = crosscheck_direct(adm_by_k, hits, xmax, KS,
                              args.crosscheck_p_max, crosscheck_q, primes_all)
    if cross["hit_mismatches"]:
        failures.append(f"trial sieve cross-check hit mismatches: "
                        f"{len(cross['hit_mismatches'])}")
    print(f"cross-check: {cross['checked_pairs']} pairs, "
          f"{len(cross['hit_mismatches'])} hit mismatches "
          f"({time.time() - t0:.1f}s)", flush=True)

    # ---------------- per-p composite enumeration ---------------------------
    print("composite subset enumeration per admissible p ...", flush=True)
    n_x, n_t = len(checkpoints), len(q_stages)
    per_k: dict[str, dict] = {}
    overall_max_omega = 0
    overall_max_enumerated_per_p = 0

    for k in KS:
        def new_cell() -> dict:
            return {"adm": 0, "S": 0.0, "omega_sum": 0, "Main_Q": 0.0,
                    "nu_prime": 0, "nu_comp": 0, "nu_tot": 0,
                    "enum_ge2": 0, "carm_ge2": 0, "mod_ge2": 0,
                    "comp2": 0, "comp3": 0, "comp4": 0, "comp5": 0,
                    "carm2": 0, "carm3": 0, "carm4": 0, "carm5": 0,
                    "n_p_prime_pos": 0, "n_p_comp_pos": 0,
                    "n_p_new": 0, "n_p_both": 0,
                    "n_p_omega_ge2": 0, "n_p_omega_ge3": 0,
                    "n_p_omega_ge4": 0, "n_p_omega_ge5": 0,
                    "n_p_size_truncated": 0,
                    "scale_2omega_phi": 0.0, "scale_ge2_phi": 0.0,
                    "scale_carm_phi": 0.0}
        cells = [[new_cell() for _ in range(n_t)] for _ in range(n_x)]
        comp_hits_all: list[dict] = []      # at QMAX, in (p, subset) order
        carm_only: list[dict] = []          # Carmichael but not mod, at QMAX
        prime_hits_qmax: list[dict] = []    # at QMAX
        omega_hist_qmax: dict[int, int] = {}
        max_omega_k = 0

        for rec in adm_by_k[k]:
            p, d, a, phi = rec["p"], rec["d"], rec["a"], rec["phi"]
            hit_qs = hits[k][p]
            if hit_qs != sorted(hit_qs):
                failures.append(f"hits not sorted k={k} p={p}")
            # B_QMAX(p), ascending; B_Q for Q < QMAX are prefixes by q.
            b_all = [q for q in hit_qs if q > p and d % q != 0]
            omega_all = len(b_all)
            max_omega_k = max(max_omega_k, omega_all)
            overall_max_omega = max(overall_max_omega, omega_all)
            omega_hist_qmax[omega_all] = omega_hist_qmax.get(omega_all, 0) + 1
            a_mod = a % d if d > 0 else 0

            per_stage = []  # per Q stage aggregates for this p
            for ti, Q in enumerate(q_stages):
                B = b_all if Q == qmax else [q for q in b_all if q <= Q]
                omega = len(B)
                prime_qs = [q for q in B if q % d == a_mod] if d > 1 else list(B)
                # note: d == 1 => every q % 1 == 0 == a_mod, handled above too;
                # the d > 1 branch and else branch agree, kept explicit.
                if d == 1:
                    prime_qs = list(B)
                nu_prime = len(prime_qs)
                limit = LIMIT_SMALL if omega <= SMALL_OMEGA_MAX else LIMIT_LARGE
                enum_ge2 = carm_ge2 = mod_ge2 = 0
                comp_by = {2: 0, 3: 0, 4: 0, 5: 0}
                carm_by = {2: 0, 3: 0, 4: 0, 5: 0}
                nu_comp_p = 0
                local_comp_hits = []
                local_carm_only = []
                for s in range(2, min(limit, omega) + 1):
                    for combo in itertools.combinations(B, s):
                        enum_ge2 += 1
                        M = math.prod(combo)
                        is_carm = all((M - 1) % (r - 1) == 0 for r in combo)
                        is_mod = (M % d == a_mod) if d > 1 else True
                        if is_mod:
                            mod_ge2 += 1
                        if is_carm:
                            carm_by[s] += 1
                            carm_ge2 += 1
                            if is_mod:
                                comp_by[s] += 1
                                nu_comp_p += 1
                                if ti == ti_max:
                                    local_comp_hits.append({
                                        "k": k, "p": p, "d": d, "a": a,
                                        "phi_d": phi, "subset": list(combo),
                                        "M": M, "size": s,
                                        "omega_p_QMAX": omega_all,
                                        "nu_prime_p_QMAX": nu_prime,
                                        "is_new_p_vs_prime_QMAX": nu_prime == 0,
                                        "label": TRUNC_LABEL})
                            elif ti == ti_max and len(carm_only) < MAX_STORED_CARM_ONLY:
                                local_carm_only.append({
                                    "k": k, "p": p, "d": d, "a": a,
                                    "phi_d": phi, "subset": list(combo),
                                    "M": M, "size": s,
                                    "M_mod_d": (M % d if d > 1 else 0),
                                    "omega_p_QMAX": omega_all,
                                    "nu_prime_p_QMAX": nu_prime,
                                    "label": TRUNC_LABEL})
                if enum_ge2 > overall_max_enumerated_per_p:
                    overall_max_enumerated_per_p = enum_ge2
                stage = {
                    "omega": omega, "nu_prime": nu_prime,
                    "prime_qs": prime_qs,
                    "nu_comp": nu_comp_p, "comp_by": comp_by,
                    "carm_by": carm_by, "carm_ge2": carm_ge2,
                    "mod_ge2": mod_ge2, "enum_ge2": enum_ge2,
                    "limit": limit,
                    "size_truncated": 1 if omega > limit else 0,
                    "local_comp_hits": local_comp_hits,
                    "local_carm_only": local_carm_only,
                }
                per_stage.append(stage)
                if ti == ti_max:
                    comp_hits_all.extend(local_comp_hits)
                    for ex in local_carm_only:
                        if len(carm_only) < MAX_STORED_CARM_ONLY:
                            carm_only.append(ex)
                    for q in prime_qs:
                        if len(prime_hits_qmax) < MAX_STORED_PRIME_HITS:
                            prime_hits_qmax.append({
                                "k": k, "p": p, "d": d, "a": a, "q": q,
                                "omega_p_QMAX": omega_all, "label": TRUNC_LABEL})

            inv_phi = 1.0 / phi
            ci_start = bisect.bisect_left(checkpoints, p)
            for ci in range(ci_start, n_x):
                for ti in range(n_t):
                    st = per_stage[ti]
                    cell = cells[ci][ti]
                    omega = st["omega"]
                    nsub_ge2 = (1 << omega) - 1 - omega if omega < 63 else 0
                    cell["adm"] += 1
                    cell["S"] += inv_phi
                    cell["omega_sum"] += omega
                    cell["Main_Q"] += omega * inv_phi
                    cell["nu_prime"] += st["nu_prime"]
                    cell["nu_comp"] += st["nu_comp"]
                    cell["nu_tot"] += st["nu_prime"] + st["nu_comp"]
                    cell["enum_ge2"] += st["enum_ge2"]
                    cell["carm_ge2"] += st["carm_ge2"]
                    cell["mod_ge2"] += st["mod_ge2"]
                    for s in (2, 3, 4, 5):
                        cell[f"comp{s}"] += st["comp_by"][s]
                        cell[f"carm{s}"] += st["carm_by"][s]
                    if st["nu_prime"] > 0:
                        cell["n_p_prime_pos"] += 1
                    if st["nu_comp"] > 0:
                        cell["n_p_comp_pos"] += 1
                        if st["nu_prime"] == 0:
                            cell["n_p_new"] += 1
                        else:
                            cell["n_p_both"] += 1
                    if omega >= 2:
                        cell["n_p_omega_ge2"] += 1
                    if omega >= 3:
                        cell["n_p_omega_ge3"] += 1
                    if omega >= 4:
                        cell["n_p_omega_ge4"] += 1
                    if omega >= 5:
                        cell["n_p_omega_ge5"] += 1
                    cell["n_p_size_truncated"] += st["size_truncated"]
                    cell["scale_2omega_phi"] += (2.0 ** omega) * inv_phi
                    cell["scale_ge2_phi"] += nsub_ge2 * inv_phi
                    cell["scale_carm_phi"] += st["carm_ge2"] * inv_phi

        grid: list[dict] = []
        for ci, X in enumerate(checkpoints):
            llx = math.log(math.log(X)) if X > math.e ** math.e else None
            for ti, Q in enumerate(q_stages):
                c = cells[ci][ti]
                grid.append({
                    "X": X, "Q": Q, "label": TRUNC_LABEL,
                    "adm_count": c["adm"], "S": c["S"],
                    "omega_sum_Q": c["omega_sum"], "Main_Q": c["Main_Q"],
                    "nu_prime_sum_Q": c["nu_prime"],
                    "nu_comp_sum_Q": c["nu_comp"],
                    "nu_tot_sum_Q": c["nu_tot"],
                    "nu_comp_by_size": {"2": c["comp2"], "3": c["comp3"],
                                        "4": c["comp4"], "5": c["comp5"]},
                    "carmichael_subsets_ge2_Q": c["carm_ge2"],
                    "carmichael_by_size": {"2": c["carm2"], "3": c["carm3"],
                                           "4": c["carm4"], "5": c["carm5"]},
                    "mod_subsets_ge2_Q": c["mod_ge2"],
                    "enumerated_subsets_ge2_Q": c["enum_ge2"],
                    "n_p_prime_pos_Q": c["n_p_prime_pos"],
                    "n_p_comp_pos_Q": c["n_p_comp_pos"],
                    "n_p_new_prime_zero_Q": c["n_p_new"],
                    "n_p_both_prime_and_comp_Q": c["n_p_both"],
                    "n_p_omega_ge2_Q": c["n_p_omega_ge2"],
                    "n_p_omega_ge3_Q": c["n_p_omega_ge3"],
                    "n_p_omega_ge4_Q": c["n_p_omega_ge4"],
                    "n_p_omega_ge5_Q": c["n_p_omega_ge5"],
                    "n_p_size_truncated_Q": c["n_p_size_truncated"],
                    "scale_2omega_over_phi_Q": c["scale_2omega_phi"],
                    "scale_ge2subsets_over_phi_Q": c["scale_ge2_phi"],
                    "scale_carmichael_over_phi_Q": c["scale_carm_phi"],
                    "comp_over_scale_2omega_phi_Q": ratio(
                        c["nu_comp"], c["scale_2omega_phi"]),
                    "comp_over_scale_carmichael_phi_Q": ratio(
                        c["nu_comp"], c["scale_carm_phi"]),
                    "loglog_X": llx,
                    "comp_over_loglog_X": ratio(c["nu_comp"], llx or 0),
                    "comp_over_Main_Q": ratio(c["nu_comp"], c["Main_Q"]),
                })

        def grid_row(X: int, Q: int) -> dict:
            for r in grid:
                if r["X"] == X and r["Q"] == Q:
                    return r
            raise KeyError((X, Q))

        corner = grid_row(xmax, qmax)
        diag_rows = []
        for X in checkpoints:
            Qd = min(10 * X, qmax)
            if Qd in q_stages:
                r = grid_row(X, Qd)
                diag_rows.append({kk: r[kk] for kk in (
                    "X", "Q", "adm_count", "omega_sum_Q", "Main_Q",
                    "nu_prime_sum_Q", "nu_comp_sum_Q", "nu_tot_sum_Q",
                    "n_p_comp_pos_Q", "n_p_new_prime_zero_Q",
                    "scale_2omega_over_phi_Q", "label")})

        stage_increments = []
        prev = None
        for Q in q_stages:
            r = grid_row(xmax, Q)
            if prev is not None:
                stage_increments.append({
                    "X": xmax, "Q_from": prev["Q"], "Q_to": Q,
                    "label": TRUNC_LABEL,
                    "delta_nu_comp": r["nu_comp_sum_Q"] - prev["nu_comp_sum_Q"],
                    "delta_nu_prime": r["nu_prime_sum_Q"] - prev["nu_prime_sum_Q"],
                    "delta_omega_sum": r["omega_sum_Q"] - prev["omega_sum_Q"],
                    "delta_carmichael_ge2": (r["carmichael_subsets_ge2_Q"]
                                              - prev["carmichael_subsets_ge2_Q"]),
                    "delta_n_p_new": (r["n_p_new_prime_zero_Q"]
                                      - prev["n_p_new_prime_zero_Q"]),
                })
            prev = r

        # ---- verify every counted composite hit at QMAX (cap: all if
        # count <= MAX_STORED_COMPOSITE_HITS, else that stored prefix and
        # note truncation of the verification list only).
        stored_comp_hits = comp_hits_all[:MAX_STORED_COMPOSITE_HITS]
        verif_checked = 0
        verif_failures = []
        verif_pow2_checked = 0
        for hit in stored_comp_hits:
            p, M, subset = hit["p"], hit["M"], hit["subset"]
            d, a = hit["d"], hit["a"]
            ok_factors = all(pow(4, p, q) == k % q for q in subset)
            ok_carm = all((M - 1) % (r - 1) == 0 for r in subset)
            ok_mod = (M % d == a % d) if d > 1 else True
            ok_sqf = len(set(subset)) == len(subset)
            ok_coprime = math.gcd(p, M) == 1
            n_elem = 2 * p * M
            ok_pow2 = pow(2, n_elem, n_elem) == k % n_elem
            verif_pow2_checked += 1
            verif_checked += 1
            hit["verified_prime_factors_pow4"] = ok_factors
            hit["verified_carmichael"] = ok_carm
            hit["verified_M_mod_d_eq_a"] = ok_mod
            hit["verified_squarefree_distinct"] = ok_sqf
            hit["verified_coprime_p"] = ok_coprime
            hit["verified_pow2_2pM_mod_2pM_eq_k"] = ok_pow2
            hit["verified_all"] = bool(ok_factors and ok_carm and ok_mod
                                       and ok_sqf and ok_coprime and ok_pow2)
            if not hit["verified_all"]:
                verif_failures.append({"p": p, "M": M, "subset": subset})
        if verif_failures:
            failures.append(f"composite hit verification failures k={k}: "
                            f"{len(verif_failures)}")
        if len(comp_hits_all) > MAX_STORED_COMPOSITE_HITS:
            failures.append(f"composite hits k={k} exceed stored cap; "
                            f"verification/sample truncated in JSON listing "
                            f"(counts in grid are complete)")

        by_p = sorted(comp_hits_all, key=lambda h: (h["p"], h["M"]))
        by_M = sorted(comp_hits_all, key=lambda h: (h["M"], h["p"]))
        new_p_hits = [h for h in by_p if h["is_new_p_vs_prime_QMAX"]]

        per_k[str(k)] = {
            "summary_at_corner": {
                "k": k, "X": xmax, "QMAX": qmax, "label": TRUNC_LABEL,
                "adm_count": corner["adm_count"], "S": corner["S"],
                "omega_sum_QMAX": corner["omega_sum_Q"],
                "Main_QMAX": corner["Main_Q"],
                "nu_prime_sum_QMAX": corner["nu_prime_sum_Q"],
                "nu_comp_sum_QMAX": corner["nu_comp_sum_Q"],
                "nu_tot_sum_QMAX": corner["nu_tot_sum_Q"],
                "nu_comp_by_size_QMAX": corner["nu_comp_by_size"],
                "carmichael_subsets_ge2_QMAX": corner["carmichael_subsets_ge2_Q"],
                "carmichael_by_size_QMAX": corner["carmichael_by_size"],
                "mod_subsets_ge2_QMAX": corner["mod_subsets_ge2_Q"],
                "enumerated_subsets_ge2_QMAX": corner["enumerated_subsets_ge2_Q"],
                "n_p_prime_pos_QMAX": corner["n_p_prime_pos_Q"],
                "n_p_comp_pos_QMAX": corner["n_p_comp_pos_Q"],
                "n_p_new_prime_zero_QMAX": corner["n_p_new_prime_zero_Q"],
                "n_p_both_prime_and_comp_QMAX": corner["n_p_both_prime_and_comp_Q"],
                "n_p_omega_ge2_QMAX": corner["n_p_omega_ge2_Q"],
                "n_p_omega_ge3_QMAX": corner["n_p_omega_ge3_Q"],
                "n_p_omega_ge4_QMAX": corner["n_p_omega_ge4_Q"],
                "n_p_omega_ge5_QMAX": corner["n_p_omega_ge5_Q"],
                "n_p_size_truncated_QMAX": corner["n_p_size_truncated_Q"],
                "max_omega_p_QMAX": max_omega_k,
                "scale_2omega_over_phi_QMAX": corner["scale_2omega_over_phi_Q"],
                "scale_ge2subsets_over_phi_QMAX": corner["scale_ge2subsets_over_phi_Q"],
                "scale_carmichael_over_phi_QMAX": corner["scale_carmichael_over_phi_Q"],
                "comp_over_scale_2omega_phi_QMAX": corner["comp_over_scale_2omega_phi_Q"],
                "comp_over_scale_carmichael_phi_QMAX": corner["comp_over_scale_carmichael_phi_Q"],
                "comp_over_Main_QMAX": corner["comp_over_Main_Q"],
                "has_composite_hit_QMAX": corner["nu_comp_sum_Q"] > 0,
                "has_new_p_QMAX": corner["n_p_new_prime_zero_Q"] > 0,
            },
            "grid_X_by_Q": grid,
            "diag_staged_Qmin10X": diag_rows,
            "stage_increments_at_XMAX": stage_increments,
            "omega_histogram_at_QMAX": {str(v): omega_hist_qmax[v]
                                        for v in sorted(omega_hist_qmax)},
            "smallest_composite_hits_by_p_at_QMAX": by_p[:20],
            "smallest_composite_hits_by_M_at_QMAX": by_M[:20],
            "composite_hits_at_new_p_prime_zero_QMAX": new_p_hits[:100],
            "n_composite_hits_at_new_p_QMAX": len(new_p_hits),
            "composite_hits_all_at_QMAX_capped2000": stored_comp_hits,
            "n_composite_hits_at_QMAX_total": len(comp_hits_all),
            "prime_hits_at_QMAX_stored": prime_hits_qmax,
            "n_prime_hits_at_QMAX_stored": len(prime_hits_qmax),
            "carmichael_only_near_misses_at_QMAX_stored": carm_only,
            "n_carmichael_only_near_misses_stored": len(carm_only),
            "verification_at_QMAX": {
                "checked": verif_checked,
                "pow2_checked": verif_pow2_checked,
                "failures": verif_failures,
                "note": "pow(4,p,q)==k%q per factor, Carmichael/mod/"
                        "squarefree/coprime re-checked, and "
                        "pow(2,2*p*M,2*p*M)==k%(2*p*M) for every stored "
                        "counted composite hit.",
            },
            "cross_validation": {},
        }
        print(f"k={k}: enumeration done ({time.time() - t0:.1f}s); "
              f"nu_comp_QMAX={corner['nu_comp_sum_Q']} "
              f"nu_prime_QMAX={corner['nu_prime_sum_Q']} "
              f"carm_ge2={corner['carmichael_subsets_ge2_Q']} "
              f"n_new={corner['n_p_new_prime_zero_Q']} "
              f"max_omega={max_omega_k}", flush=True)
        del cells

    # ---------------- Phase 20 cross-validation ------------------------------
    phase20_cmp: dict = {"phase20_json_found": phase20_path.exists(),
                         "path": str(phase20_path)}
    if phase20_path.exists():
        with open(phase20_path, encoding="utf-8") as fh:
            p20 = json.load(fh)
        adm_mismatches = []
        s_diffs = []
        per_k20: dict[str, dict] = {}
        for k in KS:
            track_key = f"a=4,k={k}"
            if track_key not in p20.get("tracks", {}):
                per_k20[str(k)] = {
                    "phase20_track_present": False,
                    "note": ("no Phase 20 track for a=4,k=%d (tracks include "
                             "k=-6, a distinct target); admissibility for "
                             "this k is validated by the independent "
                             "brute-force check for p<=%d and by internal "
                             "a_p verification" % (k, BRUTE_ADM_P_MAX)),
                }
                per_k[str(k)]["cross_validation"]["phase20"] = per_k20[str(k)]
                continue
            track = p20["tracks"][track_key]
            ref_by_x = {c["X"]: c for c in track["checkpoints"]}
            mism = []
            max_sdiff = 0.0
            our_by_x = {}
            for r in per_k[str(k)]["grid_X_by_Q"]:
                our_by_x.setdefault(r["X"], r)
            for X, ref in sorted(ref_by_x.items()):
                if X > xmax or X not in our_by_x:
                    continue
                ours = our_by_x[X]
                sdiff = abs(ours["S"] - ref["S_sum_inv_phi"])
                max_sdiff = max(max_sdiff, sdiff)
                s_diffs.append(sdiff)
                if ours["adm_count"] != ref["adm_count"] or sdiff > 1e-9:
                    mism.append({"X": X, "ours_adm": ours["adm_count"],
                                 "phase20_adm": ref["adm_count"],
                                 "ours_S": ours["S"],
                                 "phase20_S": ref["S_sum_inv_phi"],
                                 "S_abs_diff": sdiff})
            adm_mismatches.extend({"k": k, **mm} for mm in mism)
            final_ref = ref_by_x.get(xmax)
            per_k20[str(k)] = {
                "phase20_track_present": True,
                "adm_mismatch_count": len(mism),
                "max_S_abs_diff": max_sdiff,
                "final_adm_ours": our_by_x[xmax]["adm_count"] if xmax in our_by_x else None,
                "final_adm_phase20": final_ref["adm_count"] if final_ref else None,
            }
            per_k[str(k)]["cross_validation"]["phase20"] = {
                "adm_mismatch_count": len(mism),
                "mismatches_sample": mism[:5],
                "max_S_abs_diff": max_sdiff,
                "final_adm_ours": per_k20[str(k)]["final_adm_ours"],
                "final_adm_phase20": per_k20[str(k)]["final_adm_phase20"],
            }
        if adm_mismatches:
            failures.append(f"Phase20 adm/S mismatches: {len(adm_mismatches)}")
        phase20_cmp.update({
            "adm_mismatch_count": len(adm_mismatches),
            "adm_mismatches_sample": adm_mismatches[:10],
            "max_S_abs_diff_overall": max(s_diffs) if s_diffs else None,
            "per_k": per_k20,
            "note": "adm_count exact and S within 1e-9 required at every "
                    "Phase 20 checkpoint X <= XMAX for k in {36,18,10}; "
                    "k=6 has no Phase 20 a=4 track (see per_k note).",
        })
        del p20
    print(f"Phase20 comparison done ({time.time() - t0:.1f}s)", flush=True)

    # ---------------- verdict (predeclared rule) -----------------------------
    flags = {}
    for k in KS:
        s = per_k[str(k)]["summary_at_corner"]
        flags[str(k)] = {
            "has_composite_hit_QMAX": s["has_composite_hit_QMAX"],
            "n_p_new_prime_zero_QMAX": s["n_p_new_prime_zero_QMAX"],
            "nu_comp_sum_QMAX": s["nu_comp_sum_QMAX"],
            "nu_prime_sum_QMAX": s["nu_prime_sum_QMAX"],
            "has_new_p_QMAX": s["has_new_p_QMAX"],
        }
    total_new_p = sum(v["n_p_new_prime_zero_QMAX"] for v in flags.values())
    total_comp = sum(v["nu_comp_sum_QMAX"] for v in flags.values())
    if total_new_p > 0:
        verdict_label = ("NEW-p COMPOSITE SUPPLY OBSERVED "
                         "[COMPUTED truncated]")
    elif total_comp > 0:
        verdict_label = ("COMPOSITE HITS ONLY AT PRIME-POSITIVE p "
                         "[COMPUTED truncated]")
    else:
        verdict_label = ("NO COMPOSITE HITS OBSERVED in box "
                         "[COMPUTED truncated]")
    verdict = {
        "label": verdict_label,
        "label_trunc_marker": TRUNC_LABEL,
        "at_corner": {"X": xmax, "QMAX": qmax},
        "total_nu_comp_QMAX_all_k": total_comp,
        "total_n_p_new_prime_zero_QMAX_all_k": total_new_p,
        "per_k_flags": flags,
        "rule": ("NEW-p COMPOSITE SUPPLY OBSERVED iff some k has "
                 "n_p_new_prime_zero_QMAX > 0 (a counted composite M at "
                 "QMAX at an admissible p with nu_p^QMAX = 0); else "
                 "COMPOSITE HITS ONLY AT PRIME-POSITIVE p iff some "
                 "nu_comp > 0; else NO COMPOSITE HITS OBSERVED.  "
                 "'New p' is at the same truncation QMAX: nu_p^QMAX = 0 "
                 "does not exclude a prime hit q > QMAX.  Each counted "
                 "composite M is nevertheless a genuine divisor with "
                 "2*p*M in A(k) (verified directly)."),
        "caveat": ("Truncated quantities only [COMPUTED truncated]: "
                   "nu_comp^Q <= nu_comp(true) and omega^Q/nu^Q <= true "
                   "values, since prime divisors q > QMAX and subsets "
                   "above the size limit are omitted and can only add "
                   "hits.  A zero count is therefore a lower bound (0), "
                   "not nonexistence.  For fixed Q the counts saturate "
                   "as X grows past Q; the Q-stage increments at XMAX "
                   "and the staged diagonal Q = min(10X, QMAX) are the "
                   "informative growth readings.  See "
                   "PHASE36_COMP_CENSUS.md."),
    }

    payload = {
        "parameters": {
            "ks": KS,
            "xmax": xmax,
            "QMAX_fixed": qmax,
            "checkpoints_X": checkpoints,
            "Q_stages": q_stages,
            "Q_diag_rule": "Q_X = min(10*X, QMAX) (only when in Q_stages)",
            "crosscheck_p_max": args.crosscheck_p_max,
            "crosscheck_q": crosscheck_q,
            "brute_adm_p_max": BRUTE_ADM_P_MAX,
            "direct_enumeration_D_limit": DIRECT_D_LIMIT,
            "subset_size_rule": (
                f"|subset| <= {LIMIT_SMALL} if omega_p^Q <= {SMALL_OMEGA_MAX} "
                f"else <= {LIMIT_LARGE}; sizes >= 2 enumerated"),
            "label": TRUNC_LABEL + " on every truncated count in this file",
            "definitions": {
                "P_k": "odd primes p not dividing k with ord_p(k) = ord_p(4)",
                "d_p": "ord_p(4)",
                "a_p": "unique a in [0,d_p) with 4^a == k (mod p)",
                "B_Q(p)": "{prime q : p < q <= Q, q | 4^p-k, q -| d_p} "
                          + TRUNC_LABEL + " (q -| d_p vacuous: d_p <= p-1 < q)",
                "omega_p^Q": "|B_Q(p)| " + TRUNC_LABEL + "; <= omega_p(true)",
                "nu_p^Q": "#{q in B_Q(p) : q == a_p (mod d_p)} (Phase 29 prime hits) "
                          + TRUNC_LABEL + "; <= nu_p(true)",
                "nu_comp_p^Q": ("#{squarefree M > 1: M is a product of "
                                "2..limit(omega_p^Q) distinct primes from "
                                "B_Q(p), forall r|M: r-1 | M-1, "
                                "M == a_p (mod d_p)} " + TRUNC_LABEL
                                + "; <= nu_comp_p(true): prime factors "
                                  "q > Q and larger subsets omitted can "
                                  "only add hits"),
                "nu_tot_p^Q": "nu_p^Q + nu_comp_p^Q " + TRUNC_LABEL,
                "n_p_new_Q": ("# admissible p <= X with nu_comp_p^Q > 0 "
                              "and nu_p^Q = 0, at the same Q " + TRUNC_LABEL),
                "scale_2omega_over_phi_Q": "sum_p 2^{omega_p^Q}/phi(d_p) "
                                           + TRUNC_LABEL,
                "scale_ge2subsets_over_phi_Q":
                    "sum_p (2^{omega_p^Q}-1-omega_p^Q)/phi(d_p) " + TRUNC_LABEL,
                "scale_carmichael_over_phi_Q":
                    "sum_p #{Carmichael subsets of B_Q(p), size>=2, "
                    "size<=limit}/phi(d_p) " + TRUNC_LABEL,
                "Main_Q": "sum_p omega_p^Q/phi(d_p) " + TRUNC_LABEL,
                "size2_impossibility": ("for distinct odd primes r,s: "
                                        "r-1 | rs-1 iff r-1 | s-1 and "
                                        "s-1 | rs-1 iff s-1 | r-1, forcing "
                                        "r=s; hence nu_comp contributions "
                                        "of size 2 are always 0"),
            },
            "verdict_rule": verdict["rule"],
        },
        "run_info": {
            "runtime_seconds": round(time.time() - t0, 3),
            "xmax": xmax,
            "QMAX_fixed": qmax,
            "adm_failures": adm_failures,
            "dlp_and_sweep_stats": dlp_stats,
            "hit_soundness_all_p": sound,
            "crosscheck_direct": {
                "checked_pairs_p_le": args.crosscheck_p_max,
                "crosscheck_q": crosscheck_q,
                "checked_pairs": cross["checked_pairs"],
                "hit_mismatch_count": len(cross["hit_mismatches"]),
                "hit_mismatches_sample": cross["hit_mismatches"][:5],
                "note": "direct = [odd prime q <= crosscheck_q : "
                        "pow(4,p,q)==k%q] compared exactly with sieve hits "
                        "<= crosscheck_q, for every admissible p <= "
                        "crosscheck_p_max, all k",
            },
            "brute_adm_small_p": brute,
            "phase20_comparison": phase20_cmp,
            "max_omega_p_QMAX_overall": overall_max_omega,
            "max_enumerated_subsets_ge2_per_p_any_Q": overall_max_enumerated_per_p,
            "inconsistencies": len(failures),
            "failure_notes": failures[:50],
        },
        "per_k": per_k,
        "verdict": verdict,
    }

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(
        json.dumps(payload, separators=(",", ":"), allow_nan=False) + "\n",
        encoding="utf-8")
    print(f"JSON written to {out_path} ({time.time() - t0:.1f}s total)", flush=True)
    print(f"verdict: {verdict_label}", flush=True)
    print(f"inconsistencies: {len(failures)}", flush=True)
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
