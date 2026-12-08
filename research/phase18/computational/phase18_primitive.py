#!/usr/bin/env python3
"""Phase 18 (S5) primitive-divisor experiment, base 4, k in {18, 36}.

For admissible primes
  P_k = {p prime, p > 2, p does not divide k, ord_p(k) = ord_p(4)},
put d_p = ord_p(4), N_p = 4^p - k, omega(p) = #{prime q | N_p : q > p}.
(For admissible p, d_p | (p-1)/2 < p < q, so any extra condition
q not dividing d_p in some definitions of omega is redundant.)

This script, for admissible p <= 200000 (default):

1. Finds every trial prime divisor q <= 10^6 (default) of N_p by the
   Phase 17 DLP sieve: for each odd prime q and each k, solve
   4^alpha == k (mod q) once (direct enumeration of <4> for small
   ord_q(4), baby-step giant-step otherwise, membership certificate
   k^{e_q} == 1 used to skip non-members), e_q = ord_q(4); then
   q | 4^p - k iff p == alpha (mod e_q).  Every hit is re-verified by
   powmod, and every trial divisor q > p is classified by type
   (A: p does not divide e_q; B: p divides e_q) and re-verified by an
   independent computation of ord_q(k).

2. Records, per admissible p, the small odd trial divisors (q <= p)
   and divides 2 and every trial hit out of N_p exactly, giving a
   cofactor rem.  omega_lb = #{trial q > p} + 1_{rem>1} is a rigorous
   lower bound for true omega(p) whenever TRIAL_LIMIT >= p.

3. NEAR-SMOOTH (trial) stress cases: admissible p with NO trial
   divisor q > p (types A and B both absent at trial level) but at
   least one odd small trial divisor q <= p.  If rem > 1 an
   invisible-to-trial large prime factor > TRIAL_LIMIT is guaranteed,
   of undetermined type.  A near-smooth case is therefore NOT a
   claim that omega(p) = 0;
   the separate exact flag rem == 1 and no trial q > p is recorded
   (true omega(p) = 0).  Near-smooth records are ranked by rem bits
   (absolute) and by rem_bits/(2p) (relative).

4. LTE diagnostics for every distinct (k, q) trial hit: mu = v_q(
   4^alpha - k), nu = v_q(4^{e_q} - 1), each computed exactly by
   successive powmod tests modulo q^s up to a cap (MU_NU_CAP; larger
   values are flagged capped, never guessed).  For each incidence
   (p, q) with p = alpha + e_q * t, t > 0, the exact exponent
   beta = v_q(N_p) from the stripping is compared with
   min(mu, nu + v_q(t)): equality is the generic LTE case, beta
   strictly above the minimum is the cancellation case of the
   Phase 17/18 LTE lemma, beta below the minimum is an inconsistency.

5. TYPE-B SEED scan (fixed-q reformulation of Phase 18 S5 (a)):
   for each prime q <= TRIAL_LIMIT with alpha_q defined, a type-B
   pair with this q and p < e_q must have p = alpha_q (see report
   Lemma E1), so we count q with alpha_q prime, alpha_q | e_q,
   split by whether alpha_q is admissible (and <= P_MAX) or not.
   The alpha_q = 0 case (q | k-1, finitely many q) is counted
   separately.  Admissible seeds must coincide with the type-B
   trial incidences found in (1); this is checked.

6. Cross-validation: (i) direct powmod trial division for admissible
   p <= CROSSCHECK_P_MAX over all odd q <= TRIAL_LIMIT; (ii) when run
   at the default bounds, totals for k = 18, 36 are checked against
   the Phase 17 S5 census (phase17_zsigmondy.json).

Standard library only, deterministic.  Exit code is nonzero iff any
internal verification fails.
"""
from __future__ import annotations

import argparse
import json
import math
import time
from pathlib import Path

KS: list[int] = [18, 36]
DEFAULT_PMAX = 200_000
DEFAULT_TRIAL_LIMIT = 10 ** 6
DIRECT_E_LIMIT = 4096
DEFAULT_CROSSCHECK_P_MAX = 200
MU_NU_CAP = 12
BUCKETS: list[tuple[int, int]] = [
    (0, 1000), (1001, 5000), (5001, 20000),
    (20001, 50000), (50001, 100000), (100001, 200000),
]
# Phase 17 S5 census totals (phase17_zsigmondy.json) at the default bounds.
EXPECTED_PHASE17 = {
    18: {"adm_count": 3532, "trial_A_incidences": 804,
         "trial_B_incidences": 0, "p_with_neither_trial": 2812},
    36: {"adm_count": 7190, "trial_A_incidences": 3128,
         "trial_B_incidences": 0, "p_with_neither_trial": 4745},
}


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


def order_mod_prime(a: int, p: int, fac_pminus1: dict[int, int]) -> int:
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
def compute_admissible(pmax: int, primes_all: list[int], ks: list[int]):
    adm_by_k: dict[int, list[dict]] = {k: [] for k in ks}
    failures: list[str] = []
    primes_le = [p for p in primes_all if 2 < p <= pmax]
    fac_pm1 = {p: factor_small(p - 1, primes_all) for p in primes_le}
    ord4_by_p = {p: order_mod_prime(4, p, fac_pm1[p]) for p in primes_le}
    for k in ks:
        for p in primes_le:
            if k % p == 0:
                continue
            d4 = ord4_by_p[p]
            if order_mod_prime(k % p, p, fac_pm1[p]) != d4:
                continue
            a = bsgs(4, k % p, p, d4)
            if a is None or pow(4, a, p) != k % p or math.gcd(a, d4) != 1:
                failures.append(
                    f"a_p verification failed k={k} p={p} a={a} d={d4}")
                continue
            adm_by_k[k].append({"p": p, "d": d4, "a": a})
    return adm_by_k, failures


# ------------------------------------------------- trial-divisor sieve (DLP)
def compute_trial_hits(pmax: int, trial_limit: int, adm_by_k, primes_all, ks):
    """hits[k][p] = list of (q, e_q, alpha_q), q odd prime <= trial_limit.

    Also returns the type-B seed scan (fixed-q alpha_q data)."""
    hits: dict[int, dict[int, list[tuple[int, int, int]]]] = {
        k: {rec["p"]: [] for rec in adm_by_k[k]} for k in ks
    }
    adm_sets = {k: set(hits[k]) for k in ks}
    prime_set = set(sieve_primes(trial_limit))
    seed_stats: dict[int, dict] = {
        k: {"q_with_alpha": 0, "alpha0_e_prime": 0,
            "alpha_prime_divides_e": 0, "seed_admissible_le_pmax": 0,
            "seed_alpha_prime_not_admissible_or_gt_pmax": 0}
        for k in ks
    }
    seed_examples_nonadm: dict[int, list[dict]] = {k: [] for k in ks}
    primes_trial = [q for q in sieve_primes(trial_limit) if q >= 3]
    n_q = len(primes_trial)
    for qi, q in enumerate(primes_trial):
        if qi % 10000 == 0:
            print(f"  trial sieve: q index {qi}/{n_q} (q={q})", flush=True)
        e_q = order_mod_prime(4, q, factor_small(q - 1, primes_all))
        solutions: dict[int, int] = {}
        if e_q <= DIRECT_E_LIMIT:
            table: dict[int, int] = {}
            val = 1
            for exp in range(e_q):
                if val not in table:
                    table[val] = exp
                val = val * 4 % q
            for k in ks:
                a = table.get(k % q)
                if a is not None:
                    solutions[k] = a
        else:
            m = math.isqrt(e_q) + 1
            baby: dict[int, int] = {}
            val = 1
            for j in range(m):
                if val not in baby:
                    baby[val] = j
                val = val * 4 % q
            inv_factor = pow(pow(4, m, q), q - 2, q)
            for k in ks:
                target = k % q
                if target == 0 or pow(target, e_q, q) != 1:
                    continue
                cur = target
                found = None
                for i in range(m + 1):
                    j = baby.get(cur)
                    if j is not None:
                        cand = i * m + j
                        if cand < e_q and pow(4, cand, q) == target:
                            found = cand
                            break
                    cur = cur * inv_factor % q
                if found is not None:
                    solutions[k] = found
        for k, alpha in solutions.items():
            if pow(4, alpha, q) != k % q:
                raise AssertionError(
                    f"bad DLP solution k={k} q={q} alpha={alpha}")
            # --- type-B seed scan (alpha_q fixed-q data) ---
            st = seed_stats[k]
            st["q_with_alpha"] += 1
            if alpha == 0 and e_q in prime_set:
                st["alpha0_e_prime"] += 1
            if alpha >= 2 and alpha in prime_set and e_q % alpha == 0:
                st["alpha_prime_divides_e"] += 1
                if alpha in adm_sets[k]:
                    st["seed_admissible_le_pmax"] += 1
                else:
                    st["seed_alpha_prime_not_admissible_or_gt_pmax"] += 1
                    if len(seed_examples_nonadm[k]) < 15:
                        seed_examples_nonadm[k].append(
                            {"q": q, "e_q": e_q, "alpha_q": alpha})
            # --- marking ---
            adm_set = adm_sets[k]
            hitlist = hits[k]
            start = alpha
            if start < 3:
                start += e_q * ((3 - start + e_q - 1) // e_q)
            for pcand in range(start, pmax + 1, e_q):
                if pcand in adm_set:
                    hitlist[pcand].append((q, e_q, alpha))
    return hits, seed_stats, seed_examples_nonadm


def crosscheck_trial_hits(adm_by_k, hits, trial_limit, ks, crosscheck_p_max):
    if crosscheck_p_max <= 0:
        return {"checked_pairs": 0, "mismatches": []}
    odd_primes = [q for q in sieve_primes(trial_limit) if q >= 3]
    checked = 0
    mismatches: list[dict] = []
    for k in ks:
        for rec in adm_by_k[k]:
            p = rec["p"]
            if p > crosscheck_p_max:
                continue
            checked += 1
            direct = [q for q in odd_primes if pow(4, p, q) == k % q]
            sieve = [q for (q, _e, _a) in hits[k][p]]
            if direct != sieve:
                mismatches.append(
                    {"k": k, "p": p, "sieve": sieve, "direct": direct})
    return {"checked_pairs": checked, "mismatches": mismatches}


# ------------------------------------------------------------- LTE diagnostics
def mu_nu(k: int, q: int, e_q: int, alpha: int, cap: int):
    """Exact (mu, nu) unless >= cap, where
    mu = v_q(4^alpha - k), nu = v_q(4^{e_q} - 1).
    Returns (mu, mu_capped, nu, nu_capped).  mu >= 1 by construction
    (alpha is a discrete log mod q); nu >= 1 since e_q = ord_q(4)."""
    mu = 0
    mu_capped = True
    for s in range(1, cap + 1):
        mod = q ** s
        if pow(4, alpha, mod) == k % mod:
            mu = s
        else:
            mu_capped = False
            break
    nu = 0
    nu_capped = True
    for s in range(1, cap + 1):
        mod = q ** s
        if pow(4, e_q, mod) == 1 % mod:
            nu = s
        else:
            nu_capped = False
            break
    return mu, mu_capped, nu, nu_capped


def v_q_int(t: int, q: int) -> int:
    if t == 0:
        return -1  # sentinel; t == 0 handled separately by callers
    v = 0
    while t % q == 0:
        t //= q
        v += 1
    return v


# ------------------------------------------------------------ classification
def empty_bucket() -> dict:
    return {
        "adm_count": 0,
        "p_with_trial_A": 0, "p_with_trial_B": 0,
        "p_with_both_trial": 0, "p_with_either_trial": 0,
        "p_with_neither_trial": 0,
        "p_with_rem_gt1": 0, "p_with_rem_eq1": 0,
        "p_with_rem_gt1_and_no_trial_divisor": 0,
        "omega_lb_ge1": 0, "omega_lb_zero": 0,
        "exact_omega_zero_count": 0,
        "trial_A_incidences": 0, "trial_B_incidences": 0,
        "trial_A_and_1modp": 0, "trial_A_not_1modp": 0,
        "trial_B_and_1modp": 0, "trial_B_not_1modp": 0,
        "near_smooth_trial_count": 0,
        "true_smooth_count": 0,
    }


def process_k(k, adm_by_k_k, hits_k, primes_all, trial_limit, failures):
    buckets = {f"{lo}-{hi}": empty_bucket() for (lo, hi) in BUCKETS}
    overall = empty_bucket()
    bucket_of = {}
    for (lo, hi) in BUCKETS:
        for p in range(lo, hi + 1):
            bucket_of[p] = f"{lo}-{hi}"
    omega_lb_zero_ps: list[int] = []
    exact_omega_zero_ps: list[int] = []
    examples_a: list[dict] = []
    examples_b: list[dict] = []
    near_smooth_records: list[dict] = []
    # LTE diagnostics
    mu_nu_cache: dict[int, tuple[int, bool, int, bool]] = {}
    mu_distinct: dict[str, int] = {}
    nu_distinct: dict[str, int] = {}
    lte = {"incidences_t0": 0, "incidences_generic_eq_min": 0,
           "incidences_cancellation_excess": 0,
           "incidences_capped_unknown": 0, "incidences_beta_lt_min": 0,
           "distinct_q_mu_capped": 0, "distinct_q_nu_capped": 0}
    cancellation_examples: list[dict] = []

    for rec in adm_by_k_k:
        p, d_p, a_p = rec["p"], rec["d"], rec["a"]
        hitlist = hits_k[p]
        for (q, _e, _alpha) in hitlist:
            if pow(4, p, q) != k % q:
                failures.append(f"hit verification failed k={k} p={p} q={q}")
        trial_reduced = []
        small_odd: list[tuple[int, int, int]] = []
        for (q, e_q, alpha_q) in hitlist:
            if q <= p:
                small_odd.append((q, e_q, alpha_q))
                continue
            if d_p % q == 0:
                failures.append(
                    f"q|d_p with q>p impossible k={k} p={p} q={q}")
            typ = "B" if e_q % p == 0 else "A"
            one_mod = ((q - 1) % p == 0)
            fac_qm1 = factor_small(q - 1, primes_all)
            ord_k = order_mod_prime(k % q, q, fac_qm1)
            expected = e_q // p if typ == "B" else e_q
            if ord_k != expected:
                failures.append(
                    f"dichotomy mismatch k={k} p={p} q={q} type={typ} "
                    f"e_q={e_q} ord_q(k)={ord_k}")
            if typ == "B" and not one_mod:
                failures.append(f"type B but q!=1 mod p k={k} p={p} q={q}")
            if typ == "A" and ord_k != e_q:
                failures.append(
                    f"type A but q not admissible-type k={k} p={p} q={q}")
            trial_reduced.append({
                "q": q, "e_q": e_q, "alpha_q": alpha_q, "type": typ,
                "q_1mod_p": one_mod,
            })
        has_a = any(t["type"] == "A" for t in trial_reduced)
        has_b = any(t["type"] == "B" for t in trial_reduced)

        # exact stripping of 2 and all trial hits, recording exponents beta
        rem = (1 << (2 * p)) - k
        v2 = (rem & -rem).bit_length() - 1
        rem >>= v2
        beta_by_q: dict[int, int] = {}
        for (q, _e, _alpha) in hitlist:
            seen = 0
            while True:
                rem_new, r = divmod(rem, q)
                if r != 0:
                    break
                rem = rem_new
                seen += 1
            if seen == 0:
                failures.append(
                    f"trial hit does not divide rem k={k} p={p} q={q}")
            beta_by_q[q] = seen

        # LTE comparison per incidence
        for (q, e_q, alpha_q) in hitlist:
            if q not in mu_nu_cache:
                mu, mu_cap, nu, nu_cap = mu_nu(
                    k, q, e_q, alpha_q, MU_NU_CAP)
                mu_nu_cache[q] = (mu, mu_cap, nu, nu_cap)
                mu_key = f">={MU_NU_CAP}" if mu_cap else str(mu)
                nu_key = f">={MU_NU_CAP}" if nu_cap else str(nu)
                mu_distinct[mu_key] = mu_distinct.get(mu_key, 0) + 1
                nu_distinct[nu_key] = nu_distinct.get(nu_key, 0) + 1
                if mu_cap:
                    lte["distinct_q_mu_capped"] += 1
                if nu_cap:
                    lte["distinct_q_nu_capped"] += 1
            else:
                mu, mu_cap, nu, nu_cap = mu_nu_cache[q]
            beta = beta_by_q[q]
            if (p - alpha_q) % e_q != 0:
                failures.append(
                    f"p != alpha mod e_q for hit k={k} p={p} q={q}")
                continue
            t = (p - alpha_q) // e_q
            if t == 0:
                lte["incidences_t0"] += 1
                if not mu_cap and beta != mu:
                    failures.append(
                        f"t=0 beta != mu k={k} p={p} q={q} beta={beta} mu={mu}")
                continue
            if mu_cap or nu_cap:
                lte["incidences_capped_unknown"] += 1
                continue
            vqt = v_q_int(t, q)
            lam = nu + vqt
            minval = min(mu, lam)
            if beta < minval:
                lte["incidences_beta_lt_min"] += 1
                failures.append(
                    f"LTE beta<min k={k} p={p} q={q} beta={beta} "
                    f"mu={mu} nu={nu} vq(t)={vqt} t={t}")
            elif beta == minval:
                lte["incidences_generic_eq_min"] += 1
            else:
                lte["incidences_cancellation_excess"] += 1
                if len(cancellation_examples) < 15:
                    cancellation_examples.append({
                        "p": p, "q": q, "e_q": e_q, "alpha_q": alpha_q,
                        "t": t, "mu": mu, "nu": nu, "vq_t": vqt,
                        "beta": beta, "min_mu_nu_vqt": minval})

        rem_gt1 = rem > 1
        rem_bits = rem.bit_length()
        omega_trial = len(trial_reduced)
        extra = 1 if (rem_gt1 and trial_limit >= p) else 0
        omega_lb = omega_trial + extra
        exact_zero = (not rem_gt1) and omega_trial == 0
        if omega_lb == 0:
            omega_lb_zero_ps.append(p)
        if exact_zero:
            exact_omega_zero_ps.append(p)

        # near-smooth (trial) stress case: no trial divisor q > p,
        # at least one odd small divisor q <= p exists.
        near_smooth = (omega_trial == 0 and len(small_odd) >= 1)
        if near_smooth:
            near_smooth_records.append({
                "p": p, "d_p": d_p, "a_p": a_p, "v2": v2,
                "small_odd_exponents": {str(q): beta_by_q[q]
                                        for (q, _e, _a) in small_odd},
                "rem_bits": rem_bits, "rem_gt1": rem_gt1,
                "rem_bits_over_2p": round(rem_bits / (2 * p), 6),
                "omega_lb": omega_lb,
                "true_smooth": bool(exact_zero),
            })

        for agg in (overall, buckets[bucket_of[p]]):
            agg["adm_count"] += 1
            agg["p_with_trial_A"] += 1 if has_a else 0
            agg["p_with_trial_B"] += 1 if has_b else 0
            agg["p_with_both_trial"] += 1 if (has_a and has_b) else 0
            agg["p_with_either_trial"] += 1 if (has_a or has_b) else 0
            agg["p_with_neither_trial"] += 1 if not (has_a or has_b) else 0
            agg["p_with_rem_gt1"] += 1 if rem_gt1 else 0
            agg["p_with_rem_eq1"] += 0 if rem_gt1 else 1
            agg["p_with_rem_gt1_and_no_trial_divisor"] += (
                1 if (rem_gt1 and omega_trial == 0) else 0)
            agg["omega_lb_ge1"] += 1 if omega_lb >= 1 else 0
            agg["omega_lb_zero"] += 1 if omega_lb == 0 else 0
            agg["exact_omega_zero_count"] += 1 if exact_zero else 0
            agg["near_smooth_trial_count"] += 1 if near_smooth else 0
            agg["true_smooth_count"] += 1 if exact_zero else 0
            for tdict in trial_reduced:
                if tdict["type"] == "A":
                    agg["trial_A_incidences"] += 1
                    agg["trial_A_and_1modp"] += 1 if tdict["q_1mod_p"] else 0
                    agg["trial_A_not_1modp"] += 0 if tdict["q_1mod_p"] else 1
                else:
                    agg["trial_B_incidences"] += 1
                    agg["trial_B_and_1modp"] += 1 if tdict["q_1mod_p"] else 0
                    agg["trial_B_not_1modp"] += 0 if tdict["q_1mod_p"] else 1

        for tdict in trial_reduced:
            entry = {"p": p, "d_p": d_p, "a_p": a_p, "q": tdict["q"],
                     "e_q": tdict["e_q"], "alpha_q": tdict["alpha_q"],
                     "q_1mod_p": tdict["q_1mod_p"]}
            if tdict["type"] == "A" and len(examples_a) < 15:
                examples_a.append(entry)
            elif tdict["type"] == "B" and len(examples_b) < 15:
                examples_b.append(entry)

    # near-smooth rankings
    by_bits = sorted(near_smooth_records,
                     key=lambda r: (r["rem_bits"], r["p"]))[:25]
    by_ratio_big = sorted(
        [r for r in near_smooth_records if r["p"] > 1000],
        key=lambda r: (r["rem_bits_over_2p"], r["p"]))[:25]
    min_ratio_overall = (
        min(near_smooth_records, key=lambda r: r["rem_bits_over_2p"])
        if near_smooth_records else None)
    max_small_count_record = (
        max(near_smooth_records,
            key=lambda r: len(r["small_odd_exponents"]))
        if near_smooth_records else None)

    return {
        "summary": overall,
        "buckets": buckets,
        "omega_lb_zero_ps": omega_lb_zero_ps,
        "exact_omega_zero_ps": exact_omega_zero_ps,
        "examples_type_A": examples_a,
        "examples_type_B": examples_b,
        "near_smooth_trial_count": len(near_smooth_records),
        "near_smooth_records": near_smooth_records,
        "near_smooth_top_by_rem_bits": by_bits,
        "near_smooth_top_by_ratio_p_gt_1000": by_ratio_big,
        "near_smooth_min_ratio_record": min_ratio_overall,
        "near_smooth_max_small_odd_count_record": max_small_count_record,
        "lte": lte,
        "mu_distinct_hit_q_distribution": dict(sorted(mu_distinct.items())),
        "nu_distinct_hit_q_distribution": dict(sorted(nu_distinct.items())),
        "distinct_hit_q_count": len(mu_nu_cache),
        "cancellation_examples": cancellation_examples,
    }


# --------------------------------------------------------------------- main
def main() -> int:
    ap = argparse.ArgumentParser(
        description="Phase 18 S5 primitive-route trial census (base 4).")
    ap.add_argument("--pmax", type=int, default=DEFAULT_PMAX)
    ap.add_argument("--trial-limit", type=int, default=DEFAULT_TRIAL_LIMIT)
    ap.add_argument("--crosscheck-p-max", type=int,
                    default=DEFAULT_CROSSCHECK_P_MAX)
    ap.add_argument("--out", type=Path, default=None)
    args = ap.parse_args()

    t0 = time.time()
    pmax, trial_limit = args.pmax, args.trial_limit
    out_path = args.out or (Path(__file__).resolve().parent
                            / "phase18_primitive.json")

    print(f"Phase18 S5 primitive census: ks={KS} PMAX={pmax} "
          f"TRIAL_LIMIT={trial_limit}", flush=True)
    primes_all = sieve_primes(max(pmax, trial_limit))
    print(f"primes up to {max(pmax, trial_limit)}: {len(primes_all)} "
          f"({time.time() - t0:.1f}s)", flush=True)

    adm_by_k, failures = compute_admissible(pmax, primes_all, KS)
    for k in KS:
        print(f"k={k}: admissible count <= {pmax}: {len(adm_by_k[k])} "
              f"({time.time() - t0:.1f}s)", flush=True)

    print("trial-divisor DLP sieve over odd q <= trial_limit ...", flush=True)
    hits, seed_stats, seed_examples_nonadm = compute_trial_hits(
        pmax, trial_limit, adm_by_k, primes_all, KS)
    print(f"trial sieve done ({time.time() - t0:.1f}s)", flush=True)

    cross = crosscheck_trial_hits(adm_by_k, hits, trial_limit, KS,
                                  args.crosscheck_p_max)
    if cross["mismatches"]:
        failures.append(f"trial sieve cross-check mismatches: "
                        f"{len(cross['mismatches'])}")
    print(f"cross-check: {cross['checked_pairs']} pairs, "
          f"{len(cross['mismatches'])} mismatches ({time.time() - t0:.1f}s)",
          flush=True)

    per_k = {}
    for k in KS:
        result = process_k(k, adm_by_k[k], hits[k], primes_all,
                           trial_limit, failures)
        result["typeB_seed_scan"] = seed_stats[k]
        result["typeB_seed_nonadmissible_examples"] = seed_examples_nonadm[k]
        per_k[str(k)] = result
        s = result["summary"]
        print(f"k={k}: adm={s['adm_count']} withA={s['p_with_trial_A']} "
              f"withB={s['p_with_trial_B']} both={s['p_with_both_trial']} "
              f"neither_trial={s['p_with_neither_trial']} "
              f"near_smooth_trial={s['near_smooth_trial_count']} "
              f"true_smooth={s['true_smooth_count']} "
              f"omega_lb_zero={s['omega_lb_zero']} "
              f"A_inc={s['trial_A_incidences']} "
              f"B_inc={s['trial_B_incidences']} "
              f"({time.time() - t0:.1f}s)", flush=True)
        # seed / type-B consistency: admissible seeds (alpha <= pmax) are
        # exactly the type-B trial incidences with p = alpha_q <= pmax.
        if seed_stats[k]["seed_admissible_le_pmax"] != s["trial_B_incidences"]:
            failures.append(
                f"typeB seed/B-incidence mismatch k={k}: seeds="
                f"{seed_stats[k]['seed_admissible_le_pmax']} "
                f"B_inc={s['trial_B_incidences']}")
        if result["lte"]["incidences_beta_lt_min"]:
            failures.append(f"LTE beta<min incidents k={k}: "
                            f"{result['lte']['incidences_beta_lt_min']}")

    check_expected = (pmax == DEFAULT_PMAX and trial_limit == DEFAULT_TRIAL_LIMIT)
    phase17_agreement: dict = {"checked": check_expected, "match": None}
    if check_expected:
        ok = True
        for k in KS:
            s = per_k[str(k)]["summary"]
            exp = EXPECTED_PHASE17[k]
            for field, val in exp.items():
                if s[field] != val:
                    ok = False
                    failures.append(
                        f"Phase17 agreement mismatch k={k} field={field} "
                        f"got {s[field]} expected {val}")
        phase17_agreement["match"] = ok

    payload = {
        "parameters": {
            "ks": KS,
            "pmax": pmax,
            "trial_limit": trial_limit,
            "direct_e_limit": DIRECT_E_LIMIT,
            "crosscheck_p_max": args.crosscheck_p_max,
            "mu_nu_cap": MU_NU_CAP,
            "buckets": [list(b) for b in BUCKETS],
            "definitions": {
                "P_k": "odd primes p not dividing k with ord_p(k)=ord_p(4)",
                "d_p": "ord_p(4)",
                "omega(p)": "#{prime q | 4^p-k : q>p}",
                "type_A": "trial q>p with p not dividing e_q=ord_q(4)",
                "type_B": "trial q>p with p dividing e_q=ord_q(4)",
                "omega_lb": "trial q>p count + 1_{rem>1} (trial_limit>=p); "
                            "rigorous lower bound for true omega(p)",
                "near_smooth_trial": "admissible p with no trial divisor "
                                     "q in (p, trial_limit] (types A and B "
                                     "both absent at trial level) but at "
                                     "least one odd trial divisor q<=p; "
                                     "rem>1 still guarantees a prime factor "
                                     ">trial_limit, so omega(p)>=1 unless "
                                     "rem==1 (true_smooth flag)",
                "true_smooth": "rem==1 and no trial q>p: true omega(p)=0",
                "mu_nu": "mu=v_q(4^alpha-k), nu=v_q(4^{e_q}-1), exact "
                         "unless >= mu_nu_cap (flagged capped)",
                "lte_generic": "beta=min(mu, nu+v_q(t)), t=(p-alpha)/e_q",
                "lte_cancellation": "beta>min(mu, nu+v_q(t))",
                "typeB_seed": "q<=trial_limit with alpha_q defined, "
                              "alpha_q prime, alpha_q | e_q (fixed-q "
                              "necessary condition for a type-B pair "
                              "with p=alpha_q<e_q)",
            },
        },
        "run_info": {
            "runtime_seconds": round(time.time() - t0, 3),
            "crosscheck": {"checked_pairs": cross["checked_pairs"],
                           "mismatch_count": len(cross["mismatches"]),
                           "mismatches_sample": cross["mismatches"][:10]},
            "phase17_agreement": phase17_agreement,
            "inconsistencies": len(failures),
            "failure_notes": failures[:50],
        },
        "per_k": per_k,
    }

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(payload, indent=1) + "\n", encoding="utf-8")
    print(f"JSON written to {out_path} ({time.time() - t0:.1f}s total)",
          flush=True)
    print(f"inconsistencies: {len(failures)}", flush=True)
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
