#!/usr/bin/env python3
"""Phase 26 (S2) truncated off-diagonal sums, base 4, k in {36, 18, 10}.

For admissible primes (odd primes p not dividing k with
ord_p(k) = ord_p(4) = d_p, 4^{a_p} == k (mod p), gcd(a_p, d_p) = 1) put

  big(p)   = {prime q > p : q | 4^p - k, q does not divide d_p},
  omega_p  = |big(p)|,
  pairs_p  = #{(q, q') in big(p)^2 : q == q' (mod d_p)}
           = sum_b N_b^2   (N_b = class counts of big(p) mod d_p),
  phi_p    = phi(d_p),
  main_p   = omega_p / phi_p,
  off_p    = (pairs_p - omega_p) / phi_p
           = (1/phi_p) * sum_b N_b (N_b - 1)  >= 0.

Summed over admissible p <= X these give Main(X), OffDiag(X) and
SumMainSq(X); the truncated Parseval identity of the brief is, per p and
hence summed,

  pairs_p/phi_p - main_p^2  =  main_p + off_p - main_p^2,
  i.e.  sum_p |D_p|^2 = Main + OffDiag - SumMainSq
  for |D_p|^2 := pairs_p/phi_p - main_p^2 = (1/phi_p) sum_b (N_b-main_p)^2.

LSQHyp is the assertion OffDiag(X) = o(Main(X)).

Exact omega_p / pairs_p require ALL prime divisors q > p of 4^p - k
(full factorisation of a ~2p-bit integer), infeasible at scale.  We compute
the TRUNCATED analogues [COMPUTED truncated] from

  B_Q(p) = {q prime : p < q <= Q, q | 4^p - k, q does not divide d_p},
  omega_Q(p) = |B_Q(p)|,   pairs_Q(p) = #{q == q' (mod d_p) in B_Q(p)^2},
  main_Q(p) = omega_Q/phi_p,   off_Q(p) = (pairs_Q - omega_Q)/phi_p,

by the Phase 17/18/21/22 DLP marking sieve (base 4): for each odd prime
q <= Q let D_q = ord_q(4) and a_q(k) solve 4^{a_q(k)} == k (mod q) when k
lies in <4> mod q; then q | 4^p - k iff p == a_q(k) (mod D_q), swept as an
arithmetic progression over the admissible p.  Every emitted hit is
re-verified by pow(4, p, q) == k mod q.

Bias direction, stated carefully.  pairs_Q <= pairs and omega_Q <= omega
termwise, and neither inequality alone fixes the direction of the
difference pairs_Q - omega_Q.  The exact decomposition with
R = big(p) \\ B_Q(p), m = |R|, cross = #{(q, r) in B_Q x R : q == r (mod d_p)}
gives, per p,

  (pairs_p - omega_p) - (pairs_Q - omega_Q)
      = (pairs_R - m) + 2*cross  >= 0,

since pairs_R >= m (the diagonal pairs (r, r)).  So OffDiag_Q(X) <=
OffDiag(X) termwise as a numerator.  What is NOT rigorous and NOT a clean
lower bound is the RATIO OffDiag_Q/Main_Q as an estimate of
OffDiag/Main: the denominator is truncated too (Main_Q <= Main, missing
sum m/phi_p), the size of the missing numerator term
((pairs_R - m) + 2*cross)/phi_p is unknown without factoring the cofactor
of 4^p - k, and at fixed Q the window (p, Q] shrinks as p -> Q so Main_Q(X)
saturates.  A heuristic estimate of the missing term is also reported:
with m_lb(p) = 1_{rem_Q(p) > 1 certified} (Phase 17 rigorous lower bound
m >= m_lb; rem = cofactor after the exact Q-trial part) and classes of the
missing primes modelled as independent uniform units mod d_p,

  E[missing off_p] ~ m (2 omega_Q + m - 1) / phi_p^2      (m = m_lb),

and the m = 2*m_lb scenario.  These are labelled heuristic, not bounds.

Defaults: XMAX = 10^6, QMAX = 10^7 (Phase 24's q range for k=36; covers
p <= 10^6 with q/p <= 10 at the top end), plus Q-cuts 10^5 and 10^6 read
off the same hit lists for Q-sensitivity.  Cross-validation:
  * admissible counts and S = sum 1/phi(d_p) at every checkpoint vs
    research/phase20/computational/phase20_reciprocal_attack.json
    (tracks a=4,k in {36,18,10}; k=36: 31267 at 10^6);
  * Q = 10^6 cut: Main (omega sum) vs Phase 17 main_trial_lower at all
    checkpoints, and (sum omega_Q, sum pairs_Q, Main_Q) vs the Phase 21
    proxy JSON at X <= 10^5;
  * direct pow(4,p,q) trial division with no AP filter: full hit lists
    for p <= CROSSCHECK_P_FULL_MAX at QMAX, and lists truncated at 10^6
    (plus per-hit powmod verification above 10^6) for p <= 200<p<=500.

Standard library only, deterministic.  Exit code nonzero iff an internal
verification fails.
"""
from __future__ import annotations

import argparse
import json
import math
import time
from collections import Counter
from pathlib import Path

BASE = 4
KS_DEFAULT = [36, 18, 10]
XMAX_DEFAULT = 1_000_000
QMAX_DEFAULT = 10_000_000
Q_CUTS_DEFAULT = [100_000, 1_000_000, 10_000_000]
CHECKPOINTS_DEFAULT = [1_000, 10_000, 50_000, 100_000, 200_000, 500_000, 1_000_000]
DIRECT_D_LIMIT = 4096        # ord_q(4) below this: enumerate <4> directly (Phase 22)
VALUATION_CAP = 16           # v_q reaching this: rem uncertified, m_lb = 0
CROSSCHECK_P_FULL_MAX = 200  # direct comparison over all q <= QMAX
CROSSCHECK_P_MID_MAX = 500   # direct comparison over q <= 10^6 (plus hit checks above)
Q_MID = 1_000_000
TRUNC_LABEL = "[COMPUTED truncated]"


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
    if d <= 2048:
        val = 1
        for x in range(d):
            if val == target:
                return x
            val = val * base % mod
        return None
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
def compute_admissible(xmax: int, primes_all: list[int], ks: list[int], failures: list[str]):
    """Phase 17/22 admissible enumeration (records have p, d, a, phi)."""
    adm_by_k: dict[int, list[dict]] = {k: [] for k in ks}
    primes_le = [p for p in primes_all if p <= xmax]
    fac_pm1 = {p: factor_small(p - 1, primes_all) for p in primes_le if p > 2}
    ord4_by_p: dict[int, int] = {}
    for p in primes_le:
        if p > 2:
            ord4_by_p[p] = order_mod_prime(4, p, fac_pm1[p])
    for k in ks:
        for p in primes_le:
            if p <= 2 or k % p == 0:
                continue
            d4 = ord4_by_p[p]
            if order_mod_prime(k % p, p, fac_pm1[p]) != d4:
                continue
            a = bsgs(4, k % p, p, d4)
            if a is None or pow(4, a, p) != k % p or math.gcd(a, d4) != 1:
                failures.append(f"a_p verification failed k={k} p={p} a={a} d={d4}")
                continue
            adm_by_k[k].append({"p": p, "d": d4, "a": a, "phi": totient(d4, primes_all)})
    return adm_by_k


# ------------------------------------------------- DLP solutions (precompute)
def compute_dlp_solutions(trial_limit: int, primes_all: list[int], ks: list[int], t0: float):
    """For each odd prime q <= trial_limit: (q, ord_q(4), {k: a}) with
    4^a == k (mod q), 0 <= a < ord_q(4).  Same method as Phase 22."""
    out: list[tuple[int, int, dict[int, int]]] = []
    primes_trial = [q for q in primes_all if 3 <= q <= trial_limit]
    n_q = len(primes_trial)
    for qi, q in enumerate(primes_trial):
        if qi % 20000 == 0:
            print(f"  DLP precompute: q index {qi}/{n_q} (q={q}) "
                  f"({time.time() - t0:.1f}s)", flush=True)
        D = order_mod_prime(4, q, factor_small(q - 1, primes_all))
        solutions: dict[int, int] = {}
        if D <= DIRECT_D_LIMIT:
            table: dict[int, int] = {}
            val = 1
            for e in range(D):
                if val not in table:
                    table[val] = e
                val = val * 4 % q
            for k in ks:
                a = table.get(k % q)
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
            for k in ks:
                h = k % q
                if h == 0 or pow(h, D, q) != 1:
                    continue  # k not in subgroup <4> mod q: no solution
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
        if solutions:
            out.append((q, D, solutions))
    return out


def compute_trial_hits(xmax: int, solutions_all, adm_by_k, ks):
    """hits[k][p] = sorted list of odd primes q <= QMAX with q | 4^p-k.

    Arithmetic-progression sweep of the stored DLP solutions (solutions_all
    is in ascending q, so the lists come out sorted), membership by bytearray.
    """
    hits: dict[int, dict[int, list[int]]] = {
        k: {rec["p"]: [] for rec in adm_by_k[k]} for k in ks
    }
    adm_flags: dict[int, bytearray] = {}
    for k in ks:
        flag = bytearray(xmax + 1)
        for p in hits[k]:
            flag[p] = 1
        adm_flags[k] = flag
    for q, D, solutions in solutions_all:
        for k, a in solutions.items():
            flag = adm_flags[k]
            hitdict = hits[k]
            start = a
            if start < 3:
                start += D * ((3 - start + D - 1) // D)
            for pcand in range(start, xmax + 1, D):
                if flag[pcand]:
                    hitdict[pcand].append(q)
    return hits


# ------------------------------------------------------------ direct check
def crosscheck_direct(adm_by_k, hits, ks, primes_all, qmax, qmid,
                      p_full_max, p_mid_max, failures):
    """Direct powmod trial division, no AP filter.

    p <= p_full_max: full hit list (q <= qmax) vs direct list over all odd
    primes q <= qmax.  p_full_max < p <= p_mid_max: hit list truncated at
    qmid vs direct list over odd primes q <= qmid, and every emitted hit
    with qmid < q <= qmax re-verified individually by powmod."""
    odd_primes = [q for q in primes_all if 3 <= q <= qmax]
    odd_mid = [q for q in odd_primes if q <= qmid]
    checked_full = 0
    checked_mid = 0
    mismatches: list[dict] = []
    for k in ks:
        for rec in adm_by_k[k]:
            p = rec["p"]
            sieve_hits = hits[k][p]
            if p <= p_full_max:
                checked_full += 1
                direct = [q for q in odd_primes if pow(4, p, q) == k % q]
                if direct != sieve_hits:
                    mismatches.append({"k": k, "p": p, "scope": "full_Qmax",
                                       "sieve": sieve_hits[:50], "direct": direct[:50]})
                    failures.append(f"direct full-Qmax crosscheck mismatch k={k} p={p}")
            elif p <= p_mid_max:
                checked_mid += 1
                direct_mid = [q for q in odd_mid if pow(4, p, q) == k % q]
                sieve_mid = [q for q in sieve_hits if q <= qmid]
                if direct_mid != sieve_mid:
                    mismatches.append({"k": k, "p": p, "scope": "mid_Q1e6",
                                       "sieve": sieve_mid[:50], "direct": direct_mid[:50]})
                    failures.append(f"direct Q1e6 crosscheck mismatch k={k} p={p}")
                for q in sieve_hits:
                    if q > qmid and pow(4, p, q) != k % q:
                        mismatches.append({"k": k, "p": p, "scope": "hit_powmod_Qgt1e6",
                                           "q": q})
                        failures.append(f"hit powmod failed k={k} p={p} q={q}")
    return {
        "checked_full_Qmax_pairs": checked_full,
        "checked_mid_Q1e6_pairs": checked_mid,
        "p_full_max": p_full_max,
        "p_mid_max": p_mid_max,
        "q_mid": qmid,
        "mismatch_count": len(mismatches),
        "mismatches_sample": mismatches[:10],
        "note": ("full hit lists compared over all odd primes <= QMAX for "
                 "p <= p_full_max; truncated (<=10^6) lists compared for "
                 "p_full_max < p <= p_mid_max with every hit above 10^6 "
                 "individually powmod-verified; no AP filter in direct lists"),
    }


# ------------------------------------------------------------ rem / m_lb
def q_valuation(p: int, k: int, q: int, cap: int) -> tuple[int, bool]:
    """Exact v_q(4^p-k) by successive powmod tests (first test = hit check).
    capped=True iff every test up to q^cap passed (rem then uncertified)."""
    e = 0
    while e < cap:
        mod = q ** (e + 1)
        if pow(4, p, mod) == k % mod:
            e += 1
        else:
            break
    return e, (e >= cap)


def np_bit_length(p: int, k: int) -> int:
    """bit_length of 4^p - k for our positive small k (exact at tiny p)."""
    if 2 * p <= 64:
        return ((1 << (2 * p)) - k).bit_length()
    # p >= 4 here in practice: k < 2^(2p-1) since bit_length(k) <= 2p-1
    if k.bit_length() <= 2 * p - 1:
        return 2 * p
    return ((1 << (2 * p)) - k).bit_length()


def rem_and_mlb(k: int, p: int, d: int, hit_qs: list[int], qmax: int,
                failures: list[str]) -> tuple[bool, bool, int]:
    """(rem_gt1_certified, capped, m_lb) at the primary QMAX, Phase 17 form.

    T = 2^{v2(k)} * prod q^{v_q} over all hits q <= QMAX divides 4^p-k;
    bit_length(T) < bit_length(4^p-k) certifies rem = (4^p-k)/T > 1, whose
    prime factors are > QMAX >= p, d, hence counted by omega(p) but not by
    omega_Q.  m_lb = 1 iff rem certified (and no capped valuation)."""
    s2 = (k & -k).bit_length() - 1  # v2(k); k > 0 here, and s2 < 2p on our ranges
    if s2 >= 2 * p:
        failures.append(f"v2 precondition failed k={k} p={p}")
    T = 1 << s2
    capped = False
    for q in hit_qs:
        e, cap_hit = q_valuation(p, k, q, VALUATION_CAP)
        if e == 0:
            failures.append(f"hit verification failed (valuation) k={k} p={p} q={q}")
            continue
        if cap_hit:
            capped = True
        T *= q ** e
    rem_gt1 = (not capped) and (T.bit_length() < np_bit_length(p, k))
    m_lb = 1 if (rem_gt1 and qmax >= p and qmax >= d) else 0
    return rem_gt1, capped, m_lb


# ------------------------------------------------------------- per-p summaries
def build_summaries(ks, adm_by_k, hits, q_cuts, qmax, failures):
    """Per admissible p: omega_Q/pairs_Q at every Q-cut, offnum, rem/m_lb,
    plus collision details at the primary QMAX.  Every hit powmod-verified."""
    per_k_records: dict[int, list[dict]] = {}
    collisions_by_k: dict[int, list[dict]] = {}
    capped_hit_count = 0
    for k in ks:
        records: list[dict] = []
        collisions: list[dict] = []
        for rec in adm_by_k[k]:
            p, d, a, phi = rec["p"], rec["d"], rec["a"], rec["phi"]
            hit_qs = hits[k][p]
            if hit_qs != sorted(hit_qs):
                failures.append(f"hits not sorted k={k} p={p}")
            for q in hit_qs:
                if pow(4, p, q) != k % q:
                    failures.append(f"hit verification failed k={k} p={p} q={q}")
            by_q: dict[str, dict] = {}
            primary_classes: dict[int, list[int]] | None = None
            for QT in q_cuts:
                reduced = [q for q in hit_qs if q <= QT and q > p and d % q != 0]
                classes = Counter(q % d for q in reduced)
                pairs = sum(c * c for c in classes.values())
                omega = len(reduced)
                offnum = pairs - omega
                if offnum < 0 or (offnum % 2) != 0:
                    failures.append(
                        f"offnum sanity failed k={k} p={p} Q={QT} omega={omega} pairs={pairs}")
                by_q[str(QT)] = {"omega_Q": omega, "pairs_Q": pairs, "offnum_Q": offnum}
                if QT == qmax:
                    primary_classes = {}
                    for q in reduced:
                        primary_classes.setdefault(q % d, []).append(q)
            rem_gt1, capped, m_lb = rem_and_mlb(k, p, d, hit_qs, qmax, failures)
            if capped:
                capped_hit_count += 1
            prim = by_q[str(qmax)]
            records.append({
                "p": p, "d": d, "a": a, "phi": phi,
                "by_Q": by_q,
                "rem_gt1_certified": bool(rem_gt1),
                "valuation_capped": bool(capped),
                "m_lb": m_lb,
            })
            if prim["offnum_Q"] > 0:
                assert primary_classes is not None
                coll_classes = [
                    {"residue_mod_d": int(r), "count": len(qs_list), "qs": qs_list}
                    for r, qs_list in sorted(primary_classes.items()) if len(qs_list) >= 2
                ]
                collisions.append({
                    "p": p, "d_p": d, "a_p": a, "phi_d": phi,
                    "omega_Qmax": prim["omega_Q"], "pairs_Qmax": prim["pairs_Q"],
                    "offnum_Qmax": prim["offnum_Q"],
                    "main_Qmax": prim["omega_Q"] / phi,
                    "offdiag_contrib_Qmax": prim["offnum_Q"] / phi,
                    "collision_classes": coll_classes,
                })
        per_k_records[k] = records
        collisions_by_k[k] = collisions
    return per_k_records, collisions_by_k, capped_hit_count


def snapshot(records: list[dict], X: int, QT: int, qmax: int) -> dict:
    recs = [r for r in records if r["p"] <= X]
    phi = lambda r: r["phi"]  # noqa: E731
    sum_omega = 0
    sum_pairs = 0
    sum_offnum = 0
    main_q = 0.0
    offdiag_q = 0.0
    sum_main_sq = 0.0
    parseval_direct = 0.0
    max_main = 0.0
    max_off = 0.0
    dist = {"0": 0, "1": 0, "2": 0, "3": 0, ">=4": 0}
    colliding = 0
    for r in recs:
        b = r["by_Q"][str(QT)]
        om, pr, offn = b["omega_Q"], b["pairs_Q"], b["offnum_Q"]
        ph = phi(r)
        mq = om / ph
        oq = offn / ph
        sum_omega += om
        sum_pairs += pr
        sum_offnum += offn
        main_q += mq
        offdiag_q += oq
        sum_main_sq += mq * mq
        parseval_direct += pr / ph - mq * mq
        if mq > max_main:
            max_main = mq
        if oq > max_off:
            max_off = oq
        if offn > 0:
            colliding += 1
        if om >= 4:
            dist[">=4"] += 1
        else:
            dist[str(om)] += 1
    out = {
        "X": X,
        "Q": QT,
        "Q_label": TRUNC_LABEL if QT == qmax else f"{TRUNC_LABEL} (Q-cut sensitivity)",
        "adm_count": len(recs),
        "S_sum_inv_phi": sum(1.0 / phi(r) for r in recs),
        "sum_inv_phi_sq": sum(1.0 / (phi(r) * phi(r)) for r in recs),
        "sum_omega_Q": sum_omega,
        "sum_pairs_Q": sum_pairs,
        "sum_offnum_Q": sum_offnum,
        "Main_Q": main_q,
        "OffDiag_Q": offdiag_q,
        "ratio_OffDiag_Q_over_Main_Q": (offdiag_q / main_q) if main_q > 0 else None,
        "sum_main_Q_sq": sum_main_sq,
        "sum_main_Q_sq_over_Main_Q": (sum_main_sq / main_q) if main_q > 0 else None,
        "parseval_trunc_direct": parseval_direct,
        "parseval_identity_Main_plus_OffDiag_minus_MainSq": main_q + offdiag_q - sum_main_sq,
        "parseval_identity_residual": parseval_direct - (main_q + offdiag_q - sum_main_sq),
        "omega_Q_distribution": dist,
        "colliding_p_count_offnum_gt_0": colliding,
        "max_main_Q": max_main,
        "max_offdiag_contrib_Q": max_off,
        "phi_min": min((phi(r) for r in recs), default=None),
        "phi_median": sorted(phi(r) for r in recs)[len(recs) // 2] if recs else None,
    }
    if QT == qmax:
        # --- missing-rem diagnostics (primary Q only) ---
        sum_m_lb = 0
        main_lb_extra = 0.0
        heur_missing_m1 = 0.0   # sum m_lb (2 omega_Q + m_lb - 1)/phi^2
        heur_missing_m2 = 0.0   # same with m = 2 m_lb
        unif_exp_trunc = 0.0    # sum omega_Q (omega_Q-1)/phi^2
        rem_count = 0
        capped_count = 0
        for r in recs:
            ph = phi(r)
            om = r["by_Q"][str(QT)]["omega_Q"]
            m = r["m_lb"]
            sum_m_lb += m
            main_lb_extra += m / ph
            if r["rem_gt1_certified"]:
                rem_count += 1
            if r["valuation_capped"]:
                capped_count += 1
            if m:
                heur_missing_m1 += m * (2 * om + m - 1) / (ph * ph)
                m2 = 2 * m
                heur_missing_m2 += m2 * (2 * om + m2 - 1) / (ph * ph)
            unif_exp_trunc += om * (om - 1) / (ph * ph)
        main_lb = main_q + main_lb_extra
        offdiag_heur_m1 = offdiag_q + heur_missing_m1
        main_scen2 = main_q + 2.0 * main_lb_extra
        offdiag_scen2 = offdiag_q + heur_missing_m2
        out.update({
            "rem_gt1_certified_count": rem_count,
            "valuation_capped_p_count": capped_count,
            "sum_m_lb": sum_m_lb,
            "Main_lb_Qmax": main_lb,
            "Main_lb_minus_Main_Q": main_lb_extra,
            "heur_missing_offdiag_m_eq_m_lb_uniform_classes": heur_missing_m1,
            "OffDiag_heur_m_eq_m_lb": offdiag_heur_m1,
            "ratio_OffDiag_heur_m1_over_Main_lb": (
                offdiag_heur_m1 / main_lb) if main_lb > 0 else None,
            "scen2_missing_offdiag_m_eq_2m_lb_uniform_classes": heur_missing_m2,
            "OffDiag_scen2_m_eq_2m_lb": offdiag_scen2,
            "Main_scen2_m_eq_2m_lb": main_scen2,
            "ratio_OffDiag_scen2_over_Main_scen2": (
                offdiag_scen2 / main_scen2) if main_scen2 > 0 else None,
            "unif_expected_OffDiag_Q_from_omega_Q": unif_exp_trunc,
            "ratio_unif_expected_OffDiag_Q_over_Main_Q": (
                unif_exp_trunc / main_q) if main_q > 0 else None,
            "heur_note": (
                "heuristic only: missing primes > Q modelled as m_lb "
                "(resp. 2*m_lb) independent uniform classes mod d_p; "
                "NOT a bound in either direction for OffDiag or its ratio"),
        })
    return out


def ratio_or_none(num: float, den: float):
    return (num / den) if den else None


# ------------------------------------------------------------- comparisons
def phase20_comparison(adm_by_k, ks, checkpoints, path: Path | None, failures):
    display = None
    if path is not None:
        try:
            display = str(path.resolve().relative_to(Path(__file__).resolve().parents[2]))
        except ValueError:
            display = str(path)
    result: dict = {"path": display, "available": False}
    if path is None or not path.exists():
        return result
    data = json.loads(path.read_text(encoding="utf-8"))
    per_k: dict = {}
    all_match = True
    for k in ks:
        track_key = f"a=4,k={k}"
        track = data["tracks"][track_key]
        theirs = {int(c["X"]): c for c in track["checkpoints"]}
        rows = []
        for X in checkpoints:
            ours_count = sum(1 for r in adm_by_k[k] if r["p"] <= X)
            ours_S = sum(1.0 / r["phi"] for r in adm_by_k[k] if r["p"] <= X)
            ref = theirs.get(X)
            if ref is None:
                rows.append({"X": X, "ours_adm_count": ours_count, "ours_S": ours_S,
                             "phase20": None})
                continue
            match = (ours_count == int(ref["adm_count"]))
            s_diff = abs(ours_S - float(ref["S_sum_inv_phi"]))
            if not match:
                all_match = False
                failures.append(f"Phase20 adm mismatch k={k} X={X} ours={ours_count} "
                                f"phase20={ref['adm_count']}")
            if s_diff > 1e-9:
                all_match = False
                failures.append(f"Phase20 S mismatch k={k} X={X} diff={s_diff}")
            rows.append({
                "X": X,
                "ours_adm_count": ours_count,
                "phase20_adm_count": int(ref["adm_count"]),
                "counts_match": match,
                "ours_S": ours_S,
                "phase20_S": float(ref["S_sum_inv_phi"]),
                "S_abs_diff": s_diff,
            })
        per_k[str(k)] = {
            "track": track_key,
            "phase20_final_adm_count": int(track["final"]["adm_count"]),
            "checkpoints": rows,
        }
    result.update({"available": True, "per_k": per_k,
                   "all_counts_and_S_match": all_match})
    return result


def phase21_comparison(snaps_by_k_q, ks, path: Path | None, failures):
    """Our Q=10^6-cut sums vs Phase 21 proxy JSON at shared checkpoints."""
    if path is None or not path.exists() or Q_MID not in (snaps_by_k_q.get(ks[0], {}) if ks else {}):
        # still attempt if the cut exists in any per-k snapshot map
        if path is None or not path.exists():
            return {"available": False}
    data = json.loads(path.read_text(encoding="utf-8"))
    per_k: dict = {}
    all_ok = True
    for k in ks:
        if str(k) not in data.get("per_k", {}):
            continue
        ours_by_X = {c["X"]: c
                     for c in snaps_by_k_q.get(str(k), {}).get(str(Q_MID), [])}
        rows = []
        for ref in data["per_k"][str(k)]["checkpoints"]:
            X = int(ref["X"])
            ours = ours_by_X.get(X)
            if ours is None:
                continue
            ok_int = (ours["sum_omega_Q"] == int(ref["sum_omega_q"])
                      and ours["sum_pairs_Q"] == int(ref["sum_n2"]))
            d_main = abs(ours["Main_Q"] - float(ref["main_q"]))
            ok = ok_int and d_main <= 1e-9
            if not ok:
                all_ok = False
                failures.append(f"Phase21 Q1e6 mismatch k={k} X={X} "
                                f"ours=({ours['sum_omega_Q']},{ours['sum_pairs_Q']},"
                                f"{ours['Main_Q']}) phase21="
                                f"({ref['sum_omega_q']},"
                                f"{ref['sum_n2']},{ref['main_q']})")
            rows.append({
                "X": X,
                "ours_sum_omega_Q1e6": ours["sum_omega_Q"],
                "phase21_sum_omega_q": int(ref["sum_omega_q"]),
                "ours_sum_pairs_Q1e6": ours["sum_pairs_Q"],
                "phase21_sum_n2": int(ref["sum_n2"]),
                "ours_Main_Q1e6": ours["Main_Q"],
                "phase21_main_q": float(ref["main_q"]),
                "Main_abs_diff": d_main,
                "match": ok,
            })
        per_k[str(k)] = rows
    return {"available": True, "path": str(path), "per_k": per_k,
            "all_match": all_ok,
            "note": ("Q=10^6 cut of the Phase 26 hit lists vs Phase 21 "
                     "equidistribution proxy (X <= 10^5 checkpoints); "
                     "sum_pairs_Q is Phase 21's sum_n2")}


def phase17_comparison(snaps_by_k_q, ks, path: Path | None, failures):
    """Our Q=10^6-cut Main_Q vs Phase 17 main_trial_lower at all checkpoints."""
    if path is None or not path.exists():
        return {"available": False}
    data = json.loads(path.read_text(encoding="utf-8"))
    per_k: dict = {}
    all_ok = True
    for k in ks:
        if str(k) not in data.get("per_k", {}):
            continue
        ours_by_X = {c["X"]: c
                     for c in snaps_by_k_q.get(str(k), {}).get(str(Q_MID), [])}
        rows = []
        for ref in data["per_k"][str(k)]["checkpoints"]:
            X = int(ref["X"])
            ours = ours_by_X.get(X)
            if ours is None:
                continue
            d = abs(ours["Main_Q"] - float(ref["main_trial_lower"]))
            ok = d <= 1e-9
            if not ok:
                all_ok = False
                failures.append(f"Phase17 main_trial mismatch k={k} X={X} diff={d}")
            rows.append({
                "X": X,
                "ours_Main_Q1e6": ours["Main_Q"],
                "phase17_main_trial_lower": float(ref["main_trial_lower"]),
                "abs_diff": d,
                "match": ok,
            })
        per_k[str(k)] = rows
    return {"available": True, "path": str(path), "per_k": per_k,
            "all_match": all_ok,
            "note": ("Main at the Q=10^6 cut only; Phase 17 main_lower_bound "
                     "(trial + rem>1 + Pollard completion at Q=10^6) is a "
                     "different, larger quantity and is not compared here")}


# --------------------------------------------------------------------- main
def main() -> int:
    ap = argparse.ArgumentParser(
        description="Phase 26 truncated off-diagonal sums (base 4).")
    ap.add_argument("--xmax", type=int, default=XMAX_DEFAULT)
    ap.add_argument("--qmax", type=int, default=QMAX_DEFAULT)
    ap.add_argument("--ks", type=int, nargs="+", default=KS_DEFAULT)
    ap.add_argument("--crosscheck-p-full-max", type=int, default=CROSSCHECK_P_FULL_MAX)
    ap.add_argument("--crosscheck-p-mid-max", type=int, default=CROSSCHECK_P_MID_MAX)
    ap.add_argument("--out", type=Path, default=None)
    ap.add_argument("--phase20-json", type=Path, default=None)
    ap.add_argument("--phase21-json", type=Path, default=None)
    ap.add_argument("--phase17-json", type=Path, default=None)
    args = ap.parse_args()

    t0 = time.time()
    ks = args.ks
    xmax, qmax = args.xmax, args.qmax
    q_cuts = sorted({c for c in Q_CUTS_DEFAULT if c <= qmax} | {qmax})
    checkpoints = [c for c in CHECKPOINTS_DEFAULT if c <= xmax]
    if not checkpoints or checkpoints[-1] != xmax:
        checkpoints.append(xmax)
    qmid = min(Q_MID, qmax)
    if qmax <= Q_MID:
        p_full_max = args.crosscheck_p_mid_max
        p_mid_max = args.crosscheck_p_mid_max
    else:
        p_full_max = args.crosscheck_p_full_max
        p_mid_max = args.crosscheck_p_mid_max

    script_dir = Path(__file__).resolve().parent
    out_path = args.out or (script_dir / "phase26_offdiag.json")
    research_dir = script_dir.parents[1]
    phase20_path = args.phase20_json or (
        research_dir / "phase20" / "computational" / "phase20_reciprocal_attack.json")
    phase21_path = args.phase21_json or (
        research_dir / "phase21" / "computational" / "phase21_equidistribution_proxy.json")
    phase17_path = args.phase17_json or (
        research_dir / "phase17" / "computational" / "phase17_hd_divergence2.json")

    failures: list[str] = []
    print(f"Phase26 offdiag: ks={ks} XMAX={xmax} QMAX={qmax} Q_cuts={q_cuts} "
          f"checkpoints={checkpoints}", flush=True)

    primes_all = sieve_primes(max(xmax, qmax))
    print(f"primes up to {max(xmax, qmax)}: {len(primes_all)} "
          f"({time.time() - t0:.1f}s)", flush=True)

    adm_by_k = compute_admissible(xmax, primes_all, ks, failures)
    for k in ks:
        print(f"k={k}: admissible <= {xmax}: {len(adm_by_k[k])} "
              f"({time.time() - t0:.1f}s)", flush=True)

    print("DLP precompute over q <= QMAX ...", flush=True)
    solutions_all = compute_dlp_solutions(qmax, primes_all, ks, t0)
    print(f"DLP done: {len(solutions_all)} primes q with a solution "
          f"({time.time() - t0:.1f}s)", flush=True)

    print("trial-divisor sweep ...", flush=True)
    hits = compute_trial_hits(xmax, solutions_all, adm_by_k, ks)
    del solutions_all
    total_hits = sum(len(v) for kd in hits.values() for v in kd.values())
    print(f"sweep done: {total_hits} total hits (all q <= QMAX, any p) "
          f"({time.time() - t0:.1f}s)", flush=True)

    print(f"direct cross-check (full QMAX p<={p_full_max}; Q1e6 p<={p_mid_max}) ...",
          flush=True)
    cross = crosscheck_direct(adm_by_k, hits, ks, primes_all, qmax, qmid,
                              p_full_max, p_mid_max, failures)
    print(f"cross-check: full={cross['checked_full_Qmax_pairs']} "
          f"mid={cross['checked_mid_Q1e6_pairs']} "
          f"mismatches={cross['mismatch_count']} ({time.time() - t0:.1f}s)", flush=True)

    print("per-p summaries (omega_Q, pairs_Q, rem/m_lb) ...", flush=True)
    records_by_k, collisions_by_k, capped_hits = build_summaries(
        ks, adm_by_k, hits, q_cuts, qmax, failures)
    del hits
    print(f"summaries done; capped-valuation p count (sum over k)={capped_hits} "
          f"({time.time() - t0:.1f}s)", flush=True)

    snaps_by_k_q: dict[str, dict[str, list[dict]]] = {}
    per_k: dict[str, dict] = {}
    for k in ks:
        recs = records_by_k[k]
        by_q_snaps: dict[str, list[dict]] = {}
        for QT in q_cuts:
            by_q_snaps[str(QT)] = [snapshot(recs, X, QT, qmax) for X in checkpoints]
        snaps_by_k_q[str(k)] = by_q_snaps
        prim = by_q_snaps[str(qmax)]
        fin = prim[-1]
        for c in prim:
            if abs(c["parseval_identity_residual"]) > 1e-6:
                failures.append(f"Parseval identity residual too large k={k} X={c['X']} "
                                f"res={c['parseval_identity_residual']}")
        per_k[str(k)] = {
            "summary_at_xmax_primary_Q": {
                "k": k, "X": xmax, "QMAX": qmax,
                "adm_count": fin["adm_count"],
                "S": fin["S_sum_inv_phi"],
                "Main_Q": fin["Main_Q"],
                "OffDiag_Q": fin["OffDiag_Q"],
                "ratio_OffDiag_Q_over_Main_Q": fin["ratio_OffDiag_Q_over_Main_Q"],
                "sum_main_Q_sq": fin["sum_main_Q_sq"],
                "Main_lb_Qmax": fin["Main_lb_Qmax"],
                "ratio_OffDiag_heur_m1_over_Main_lb": fin["ratio_OffDiag_heur_m1_over_Main_lb"],
                "ratio_OffDiag_scen2_over_Main_scen2": fin["ratio_OffDiag_scen2_over_Main_scen2"],
                "colliding_p_count": fin["colliding_p_count_offnum_gt_0"],
                "label": TRUNC_LABEL,
            },
            "checkpoints_by_Q": by_q_snaps,
            "primary_Q_checkpoints": prim,
            "collision_details_primary_Q": collisions_by_k[k],
            "collision_details_primary_Q_count": len(collisions_by_k[k]),
        }
        print(f"k={k}: X={xmax} Q={qmax} adm={fin['adm_count']} S={fin['S_sum_inv_phi']:.6f} "
              f"Main_Q={fin['Main_Q']:.6f} OffDiag_Q={fin['OffDiag_Q']:.6g} "
              f"ratio={fin['ratio_OffDiag_Q_over_Main_Q']} "
              f"Main_lb={fin['Main_lb_Qmax']:.6f} "
              f"heur_ratio={fin['ratio_OffDiag_heur_m1_over_Main_lb']} "
              f"colliding_p={fin['colliding_p_count_offnum_gt_0']} "
              f"({time.time() - t0:.1f}s)", flush=True)

    comp20 = phase20_comparison(adm_by_k, ks, checkpoints,
                                phase20_path if phase20_path.exists() else None, failures)
    comp21 = phase21_comparison(snaps_by_k_q, ks,
                                phase21_path if phase21_path.exists() else None, failures)
    comp17 = phase17_comparison(snaps_by_k_q, ks,
                                phase17_path if phase17_path.exists() else None, failures)
    print(f"comparisons done ({time.time() - t0:.1f}s)", flush=True)

    payload = {
        "parameters": {
            "base": BASE,
            "ks": ks,
            "xmax": xmax,
            "QMAX_primary": qmax,
            "Q_cuts": q_cuts,
            "checkpoints": checkpoints,
            "crosscheck_p_full_max": p_full_max,
            "crosscheck_p_mid_max": p_mid_max,
            "Q_mid_for_crosscheck_and_comparisons": qmid,
            "valuation_cap": VALUATION_CAP,
            "direct_enumeration_D_limit": DIRECT_D_LIMIT,
            "label": TRUNC_LABEL,
            "definitions": {
                "P_k": "odd primes p not dividing k with ord_p(k) = ord_p(4) = d_p; "
                       "a_p in [0,d_p) with 4^{a_p} == k (mod p), gcd(a_p,d_p)=1",
                "big(p)": "{prime q > p : q | 4^p-k, q does not divide d_p} "
                          "(= Lean bigPrimeDivsFour)",
                "omega_p": "|big(p)| (true, unknown at scale)",
                "pairs_p": "#{ (q,q') in big(p)^2 : q == q' (mod d_p) } = sum_b N_b^2",
                "B_Q(p)": "{prime q : p < q <= Q, q | 4^p-k, q does not divide d_p} "
                          + TRUNC_LABEL,
                "omega_Q_pairs_Q": "omega_Q = |B_Q(p)|, pairs_Q = class-collision "
                                   "count in B_Q(p)^2 " + TRUNC_LABEL +
                                   "; omega_Q <= omega_p and pairs_Q <= pairs_p termwise",
                "main_Q_offdiag_Q": "main_Q = omega_Q/phi(d_p); "
                                    "off_Q = (pairs_Q - omega_Q)/phi(d_p) " + TRUNC_LABEL,
                "Main_Q_OffDiag_Q": "sums over admissible p <= X " + TRUNC_LABEL,
                "parseval_trunc": "sum_{p<=X} (pairs_Q/phi_p - main_Q^2) "
                                  "= Main_Q + OffDiag_Q - sum main_Q^2 "
                                  "(truncated analogue; finite-sum identity checked per checkpoint)",
                "LSQHyp": "OffDiag(X) = o(Main(X)) for the TRUE (untruncated) sums",
                "rem_m_lb": "rem_Q(p) = (4^p-k)/T_Q(p), T_Q the exact Q-trial part "
                            "(2^{v2(k)} times q^{v_q} over hits q<=Q); "
                            "m_lb = 1_{rem>1 certified} <= m := omega_p - omega_Q "
                            "when Q >= p and Q >= d_p (Phase 17); primary QMAX satisfies this",
                "bias_direction": (
                    "Per p, with R = big(p)\\B_Q(p), m=|R|, "
                    "cross=#{(q,r) in B_Q x R : q==r mod d_p}: "
                    "(pairs-omega) - (pairs_Q-omega_Q) = (pairs_R-m) + 2*cross >= 0. "
                    "Hence OffDiag_Q <= OffDiag termwise as a numerator. Neither "
                    "pairs_Q<=pairs nor omega_Q<=omega alone gives this; pairs_Q-omega_Q "
                    "vs pairs-omega differs by exactly the displayed non-negative missing "
                    "contribution. The RATIO OffDiag_Q/Main_Q is nevertheless NOT a "
                    "rigorous lower or upper bound for OffDiag/Main: Main_Q also omits "
                    "sum m/phi_p, the missing numerator size is unknown without factoring "
                    "the cofactor, and fixed-Q truncation saturates as p -> Q. "
                    + TRUNC_LABEL),
                "heuristic_missing": (
                    "E[missing off_p] ~ m(2 omega_Q + m - 1)/phi_p^2 under independent "
                    "uniform classes mod d_p for the m missing primes; reported for "
                    "m = m_lb and scenario m = 2*m_lb. Heuristic, not a bound."),
            },
            "method": (
                "DLP marking sieve as Phase 17/22 at QMAX (default 10^7): orders "
                "ord_q(4) from factorisations of q-1, discrete logs of k base 4 "
                "mod q (direct enumeration for ord <= 4096, BSGS above), AP sweep "
                "over admissible p <= XMAX; every hit re-verified by powmod; "
                "Q-cuts 10^5/10^6/10^7 are subsets of the same hit lists. "
                "Residues q mod d_p are exact small-integer remainders."),
        },
        "run_info": {
            "runtime_seconds": round(time.time() - t0, 3),
            "xmax": xmax,
            "QMAX_primary": qmax,
            "total_hits_all_q_le_QMAX_any_p": total_hits,
            "valuation_capped_p_count_sum_over_k": capped_hits,
            "crosscheck_direct": cross,
            "phase20_comparison": comp20,
            "phase21_comparison_Q1e6": comp21,
            "phase17_comparison_Q1e6_main_trial": comp17,
            "inconsistencies": len(failures),
            "failure_notes_sample": failures[:50],
        },
        "per_k": per_k,
        "conclusion_truncated": {
            "label": TRUNC_LABEL,
            "at_xmax_primary_Q": {
                str(k): per_k[str(k)]["summary_at_xmax_primary_Q"] for k in ks
            },
            "scope": (
                f"Truncated sums only: admissible p <= {xmax}, prime divisors "
                f"q with p < q <= {qmax} (primary), plus Q-cuts. OffDiag_Q <= OffDiag "
                "termwise (numerator decomposition in parameters.bias_direction), but "
                "ratio_OffDiag_Q_over_Main_Q is not a rigorous bound for the true "
                "OffDiag/Main in either direction, and fixed-Q Main_Q(X) saturates "
                "as X -> QMAX. Heuristic rows (m_lb / 2*m_lb uniform classes) are "
                "model estimates, not bounds. See the Phase 26 report for the read."),
        },
    }

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(payload, indent=1) + "\n", encoding="utf-8")
    print(f"JSON written to {out_path} ({time.time() - t0:.1f}s total)", flush=True)
    print(f"inconsistencies: {len(failures)}", flush=True)
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
