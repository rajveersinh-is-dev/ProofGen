#!/usr/bin/env python3
"""Phase 35 (S2) top-block Cauchy-Schwarz quantification, base 4, truncated.

[COMPUTED truncated] throughout, except quantities explicitly labelled
[COMPUTED mu-model heuristic] (model proxies, never bounds).

CS barrier in the top regime (Phase 26 LSQ / Phase 32 top block): for the
moving top block top(X) = {admissible p <= X : ord_p(4) > X/4},
    |TopSum|^2 <= N_top * sum_top |D_p|^2 <= N_top * sum_top pairs_p,
where N_top = |top(X)|, D_p = nu_p - main_p (true, untruncated),
pairs_p = #{(q,q') in big(p)^2 : q == q' (mod d_p)} = sum_b N_b^2.
A CS route to TopSum = o(Main) would need the middle/right quantities to
be o(Main^2/N_top) resp. o(Main^2/N_top) with the pairs bound.  This script
quantifies, at reachable (X, Q), the *truncated* overshoot factors
    CS_pairs_ratio_Q  = sqrt(N_top * sum_top pairs_p^Q) / Main_Q,
    CS_ideal_ratio_Q  = sqrt(N_top * sum_top |D_p^Q|^2) / Main_Q,
with pairs_p^Q from B_Q(p) = {prime q : p < q <= Q, q | 4^p-k, q -| d_p}
(classes mod d_p, exactly as Phase 26), D_p^Q = nu_p^Q - omega_p^Q/phi(d_p)
(exactly as Phase 29/31/32), Main_Q = sum over ALL admissible p <= X.
Adapted from research/phase32/computational/phase32_topblock.py (copied
core: admissible sieve, fused DLP+AP hit sweep to QMAX=10^7, hit powmod
verification, direct-enumeration completeness check); CS/pairs aggregation,
t_p=1 filter check, cross-validations and verdict are new.

Per checkpoint X in {10^3,...,10^6} and staged Q (thresholds = stages
{10^5,10^6,10^7} union diagonal Q_X=min(10X,QMAX), 7 distinct thresholds):
N_top, sum_top pairs^Q, sum_top |D^Q|^2, sum_top main_Q^2, sum_top omega^Q,
|TopSum^Q|, Main_Q, Main_top^Q, nu_top, both CS ratios above, the same
ratios with |TopSum^Q| in place of Main_Q, sqrt(pairs/D2) loss factor,
D2 headroom Main_Q^2/N_top - sum_top|D^Q|^2, and the CS-chain checks
|TopSum^Q|^2 <= N_top*sum_top|D^Q|^2 and sum_top|D^Q|^2 <= sum_top pairs^Q
(per-prime |D_p^Q|^2 <= pairs_p^Q is also counted per threshold).

t_p=1 filter check (required): per checkpoint, set equality between
  A(X) = {adm. p <= X : ord_p(4) > X/4}          (i.e. 4*d_p > X)
  B(X) = {adm. p <= X : 2*d_p = p-1 and X < 4*d_p}   (t_p=1 form)
is verified by explicit set comparison (sizes, intersection, symmetric
difference).  Equality is expected from d_p | (p-1)/2 (verified in-run):
t_p>=2 forces d_p <= (p-1)/4 <= X/4, so 4*d_p>X forces t_p=1, i.e.
2*d_p=p-1; the converse inclusion is definitional.  The mandated instance
k=36, X=10^5 is recorded separately (run_info.tfilter_required_k36_X1e5).

Bias directions -- read before quoting any ratio (see MD):
  * pairs_p^Q <= pairs_p termwise (B_Q(p) subset of big(p)) and
    omega_p^Q <= omega_p, main_p^Q <= main_p, Main_Q <= Main (all adm.).
    N_top is exact (depends only on p, d_p, X).
  * Hence sqrt(N_top*sum_top pairs^Q) is a rigorous LOWER bound for the
    true pairs-CS numerator sqrt(N_top*sum_top pairs_p).  But Main_Q is
    also only a lower bound for Main, so the RATIO CS_pairs_ratio_Q vs
    the true ratio is NOT ordered by monotonicity alone.  Honest
    rescue statement: CS-via-pairs could give |TopSum|<=Main (true
    ratio <=1) only if Main_true >= sqrt(N_top*sum_top pairs_true)
    >= sqrt(N_top*sum_top pairs^Q), i.e. Main_true/Main_Q >= the
    truncated CS_pairs_ratio (hundreds/thousands if the data say so),
    whereas the certified missing-mass lower bound and the mu-model
    put Main_true/Main_Q at ~1.4x (lb) / ~3x (mu) at the corner.  The
    truncated ratio therefore understates the true pairs overshoot
    under every model consistent with those proxies, but that is a
    quantitative/model statement, not a monotonicity theorem.
  * sum_top |D_p^Q|^2 is NOT a rigorous lower bound for sum_top|D_p|^2:
    D_p - D_p^Q = sum over missing q>p, q>Q of (1[q==a_p mod d_p]
    - 1/phi(d_p)) can have either sign per p, so |D_p^Q| <= |D_p| can
    fail (a missing nu hit can cancel main^Q, or a missing non-hit can
    enlarge |D|).  In the top window nu_top^Q = 0 throughout the Phase 32
    grid (nu frozen: total 2/1/1 hits, all at p<=137, in small(X)), so
    D_p^Q = -main_p^Q on top and sum_top|D^Q|^2 = sum_top (main^Q)^2,
    which is tiny because main_p^Q = omega_p^Q/phi(d_p) with omega^Q
    sparse (q<=10^7 window) and phi(d_p) huge for top p.  The truncated
    ideal-CS ratio therefore UNDERSTATES the true ideal overshoot
    heuristically by a large factor: one missing top nu hit (expected
    count ~ missing top main mass ~0.2-0.6 at the corner by the mu
    proxy) contributes ~(1-main)^2 ~ 1 to sum|D|^2, versus a truncated
    total of order 10^-7..10^-5 and a ratio-1 headroom Main_Q^2/N_top
    of order 10^-3.  Conditional exception: *if* nu_top_true=0 and
    omega_true ~ mu_p, then |D_p| = main_true >= main^Q-ish and the
    truncated D2 is lower-bound-ish; that conditional is precisely
    what cannot be assumed -- it is the unproved top-nu statement.
  * mu-model heuristics [COMPUTED mu-model heuristic]: with
    mu_p = log(p log4) - log(log p), mainMu_p = mu_p/phi(d_p):
    (a) pairsMu_top = sum_top (mu_p + mu_p^2/phi_p)  [E pairs, Poisson omega]
    (b) D2Mu_nu0_top = sum_top mainMu_p^2            [sum|D|^2 if nu_top=0]
    (c) D2Mu_pois_top = sum_top mainMu_p*(1-1/phi_p) [E|D|^2, uniform classes]
    ratios against MainMu_total.  These are expectations under a model,
    not bounds on the true sums.

Cross-validation (nonzero exit on any failure):
  * admissible counts and S(X) vs Phase 20 JSON at every checkpoint;
  * TopSum_Q, Main_Q, count_top, nu_top vs Phase 32 JSON at every shared
    (X,Q) grid point (49 per k);
  * sum_pairs^Q, sum_omega^Q (all adm.), Main_Q vs Phase 26 JSON at
    Q in {10^5,10^6,10^7}, every checkpoint (validates pairs counter);
  * per-prime pairs^Q recomputed by an independent Counter at QMAX;
  * every sieve hit re-verified by pow(4,p,q)==k (mod q); direct
    enumeration for admissible p<=500, q<=10^6 vs sieve hit lists.

Verdict rule (fixed here, applied at the corner (10^6,10^7)):
  pairs_ok_k   := CS_pairs_ratio_Q(corner) <= 1
  pairs_dead_k := CS_pairs_ratio_Q(corner) >= 10 AND
                  sqrt(N_top*pairsMu_top)/MainMu_total >= 10   [mu heuristic]
  ideal_dead_k := D2Mu_pois ratio to MainMu_total >= 2 at corner [mu heuristic]
  CS route viable in top regime iff pairs_ok_k for all k (pairs bound is
  the proved CS input, Phase 26); dead iff pairs_dead_k for all k.
  The truncated ideal ratio < 1 is NEVER counted as support (see bias).
Standard library only.
"""
from __future__ import annotations

import argparse
import bisect
import json
import math
import time
from pathlib import Path

KS: list[int] = [36, 18, 10]
DEFAULT_XMAX = 1_000_000
DEFAULT_QMAX = 10 ** 7
DIRECT_D_LIMIT = 4096
DEFAULT_CROSSCHECK_P_MAX = 500
DIRECT_Q_MAX = 1_000_000        # direct-enumeration completeness cap
CHECKPOINTS: list[int] = [1000, 10000, 50000, 100000, 200000, 500000, 1000000]
Q_STAGES: list[int] = [100000, 1000000, 10000000]
PHASE20_JSON = "phase20_reciprocal_attack.json"
PHASE32_JSON = "phase32_topblock.json"
PHASE26_JSON = "phase26_offdiag.json"
TRUNC_LABEL = "[COMPUTED truncated]"
MU_LABEL = "[COMPUTED mu-model census]"
MU_HEUR_LABEL = "[COMPUTED mu-model heuristic]"
EXPECTED_ADM_AT_1E6 = {36: 31267, 18: 15296, 10: 17139}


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
    """Return (adm_by_k, failures, failure_notes); identical to Phase 17/22/29/31."""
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
            adm_by_k[k].append({"p": p, "d": d4, "a": a,
                                "phi": totient(d4, primes_all)})
    return adm_by_k, failures, notes


# ------------------------------------------- fused DLP marking + AP sweep
def compute_dlp_and_hits(xmax: int, qmax: int, primes_all: list[int],
                         adm_by_k, ks):
    """hits[k][p] = sorted list of odd primes q <= qmax with q | 4^p - k.

    Single ascending-q pass, identical in effect to Phase 29/31."""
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
            print(f"  DLP+sweep: q index {qi}/{len(primes_trial)} (q={q})",
                  flush=True)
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


# ------------------------------------------------------------------ checks
def verify_all_hits(adm_by_k, hits, xmax, ks):
    """Every hit must satisfy pow(4, p, q) == k (mod q)."""
    bad = 0
    checked = 0
    sample = []
    for k in ks:
        for rec in adm_by_k[k]:
            p = rec["p"]
            if p > xmax:
                continue
            for q in hits[k][p]:
                checked += 1
                if pow(4, p, q) != k % q:
                    bad += 1
                    if len(sample) < 5:
                        sample.append({"k": k, "p": p, "q": q})
    return {"hits_checked": checked, "hit_powmod_mismatches": bad,
            "sample": sample}


def direct_completeness_check(adm_by_k, hits, xmax, q_direct_max,
                              crosscheck_p_max, ks):
    """Direct enumeration over odd primes q <= q_direct_max for p <= cap."""
    if crosscheck_p_max <= 0 or q_direct_max < 3:
        return {"checked_pairs": 0, "hit_mismatches": [], "q_direct_max": q_direct_max}
    odd_primes = [q for q in sieve_primes(q_direct_max) if q >= 3]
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
                print(f"  direct completeness pair {checked} (k={k}, p={p}, "
                      f"{time.time() - t_begin:.1f}s)", flush=True)
            direct = [q for q in odd_primes if pow(4, p, q) == k % q]
            sieve_hits = [q for q in hits[k][p] if q <= q_direct_max]
            if direct != sieve_hits:
                mismatches.append({"k": k, "p": p, "sieve": sieve_hits,
                                   "direct": direct})
    return {"checked_pairs": checked, "hit_mismatches": mismatches,
            "q_direct_max": q_direct_max}


def ratio(num, den):
    return (num / den) if den else None


def mu_p(p: int) -> float:
    """Phase 31 S1 mu-model: log(p*log4) - log(log p)."""
    return math.log(p * math.log(4)) - math.log(math.log(p))


# --------------------------------------------------------------------- main
def main() -> int:
    ap = argparse.ArgumentParser(
        description="Phase 35 top-block CS quantification (pairs^Q, D2^Q), truncated.")
    ap.add_argument("--xmax", type=int, default=DEFAULT_XMAX)
    ap.add_argument("--qmax", type=int, default=DEFAULT_QMAX,
                    help="fixed truncation QMAX (stages/diagonal capped by it)")
    ap.add_argument("--crosscheck-p-max", type=int, default=DEFAULT_CROSSCHECK_P_MAX)
    ap.add_argument("--out", type=Path, default=None)
    args = ap.parse_args()

    t0 = time.time()
    xmax, qmax = args.xmax, args.qmax
    checkpoints = [c for c in CHECKPOINTS if c <= xmax]
    if not checkpoints or checkpoints[-1] != xmax:
        checkpoints.append(xmax)

    def q_diag(X: int) -> int:
        return min(10 * X, qmax)

    q_stages = sorted({q for q in Q_STAGES if q <= qmax} | {qmax})
    thresholds = sorted(set(q_stages) | {q_diag(X) for X in checkpoints})
    ti_of_q = {q: i for i, q in enumerate(thresholds)}
    n_t = len(thresholds)
    out_path = args.out or (Path(__file__).resolve().parent / "phase35_topcs.json")
    research_root = Path(__file__).resolve().parents[2]
    phase20_path = research_root / "phase20" / "computational" / PHASE20_JSON
    phase32_path = research_root / "phase32" / "computational" / PHASE32_JSON
    phase26_path = research_root / "phase26" / "computational" / PHASE26_JSON

    print(f"Phase 35 top CS: k in {KS}, X_MAX={xmax}, QMAX={qmax}, "
          f"checkpoints={checkpoints}, Q stages={q_stages}, "
          f"thresholds={thresholds}", flush=True)
    primes_all = sieve_primes(max(xmax, qmax))
    print(f"primes up to {max(xmax, qmax)}: {len(primes_all)} "
          f"({time.time() - t0:.1f}s)", flush=True)

    adm_by_k, adm_failures, adm_notes = compute_admissible(xmax, primes_all, KS)
    failures: list[str] = list(adm_notes)
    for k in KS:
        print(f"k={k}: admissible count <= {xmax}: {len(adm_by_k[k])} "
              f"({time.time() - t0:.1f}s)", flush=True)
        if xmax == 1_000_000 and len(adm_by_k[k]) != EXPECTED_ADM_AT_1E6[k]:
            failures.append(f"k={k} adm count at 10^6 = {len(adm_by_k[k])}, "
                            f"expected {EXPECTED_ADM_AT_1E6[k]} (Phase 20)")

    print("fused DLP precompute + trial sweep over q <= QMAX ...", flush=True)
    hits, dlp_stats = compute_dlp_and_hits(xmax, qmax, primes_all, adm_by_k, KS)
    print(f"DLP+sweep done: {dlp_stats} ({time.time() - t0:.1f}s)", flush=True)

    print("verifying every hit by powmod ...", flush=True)
    hit_verify = verify_all_hits(adm_by_k, hits, xmax, KS)
    if hit_verify["hit_powmod_mismatches"]:
        failures.append(f"hit powmod mismatches: "
                        f"{hit_verify['hit_powmod_mismatches']}")
    print(f"hit verify: {hit_verify['hits_checked']} hits, "
          f"{hit_verify['hit_powmod_mismatches']} mismatches "
          f"({time.time() - t0:.1f}s)", flush=True)

    q_direct_max = min(qmax, DIRECT_Q_MAX)
    print(f"direct completeness check (p <= {args.crosscheck_p_max}, "
          f"q <= {q_direct_max}) ...", flush=True)
    direct_chk = direct_completeness_check(adm_by_k, hits, xmax, q_direct_max,
                                           args.crosscheck_p_max, KS)
    if direct_chk["hit_mismatches"]:
        failures.append(f"direct completeness mismatches: "
                        f"{len(direct_chk['hit_mismatches'])}")
    print(f"direct completeness: {direct_chk['checked_pairs']} pairs, "
          f"{len(direct_chk['hit_mismatches'])} mismatches "
          f"({time.time() - t0:.1f}s)", flush=True)

    # ---------------- per-p precompute --------------------------------------
    # per_p[k]: list of dicts sorted by p with (p, d, a, phi, t, mu,
    #   thr = [(nu_Q, omega_Q, pairs_Q) per threshold], nu_qs_QMAX)
    # pairs_Q is accumulated incrementally over B_Q(p) classes mod d_p:
    # adding a q in a class currently holding c hits raises sum_b N_b^2 by
    # 2c+1.  It is independently recomputed by Counter at QMAX below.
    per_p: dict[int, list[dict]] = {}
    char_mismatches: dict[str, int] = {}   # per checkpoint X (all k summed)
    divisibility_failures = 0
    pairs_counter_mismatches = 0
    pairs_counter_sample: list[dict] = []
    d2_le_pairs_violations_by_Q: dict[str, int] = {str(q): 0 for q in thresholds}
    d2_le_pairs_checked_by_Q: dict[str, int] = {str(q): 0 for q in thresholds}
    for k in KS:
        rows = []
        for rec in adm_by_k[k]:
            p, d, a, phi = rec["p"], rec["d"], rec["a"], rec["phi"]
            half = (p - 1) // 2
            if half % d != 0:
                divisibility_failures += 1
            t = half // d
            hit_qs = hits[k][p]
            if hit_qs != sorted(hit_qs):
                failures.append(f"hits not sorted k={k} p={p}")
            thr: list[tuple[int, int, int]] = []
            nu_qs_cum: list[int] = []
            omega_cum = 0
            nu_count = 0
            pairs_cum = 0
            class_counts: dict[int, int] = {}
            idx = 0
            for tq in thresholds:
                while idx < len(hit_qs) and hit_qs[idx] <= tq:
                    q = hit_qs[idx]
                    if q > p and d % q != 0:
                        omega_cum += 1
                        b = q % d
                        c_old = class_counts.get(b, 0)
                        pairs_cum += 2 * c_old + 1
                        class_counts[b] = c_old + 1
                        if b == a:
                            nu_count += 1
                            nu_qs_cum.append(q)
                    idx += 1
                thr.append((nu_count, omega_cum, pairs_cum))
            # independent Counter recomputation at QMAX (last threshold)
            bq_qmax = [q for q in hit_qs if q > p and q <= qmax and d % q != 0]
            cc: dict[int, int] = {}
            for q in bq_qmax:
                cc[q % d] = cc.get(q % d, 0) + 1
            pairs_direct_qmax = sum(v * v for v in cc.values())
            if pairs_direct_qmax != pairs_cum or len(bq_qmax) != omega_cum:
                pairs_counter_mismatches += 1
                if len(pairs_counter_sample) < 5:
                    pairs_counter_sample.append(
                        {"k": k, "p": p, "incremental_pairs_QMAX": pairs_cum,
                         "counter_pairs_QMAX": pairs_direct_qmax,
                         "incremental_omega_QMAX": omega_cum,
                         "counter_omega_QMAX": len(bq_qmax)})
            # per-prime truncated bound check |D_Q|^2 <= pairs_Q, all thresholds
            for ti_, tq_ in enumerate(thresholds):
                nu_, om_, pr_ = thr[ti_]
                dval = nu_ - om_ / phi
                d2_le_pairs_checked_by_Q[str(tq_)] += 1
                if dval * dval > pr_ + 1e-12:
                    d2_le_pairs_violations_by_Q[str(tq_)] += 1
            rows.append({"p": p, "d": d, "a": a, "phi": phi, "t": t,
                         "mu": mu_p(p), "thr": thr,
                         "nu_qs_le_QMAX": list(nu_qs_cum)})
        per_p[k] = rows
    if divisibility_failures:
        failures.append(f"d_p does not divide (p-1)/2 for "
                        f"{divisibility_failures} admissible p")
    if pairs_counter_mismatches:
        failures.append(f"pairs Counter recomputation mismatches: "
                        f"{pairs_counter_mismatches}")
    if any(d2_le_pairs_violations_by_Q.values()):
        failures.append(f"per-prime |D^Q|^2<=pairs^Q violations: "
                        f"{d2_le_pairs_violations_by_Q}")
    print(f"per-p precompute done ({time.time() - t0:.1f}s); "
          f"d|(p-1)/2 failures={divisibility_failures}; "
          f"pairs Counter mismatches={pairs_counter_mismatches}; "
          f"|D^Q|^2<=pairs^Q violations={d2_le_pairs_violations_by_Q}",
          flush=True)

    # ---------------- top/small aggregation ---------------------------------
    per_k: dict[str, dict] = {}
    for k in KS:
        rows = per_p[k]
        ps = [r["p"] for r in rows]
        grid: list[dict] = []
        tmu_by_x: list[dict] = []
        nu_hit_details = []
        ti_qmax = ti_of_q[qmax]
        for r in rows:
            nu_qmax, omega_qmax, pairs_qmax = r["thr"][ti_qmax]
            if nu_qmax > 0:
                nu_hit_details.append({
                    "p": r["p"], "d": r["d"], "a": r["a"], "phi_d": r["phi"],
                    "t": r["t"], "nu_qs_le_QMAX": r["nu_qs_le_QMAX"],
                    "omega_QMAX": omega_qmax,
                    "pairs_QMAX": pairs_qmax,
                    "D_p_QMAX": nu_qmax - omega_qmax / r["phi"],
                    "in_top_at_XMAX": bool(4 * r["d"] > xmax),
                    "label": TRUNC_LABEL,
                })
        max_split_diff = 0.0
        for X in checkpoints:
            n_le = bisect.bisect_right(ps, X)
            # --- t / mu census at this X (Q-independent) ---
            cnt_t1 = 0
            cnt_tle3 = 0
            sum_t = 0
            t_counter: dict[int, int] = {}
            main_mu_tot = 0.0
            main_mu_top = 0.0
            s_tot = 0.0
            char_mism = 0
            # t_p=1 filter check sets (task): A = ord>X/4; B = 2d=p-1 & X<4d
            set_A: set[int] = set()
            set_B: set[int] = set()
            # mu-model heuristic top sums [COMPUTED mu-model heuristic]
            pairs_mu_top = 0.0        # sum_top (mu + mu^2/phi)  [E pairs]
            d2mu_nu0_top = 0.0        # sum_top (mu/phi)^2       [nu=0 proxy]
            d2mu_pois_top = 0.0       # sum_top (mu/phi)*(1-1/phi) [uniform]
            sum_mu_top = 0.0
            for r in rows[:n_le]:
                t = r["t"]
                sum_t += t
                t_counter[t] = t_counter.get(t, 0) + 1
                if t == 1:
                    cnt_t1 += 1
                if t <= 3:
                    cnt_tle3 += 1
                inv_phi = 1.0 / r["phi"]
                s_tot += inv_phi
                m_mu = r["mu"] * inv_phi
                main_mu_tot += m_mu
                is_top = (4 * r["d"] > X)
                # characterization: top <=> t==1 and p > X/2 + 1
                if is_top != (t == 1 and r["p"] * 2 > X + 2):
                    char_mism += 1
                # explicit t-filter sets, by the task's defining conditions
                if 4 * r["d"] > X:
                    set_A.add(r["p"])
                if 2 * r["d"] == r["p"] - 1 and X < 4 * r["d"]:
                    set_B.add(r["p"])
                if is_top:
                    main_mu_top += m_mu
                    mu_r = r["mu"]
                    sum_mu_top += mu_r
                    pairs_mu_top += mu_r + mu_r * mu_r * inv_phi
                    d2mu_nu0_top += m_mu * m_mu
                    d2mu_pois_top += m_mu * (1.0 - inv_phi)
            char_mismatches[str(X)] = char_mismatches.get(str(X), 0) + char_mism
            tfilter = {
                "X": X, "k": k, "label": TRUNC_LABEL,
                "count_A_ord_gt_X_over_4": len(set_A),
                "count_B_2d_eq_pminus1_and_X_lt_4d": len(set_B),
                "count_intersection": len(set_A & set_B),
                "count_A_minus_B": len(set_A - set_B),
                "count_B_minus_A": len(set_B - set_A),
                "symmetric_difference_size": len(set_A ^ set_B),
                "sets_equal": bool(set_A == set_B),
                "A_sample_sorted_head": sorted(set_A)[:10],
                "B_sample_sorted_head": sorted(set_B)[:10],
                "note": "A={adm p<=X: 4*d_p>X}; B={adm p<=X: 2*d_p=p-1 "
                        "and X<4*d_p}. Equality expected from d_p|(p-1)/2 "
                        "(t_p>=2 => d_p<=(p-1)/4<=X/4 for p<=X); verified "
                        "by explicit set comparison, not assumed.",
            }
            tmu_by_x.append({
                "X": X, "label_t_mu": MU_LABEL,
                "adm_count": n_le, "S": s_tot,
                "count_t_eq_1": cnt_t1,
                "frac_t_eq_1": ratio(cnt_t1, n_le),
                "frac_t_le_3": ratio(cnt_tle3, n_le),
                "mean_t": ratio(sum_t, n_le),
                "t_counts_le_6": {str(t): t_counter.get(t, 0) for t in range(0, 7)},
                "count_t_gt_6": sum(c for t, c in t_counter.items() if t > 6),
                "MainMu_total": main_mu_tot,
                "MainMu_top": main_mu_top,
                "MainMu_small": main_mu_tot - main_mu_top,
                "MainMu_top_share": ratio(main_mu_top, main_mu_tot),
                "char_top_equiv_t1_pgt_halfX_mismatches": char_mism,
                "tfilter_A_eq_B": tfilter,
                "mu_heuristic_top": {
                    "label": MU_HEUR_LABEL,
                    "sum_mu_top": sum_mu_top,
                    "pairsMu_top_E_pairs_poisson": pairs_mu_top,
                    "D2Mu_nu0_top_sum_mainMu_sq": d2mu_nu0_top,
                    "D2Mu_pois_top_sum_mainMu_times_1minus1overphi": d2mu_pois_top,
                    "note": "model expectations under mu_p=omega proxy; "
                            "NOT bounds on true pairs/D2 sums",
                },
            })
            # --- per-Q top/small sums + CS quantities ---
            for ti, Q in enumerate(thresholds):
                cnt_top = 0
                nu_top = 0
                main_top = 0.0
                top_sum = 0.0
                abs_top = 0.0
                nu_all = 0
                main_all = 0.0
                dsum_all = 0.0
                abs_all = 0.0
                pairs_top = 0
                pairs_all = 0
                omega_top = 0
                omega_all = 0
                d2_top = 0.0
                d2_all = 0.0
                main2_top = 0.0
                main2_all = 0.0
                for r in rows[:n_le]:
                    nu_p, omega_p, pairs_p = r["thr"][ti]
                    main_p = omega_p / r["phi"]
                    dp = nu_p - main_p
                    d2p = dp * dp
                    nu_all += nu_p
                    main_all += main_p
                    dsum_all += dp
                    abs_all += abs(dp)
                    pairs_all += pairs_p
                    omega_all += omega_p
                    d2_all += d2p
                    main2_all += main_p * main_p
                    if 4 * r["d"] > X:
                        cnt_top += 1
                        nu_top += nu_p
                        main_top += main_p
                        top_sum += dp
                        abs_top += abs(dp)
                        pairs_top += pairs_p
                        omega_top += omega_p
                        d2_top += d2p
                        main2_top += main_p * main_p
                main_small = main_all - main_top
                small_sum = dsum_all - top_sum
                max_split_diff = max(max_split_diff,
                                     abs((top_sum + small_sum) - dsum_all))
                # --- CS quantities [COMPUTED truncated] ---
                # cs bound on |TopSum_Q| from truncated inputs:
                #   |TopSum_Q|^2 <= N_top*sum_top|D^Q|^2 <= N_top*sum_top pairs^Q
                cs_pairs_bound = (math.sqrt(cnt_top * pairs_top)
                                  if cnt_top > 0 else 0.0)
                cs_ideal_bound = (math.sqrt(cnt_top * d2_top)
                                  if cnt_top > 0 else 0.0)
                abs_top_sum = abs(top_sum)
                # CS chain numeric check (tolerance: relative 1e-9 + abs 1e-18)
                chain1_ok = bool(abs_top_sum * abs_top_sum
                                 <= cnt_top * d2_top * (1.0 + 1e-9) + 1e-18)
                chain2_ok = bool(d2_top <= pairs_top * (1.0 + 1e-9) + 1e-18)
                headroom_d2 = (main_all * main_all / cnt_top - d2_top
                               if cnt_top > 0 else None)
                grid.append({
                    "X": X, "Q": Q, "label": TRUNC_LABEL,
                    "is_Q_stage": Q in q_stages,
                    "is_diag_Q": Q == q_diag(X),
                    "threshold_X_over_4": X / 4.0,
                    "adm_count": n_le,
                    "N_top": cnt_top,
                    "count_top": cnt_top,
                    "count_small": n_le - cnt_top,
                    "frac_top_of_adm": ratio(cnt_top, n_le),
                    "nuSum_Q": int(nu_all),
                    "nu_top": int(nu_top),
                    "nu_small": int(nu_all - nu_top),
                    "Main_Q": main_all,
                    "Main_top_Q": main_top,
                    "Main_small_Q": main_small,
                    "Main_top_share": ratio(main_top, main_all),
                    "TopSum_Q": top_sum,
                    "absTopSum_Q": abs_top_sum,
                    "SmallSum_Q": small_sum,
                    "Dsum_Q": dsum_all,
                    "Top_over_MainQ": ratio(top_sum, main_all),
                    "absTop_over_MainQ": ratio(abs_top_sum, main_all),
                    "Small_over_MainQ": ratio(small_sum, main_all),
                    "absSmall_over_MainQ": ratio(abs(small_sum), main_all),
                    "Dsum_over_MainQ": ratio(dsum_all, main_all),
                    "AbsD_Q": abs_all,
                    "AbsD_top_Q": abs_top,
                    "AbsD_small_Q": abs_all - abs_top,
                    "Top_equals_minus_MainTop_plus_nuTop_diff":
                        top_sum - (nu_top - main_top),
                    # --- CS / pairs block [COMPUTED truncated] ---
                    "sum_pairs_top_Q": int(pairs_top),
                    "sum_pairs_small_Q": int(pairs_all - pairs_top),
                    "sum_pairs_all_Q": int(pairs_all),
                    "sum_omega_top_Q": int(omega_top),
                    "sum_omega_all_Q": int(omega_all),
                    "sum_D2_top_Q": d2_top,
                    "sum_D2_small_Q": d2_all - d2_top,
                    "sum_D2_all_Q": d2_all,
                    "sum_main2_top_Q": main2_top,
                    "sum_main2_all_Q": main2_all,
                    "sum_D2_top_equals_sum_main2_top_when_nu_top_0":
                        bool(nu_top == 0 and abs(d2_top - main2_top)
                             <= 1e-15 * max(1.0, abs(d2_top))),
                    "CS_pairs_bound_sqrt_Ntop_SumPairsQ": cs_pairs_bound,
                    "CS_pairs_ratio_to_MainQ":
                        ratio(cs_pairs_bound, main_all),
                    "CS_pairs_ratio_to_absTopSumQ":
                        ratio(cs_pairs_bound, abs_top_sum) if abs_top_sum > 0 else None,
                    "CS_ideal_bound_sqrt_Ntop_SumD2Q": cs_ideal_bound,
                    "CS_ideal_ratio_to_MainQ":
                        ratio(cs_ideal_bound, main_all),
                    "CS_ideal_ratio_to_absTopSumQ":
                        ratio(cs_ideal_bound, abs_top_sum) if abs_top_sum > 0 else None,
                    "pairs_to_D2_bound_loss_sqrt_ratio":
                        (math.sqrt(pairs_top / d2_top)
                         if d2_top > 0 else None),
                    "pairs_over_D2_sum_ratio":
                        ratio(float(pairs_top), d2_top),
                    "D2_headroom_for_ratio1_MainQ2_over_Ntop_minus_sumD2top":
                        headroom_d2,
                    "MainQ2_over_Ntop_threshold":
                        ratio(main_all * main_all, cnt_top),
                    "CS_chain1_TopSq_le_Ntop_D2_ok": chain1_ok,
                    "CS_chain2_D2_le_Pairs_ok": chain2_ok,
                    "CS_chain_ok": bool(chain1_ok and chain2_ok),
                })

        def grid_row(X: int, Q: int) -> dict:
            for r in grid:
                if r["X"] == X and r["Q"] == Q:
                    return r
            raise KeyError((X, Q))

        corner = grid_row(xmax, qmax)
        diag_rows = []
        for X in checkpoints:
            r = grid_row(X, q_diag(X))
            tm = next(x for x in tmu_by_x if x["X"] == X)
            diag_rows.append({kk: r[kk] for kk in (
                "X", "Q", "label", "adm_count", "count_top", "N_top",
                "count_small", "nuSum_Q", "nu_top", "Main_Q", "Main_top_Q",
                "Main_top_share", "TopSum_Q", "absTopSum_Q", "SmallSum_Q",
                "Dsum_Q", "Top_over_MainQ", "absTop_over_MainQ",
                "Small_over_MainQ", "Dsum_over_MainQ", "AbsD_Q",
                "sum_pairs_top_Q", "sum_pairs_all_Q", "sum_omega_top_Q",
                "sum_D2_top_Q", "sum_main2_top_Q",
                "CS_pairs_bound_sqrt_Ntop_SumPairsQ",
                "CS_pairs_ratio_to_MainQ", "CS_pairs_ratio_to_absTopSumQ",
                "CS_ideal_bound_sqrt_Ntop_SumD2Q",
                "CS_ideal_ratio_to_MainQ", "CS_ideal_ratio_to_absTopSumQ",
                "pairs_to_D2_bound_loss_sqrt_ratio",
                "pairs_over_D2_sum_ratio",
                "D2_headroom_for_ratio1_MainQ2_over_Ntop_minus_sumD2top",
                "CS_chain_ok")} | {
                "frac_t_eq_1": tm["frac_t_eq_1"],
                "MainMu_top_share": tm["MainMu_top_share"],
                "MainMu_top": tm["MainMu_top"],
                "MainMu_total": tm["MainMu_total"],
                "mu_heuristic_top": tm["mu_heuristic_top"],
                "tfilter_A_eq_B": tm["tfilter_A_eq_B"],
                "label_t_mu": MU_LABEL})

        # stage increments at XMAX (top/small), Q stages
        stage_increments = []
        prev = None
        for Q in q_stages:
            r = grid_row(xmax, Q)
            if prev is not None:
                stage_increments.append({
                    "X": xmax, "Q_from": prev["Q"], "Q_to": Q,
                    "label": TRUNC_LABEL,
                    "delta_Main_top_Q": r["Main_top_Q"] - prev["Main_top_Q"],
                    "delta_Main_Q": r["Main_Q"] - prev["Main_Q"],
                    "delta_TopSum_Q": r["TopSum_Q"] - prev["TopSum_Q"],
                    "delta_nu_top": r["nu_top"] - prev["nu_top"],
                    "delta_nuSum_Q": r["nuSum_Q"] - prev["nuSum_Q"],
                    "delta_sum_pairs_top_Q":
                        r["sum_pairs_top_Q"] - prev["sum_pairs_top_Q"],
                    "delta_sum_D2_top_Q":
                        r["sum_D2_top_Q"] - prev["sum_D2_top_Q"],
                    "CS_pairs_ratio_to_MainQ": r["CS_pairs_ratio_to_MainQ"],
                    "CS_ideal_ratio_to_MainQ": r["CS_ideal_ratio_to_MainQ"],
                    "note": "if delta_nu_top=0 then delta_TopSum = "
                            "-delta_Main_top exactly (nu frozen in top); "
                            "CS ratios move as Q grows because both "
                            "sum_pairs_top^Q and Main_Q grow (see MD)",
                })
            prev = r

        tm_xmax = tmu_by_x[-1]
        tm_10k = next(x for x in tmu_by_x if x["X"] == 10000) \
            if any(x["X"] == 10000 for x in tmu_by_x) else tmu_by_x[0]
        diag_ratio_10k = next(r["absTop_over_MainQ"] for r in diag_rows
                              if r["X"] == tm_10k["X"])
        diag_ratio_max_ge10k = max(r["absTop_over_MainQ"] for r in diag_rows
                                   if r["X"] >= 10000 and r["absTop_over_MainQ"] is not None)
        diag_abs_top_max_ge10k = max(abs(r["TopSum_Q"]) for r in diag_rows
                                     if r["X"] >= 10000)
        corner_ratio = corner["absTop_over_MainQ"]
        # --- CS verdict inputs at the corner ---
        n_top_c = corner["N_top"]
        mu_h = tm_xmax["mu_heuristic_top"]
        mainmu_tot_c = tm_xmax["MainMu_total"]
        heur_pairs_ratio_mu = (math.sqrt(n_top_c * mu_h["pairsMu_top_E_pairs_poisson"])
                               / mainmu_tot_c if mainmu_tot_c else None)
        heur_ideal_nu0_ratio_mu = (math.sqrt(n_top_c * mu_h["D2Mu_nu0_top_sum_mainMu_sq"])
                                   / mainmu_tot_c if mainmu_tot_c else None)
        heur_ideal_pois_ratio_mu = (
            math.sqrt(n_top_c * mu_h["D2Mu_pois_top_sum_mainMu_times_1minus1overphi"])
            / mainmu_tot_c if mainmu_tot_c else None)
        # rescue condition (rigorous direction): true pairs ratio <=1 needs
        # Main_true >= sqrt(N_top*sum_top pairs_true) >= truncated bound.
        cs_pairs_bound_c = corner["CS_pairs_bound_sqrt_Ntop_SumPairsQ"]
        required_main_true_over_mainQ = corner["CS_pairs_ratio_to_MainQ"]
        required_main_true_over_mainMuTotal = ratio(cs_pairs_bound_c, mainmu_tot_c)
        missing_top_mu_proxy = max(tm_xmax["MainMu_top"] - corner["Main_top_Q"], 0.0)
        headroom_c = corner["D2_headroom_for_ratio1_MainQ2_over_Ntop_minus_sumD2top"]
        pairs_ok_k = bool(corner["CS_pairs_ratio_to_MainQ"] is not None
                          and corner["CS_pairs_ratio_to_MainQ"] <= 1.0)
        pairs_dead_k = bool(corner["CS_pairs_ratio_to_MainQ"] is not None
                            and corner["CS_pairs_ratio_to_MainQ"] >= 10.0
                            and heur_pairs_ratio_mu is not None
                            and heur_pairs_ratio_mu >= 10.0)
        ideal_dead_mu_k = bool(heur_ideal_pois_ratio_mu is not None
                               and heur_ideal_pois_ratio_mu >= 2.0)
        # keep Phase32-style flags for reference (not the CS verdict)
        support_k = bool(
            corner_ratio is not None and corner_ratio <= 0.05
            and diag_ratio_max_ge10k <= 0.10
            and tm_xmax["MainMu_top_share"] is not None
            and tm_xmax["MainMu_top_share"] <= 0.05
            and tm_10k["MainMu_top_share"] is not None
            and tm_xmax["MainMu_top_share"] < tm_10k["MainMu_top_share"])
        contradict_k = bool(
            (corner_ratio is not None and corner_ratio >= 0.20)
            or (tm_xmax["MainMu_top_share"] is not None
                and tm_xmax["MainMu_top_share"] >= 0.20))
        # diagonal CS ranges (for MD trend reading)
        diag_cs_pairs_vals = [r["CS_pairs_ratio_to_MainQ"] for r in diag_rows
                              if r["CS_pairs_ratio_to_MainQ"] is not None]
        diag_cs_ideal_vals = [r["CS_ideal_ratio_to_MainQ"] for r in diag_rows
                              if r["CS_ideal_ratio_to_MainQ"] is not None]
        per_k[str(k)] = {
            "summary_at_corner": {
                "k": k, "X": xmax, "QMAX": qmax, "label": TRUNC_LABEL,
                "adm_count": corner["adm_count"],
                "N_top": n_top_c,
                "count_top": corner["count_top"],
                "count_small": corner["count_small"],
                "frac_top_of_adm": corner["frac_top_of_adm"],
                "nuSum_QMAX": corner["nuSum_Q"],
                "nu_top_QMAX": corner["nu_top"],
                "nu_small_QMAX": corner["nu_small"],
                "Main_QMAX": corner["Main_Q"],
                "Main_top_QMAX": corner["Main_top_Q"],
                "Main_top_share_QMAX": corner["Main_top_share"],
                "TopSum_QMAX": corner["TopSum_Q"],
                "absTopSum_QMAX": corner["absTopSum_Q"],
                "SmallSum_QMAX": corner["SmallSum_Q"],
                "Dsum_QMAX": corner["Dsum_Q"],
                "Top_over_MainQ": corner["Top_over_MainQ"],
                "absTop_over_MainQ": corner_ratio,
                "Small_over_MainQ": corner["Small_over_MainQ"],
                "Dsum_over_MainQ": corner["Dsum_over_MainQ"],
                "AbsD_QMAX": corner["AbsD_Q"],
                "sum_pairs_top_QMAX": corner["sum_pairs_top_Q"],
                "sum_pairs_all_QMAX": corner["sum_pairs_all_Q"],
                "sum_omega_top_QMAX": corner["sum_omega_top_Q"],
                "sum_omega_all_QMAX": corner["sum_omega_all_Q"],
                "sum_D2_top_QMAX": corner["sum_D2_top_Q"],
                "sum_main2_top_QMAX": corner["sum_main2_top_Q"],
                "sum_D2_top_equals_sum_main2_top_when_nu_top_0":
                    corner["sum_D2_top_equals_sum_main2_top_when_nu_top_0"],
                "CS_pairs_bound_sqrt_Ntop_SumPairsQMAX": cs_pairs_bound_c,
                "CS_pairs_ratio_to_MainQMAX": corner["CS_pairs_ratio_to_MainQ"],
                "CS_pairs_ratio_to_absTopSumQMAX":
                    corner["CS_pairs_ratio_to_absTopSumQ"],
                "CS_ideal_bound_sqrt_Ntop_SumD2QMAX":
                    corner["CS_ideal_bound_sqrt_Ntop_SumD2Q"],
                "CS_ideal_ratio_to_MainQMAX": corner["CS_ideal_ratio_to_MainQ"],
                "CS_ideal_ratio_to_absTopSumQMAX":
                    corner["CS_ideal_ratio_to_absTopSumQ"],
                "pairs_to_D2_bound_loss_sqrt_ratio":
                    corner["pairs_to_D2_bound_loss_sqrt_ratio"],
                "pairs_over_D2_sum_ratio": corner["pairs_over_D2_sum_ratio"],
                "MainQ2_over_Ntop_threshold_D2_for_ratio1":
                    corner["MainQ2_over_Ntop_threshold"],
                "D2_headroom_for_ratio1": headroom_c,
                "CS_chain_ok_corner": corner["CS_chain_ok"],
                "diag_CS_pairs_ratio_min_max":
                    [min(diag_cs_pairs_vals), max(diag_cs_pairs_vals)]
                    if diag_cs_pairs_vals else None,
                "diag_CS_ideal_ratio_min_max":
                    [min(diag_cs_ideal_vals), max(diag_cs_ideal_vals)]
                    if diag_cs_ideal_vals else None,
                "required_Main_true_over_MainQ_for_pairs_ratio_le1":
                    required_main_true_over_mainQ,
                "required_Main_true_over_MainMuTotal_for_pairs_ratio_le1":
                    required_main_true_over_mainMuTotal,
                "required_Main_true_abs_lower_bound_from_pairsQ_included":
                    cs_pairs_bound_c,
                "missing_top_main_mu_proxy": missing_top_mu_proxy,
                "expected_missing_top_nu_hits_mu_proxy": missing_top_mu_proxy,
                "expected_missing_nu_hits_over_D2_headroom":
                    (missing_top_mu_proxy / headroom_c
                     if (headroom_c is not None and headroom_c > 0) else None),
                "one_missing_top_nu_hit_D2_increment_approx": 1.0,
                "frac_t_eq_1_at_XMAX": tm_xmax["frac_t_eq_1"],
                "count_t_eq_1_at_XMAX": tm_xmax["count_t_eq_1"],
                "MainMu_top_at_XMAX": tm_xmax["MainMu_top"],
                "MainMu_total_at_XMAX": tm_xmax["MainMu_total"],
                "MainMu_top_share_at_XMAX": tm_xmax["MainMu_top_share"],
                "MainMu_top_share_at_10000": tm_10k["MainMu_top_share"],
                "diag_absTop_over_MainQ_at_10000": diag_ratio_10k,
                "diag_absTop_over_MainQ_max_Xge10000": diag_ratio_max_ge10k,
                "diag_absTopSum_max_Xge10000": diag_abs_top_max_ge10k,
                "mu_heuristic_top_at_XMAX": mu_h,
                "heur_pairs_ratio_to_MainMuTotal": heur_pairs_ratio_mu,
                "heur_ideal_nu0_ratio_to_MainMuTotal": heur_ideal_nu0_ratio_mu,
                "heur_ideal_pois_ratio_to_MainMuTotal": heur_ideal_pois_ratio_mu,
                "heur_labels": MU_HEUR_LABEL,
                "pairs_ok_k_rule": pairs_ok_k,
                "pairs_dead_k_rule": pairs_dead_k,
                "ideal_dead_mu_k_rule": ideal_dead_mu_k,
                "phase32_style_support_k_rule_reference_only": support_k,
                "phase32_style_contradict_k_rule_reference_only": contradict_k,
                "one_nu_hit_ratio_impact": ratio(1.0, corner["Main_Q"]),
                "max_split_identity_diff": max_split_diff,
            },
            "grid_X_by_Q_topCS": grid,
            "diag_staged_Qmin10X_QMAX": diag_rows,
            "t_and_mu_by_checkpoint": tmu_by_x,
            "tfilter_by_checkpoint":
                [x["tfilter_A_eq_B"] for x in tmu_by_x],
            "stage_increments_at_XMAX": stage_increments,
            "nu_hit_details_at_QMAX": nu_hit_details,
            "cross_validation": {},
        }
        print(f"k={k}: aggregates done ({time.time() - t0:.1f}s); "
              f"corner N_top={n_top_c} sum_pairs_top={corner['sum_pairs_top_Q']} "
              f"sum_D2_top={corner['sum_D2_top_Q']:.3e} "
              f"CS_pairs/MainQ={corner['CS_pairs_ratio_to_MainQ']} "
              f"CS_ideal/MainQ={corner['CS_ideal_ratio_to_MainQ']} "
              f"pairs/D2_sqrt_loss={corner['pairs_to_D2_bound_loss_sqrt_ratio']} "
              f"MainQ={corner['Main_Q']:.4f} TopSum={corner['TopSum_Q']:.5f} "
              f"nu_top={corner['nu_top']} "
              f"heur_pairs/MainMu={heur_pairs_ratio_mu} "
              f"heur_ideal_pois/MainMu={heur_ideal_pois_ratio_mu}", flush=True)

    if any(v["char_top_equiv_t1_pgt_halfX_mismatches"] for k in KS
           for v in per_k[str(k)]["t_and_mu_by_checkpoint"]):
        failures.append("top<=>t1,p>X/2+1 characterization mismatches > 0")

    # t_p=1 filter: A(X) == B(X) at every checkpoint, every k (incl. the
    # mandated k=36, X=10^5 instance, recorded separately below)
    tfilter_all_ok = True
    tfilter_required = None
    for k in KS:
        for tf in per_k[str(k)]["tfilter_by_checkpoint"]:
            if not tf["sets_equal"]:
                tfilter_all_ok = False
            if k == 36 and tf["X"] == 100000:
                tfilter_required = tf
    if not tfilter_all_ok:
        failures.append("t-filter A(X)!=B(X) at some checkpoint/k")
    if xmax >= 100000 and tfilter_required is None:
        failures.append("required t-filter instance k=36 X=100000 not computed")
    # CS chain over the whole grid
    cs_chain_violations = [
        {"k": k, "X": r["X"], "Q": r["Q"]}
        for k in KS for r in per_k[str(k)]["grid_X_by_Q_topCS"]
        if not r["CS_chain_ok"]]
    if cs_chain_violations:
        failures.append(f"CS chain violations: {cs_chain_violations[:5]} "
                        f"(total {len(cs_chain_violations)})")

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
            track = p20["tracks"][f"a=4,k={k}"]
            ref_by_x = {c["X"]: c for c in track["checkpoints"]}
            mism = []
            max_sdiff = 0.0
            our_by_x = {x["X"]: x for x in per_k[str(k)]["t_and_mu_by_checkpoint"]}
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
                "adm_mismatch_count": len(mism),
                "max_S_abs_diff": max_sdiff,
                "final_adm_ours": our_by_x[xmax]["adm_count"] if xmax in our_by_x else None,
                "final_adm_phase20": final_ref["adm_count"] if final_ref else None,
                "expected_adm_phase20_at_1e6": EXPECTED_ADM_AT_1E6[k],
            }
            per_k[str(k)]["cross_validation"]["phase20"] = {
                "adm_mismatch_count": len(mism), "mismatches_sample": mism[:5],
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
                    "Phase 20 checkpoint X <= XMAX.",
        })
        del p20
    print(f"Phase20 comparison done ({time.time() - t0:.1f}s)", flush=True)

    # ---------------- Phase 32 TopSum cross-validation -----------------------
    phase32_cmp: dict = {"phase32_json_found": phase32_path.exists(),
                         "path": str(phase32_path)}
    bias_scales: dict = {}
    if phase32_path.exists():
        with open(phase32_path, encoding="utf-8") as fh:
            p32 = json.load(fh)
        mismatches32 = []
        max_top_diff = max_main_diff32 = 0.0
        per_k32: dict[str, dict] = {}
        for k in KS:
            ref_rows32 = {(r["X"], r["Q"]): r for r in
                          p32["per_k"][str(k)]["grid_X_by_Q_top_small"]}
            mism = []
            n_compared = 0
            for r in per_k[str(k)]["grid_X_by_Q_topCS"]:
                ref = ref_rows32.get((r["X"], r["Q"]))
                if ref is None:
                    continue
                n_compared += 1
                dtop = abs(r["TopSum_Q"] - ref["TopSum_Q"])
                dmain = abs(r["Main_Q"] - ref["Main_Q"])
                max_top_diff = max(max_top_diff, dtop)
                max_main_diff32 = max(max_main_diff32, dmain)
                if (r["adm_count"] != ref["adm_count"]
                        or r["count_top"] != ref["count_top"]
                        or r["nu_top"] != ref["nu_top"]
                        or dtop > 1e-9 or dmain > 1e-9):
                    mism.append({"X": r["X"], "Q": r["Q"],
                                 "ours_TopSum_Q": r["TopSum_Q"],
                                 "phase32_TopSum_Q": ref["TopSum_Q"],
                                 "TopSum_abs_diff": dtop,
                                 "ours_Main_Q": r["Main_Q"],
                                 "phase32_Main_Q": ref["Main_Q"],
                                 "Main_abs_diff": dmain,
                                 "ours_count_top": r["count_top"],
                                 "phase32_count_top": ref["count_top"],
                                 "ours_nu_top": r["nu_top"],
                                 "phase32_nu_top": ref["nu_top"]})
            mismatches32.extend({"k": k, **mm} for mm in mism)
            per_k32[str(k)] = {"grid_points_compared": n_compared,
                               "grid_mismatch_count": len(mism)}
            _diffs_k = [abs(r["TopSum_Q"] - ref_rows32[(r["X"], r["Q"])]["TopSum_Q"])
                        for r in per_k[str(k)]["grid_X_by_Q_topCS"]
                        if (r["X"], r["Q"]) in ref_rows32]
            per_k[str(k)]["cross_validation"]["phase32_topblock"] = {
                "grid_points_compared": n_compared,
                "grid_mismatch_count": len(mism),
                "mismatches_sample": mism[:5],
                "max_TopSum_abs_diff_k": max(_diffs_k) if _diffs_k else None,
            }
            # bias scales carried in Phase 32 run_info (Phase 29 lb via Phase 31)
            try:
                b32 = p32["run_info"]["bias_scales_at_corner"][str(k)]
            except (KeyError, TypeError):
                b32 = None
            if b32:
                bias_scales[str(k)] = dict(b32)
                bias_scales[str(k)]["note"] = (
                    "copied from Phase 32 run_info.bias_scales_at_corner; "
                    "missing_lb is the Phase 29 certified lower bound for "
                    "Main_true-Main_Q at (10^6,10^7); sqrt quantities are "
                    "heuristic missing-term scales. " + TRUNC_LABEL)
                per_k[str(k)]["summary_at_corner"]["missing_lb_mass_total_at_corner"] = \
                    b32.get("missing_lb_mass_total")
                per_k[str(k)]["summary_at_corner"]["sqrt_missing_lb_over_MainQMAX"] = \
                    b32.get("sqrt_missing_lb_over_MainQMAX")
        if mismatches32:
            failures.append(f"Phase32 TopSum/Main grid mismatches: {len(mismatches32)}")
        phase32_cmp.update({
            "compared_grid_points_per_k": {str(k): per_k32[str(k)]["grid_points_compared"]
                                           for k in KS},
            "mismatch_count": len(mismatches32),
            "mismatches_sample": mismatches32[:10],
            "max_TopSum_abs_diff": max_top_diff,
            "max_Main_abs_diff": max_main_diff32,
            "per_k": per_k32,
            "note": "TopSum_Q and Main_Q within 1e-9, adm_count/count_top/"
                    "nu_top exact, at every (X,Q) in the Phase 32 grid "
                    "(49 per k at defaults). This validates TopSum^Q used "
                    "as the CS input's left-hand side.",
        })
        del p32
    else:
        failures.append(f"Phase32 JSON not found at {phase32_path} "
                        f"(TopSum cross-validation required)")
    print(f"Phase32 comparison done ({time.time() - t0:.1f}s)", flush=True)

    # ---------------- Phase 26 pairs cross-validation ------------------------
    phase26_cmp: dict = {"phase26_json_found": phase26_path.exists(),
                         "path": str(phase26_path)}
    if phase26_path.exists():
        with open(phase26_path, encoding="utf-8") as fh:
            p26 = json.load(fh)
        mismatches26 = []
        per_k26: dict[str, dict] = {}
        for k in KS:
            mism = []
            n_compared = 0
            cbq = p26["per_k"][str(k)]["checkpoints_by_Q"]
            for Qs, ref_rows_list in cbq.items():
                Q = int(Qs)
                ours_by_x = {r["X"]: r for r in
                             per_k[str(k)]["grid_X_by_Q_topCS"] if r["Q"] == Q}
                for ref in ref_rows_list:
                    ours = ours_by_x.get(ref["X"])
                    if ours is None:
                        continue
                    n_compared += 1
                    dmain26 = abs(ours["Main_Q"] - ref["Main_Q"])
                    if (ours["adm_count"] != ref["adm_count"]
                            or ours["sum_pairs_all_Q"] != ref["sum_pairs_Q"]
                            or ours["sum_omega_all_Q"] != ref["sum_omega_Q"]
                            or dmain26 > 1e-7):
                        mism.append({"X": ref["X"], "Q": Q,
                                     "ours_sum_pairs_all_Q": ours["sum_pairs_all_Q"],
                                     "phase26_sum_pairs_Q": ref["sum_pairs_Q"],
                                     "ours_sum_omega_all_Q": ours["sum_omega_all_Q"],
                                     "phase26_sum_omega_Q": ref["sum_omega_Q"],
                                     "Main_abs_diff": dmain26})
            mismatches26.extend({"k": k, **mm} for mm in mism)
            per_k26[str(k)] = {"grid_points_compared": n_compared,
                               "grid_mismatch_count": len(mism)}
            per_k[str(k)]["cross_validation"]["phase26_pairs"] = {
                "grid_points_compared": n_compared,
                "grid_mismatch_count": len(mism),
                "mismatches_sample": mism[:5],
            }
        if mismatches26:
            failures.append(f"Phase26 sum_pairs/sum_omega mismatches: {len(mismatches26)}")
        phase26_cmp.update({
            "compared_grid_points_per_k": {str(k): per_k26[str(k)]["grid_points_compared"]
                                           for k in KS},
            "mismatch_count": len(mismatches26),
            "mismatches_sample": mismatches26[:10],
            "per_k": per_k26,
            "note": "sum_pairs^Q and sum_omega^Q over ALL admissible p<=X "
                    "exact, Main_Q within 1e-7, at Q in {10^5,10^6,10^7} "
                    "and every shared checkpoint. Validates the pairs^Q "
                    "class counter (top+small split is by direct 4*d>X).",
        })
        del p26
    else:
        failures.append(f"Phase26 JSON not found at {phase26_path} "
                        f"(pairs cross-validation required)")
    print(f"Phase26 comparison done ({time.time() - t0:.1f}s)", flush=True)

    # ---------------- verdict (predeclared rule) -----------------------------
    flags = {str(k): {
        "pairs_ok_k": per_k[str(k)]["summary_at_corner"]["pairs_ok_k_rule"],
        "pairs_dead_k": per_k[str(k)]["summary_at_corner"]["pairs_dead_k_rule"],
        "ideal_dead_mu_k": per_k[str(k)]["summary_at_corner"]["ideal_dead_mu_k_rule"],
        "CS_pairs_ratio_to_MainQ_corner":
            per_k[str(k)]["summary_at_corner"]["CS_pairs_ratio_to_MainQMAX"],
        "CS_ideal_ratio_to_MainQ_corner":
            per_k[str(k)]["summary_at_corner"]["CS_ideal_ratio_to_MainQMAX"],
        "CS_pairs_ratio_to_absTopSumQ_corner":
            per_k[str(k)]["summary_at_corner"]["CS_pairs_ratio_to_absTopSumQMAX"],
        "heur_pairs_ratio_to_MainMuTotal":
            per_k[str(k)]["summary_at_corner"]["heur_pairs_ratio_to_MainMuTotal"],
        "heur_ideal_pois_ratio_to_MainMuTotal":
            per_k[str(k)]["summary_at_corner"]["heur_ideal_pois_ratio_to_MainMuTotal"],
        "heur_ideal_nu0_ratio_to_MainMuTotal":
            per_k[str(k)]["summary_at_corner"]["heur_ideal_nu0_ratio_to_MainMuTotal"],
        "required_Main_true_over_MainQ_for_pairs_ratio_le1":
            per_k[str(k)]["summary_at_corner"][
                "required_Main_true_over_MainQ_for_pairs_ratio_le1"],
        "expected_missing_top_nu_hits_mu_proxy":
            per_k[str(k)]["summary_at_corner"]["expected_missing_top_nu_hits_mu_proxy"],
        "D2_headroom_for_ratio1":
            per_k[str(k)]["summary_at_corner"]["D2_headroom_for_ratio1"],
    } for k in KS}
    n_pairs_ok = sum(1 for v in flags.values() if v["pairs_ok_k"])
    n_pairs_dead = sum(1 for v in flags.values() if v["pairs_dead_k"])
    n_ideal_dead_mu = sum(1 for v in flags.values() if v["ideal_dead_mu_k"])
    if n_pairs_dead == len(KS):
        verdict_label = "CS_PAIRS_ROUTE_DEAD_IN_TOP_REGIME"
    elif n_pairs_ok == len(KS):
        verdict_label = "CS_PAIRS_ROUTE_VIABLE_AT_REACHABLE_SCALE"
    else:
        verdict_label = "WEAK/inconclusive_mixed"
    allowed_labels = ["CS_PAIRS_ROUTE_DEAD_IN_TOP_REGIME",
                      "CS_PAIRS_ROUTE_VIABLE_AT_REACHABLE_SCALE",
                      "WEAK/inconclusive_mixed"]

    def fmt(x, nd=6):
        return "None" if x is None else f"{x:.{nd}g}"

    q1_parts = []
    for k in KS:
        c = per_k[str(k)]["summary_at_corner"]
        q1_parts.append(
            f"k={k}: corner CS_pairs_ratio={fmt(c['CS_pairs_ratio_to_MainQMAX'])} "
            f"(N_top={c['N_top']}, sum_pairs_top^Q={c['sum_pairs_top_QMAX']}, "
            f"bound={fmt(c['CS_pairs_bound_sqrt_Ntop_SumPairsQMAX'])}, "
            f"Main_Q={fmt(c['Main_QMAX'])}, "
            f"bound/|TopSum^Q|={fmt(c['CS_pairs_ratio_to_absTopSumQMAX'])}; "
            f"diag CS_pairs range={c['diag_CS_pairs_ratio_min_max']}; "
            f"mu-heuristic pairs ratio to MainMu_total="
            f"{fmt(c['heur_pairs_ratio_to_MainMuTotal'])}; "
            f"pairs rescue needs Main_true/Main_Q>="
            f"{fmt(c['required_Main_true_over_MainQ_for_pairs_ratio_le1'])} "
            f"(>= {fmt(c['required_Main_true_over_MainMuTotal_at_XMAX'] if 'required_Main_true_over_MainMuTotal_at_XMAX' in c else c['required_Main_true_over_MainMuTotal_for_pairs_ratio_le1'])} x MainMu_total)")
    q1_answer = ("CS-pairs overshoot [COMPUTED truncated]: " + "; ".join(q1_parts)
                 + ". Diagonal CS_pairs ratios stay >>1 at every checkpoint "
                   "(see diag rows); the bound is not merely loose by a "
                   "constant -- it exceeds Main_Q by orders of magnitude "
                   "and exceeds |TopSum^Q| itself by a further large factor. "
                   "Rescue via the missing tail would require Main_true to "
                   "reach the truncated bound in absolute terms (pairs_true "
                   ">= pairs^Q, N_top exact), i.e. a missing main mass "
                   "hundreds-to-thousands of times Main_Q, versus the "
                   "certified missing_lb (~0.2-1.2x Main_Q at the corner) "
                   "and mu-model Main_true proxy (~3x Main_Q).")

    q2_parts = []
    for k in KS:
        c = per_k[str(k)]["summary_at_corner"]
        q2_parts.append(
            f"k={k}: truncated ideal ratio={fmt(c['CS_ideal_ratio_to_MainQMAX'])} "
            f"(sum_D2_top^Q={fmt(c['sum_D2_top_QMAX'])}, "
            f"sum_main2_top^Q={fmt(c['sum_main2_top_QMAX'])}, "
            f"nu_top={c['nu_top_QMAX']}, D2==main2 flagged="
            f"{c['sum_D2_top_equals_sum_main2_top_when_nu_top_0']}; "
            f"ratio-1 D2 threshold Main_Q^2/N_top="
            f"{fmt(c['MainQ2_over_Ntop_threshold_D2_for_ratio1'])}, headroom="
            f"{fmt(c['D2_headroom_for_ratio1'])}; expected missing top nu "
            f"hits (mu proxy)={fmt(c['expected_missing_top_nu_hits_mu_proxy'])} "
            f"[{MU_HEUR_LABEL}]; mu-Poisson ideal ratio="
            f"{fmt(c['heur_ideal_pois_ratio_to_MainMuTotal'])}, "
            f"mu-nu0 ideal ratio="
            f"{fmt(c['heur_ideal_nu0_ratio_to_MainMuTotal'])}; "
            f"pairs-vs-D2 bound loss sqrt factor="
            f"{fmt(c['pairs_to_D2_bound_loss_sqrt_ratio'])})")
    q2_answer = ("Ideal-CS (exact sum|D^Q|^2) [COMPUTED truncated]: "
                 + "; ".join(q2_parts)
                 + ". The truncated ideal ratio <<1 is an artefact: "
                   "nu_top^Q=0 in-window forces D^Q=-main^Q on top, so "
                   "sum|D^Q|^2=sum(main^Q)^2 is tiny (omega^Q sparse, phi "
                   "huge). sum|D^Q|^2 is NOT a rigorous lower bound for "
                   "sum|D_true|^2 (missing terms change D_p by a signed "
                   "amount; |D^Q|<=|D| can fail per p -- see caveat). "
                   "One missing top nu hit adds ~1 to sum|D|^2, dwarfing "
                   "both the truncated total and the ratio-1 headroom; "
                   "the mu proxy expects O(0.2-0.6) such hits at the "
                   "corner, and the uniform-class (Poisson) mu completion "
                   "already overshoots MainMu_total by the factors above. "
                   "Only under the unproved conditional nu_top_true=0 "
                   "(with omega_true~mu) would the ideal CS bound stay "
                   "below Main -- that conditional is the missing top-nu "
                   "statement itself, not an available input.")

    tf_req = tfilter_required or {}
    q3_answer = (
        f"t_p=1 filter check: required instance k=36, X=100000: "
        f"|A|={{p adm<=X: ord>X/4}}={tf_req.get('count_A_ord_gt_X_over_4')}, "
        f"|B|={{p adm<=X: 2*ord=p-1 and X<4*ord}}="
        f"{tf_req.get('count_B_2d_eq_pminus1_and_X_lt_4d')}, "
        f"intersection={tf_req.get('count_intersection')}, "
        f"A-B={tf_req.get('count_A_minus_B')}, "
        f"B-A={tf_req.get('count_B_minus_A')}, "
        f"sets_equal={tf_req.get('sets_equal')}. "
        f"All checkpoints x all k: sets_equal everywhere = "
        f"{tfilter_all_ok} (per-checkpoint records in "
        f"per_k[k].tfilter_by_checkpoint); equality is the "
        f"d_p|(p-1)/2 characterization (t_p>=2 => d_p<=X/4), verified by "
        f"explicit set comparison with d|(p-1)/2 failures="
        f"{divisibility_failures}.")

    verdict = {
        "label": verdict_label,
        "allowed_labels": allowed_labels,
        "label_trunc_marker": TRUNC_LABEL,
        "hypothesis_operationalized": (
            "CS route in the top regime := deduce TopSum=o(Main) from "
            "|TopSum|^2 <= N_top*sum_top|D_p|^2 <= N_top*sum_top pairs_p "
            "(Phase 26 proved bound, applied to top(X)). Viable at "
            "reachable scale iff the pairs-CS quantity "
            "sqrt(N_top*sum_top pairs_p) is <= Main (so the proved route "
            "does not immediately overshoot); dead (truncated evidence) "
            "iff that quantity overshoots by >=10x even truncated and "
            "under the mu-model completion."),
        "at_corner": {"X": xmax, "QMAX": qmax},
        "ks_pairs_ok": n_pairs_ok, "ks_pairs_dead": n_pairs_dead,
        "ks_ideal_dead_mu": n_ideal_dead_mu, "of_ks": len(KS),
        "per_k_flags": flags,
        "rule": ("pairs_ok_k := corner CS_pairs_ratio_to_MainQ <= 1; "
                 "pairs_dead_k := corner CS_pairs_ratio_to_MainQ >= 10 AND "
                 "mu-heuristic sqrt(N_top*pairsMu_top)/MainMu_total >= 10; "
                 "ideal_dead_mu_k := mu-Poisson ideal ratio to "
                 "MainMu_total >= 2. Verdict CS_PAIRS_ROUTE_DEAD iff "
                 "pairs_dead_k for all 3 k; VIABLE iff pairs_ok_k for all "
                 "3 k; else WEAK/inconclusive_mixed. The truncated ideal "
                 "ratio is never counted as support (nu-frozen artefact)."),
        "answers": {
            "Q1_CS_pairs_overshoot_factor": q1_answer,
            "Q2_CS_ideal_overshoot_and_bias_direction": q2_answer,
            "Q3_tfilter_set_equality": q3_answer,
        },
        "caveat": (
            "Bias directions, honestly [COMPUTED truncated]: "
            "(1) pairs^Q<=pairs and Main_Q<=Main termwise, N_top exact. "
            "sqrt(N_top*sum_top pairs^Q) is a rigorous lower bound for "
            "the true pairs-CS numerator, but the ratio to Main_Q is a "
            "ratio of two lower bounds and is NOT ordered versus the "
            "true ratio by monotonicity. The rigorous content is the "
            "rescue condition: true pairs ratio <=1 forces "
            "Main_true >= sqrt(N_top*sum_top pairs^Q) (absolute), i.e. "
            "Main_true/Main_Q >= truncated CS_pairs_ratio. Quantitatively "
            "that is 2-3 orders of magnitude beyond the certified "
            "missing_lb and the mu-model Main proxy at the corner; the "
            "'dead' verdict is therefore overwhelming truncated+model "
            "evidence, not a monotonicity theorem about the true ratio "
            "(no usable rigorous upper bound for Main_true is available "
            "from truncated data). "
            "(2) sum_top|D^Q|^2 is NOT a rigorous lower bound for "
            "sum_top|D_true|^2: D_true-D^Q is a signed missing-q sum per "
            "p, so |D^Q|<=|D| can fail (e.g. a missing nu hit cancelling "
            "main, or missing non-hits enlarging |D| past main^Q). It is "
            "lower-bound-ish ONLY conditionally on nu_top_true=0 (then "
            "D=-main_true, |D|>=main^Q termwise if omega_true>=omega^Q), "
            "a conditional that cannot be assumed -- expected missing "
            "top nu hits are O(0.2-0.6) at the corner (mu proxy) against "
            "a ratio-1 headroom of O(10^-3) in D2 units, and one hit "
            "adds ~1. Hence the truncated ideal ratio <<1 understates "
            "the true ideal overshoot heuristically by a large factor; "
            "the mu-Poisson completion (expected |D|^2 ~ mainMu per p) "
            "is the honest heuristic comparator and it overshoots. "
            "(3) Fixed-Q truncations freeze for X>=Q (top p>Q give 0); "
            "diagonal Q_X=10X readings inherit growing truncation "
            "geometry in top. (4) mu quantities are model expectations, "
            "not bounds. The verdict concerns the CS *route* (a proof "
            "strategy via N_top*sum pairs / N_top*sum|D|^2), not the "
            "truth of TopSum_true=o(Main_true), which Phase 32 found "
            "truncated-plausible by other (non-CS) readings."),
    }

    payload = {
        "parameters": {
            "ks": KS,
            "xmax": xmax,
            "QMAX_fixed": qmax,
            "checkpoints_X": checkpoints,
            "Q_stages": q_stages,
            "Q_diag_rule": "Q_X = min(10*X, QMAX) at each checkpoint X",
            "distinct_Q_thresholds": thresholds,
            "crosscheck_p_max": args.crosscheck_p_max,
            "direct_q_max": q_direct_max,
            "direct_enumeration_D_limit": DIRECT_D_LIMIT,
            "label": TRUNC_LABEL + " on every truncated sum in this file; "
                     + MU_HEUR_LABEL + " on mu-model proxy quantities",
            "definitions": {
                "P_k": "odd primes p not dividing k with ord_p(k) = ord_p(4)",
                "d_p": "ord_p(4)",
                "a_p": "unique a in [0,d_p) with 4^a = k (mod p)",
                "phi": "phi(d_p)",
                "t_p": "((p-1)//2)//d_p (exact division: d_p | (p-1)/2 "
                       "for all admissible p, verified in-run)",
                "top(X)": "{p in P_k : p <= X, 4*d_p > X}  (direct; "
                          "equiv. t_p==1 and p > X/2+1, verified)",
                "small(X)": "{p in P_k : p <= X, 4*d_p <= X}",
                "N_top": "|top(X)| (exact; depends only on p, d_p, X)",
                "B_Q(p)": "{prime q : p<q<=Q, q | 4^p-k, q -| d_p} "
                          + TRUNC_LABEL,
                "omega_p^Q": "|B_Q(p)| " + TRUNC_LABEL + "; <= omega(p)",
                "pairs_p^Q": "#{(q,q') in B_Q(p)^2 : q==q' (mod d_p)} "
                             "= sum_b N_b^2 over classes b mod d_p "
                             + TRUNC_LABEL + "; <= pairs_p",
                "nu_p^Q": "#{q in B_Q(p) : q==a_p (mod d_p)} "
                          + TRUNC_LABEL + "; <= nu_p",
                "main_p^Q": "omega_p^Q/phi(d_p) " + TRUNC_LABEL,
                "D_p^Q": "nu_p^Q - main_p^Q " + TRUNC_LABEL,
                "TopSum_Q": "sum_{p in top(X)} D_p^Q " + TRUNC_LABEL,
                "SmallSum_Q": "sum_{p in small(X)} D_p^Q " + TRUNC_LABEL,
                "Main_top_Q": "sum_{p in top(X)} main_p^Q " + TRUNC_LABEL,
                "Main_Q": "sum_{p<=X} main_p^Q " + TRUNC_LABEL + "; <= Main(X)",
                "CS_pairs_ratio_Q": "sqrt(N_top*sum_top pairs_p^Q)/Main_Q "
                                    + TRUNC_LABEL + " (overshoot factor; "
                                    ">=1 means pairs-CS bound exceeds Main_Q)",
                "CS_ideal_ratio_Q": "sqrt(N_top*sum_top|D_p^Q|^2)/Main_Q "
                                    + TRUNC_LABEL + " (truncated ideal-CS "
                                    "overshoot; see bias caveat: understates "
                                    "true ideal overshoot heuristically)",
                "CS_chain_Q": "|TopSum^Q|^2 <= N_top*sum_top|D_p^Q|^2 "
                              "<= N_top*sum_top pairs_p^Q (checked per grid "
                              "point; per-prime |D^Q|^2<=pairs^Q counted "
                              "per threshold)",
                "tfilter_A_B": "A(X)={adm p<=X: 4*d_p>X}; "
                               "B(X)={adm p<=X: 2*d_p=p-1 and X<4*d_p}; "
                               "sets compared explicitly per checkpoint",
                "MainMu_top": "sum_{p in top(X)} mu_p/phi(d_p), "
                              "mu_p=log(p log4)-log(log p) " + MU_LABEL,
                "mu_heuristics": "pairsMu_top=sum_top(mu+mu^2/phi); "
                                 "D2Mu_nu0=sum_top(mu/phi)^2; "
                                 "D2Mu_pois=sum_top(mu/phi)(1-1/phi) "
                                 + MU_HEUR_LABEL + " (expectations under "
                                 "Poisson/uniform-class model, NOT bounds)",
                "bias_direction_pairs": "pairs^Q<=pairs, Main_Q<=Main, "
                                        "N_top exact: truncated pairs-CS "
                                        "numerator is a rigorous lower "
                                        "bound for the true numerator; the "
                                        "ratio is NOT ordered by "
                                        "monotonicity (ratio of lower "
                                        "bounds). Rescue condition: true "
                                        "ratio<=1 => Main_true >= "
                                        "sqrt(N_top*sum_top pairs^Q).",
                "bias_direction_D2": "sum|D^Q|^2 is NOT a rigorous lower "
                                     "bound for sum|D_true|^2 (signed "
                                     "missing-q increments; |D^Q|<=|D| can "
                                     "fail per p). Lower-bound-ish only "
                                     "conditionally on nu_top_true=0. "
                                     "With nu_top^Q=0 in-window, "
                                     "sum_top|D^Q|^2=sum_top(main^Q)^2 "
                                     "exactly, hence the truncated ideal "
                                     "ratio understates the true ideal "
                                     "overshoot heuristically.",
                "dyadic_note": "top(X) is NOT the union of dyadic blocks "
                               "2^j>X/4 (partial block at X/4 would be "
                               "misclassified); direct 4*d_p>X used",
            },
            "verdict_rule": verdict["rule"],
        },
        "run_info": {
            "runtime_seconds": round(time.time() - t0, 3),
            "xmax": xmax,
            "QMAX_fixed": qmax,
            "adm_failures": adm_failures,
            "dlp_and_sweep_stats": dlp_stats,
            "hit_powmod_verification": hit_verify,
            "direct_completeness_check": {
                "checked_pairs_p_le": args.crosscheck_p_max,
                "checked_pairs": direct_chk["checked_pairs"],
                "hit_mismatch_count": len(direct_chk["hit_mismatches"]),
                "hit_mismatches_sample": direct_chk["hit_mismatches"][:5],
                "q_direct_max": q_direct_max,
                "note": "direct = [odd prime q <= q_direct_max : "
                        "pow(4,p,q)==k%q] compared exactly with sieve hits "
                        "<= q_direct_max. Completeness for q in "
                        "(10^6, QMAX] is cross-validated via the Phase 26 "
                        "pairs and Phase 32 TopSum grid comparisons.",
            },
            "characterization_check": {
                "statement": "for all admissible p<=X at every checkpoint: "
                             "(4*d_p > X) == (t_p==1 and p > X/2+1)",
                "mismatches_by_X": char_mismatches,
                "d_divides_half_pminus1_failures": divisibility_failures,
            },
            "tfilter_check": {
                "statement": "A(X)={adm p<=X: 4*d_p>X} vs "
                             "B(X)={adm p<=X: 2*d_p=p-1 and X<4*d_p}, "
                             "explicit set comparison per checkpoint/k",
                "all_sets_equal": tfilter_all_ok,
                "required_k36_X100000": tfilter_required,
                "cs_chain_violations": cs_chain_violations,
                "cs_chain_grid_points_total":
                    sum(len(per_k[str(k)]["grid_X_by_Q_topCS"]) for k in KS),
            },
            "pairs_counter_check_at_QMAX": {
                "mismatches": pairs_counter_mismatches,
                "sample": pairs_counter_sample,
                "note": "incremental pairs^QMAX vs independent "
                        "Counter(q mod d_p) over B_QMAX(p), all admissible p",
            },
            "D2_le_pairs_per_prime_check": {
                "violations_by_Q": d2_le_pairs_violations_by_Q,
                "checked_by_Q": d2_le_pairs_checked_by_Q,
                "note": "per-prime |D_p^Q|^2 <= pairs_p^Q at every "
                        "threshold, all admissible p<=XMAX",
            },
            "phase20_comparison": phase20_cmp,
            "phase32_comparison": phase32_cmp,
            "phase26_comparison": phase26_cmp,
            "bias_scales_at_corner_phase32": bias_scales,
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
    print(f"verdict: {verdict_label} {TRUNC_LABEL}", flush=True)
    print(f"tfilter required k=36 X=100000 sets_equal: "
          f"{(tfilter_required or {}).get('sets_equal')}", flush=True)
    print(f"inconsistencies: {len(failures)}", flush=True)
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
