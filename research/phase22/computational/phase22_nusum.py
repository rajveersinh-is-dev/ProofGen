#!/usr/bin/env python3
"""Phase 22 (S2) nuSum growth, base 4, even k, truncated lower bounds.

Adapted from Phase 17 (research/phase17/computational/phase17_hd_divergence2.py,
itself extending Phase 16; same admissible-set computation, same DLP trial
sieve, same BSGS/order machinery, directly reused below).  Phase 17 asked
whether Main(X) = sum_{p in P_k, p<=X} omega(p)/phi(d_p) diverges rigorously
(main_lower_bound, with bounded Pollard-Brent exact factoring for p <= 10000);
this script instead tracks the SIGNED/equidistributed count

  nu_p(k)   = #{prime q > p : q does not divide d_p, q | 4^p - k,
                     q == a_p (mod d_p)},
  nuSum(X)  = sum_{p in P_k, p <= X} nu_p(k),

against the signed equidistribution hypothesis  nuSum(X) >= (1/2) Main(X)
eventually, where

  P_k = {odd primes p not dividing k : ord_p(k) = ord_p(4)},
  d_p = ord_p(4),
  a_p = unique a in [0, d_p) with 4^a == k (mod p)   (then gcd(a_p, d_p)=1),
  omega(p) = #{prime q | 4^p - k : q > p, q does not divide d_p}.

Exact nu_p requires factoring 4^p - k (infeasible at large p).  We therefore
compute the TRUNCATED counts

  nu_p^Q = #{prime q in (p, Q] : q -| d_p, q | 4^p - k, q == a_p (mod d_p)},
  nuSum^Q(X) = sum_{p in P_k, p <= X} nu_p^Q          [COMPUTED truncated
                                                        lower bound]

by the same DLP marking sieve as Phase 17/18 (base 4): for each odd prime
q <= QMAX, D = ord_q(4) and the solution a of 4^a == k (mod q) in <4> give
q | 4^p - k iff p == a (mod D), swept as an arithmetic progression over the
admissible p.  Every hit is re-verified (pow(4, p, q) == k mod q, inside the
valuation computation).  Two Q regimes are reported from the same hits:

  * staged:  Q_X = min(10*X, QMAX) at each checkpoint X,
  * fixed:   Q = QMAX (= 10^6 by default; this is exactly Phase 17's
             nu_sum_trial, used as a cross-check).

Both satisfy nu_p^Q <= nu_p and nuSum^Q(X) <= nuSum(X) termwise.

Denominator: a rigorous lower bound for Main(X) in the Phase-17 form,

  main_lb^Q(X) = sum_{p in P_k, p <= X} omega_lb^Q(p) / phi(d_p),
  omega_lb^Q(p) = omega_p^Q + 1_{rem_Q(p) > 1 certified},     (and 0 extra
                  if Q < p or Q < d_p, so the extra prime provably counts)

where omega_p^Q counts trial prime divisors q <= Q of 4^p-k with q > p and
q -| d_p, and rem_Q(p) = (4^p-k)/T_Q(p) with T_Q(p) = 2^{v_2(4^p-k)} *
prod_{q <= Q, q | 4^p-k} q^{v_q(4^p-k)} the exact Q-trial part (valuations by
successive powmod tests q^{e+1}, capped; v_2(4^p-k) = v_2(k) exactly here
since v_2(|k|) <= 2 < 2p).  T_Q(p) | 4^p-k by construction, so
bit_length(T_Q(p)) < bit_length(4^p-k) certifies rem_Q(p) > 1 rigorously
without forming 4^p-k at large p; then rem_Q(p) has a prime factor
q' > Q >= p with q' -| d_p (q' > Q >= d_p), counted by omega(p) but invisible
to trial division, justifying the +1.  Termwise omega_lb^Q(p) <= omega(p),
hence main_lb^Q(X) <= Main(X): rigorous.  This is Phase 17's large-p formula
applied at every p; it omits only Phase 17's complete-factorization
refinement at small p (where Pollard-Brent sometimes replaces trial+1 by the
true omega(p) > trial+1), so main_lb^Q here is <= Phase 17's
main_lower_bound termwise (verified checkpoint-wise against the Phase 17
JSON when QMAX = 10^6).  The difference is reported, not hidden.

Ratios nuSum^Q(X)/main_lb^Q(X) are ratios of two lower bounds for the two
sides of the signed hypothesis; neither nuSum^Q >= main_lb^Q/2 nor its
negation rigorously decides nuSum(X) >= Main(X)/2 (see report caveats: the
omitted q > Q contributions to nuSum have the same order of expected size,
~S(X), as the threshold itself).

Cross-validation (exit code is nonzero on any failure):
  * admissible set: a_p / order checks as Phase 17, plus adm_count at every
    checkpoint compared with research/phase17/computational/
    phase17_hd_divergence2.json;
  * nu^Q vs direct pow(4,p,q): for every admissible p <= 500, the full trial
    hit list q <= QMAX from the sieve is compared with direct modular
    exponentiation over all odd primes q <= QMAX, and nu_p^Q is compared
    at the fixed Q and at every staged threshold (0 mismatches required);
    the fixed-Q nuSum is also compared with Phase 17's nu_sum_trial.

Standard library only.  Defaults reproduce the delivered JSON:
k in {10, 18, 36, -6, -30} (the Phase 17 set, so adm counts cross-check
directly; k = 6, 12 omitted for the time budget / no Phase 17 reference),
XMAX = 10^6, QMAX = 10^6, checkpoints as in Phase 17.
"""
from __future__ import annotations

import argparse
import bisect
import json
import math
import time
from pathlib import Path

KS: list[int] = [10, 18, 36, -6, -30]
DEFAULT_XMAX = 1_000_000
DEFAULT_QMAX = 10 ** 6
DIRECT_D_LIMIT = 4096          # ord_q(4) below this: enumerate <4> directly
DEFAULT_CROSSCHECK_P_MAX = 500
VALUATION_CAP = 8              # v_q reaching this: rem uncertified (no +1)
CHECKPOINTS: list[int] = [1000, 10000, 50000, 100000, 200000, 500000, 1000000]
PHASE17_JSON = "phase17_hd_divergence2.json"
TRUNC_LABEL = "[COMPUTED truncated lower bound]"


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
    """Return (adm_by_k, failures, failure_notes); identical to Phase 17."""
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


# ------------------------------------------------- DLP solutions (precompute)
def compute_dlp_solutions(trial_limit: int, primes_all: list[int], ks: list[int]):
    """For each odd prime q <= trial_limit: (q, ord_q(4), {k: a}) with
    4^a == k (mod q), 0 <= a < ord_q(4).  Same DLP method as Phase 17;
    solutions are stored once instead of being swept inline."""
    out: list[tuple[int, int, dict[int, int]]] = []
    primes_trial = [q for q in primes_all if 3 <= q <= trial_limit]
    n_q = len(primes_trial)
    for qi, q in enumerate(primes_trial):
        if qi % 20000 == 0:
            print(f"  DLP precompute: q index {qi}/{n_q} (q={q})", flush=True)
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

    Arithmetic-progression sweep of the stored DLP solutions, as Phase 17
    (solutions_all is in ascending q, so the lists come out sorted).
    """
    hits: dict[int, dict[int, list[int]]] = {
        k: {rec["p"]: [] for rec in adm_by_k[k]} for k in ks
    }
    adm_sets = {k: set(hits[k]) for k in ks}
    for q, D, solutions in solutions_all:
        for k, a in solutions.items():
            adm_set = adm_sets[k]
            hitdict = hits[k]
            start = a
            if start < 3:
                start += D * ((3 - start + D - 1) // D)
            for pcand in range(start, xmax + 1, D):
                if pcand in adm_set:
                    hitdict[pcand].append(q)
    return hits


# ------------------------------------------------------------ direct check
def nu_of_hits(hit_qs, p: int, d: int, a: int, qmax: int | None = None) -> int:
    return sum(1 for q in hit_qs
               if q > p and d % q != 0 and q % d == a
               and (qmax is None or q <= qmax))


def crosscheck_direct(adm_by_k, hits, xmax, qmax, ks, crosscheck_p_max,
                      staged_qs_for_p):
    """Direct powmod trial division for admissible p <= crosscheck_p_max.

    Compares the full sieve hit list with the direct list, and nu_p^Q with
    the direct nu at the fixed Q=QMAX and at every staged threshold that
    applies to this p (thresholds Q_X for checkpoints X >= p)."""
    if crosscheck_p_max <= 0:
        return {"checked_pairs": 0, "hit_mismatches": [], "nu_mismatches": []}
    odd_primes = [q for q in sieve_primes(qmax) if q >= 3]
    checked = 0
    hit_mismatches: list[dict] = []
    nu_mismatches: list[dict] = []
    for k in ks:
        for rec in adm_by_k[k]:
            p, d, a = rec["p"], rec["d"], rec["a"]
            if p > crosscheck_p_max or p > xmax:
                continue
            checked += 1
            direct = [q for q in odd_primes if pow(4, p, q) == k % q]
            sieve_hits = hits[k][p]
            if direct != sieve_hits:
                hit_mismatches.append({"k": k, "p": p,
                                       "sieve": sieve_hits, "direct": direct})
            thresholds = sorted(set(staged_qs_for_p(p)) | {qmax})
            for tq in thresholds:
                nu_sieve = nu_of_hits(sieve_hits, p, d, a, tq)
                nu_direct = nu_of_hits(direct, p, d, a, tq)
                if nu_sieve != nu_direct:
                    nu_mismatches.append({"k": k, "p": p, "Q": tq,
                                          "sieve": nu_sieve, "direct": nu_direct})
    return {"checked_pairs": checked,
            "hit_mismatches": hit_mismatches, "nu_mismatches": nu_mismatches}


# ------------------------------------------------------------ valuations
def v2_abs(n: int) -> int:
    n = abs(n)
    return (n & -n).bit_length() - 1


def np_bit_length(p: int, k: int) -> int:
    """Exact bit_length of 4^p - k (closed form for our ranges, exact
    fallback at tiny p where the bounds fail)."""
    if k > 0:
        if k < (1 << (2 * p - 1)):
            return 2 * p            # 2^(2p-1) < 4^p-k < 4^p = 2^(2p)
        return ((1 << (2 * p)) - k).bit_length()
    if k < 0:
        if -k < (1 << (2 * p)):
            return 2 * p + 1        # 2^(2p) < 4^p+|k| < 2^(2p+1) for |k| small
        return ((1 << (2 * p)) - k).bit_length()
    return 2 * p + 1                # k = 0: unused for our ks


def q_valuation(p: int, k: int, q: int, cap: int) -> tuple[int, bool]:
    """Exact v_q(4^p-k) by successive powmod tests (first test = hit check).
    capped=True iff every test up to q^cap passed (caller drops the +1)."""
    e = 0
    while e < cap:
        mod = q ** (e + 1)
        if pow(4, p, mod) == k % mod:
            e += 1
        else:
            break
    return e, (e >= cap)


def linfit(xs: list[float], ys: list[float]) -> dict:
    n = len(xs)
    if n < 2:
        return {"slope": None, "intercept": None, "r2": None, "n_points": n}
    mx = sum(xs) / n
    my = sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    syy = sum((y - my) ** 2 for y in ys)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    if sxx == 0:
        return {"slope": None, "intercept": None, "r2": None, "n_points": n}
    slope = sxy / sxx
    if syy == 0:
        # constant nonzero series: slope is exactly 0, r2 undefined
        return {"slope": 0.0, "intercept": my, "r2": None, "n_points": n,
                "note": "series constant on fitted points"}
    return {"slope": slope, "intercept": my - slope * mx,
            "r2": (sxy * sxy) / (sxx * syy), "n_points": n}


def series_fits(checkpoints: list[dict], field: str) -> dict:
    pts = [c for c in checkpoints if c[field] is not None and c[field] > 0]
    xs = [c["X"] for c in pts]
    return {
        # log-log slope: log(series) vs log(X), positive points only
        "loglog_slope_log_y_vs_log_X": linfit(
            [math.log(x) for x in xs], [math.log(c[field]) for c in pts]),
        # linear fit in loglog(X) (Phase 17's growth coordinate)
        "linear_vs_loglogX": linfit(
            [math.log(math.log(x)) for x in xs if x > 1],
            [c[field] for c in pts if c["X"] > 1]),
        "points_used_X": xs,
        "values": [c[field] for c in pts],
    }


# --------------------------------------------------------------------- main
def main() -> int:
    ap = argparse.ArgumentParser(description="Phase 22 nuSum growth (base 4, truncated).")
    ap.add_argument("--xmax", type=int, default=DEFAULT_XMAX)
    ap.add_argument("--qmax", type=int, default=DEFAULT_QMAX,
                    help="fixed truncation QMAX (staged Q_X = min(10 X, QMAX))")
    ap.add_argument("--crosscheck-p-max", type=int, default=DEFAULT_CROSSCHECK_P_MAX)
    ap.add_argument("--out", type=Path, default=None)
    args = ap.parse_args()

    t0 = time.time()
    xmax, qmax = args.xmax, args.qmax
    checkpoints = [c for c in CHECKPOINTS if c <= xmax]
    if not checkpoints or checkpoints[-1] != xmax:
        checkpoints.append(xmax)

    def q_staged(X: int) -> int:
        return min(10 * X, qmax)

    distinct_qs = sorted({q_staged(X) for X in checkpoints} | {qmax})
    out_path = args.out or (Path(__file__).resolve().parent / "phase22_nusum.json")
    phase17_path = Path(__file__).resolve().parents[2] / "phase17" / "computational" / PHASE17_JSON

    print(f"Phase 22 nuSum growth: k in {KS}, X_MAX={xmax}, QMAX={qmax}, "
          f"checkpoints={checkpoints}", flush=True)
    primes_all = sieve_primes(max(xmax, qmax))
    print(f"primes up to {max(xmax, qmax)}: {len(primes_all)} "
          f"({time.time() - t0:.1f}s)", flush=True)

    adm_by_k, adm_failures, adm_notes = compute_admissible(xmax, primes_all, KS)
    failures: list[str] = list(adm_notes)
    for k in KS:
        print(f"k={k}: admissible count <= {xmax}: {len(adm_by_k[k])} "
              f"({time.time() - t0:.1f}s)", flush=True)

    print("DLP precompute over q <= QMAX ...", flush=True)
    solutions_all = compute_dlp_solutions(qmax, primes_all, KS)
    print(f"DLP precompute done: {len(solutions_all)} primes q with a solution "
          f"({time.time() - t0:.1f}s)", flush=True)

    print("trial-divisor sweep ...", flush=True)
    hits = compute_trial_hits(xmax, solutions_all, adm_by_k, KS)
    print(f"trial sweep done ({time.time() - t0:.1f}s)", flush=True)

    def staged_qs_for_p(p: int) -> list[int]:
        return [q_staged(X) for X in checkpoints if X >= p]

    print(f"cross-check vs direct powmod for p <= {args.crosscheck_p_max} ...",
          flush=True)
    cross = crosscheck_direct(adm_by_k, hits, xmax, qmax, KS,
                              args.crosscheck_p_max, staged_qs_for_p)
    if cross["hit_mismatches"]:
        failures.append(f"trial sieve cross-check hit mismatches: "
                        f"{len(cross['hit_mismatches'])}")
    if cross["nu_mismatches"]:
        failures.append(f"nu^Q cross-check mismatches: {len(cross['nu_mismatches'])}")
    print(f"cross-check: {cross['checked_pairs']} pairs, "
          f"{len(cross['hit_mismatches'])} hit mismatches, "
          f"{len(cross['nu_mismatches'])} nu mismatches "
          f"({time.time() - t0:.1f}s)", flush=True)

    # ---------------- per-pair aggregates (valuations + thresholds) ----------
    print("valuations and checkpoint aggregates ...", flush=True)
    capped_count = 0
    uncertified_rem = 0  # pairs (fixed Q) with no certified rem>1 decision
    per_k: dict[str, dict] = {}
    for k in KS:
        s2 = v2_abs(k)
        cum = {field: [0.0] * len(checkpoints) if field not in ("adm",)
               else [0] * len(checkpoints)
               for field in ("adm", "S", "nu_staged", "main_lb_staged",
                             "main_trial_staged", "nu_fixed", "main_lb_fixed",
                             "main_trial_fixed")}
        nu_hit_details = []
        for rec in adm_by_k[k]:
            p, d, a, phi = rec["p"], rec["d"], rec["a"], rec["phi"]
            hit_qs = hits[k][p]
            if hit_qs != sorted(hit_qs):
                failures.append(f"hits not sorted k={k} p={p}")
            if s2 >= 2 * p:
                failures.append(f"v2 formula precondition failed k={k} p={p}")
            # exact valuations for every hit (all q <= QMAX dividing 4^p-k)
            vals: dict[int, int] = {}
            capped_qs: set[int] = set()
            for q in hit_qs:
                e, capped = q_valuation(p, k, q, VALUATION_CAP)
                if e == 0:
                    failures.append(f"hit verification failed k={k} p={p} q={q}")
                    continue
                vals[q] = e
                if capped:
                    capped_qs.add(q)
                    capped_count += 1
            n_bits = np_bit_length(p, k)
            # prefix trial parts at each distinct threshold
            thr: dict[int, dict] = {}
            for tq in distinct_qs:
                omega_qs = [q for q in hit_qs if q <= tq and q > p and d % q != 0]
                nu_qs = [q for q in omega_qs if q % d == a]
                capped_here = any(q in capped_qs for q in hit_qs if q <= tq)
                t_part = 1 << s2
                for q in hit_qs:
                    if q > tq:
                        break
                    if q in vals:
                        t_part *= q ** vals[q]
                rem_cert = (not capped_here) and t_part.bit_length() < n_bits
                extra = 1 if (rem_cert and tq >= p and tq >= d) else 0
                thr[tq] = {
                    "nu": len(nu_qs), "nu_qs": nu_qs,
                    "omega_trial": len(omega_qs),
                    "omega_lb": len(omega_qs) + extra,
                    "rem_gt1_certified": rem_cert,
                    "extra_plus1": extra,
                    "capped_included": capped_here,
                }
            if thr[qmax]["rem_gt1_certified"] is False and hits[k][p]:
                uncertified_rem += 1
            if thr[qmax]["nu"] > 0:
                nu_hit_details.append({
                    "p": p, "d": d, "a": a, "phi_d": phi,
                    "nu_qs_le_QMAX": thr[qmax]["nu_qs"],
                    "nu_count_by_staged_Q": {
                        str(q_staged(X)): thr[q_staged(X)]["nu"]
                        for X in checkpoints if X >= p},
                })
            inv_phi = 1.0 / phi
            for ci, X in enumerate(checkpoints):
                if p > X:
                    continue
                ts = thr[q_staged(X)]
                tf = thr[qmax]
                cum["adm"][ci] += 1
                cum["S"][ci] += inv_phi
                cum["nu_staged"][ci] += ts["nu"]
                cum["main_lb_staged"][ci] += ts["omega_lb"] * inv_phi
                cum["main_trial_staged"][ci] += ts["omega_trial"] * inv_phi
                cum["nu_fixed"][ci] += tf["nu"]
                cum["main_lb_fixed"][ci] += tf["omega_lb"] * inv_phi
                cum["main_trial_fixed"][ci] += tf["omega_trial"] * inv_phi

        cps = []
        for ci, X in enumerate(checkpoints):
            def ratio(num, den):
                return (num / den) if den else None
            cps.append({
                "X": X,
                "Q_staged": q_staged(X),
                "adm_count": cum["adm"][ci],
                "S": cum["S"][ci],
                "nuSum_staged": int(cum["nu_staged"][ci]),
                "nuSum_staged_label": TRUNC_LABEL,
                "main_trial_staged": cum["main_trial_staged"][ci],
                "main_lb_staged": cum["main_lb_staged"][ci],
                "ratio_staged_nuSum_over_main_lb": ratio(
                    cum["nu_staged"][ci], cum["main_lb_staged"][ci]),
                "nuSum_fixedQ": int(cum["nu_fixed"][ci]),
                "nuSum_fixedQ_label": TRUNC_LABEL,
                "main_trial_fixedQ": cum["main_trial_fixed"][ci],
                "main_lb_fixedQ": cum["main_lb_fixed"][ci],
                "ratio_fixedQ_nuSum_over_main_lb": ratio(
                    cum["nu_fixed"][ci], cum["main_lb_fixed"][ci]),
            })
        fits = {
            "nuSum_staged": series_fits(cps, "nuSum_staged"),
            "nuSum_fixedQ": series_fits(cps, "nuSum_fixedQ"),
            "main_lb_staged": series_fits(cps, "main_lb_staged"),
            "main_lb_fixedQ": series_fits(cps, "main_lb_fixedQ"),
            "S": series_fits(cps, "S"),
        }
        per_k[str(k)] = {
            "summary_at_xmax": {
                "k": k, "X": xmax, "Q_staged_at_xmax": q_staged(xmax),
                "QMAX_fixed": qmax,
                "adm_count": cps[-1]["adm_count"],
                "S": cps[-1]["S"],
                "nuSum_staged": cps[-1]["nuSum_staged"],
                "main_lb_staged": cps[-1]["main_lb_staged"],
                "ratio_staged": cps[-1]["ratio_staged_nuSum_over_main_lb"],
                "nuSum_fixedQ": cps[-1]["nuSum_fixedQ"],
                "main_lb_fixedQ": cps[-1]["main_lb_fixedQ"],
                "ratio_fixedQ": cps[-1]["ratio_fixedQ_nuSum_over_main_lb"],
                "ratio_staged_ge_half": (cps[-1]["ratio_staged_nuSum_over_main_lb"]
                                         is not None
                                         and cps[-1]["ratio_staged_nuSum_over_main_lb"] >= 0.5),
                "ratio_fixedQ_ge_half": (cps[-1]["ratio_fixedQ_nuSum_over_main_lb"]
                                         is not None
                                         and cps[-1]["ratio_fixedQ_nuSum_over_main_lb"] >= 0.5),
            },
            "checkpoints": cps,
            "growth_fits": fits,
            "nu_hit_details_fixedQ": nu_hit_details,
        }
        print(f"k={k}: aggregates done ({time.time() - t0:.1f}s); "
              f"nuSum_fixedQ@Xmax={cps[-1]['nuSum_fixedQ']} "
              f"main_lb_fixedQ={cps[-1]['main_lb_fixedQ']:.4f}", flush=True)

    # ---------------- Phase 17 cross-validation ------------------------------
    phase17_cmp: dict = {"phase17_json_found": phase17_path.exists(),
                         "path": str(phase17_path)}
    if phase17_path.exists():
        with open(phase17_path, encoding="utf-8") as fh:
            p17 = json.load(fh)
        adm_mismatches = []
        nu_fixed_mismatches = []
        main_lb_diffs = []   # ours (fixed Q) minus Phase 17 main_lower_bound
        for k in KS:
            p17_cps = {c["X"]: c for c in p17["per_k"][str(k)]["checkpoints"]}
            for cp in per_k[str(k)]["checkpoints"]:
                ref = p17_cps.get(cp["X"])
                if ref is None:
                    continue
                cp["phase17_adm_count"] = ref["adm_count"]
                cp["phase17_main_lower_bound"] = ref["main_lower_bound"]
                cp["phase17_nu_sum_trial"] = ref["nu_sum_trial"]
                cp["phase17_S"] = ref["S"]
                cp["adm_matches_phase17"] = (cp["adm_count"] == ref["adm_count"])
                cp["ratio_fixedQ_over_phase17_main_lb"] = (
                    cp["nuSum_fixedQ"] / ref["main_lower_bound"]
                    if ref["main_lower_bound"] else None)
                cp["main_lb_fixedQ_minus_phase17"] = (
                    cp["main_lb_fixedQ"] - ref["main_lower_bound"])
                if cp["adm_count"] != ref["adm_count"]:
                    adm_mismatches.append({"k": k, "X": cp["X"],
                                           "ours": cp["adm_count"],
                                           "phase17": ref["adm_count"]})
                if qmax == 10 ** 6 and cp["nuSum_fixedQ"] != ref["nu_sum_trial"]:
                    nu_fixed_mismatches.append({"k": k, "X": cp["X"],
                                                "ours": cp["nuSum_fixedQ"],
                                                "phase17": ref["nu_sum_trial"]})
                main_lb_diffs.append(cp["main_lb_fixedQ_minus_phase17"])
        if adm_mismatches:
            failures.append(f"Phase17 adm_count mismatches: {len(adm_mismatches)}")
        if nu_fixed_mismatches:
            failures.append(f"Phase17 nu_sum_trial mismatches (Q=10^6): "
                            f"{len(nu_fixed_mismatches)}")
        phase17_cmp.update({
            "adm_mismatch_count": len(adm_mismatches),
            "adm_mismatches_sample": adm_mismatches[:10],
            "nu_fixedQ_vs_phase17_nu_sum_trial_mismatch_count":
                (len(nu_fixed_mismatches) if qmax == 10 ** 6 else None),
            "nu_fixedQ_vs_phase17_mismatches_sample": nu_fixed_mismatches[:10],
            "main_lb_fixedQ_minus_phase17_min": min(main_lb_diffs) if main_lb_diffs else None,
            "main_lb_fixedQ_minus_phase17_max": max(main_lb_diffs) if main_lb_diffs else None,
            "note": ("main_lb_fixedQ here uses the Phase-17 large-p formula "
                     "(trial + 1_{rem>1}) at every p; Phase 17 additionally uses "
                     "true omega(p) at the few completely factored small p, so "
                     "diffs <= 0 are expected and quantify that refinement. "
                     "nu comparison is exact only when QMAX=10^6."),
        })
        del p17
    print(f"Phase17 comparison done ({time.time() - t0:.1f}s)", flush=True)

    # ---------------- verdict (truncated literal; see caveats) ----------------
    n_staged_pass = sum(1 for k in KS
                        if per_k[str(k)]["summary_at_xmax"]["ratio_staged_ge_half"])
    n_fixed_pass = sum(1 for k in KS
                       if per_k[str(k)]["summary_at_xmax"]["ratio_fixedQ_ge_half"])
    payload = {
        "parameters": {
            "ks": KS,
            "ks_note": ("Phase 17 set {10,18,36,-6,-30}; k=6,12 from the task "
                        "list omitted (time budget; no Phase 17 adm reference)"),
            "xmax": xmax,
            "QMAX_fixed": qmax,
            "checkpoints": checkpoints,
            "Q_staged_rule": "Q_X = min(10*X, QMAX) at each checkpoint X",
            "distinct_Q_thresholds": distinct_qs,
            "crosscheck_p_max": args.crosscheck_p_max,
            "valuation_cap": VALUATION_CAP,
            "direct_enumeration_D_limit": DIRECT_D_LIMIT,
            "definitions": {
                "P_k": "odd primes p not dividing k with ord_p(k) = ord_p(4)",
                "d_p": "ord_p(4)",
                "a_p": "unique a in [0,d_p) with 4^a = k (mod p)",
                "omega(p)": "#{prime q | 4^p-k : q>p, q does not divide d_p}",
                "nu(p)": "#{such q : q = a_p (mod d_p)}",
                "Main(X)": "sum_{p in P_k, p<=X} omega(p)/phi(d_p) (true, unknown)",
                "nuSum(X)": "sum_{p in P_k, p<=X} nu(p) (true, unknown)",
                "signed_hypothesis": "nuSum(X) >= (1/2) Main(X) eventually",
                "nu_p^Q": "#{prime q in (p,Q] : q -| d_p, q | 4^p-k, q==a_p (mod d_p)} "
                          + TRUNC_LABEL + "; nu_p^Q <= nu_p termwise",
                "nuSum_Q(X)": "sum_{p in P_k, p<=X} nu_p^Q " + TRUNC_LABEL,
                "omega_lb^Q(p)": "omega_p^Q + 1_{rem_Q(p)>1 certified and Q>=p and Q>=d_p}; "
                                 "rigorous lower bound for omega(p) (Phase-17 formula, "
                                 "complete-p Pollard refinement omitted; see docstring)",
                "main_lb^Q(X)": "sum_{p in P_k, p<=X} omega_lb^Q(p)/phi(d_p); "
                                "rigorous lower bound for Main(X)",
                "ratio": "nuSum_Q(X)/main_lb^Q(X): ratio of two lower bounds for the "
                         "two sides of the signed hypothesis; NOT a rigorous bound "
                         "on the true ratio nuSum(X)/Main(X) in either direction",
                "S(X)": "sum_{p in P_k, p<=X} 1/phi(d_p) (expected size of the omitted "
                        "q>Q contribution to nuSum, order-wise)",
            },
        },
        "run_info": {
            "runtime_seconds": round(time.time() - t0, 3),
            "xmax": xmax,
            "QMAX_fixed": qmax,
            "adm_failures": adm_failures,
            "crosscheck_direct": {
                "checked_pairs_p_le": args.crosscheck_p_max,
                "checked_pairs": cross["checked_pairs"],
                "hit_mismatch_count": len(cross["hit_mismatches"]),
                "hit_mismatches_sample": cross["hit_mismatches"][:5],
                "nu_mismatch_count": len(cross["nu_mismatches"]),
                "nu_mismatches_sample": cross["nu_mismatches"][:5],
                "note": "nu compared at Q=QMAX and at every staged Q_X with X>=p",
            },
            "valuation_capped_hits": capped_count,
            "pairs_without_certified_rem_gt1_at_QMAX_with_hits": uncertified_rem,
            "phase17_comparison": phase17_cmp,
            "inconsistencies": len(failures),
            "failure_notes": failures[:50],
        },
        "per_k": per_k,
        "verdict_truncated_literal": {
            "at_Xmax_QMAX": qmax,
            "ks_with_ratio_staged_ge_half_at_xmax": n_staged_pass,
            "ks_with_ratio_fixedQ_ge_half_at_xmax": n_fixed_pass,
            "of_ks": len(KS),
            "label": ("SUPPORTED(truncated)" if n_staged_pass == len(KS)
                      else "CONTRADICTED(truncated)" if n_staged_pass == 0
                      else "WEAK/mixed(truncated)"),
            "caveat": ("Literal truncated-ratio test only. nuSum_Q omits all "
                       "q>Q prime factors of 4^p-k; their equidistributed expected "
                       "contribution is ~sum_{incomplete p} omega_rem(p)/phi(d_p) "
                       "~ S(X), the same order as Main(X)/2 thresholds here, and "
                       "main_lb^Q <= Main(X). Hence failure (or success) of the "
                       "truncated ratio does not by itself prove or refute the "
                       "true signed hypothesis; see PHASE22_NUSUM_GROWTH.md."),
        },
    }

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(payload, separators=(",", ":")) + "\n", encoding="utf-8")
    print(f"JSON written to {out_path} ({time.time() - t0:.1f}s total)", flush=True)
    print(f"inconsistencies: {len(failures)}", flush=True)
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
