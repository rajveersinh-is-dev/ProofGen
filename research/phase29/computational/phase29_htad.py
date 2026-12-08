#!/usr/bin/env python3
"""Phase 29 (S2) direct HT-AD test, base 4, truncated. [COMPUTED truncated]

HT-AD (as posed for this computation) is the cancellation claim

    sum_{p in P_k, p <= X} (nu_p - main_p) = o(Main(X)),

where, for base a = 4 and even k in {36, 18, 10},

    P_k   = {odd primes p not dividing k : ord_p(k) = ord_p(4)},
    d_p   = ord_p(4),
    a_p   = unique a in [0, d_p) with 4^a == k (mod p)  (then gcd(a_p, d_p)=1),
    omega(p) = #{prime q | 4^p - k : q > p, q does not divide d_p},
    nu(p)    = #{such q : q == a_p (mod d_p)},
    main_p   = omega(p) / phi(d_p),
    Main(X)  = sum_{p in P_k, p <= X} main_p.

Exact nu_p / omega(p) require factoring 4^p - k (infeasible at large p).
This script therefore computes the TRUNCATED quantities obtained by DLP
marking over primes q in (p, Q] only [COMPUTED truncated]:

    nu_p^Q    = #{prime q in (p, Q] : q -| d_p, q | 4^p - k, q == a_p (mod d_p)},
    omega_p^Q = #{prime q in (p, Q] : q -| d_p, q | 4^p - k},
    main_p^Q  = omega_p^Q / phi(d_p),
    D_p^Q     = nu_p^Q - main_p^Q,
    Dsum^Q(X) = sum_{p in P_k, p <= X} D_p^Q,
    AbsD^Q(X) = sum_{p in P_k, p <= X} |D_p^Q|,
    Main_Q(X) = sum_{p in P_k, p <= X} main_p^Q.

Termwise nu_p^Q <= nu_p, omega_p^Q <= omega(p), main_p^Q <= main_p, hence
Main_Q(X) <= Main(X).  The marking sieve is the Phase 17 / Phase 22 one
(research/phase22/computational/phase22_nusum.py, itself extending Phase 17):
for each odd prime q <= QMAX, D = ord_q(4) and the solution a of
4^a == k (mod q) in <4> give q | 4^p - k iff p == a (mod D), swept as an
arithmetic progression over the admissible p.  Here the Phase 22 two-phase
DLP-then-sweep is fused into a single ascending-q pass (same smallest a,
same arithmetic progressions, same sorted hit lists) to avoid storing
~5*10^5 discrete-log solutions at QMAX = 10^7; inside the pass, the shared
baby-step table is built only when at least one k lies in <4> mod q (a pure
speed-up: no solution exists otherwise).  Every hit is additionally
re-verified below through the valuation computation (powmod q, q^2, ...)
and, for p <= 500, against direct pow(4, p, q) enumeration.

Secondary sensitivity series (Phase 22 form): MainLb_Q uses
    omega_lb^Q(p) = omega_p^Q + 1_{rem_Q(p) > 1 certified, Q >= p, Q >= d_p},
    rem_Q(p) = (4^p - k) / T_Q(p),
with T_Q(p) the exact Q-trial part (2-adic and q-adic valuations by
successive powmod tests, capped).  MainLb_Q <= Main(X) rigorously, but
DsumLb_Q = nuSum_Q - MainLb_Q is NOT a bound for the true signed sum: it
counts a certified missing prime factor in the main term while omitting
that prime's possible nu contribution.  It is reported only to quantify
the missing-main lower bound (MainLb_Q - Main_Q).

Bias identity (exact, per p, hence summed): with M^Q the sum over missing
prime factors q > Q (q | 4^p - k, q > p, q -| d_p),

    D_p - D_p^Q = sum_{missing q} (1[q == a_p (mod d_p)] - 1/phi(d_p)),
    sum D^Q     = sum D_true - M^Q.

Under equidistribution of the missing prime factors the bracket has mean
approx. 0 and typical size approx. sqrt(missing main mass)
(sqrt(Main(X) - Main_Q(X)), unknown; >= sqrt(MainLb_Q - Main_Q) since
MainLb_Q <= Main(X)).  Likewise, under equidistribution Dixit-style
included-hit noise for Dsum^Q itself has scale approx. sqrt(Main_Q(X))
(variance sum over included hits of (1/phi)(1 - 1/phi) <= Main_Q).
Both scales are reported per checkpoint; neither is a bound.

Checkpoints: X in CHECKPOINTS (the Phase 20 / Phase 22 list) crossed with
Q stages {10^5, 10^6, 10^7} (<= QMAX), plus the staged diagonal
Q_X = min(10 X, QMAX).  For fixed Q the sums freeze once X >= Q (p > Q
contribute 0), so the X -> infinity reading at fixed Q is necessarily
saturation, not ratio -> 0; the diagonal and fixed-X / growing-Q readings
are the informative ones.  See PHASE29_HTAD_DIRECT.md.

Cross-validation (exit code is nonzero on any failure):
  * admissible counts and S(X) at every checkpoint vs
    research/phase20/computational/phase20_reciprocal_attack.json
    (tracks a=4,k in {36,18,10});
  * at Q = 10^6, nuSum_Q / Main_Q / MainLb_Q / S / adm_count vs
    research/phase22/computational/phase22_nusum.json (when present and
    when Q = 10^6 is among the thresholds);
  * nu^Q vs direct pow(4, p, q): for every admissible p <= 500, the full
    sieve hit list q <= QMAX is compared with direct modular
    exponentiation over all odd primes q <= QMAX, and nu_p^Q is compared
    at every threshold (0 mismatches required).

q-side diagnostic: hits with q > 10^6 are inverted per prime q, giving the
inner p-sums C_q = sum_{included hits p of q} (1[q == a_p (mod d_p)]
- 1/phi(d_p)); bin totals over q ranges and the 20 largest q seen are
reported (their sum over (10^6, QMAX] is checked against
Dsum^{QMAX}(XMAX) - Dsum^{10^6}(XMAX)).

Standard library only.  Defaults reproduce the delivered JSON:
k in {36, 18, 10}, XMAX = 10^6, QMAX = 10^7.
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
DIRECT_D_LIMIT = 4096          # ord_q(4) below this: enumerate <4> directly
DEFAULT_CROSSCHECK_P_MAX = 500
VALUATION_CAP = 8              # v_q reaching this: rem uncertified (no +1)
CHECKPOINTS: list[int] = [1000, 10000, 50000, 100000, 200000, 500000, 1000000]
Q_STAGES: list[int] = [100000, 1000000, 10000000]
Q_INVERT_MIN = 1000000         # q-side inversion only for q > this
PHASE20_JSON = "phase20_reciprocal_attack.json"
PHASE22_JSON = "phase22_nusum.json"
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
    """Return (adm_by_k, failures, failure_notes); identical to Phase 17/22."""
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


# ------------------------------------------- fused DLP marking + AP sweep
def compute_dlp_and_hits(xmax: int, qmax: int, primes_all: list[int],
                         adm_by_k, ks):
    """hits[k][p] = sorted list of odd primes q <= qmax with q | 4^p - k.

    Single ascending-q pass: for each odd prime q, D = ord_q(4); the ks
    with k in <4> (mod q) (tested by pow(k, D, q) == 1 in the cyclic group;
    k == 0 mod q has no solution) get their smallest solution a of
    4^a == k (mod q) by direct enumeration (D <= DIRECT_D_LIMIT) or by a
    baby-step table shared across the surviving ks, then the progression
    p == a (mod D) is swept over admissible p <= xmax immediately.
    Ascending q makes every hit list sorted.
    Returns (hits, stats)."""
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


# ------------------------------------------------------------ direct check
def nu_of_hits(hit_qs, p: int, d: int, a: int, qmax: int | None = None) -> int:
    return sum(1 for q in hit_qs
               if q > p and d % q != 0 and q % d == a
               and (qmax is None or q <= qmax))


def crosscheck_direct(adm_by_k, hits, xmax, qmax, ks, crosscheck_p_max,
                      thresholds):
    """Direct powmod trial division for admissible p <= crosscheck_p_max.

    Compares the full sieve hit list with the direct list over all odd
    primes q <= qmax, and nu_p^T for every threshold T in `thresholds`."""
    if crosscheck_p_max <= 0:
        return {"checked_pairs": 0, "hit_mismatches": [], "nu_mismatches": []}
    odd_primes = [q for q in sieve_primes(qmax) if q >= 3]
    checked = 0
    hit_mismatches: list[dict] = []
    nu_mismatches: list[dict] = []
    t_begin = time.time()
    for k in ks:
        for rec in adm_by_k[k]:
            p, d, a = rec["p"], rec["d"], rec["a"]
            if p > crosscheck_p_max or p > xmax:
                continue
            checked += 1
            if checked % 20 == 1:
                print(f"  direct cross-check pair {checked} (k={k}, p={p}, "
                      f"{time.time() - t_begin:.1f}s)", flush=True)
            direct = [q for q in odd_primes if pow(4, p, q) == k % q]
            sieve_hits = hits[k][p]
            if direct != sieve_hits:
                hit_mismatches.append({"k": k, "p": p,
                                       "sieve": sieve_hits, "direct": direct})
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


def ratio(num, den):
    return (num / den) if den else None


# --------------------------------------------------------------------- main
def main() -> int:
    ap = argparse.ArgumentParser(description="Phase 29 HT-AD direct test (base 4, truncated).")
    ap.add_argument("--xmax", type=int, default=DEFAULT_XMAX)
    ap.add_argument("--qmax", type=int, default=DEFAULT_QMAX,
                    help="fixed truncation QMAX (stages/diagonal are capped by it)")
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
    out_path = args.out or (Path(__file__).resolve().parent / "phase29_htad.json")
    research_root = Path(__file__).resolve().parents[2]
    phase20_path = research_root / "phase20" / "computational" / PHASE20_JSON
    phase22_path = research_root / "phase22" / "computational" / PHASE22_JSON

    print(f"Phase 29 HT-AD direct: k in {KS}, X_MAX={xmax}, QMAX={qmax}, "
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

    print("fused DLP precompute + trial sweep over q <= QMAX ...", flush=True)
    hits, dlp_stats = compute_dlp_and_hits(xmax, qmax, primes_all, adm_by_k, KS)
    print(f"DLP+sweep done: {dlp_stats} ({time.time() - t0:.1f}s)", flush=True)

    print(f"cross-check vs direct powmod for p <= {args.crosscheck_p_max} ...",
          flush=True)
    cross = crosscheck_direct(adm_by_k, hits, xmax, qmax, KS,
                              args.crosscheck_p_max, thresholds)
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
    n_x, n_t = len(checkpoints), len(thresholds)
    per_k: dict[str, dict] = {}
    qside_internal_checks: list[dict] = []
    for k in KS:
        s2 = v2_abs(k)
        # cells[ci][ti]: accumulators for (X=checkpoints[ci], Q=thresholds[ti])
        def new_cell() -> dict:
            return {"adm": 0, "S": 0.0, "nu": 0, "omega_sum": 0,
                    "Main_Q": 0.0, "MainLb_Q": 0.0,
                    "Dsum_Q": 0.0, "DsumLb_Q": 0.0,
                    "AbsD_Q": 0.0, "AbsD_Lb_Q": 0.0,
                    "PosD_Q": 0.0, "NegAbsD_Q": 0.0,
                    "PosD_Lb_Q": 0.0, "NegAbsD_Lb_Q": 0.0,
                    "n_Dpos": 0, "n_Dneg": 0, "n_Dzero": 0,
                    "n_p_nu_pos": 0, "n_p_omega_pos": 0, "extra_count": 0}
        cells = [[new_cell() for _ in range(n_t)] for _ in range(n_x)]
        nu_hit_details = []
        dmax_qmax = None   # (D_p^QMAX, p)
        dmin_qmax = None
        for rec in adm_by_k[k]:
            p, d, a, phi = rec["p"], rec["d"], rec["a"], rec["phi"]
            hit_qs = hits[k][p]
            if hit_qs != sorted(hit_qs):
                failures.append(f"hits not sorted k={k} p={p}")
            if s2 >= 2 * p:
                failures.append(f"v2 formula precondition failed k={k} p={p}")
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
            # cumulative counts / trial parts at each threshold, ascending
            thr: list[tuple[int, int, int, int]] = []  # nu, omega, omega_lb, extra
            nu_qs_cum: list[int] = []
            omega_cum = 0
            t_part = 1 << s2
            capped_cum = False
            idx = 0
            for tq in thresholds:
                while idx < len(hit_qs) and hit_qs[idx] <= tq:
                    q = hit_qs[idx]
                    if q in vals:
                        t_part *= q ** vals[q]
                    if q in capped_qs:
                        capped_cum = True
                    if q > p and d % q != 0:
                        omega_cum += 1
                        if q % d == a:
                            nu_qs_cum.append(q)
                    idx += 1
                rem_cert = (not capped_cum) and t_part.bit_length() < n_bits
                extra = 1 if (rem_cert and tq >= p and tq >= d) else 0
                thr.append((len(nu_qs_cum), omega_cum, omega_cum + extra, extra))
            nu_qmax, omega_qmax, omega_lb_qmax, _extra_qmax = thr[ti_of_q[qmax]]
            inv_phi = 1.0 / phi
            dp_qmax = nu_qmax - omega_qmax * inv_phi
            if dmax_qmax is None or dp_qmax > dmax_qmax[0]:
                dmax_qmax = (dp_qmax, p)
            if dmin_qmax is None or dp_qmax < dmin_qmax[0]:
                dmin_qmax = (dp_qmax, p)
            if nu_qmax > 0:
                nu_hit_details.append({
                    "p": p, "d": d, "a": a, "phi_d": phi,
                    "nu_qs_le_QMAX": list(nu_qs_cum),
                    "omega_QMAX": omega_qmax,
                    "D_p_QMAX": dp_qmax,
                    "D_p_Lb_QMAX": nu_qmax - omega_lb_qmax * inv_phi,
                    "label": TRUNC_LABEL,
                })
            ci_start = bisect.bisect_left(checkpoints, p)
            for ci in range(ci_start, n_x):
                row_cells = cells[ci]
                for ti in range(n_t):
                    cell = row_cells[ti]
                    nu_p, omega_p, omega_lb_p, extra_p = thr[ti]
                    dp = nu_p - omega_p * inv_phi
                    dp_lb = nu_p - omega_lb_p * inv_phi
                    cell["adm"] += 1
                    cell["S"] += inv_phi
                    cell["nu"] += nu_p
                    cell["omega_sum"] += omega_p
                    cell["Main_Q"] += omega_p * inv_phi
                    cell["MainLb_Q"] += omega_lb_p * inv_phi
                    cell["Dsum_Q"] += dp
                    cell["DsumLb_Q"] += dp_lb
                    cell["AbsD_Q"] += abs(dp)
                    cell["AbsD_Lb_Q"] += abs(dp_lb)
                    if dp > 0:
                        cell["PosD_Q"] += dp
                        cell["n_Dpos"] += 1
                    elif dp < 0:
                        cell["NegAbsD_Q"] += -dp
                        cell["n_Dneg"] += 1
                    else:
                        cell["n_Dzero"] += 1
                    if dp_lb > 0:
                        cell["PosD_Lb_Q"] += dp_lb
                    elif dp_lb < 0:
                        cell["NegAbsD_Lb_Q"] += -dp_lb
                    if nu_p > 0:
                        cell["n_p_nu_pos"] += 1
                    if omega_p > 0:
                        cell["n_p_omega_pos"] += 1
                    cell["extra_count"] += extra_p

        grid: list[dict] = []
        for ci, X in enumerate(checkpoints):
            for ti, Q in enumerate(thresholds):
                c = cells[ci][ti]
                main_q = c["Main_Q"]
                main_lb = c["MainLb_Q"]
                abs_q = c["AbsD_Q"]
                abs_lb = c["AbsD_Lb_Q"]
                grid.append({
                    "X": X, "Q": Q, "label": TRUNC_LABEL,
                    "is_Q_stage": Q in q_stages,
                    "is_diag_Q": Q == q_diag(X),
                    "adm_count": c["adm"], "S": c["S"],
                    "nuSum_Q": int(c["nu"]),
                    "omega_sum_Q": int(c["omega_sum"]),
                    "Main_Q": main_q, "MainLb_Q": main_lb,
                    "Dsum_Q": c["Dsum_Q"], "DsumLb_Q": c["DsumLb_Q"],
                    "AbsD_Q": abs_q, "AbsD_Lb_Q": abs_lb,
                    "PosD_Q": c["PosD_Q"], "NegAbsD_Q": c["NegAbsD_Q"],
                    "PosD_Lb_Q": c["PosD_Lb_Q"], "NegAbsD_Lb_Q": c["NegAbsD_Lb_Q"],
                    "ratio_signed_Q": ratio(c["Dsum_Q"], main_q),
                    "ratio_abs_Q": ratio(abs_q, main_q),
                    "ratio_signed_Lb_Q": ratio(c["DsumLb_Q"], main_lb),
                    "ratio_abs_Lb_Q": ratio(abs_lb, main_lb),
                    "cancellation_index_Q": (
                        1.0 - abs(c["Dsum_Q"]) / abs_q if abs_q > 0 else None),
                    "cancellation_index_Lb_Q": (
                        1.0 - abs(c["DsumLb_Q"]) / abs_lb if abs_lb > 0 else None),
                    "extra_lb_count": int(c["extra_count"]),
                    "missing_lb_mass_Q": main_lb - main_q,
                    "n_Dpos_Q": c["n_Dpos"], "n_Dneg_Q": c["n_Dneg"],
                    "n_Dzero_Q": c["n_Dzero"],
                    "n_p_nu_pos_Q": c["n_p_nu_pos"],
                    "n_p_omega_pos_Q": c["n_p_omega_pos"],
                    "sqrt_Main_Q": math.sqrt(main_q) if main_q > 0 else None,
                    "z_signed_Q": (
                        c["Dsum_Q"] / math.sqrt(main_q) if main_q > 0 else None),
                    "sqrt_missing_lb_mass_Q": (
                        math.sqrt(main_lb - main_q)
                        if main_lb - main_q > 0 else 0.0),
                })

        def grid_row(X: int, Q: int) -> dict:
            for r in grid:
                if r["X"] == X and r["Q"] == Q:
                    return r
            raise KeyError((X, Q))

        diag_rows = []
        for X in checkpoints:
            r = grid_row(X, q_diag(X))
            diag_rows.append({kk: r[kk] for kk in (
                "X", "Q", "adm_count", "S", "nuSum_Q", "Main_Q", "MainLb_Q",
                "Dsum_Q", "AbsD_Q", "ratio_signed_Q", "ratio_abs_Q",
                "ratio_signed_Lb_Q", "cancellation_index_Q", "label")})

        stage_increments = []
        prev = None
        for Q in q_stages:
            r = grid_row(xmax, Q)
            if prev is not None:
                dm = r["Main_Q"] - prev["Main_Q"]
                stage_increments.append({
                    "X": xmax, "Q_from": prev["Q"], "Q_to": Q,
                    "label": TRUNC_LABEL,
                    "delta_Main_Q": dm,
                    "delta_MainLb_Q": r["MainLb_Q"] - prev["MainLb_Q"],
                    "delta_nuSum_Q": r["nuSum_Q"] - prev["nuSum_Q"],
                    "delta_Dsum_Q": r["Dsum_Q"] - prev["Dsum_Q"],
                    "delta_DsumLb_Q": r["DsumLb_Q"] - prev["DsumLb_Q"],
                    "delta_AbsD_Q": r["AbsD_Q"] - prev["AbsD_Q"],
                    "incremental_signed_over_deltaMain_Q": ratio(
                        r["Dsum_Q"] - prev["Dsum_Q"], dm),
                })
            prev = r

        # ---------------- q-side diagnostic (invert q > Q_INVERT_MIN) -----
        per_q: dict[int, list] = {}   # q -> [hits, nu_hits, sum_inv_phi, p_list]
        for rec in adm_by_k[k]:
            p, d, a, phi = rec["p"], rec["d"], rec["a"], rec["phi"]
            if p > xmax:
                continue
            inv_phi = 1.0 / phi
            for q in hits[k][p]:
                if q <= Q_INVERT_MIN or q <= p or d % q == 0:
                    continue
                entry = per_q.get(q)
                if entry is None:
                    entry = [0, 0, 0.0, []]
                    per_q[q] = entry
                entry[0] += 1
                entry[2] += inv_phi
                if q % d == a:
                    entry[1] += 1
                entry[3].append(p)
        q_bins_edges = [0, 100000, 1000000, 5000000, qmax]
        q_bins = []
        seen_edges = sorted({e for e in q_bins_edges if e <= qmax} | {qmax})
        for lo, hi in zip(seen_edges[:-1], seen_edges[1:]):
            b_hits = b_nu = 0
            b_inv = 0.0
            b_qpos = b_qneg = b_qzero = 0
            b_nq = 0
            b_dmax = b_dmin = None
            for q, entry in per_q.items():
                if not (lo < q <= hi):
                    continue
                b_nq += 1
                b_hits += entry[0]
                b_nu += entry[1]
                b_inv += entry[2]
                dq = entry[1] - entry[2]
                if dq > 0:
                    b_qpos += 1
                elif dq < 0:
                    b_qneg += 1
                else:
                    b_qzero += 1
                b_dmax = dq if b_dmax is None or dq > b_dmax else b_dmax
                b_dmin = dq if b_dmin is None or dq < b_dmin else b_dmin
            if lo >= Q_INVERT_MIN or b_nq:
                q_bins.append({
                    "q_lo_exclusive": lo, "q_hi_inclusive": hi,
                    "n_q_seen": b_nq,
                    "included_p_hits": b_hits,
                    "nu_hits": b_nu,
                    "sum_inv_phi": b_inv,
                    "D_contrib_bin": b_nu - b_inv,
                    "n_q_Dpos": b_qpos, "n_q_Dneg": b_qneg, "n_q_Dzero": b_qzero,
                    "max_D_contrib_per_q": b_dmax,
                    "min_D_contrib_per_q": b_dmin,
                })
        largest_q = []
        for q in sorted(per_q.keys(), reverse=True)[:20]:
            cnt, nu_c, inv_c, plist = per_q[q]
            largest_q.append({
                "q": q, "included_p_count": cnt, "nu_count": nu_c,
                "sum_inv_phi": inv_c, "D_contrib_q": nu_c - inv_c,
                "p_list_first50": plist[:50],
                "p_list_truncated": len(plist) > 50,
            })
        # internal check: sum over (Q_INVERT_MIN, QMAX] equals grid difference
        if Q_INVERT_MIN in ti_of_q:
            qside_sum = sum(e[1] - e[2] for e in per_q.values())
            grid_diff = (grid_row(xmax, qmax)["Dsum_Q"]
                         - grid_row(xmax, Q_INVERT_MIN)["Dsum_Q"])
            qside_internal_checks.append({
                "k": k, "X": xmax,
                "qside_D_sum_gt_1e6": qside_sum,
                "grid_unity_Dsum_QMAX_minus_Dsum_1e6": grid_diff,
                "abs_diff": abs(qside_sum - grid_diff),
            })
            if abs(qside_sum - grid_diff) > 1e-6:
                failures.append(
                    f"q-side internal check failed k={k}: diff "
                    f"{abs(qside_sum - grid_diff)}")
        q_side = {
            "method": ("invert hits with q > %d (included: q>p, q -| d_p); "
                       "C_q = nu_hits_q - sum_{included p} 1/phi(d_p) "
                       "[COMPUTED truncated]" % Q_INVERT_MIN),
            "n_q_seen_gt_invert_min": len(per_q),
            "largest_q_seen_gt_invert_min": (max(per_q) if per_q else None),
            "largest_q_seen_overall": dlp_stats["max_q_with_hit"],
            "bins": q_bins,
            "largest_20_q_by_value": largest_q,
        }

        corner = grid_row(xmax, qmax)
        sr = corner["ratio_signed_Q"]
        ar = corner["ratio_abs_Q"]
        canc = corner["cancellation_index_Q"]
        zsc = corner["z_signed_Q"]
        support_k = bool(sr is not None and abs(sr) <= 0.35
                         and canc is not None and canc >= 0.5
                         and ar is not None and ar >= 0.5)
        contradict_k = bool(sr is not None and sr <= -0.65
                            and canc is not None and canc < 0.35
                            and zsc is not None and abs(zsc) > 2.0)
        power_low = bool(corner["Main_Q"] < 10.0 or corner["nuSum_Q"] < 10)
        row_1e6 = grid_row(xmax, 1000000) if 1000000 in ti_of_q else None
        per_k[str(k)] = {
            "summary_at_corner": {
                "k": k, "X": xmax, "QMAX": qmax, "label": TRUNC_LABEL,
                "adm_count": corner["adm_count"], "S": corner["S"],
                "nuSum_QMAX": corner["nuSum_Q"],
                "Main_QMAX": corner["Main_Q"],
                "MainLb_QMAX": corner["MainLb_Q"],
                "Dsum_QMAX": corner["Dsum_Q"],
                "AbsD_QMAX": corner["AbsD_Q"],
                "ratio_signed_QMAX": sr,
                "ratio_abs_QMAX": ar,
                "ratio_signed_Lb_QMAX": corner["ratio_signed_Lb_Q"],
                "cancellation_index_QMAX": canc,
                "z_signed_QMAX": zsc,
                "missing_lb_mass_QMAX": corner["missing_lb_mass_Q"],
                "ratio_signed_at_XMAX_Q1e6": (
                    row_1e6["ratio_signed_Q"] if row_1e6 else None),
                "support_k_rule": support_k,
                "contradict_k_rule": contradict_k,
                "statistical_power_low_rule": power_low,
            },
            "grid_X_by_Q": grid,
            "diag_staged_Qmin10X_QMAX": diag_rows,
            "stage_increments_at_XMAX": stage_increments,
            "q_side_diagnostic": q_side,
            "nu_hit_details_at_QMAX": nu_hit_details,
            "D_extremes_at_QMAX": {
                "max_D_p_QMAX": dmax_qmax[0] if dmax_qmax else None,
                "argmax_p": dmax_qmax[1] if dmax_qmax else None,
                "min_D_p_QMAX": dmin_qmax[0] if dmin_qmax else None,
                "argmin_p": dmin_qmax[1] if dmin_qmax else None,
                "label": TRUNC_LABEL,
            },
            "cross_validation": {},
        }
        print(f"k={k}: aggregates done ({time.time() - t0:.1f}s); "
              f"Main_QMAX@Xmax={corner['Main_Q']:.4f} "
              f"nuSum={corner['nuSum_Q']} Dsum={corner['Dsum_Q']:.4f} "
              f"AbsD={corner['AbsD_Q']:.4f}", flush=True)
        del per_q, cells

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
            # our adm/S per X: read from any grid row with that X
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
                "adm_mismatch_count": len(mism),
                "max_S_abs_diff": max_sdiff,
                "final_adm_ours": our_by_x[xmax]["adm_count"] if xmax in our_by_x else None,
                "final_adm_phase20": final_ref["adm_count"] if final_ref else None,
                "final_S_phase20": final_ref["S_sum_inv_phi"] if final_ref else None,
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
                    "Phase 20 checkpoint X <= XMAX.",
        })
        del p20
    print(f"Phase20 comparison done ({time.time() - t0:.1f}s)", flush=True)

    # ---------------- Phase 22 cross-validation at Q = 10^6 ------------------
    phase22_cmp: dict = {"phase22_json_found": phase22_path.exists(),
                         "path": str(phase22_path)}
    if phase22_path.exists() and 1000000 in ti_of_q:
        with open(phase22_path, encoding="utf-8") as fh:
            p22 = json.load(fh)
        mismatches = []
        max_main_diff = 0.0
        max_mainlb_diff = 0.0
        max_s_diff = 0.0
        per_k22: dict[str, dict] = {}
        for k in KS:
            if str(k) not in p22.get("per_k", {}):
                continue
            ref_by_x = {c["X"]: c for c in p22["per_k"][str(k)]["checkpoints"]}
            mism = []
            our_rows = {r["X"]: r for r in per_k[str(k)]["grid_X_by_Q"]
                        if r["Q"] == 1000000}
            for X, ours in sorted(our_rows.items()):
                ref = ref_by_x.get(X)
                if ref is None:
                    continue
                dm = abs(ours["Main_Q"] - ref["main_trial_fixedQ"])
                dl = abs(ours["MainLb_Q"] - ref["main_lb_fixedQ"])
                ds = abs(ours["S"] - ref["S"])
                max_main_diff = max(max_main_diff, dm)
                max_mainlb_diff = max(max_mainlb_diff, dl)
                max_s_diff = max(max_s_diff, ds)
                if (ours["adm_count"] != ref["adm_count"]
                        or ours["nuSum_Q"] != ref["nuSum_fixedQ"]
                        or dm > 1e-9 or dl > 1e-9 or ds > 1e-9):
                    mism.append({"X": X, "ours_adm": ours["adm_count"],
                                 "phase22_adm": ref["adm_count"],
                                 "ours_nu": ours["nuSum_Q"],
                                 "phase22_nu": ref["nuSum_fixedQ"],
                                 "main_abs_diff": dm, "mainlb_abs_diff": dl,
                                 "S_abs_diff": ds})
            mismatches.extend({"k": k, **mm} for mm in mism)
            per_k22[str(k)] = {"mismatch_count": len(mism)}
            per_k[str(k)]["cross_validation"]["phase22_Q1e6"] = {
                "mismatch_count": len(mism), "mismatches_sample": mism[:5]}
        if mismatches:
            failures.append(f"Phase22 Q=10^6 mismatches: {len(mismatches)}")
        phase22_cmp.update({
            "compared_at_Q": 1000000,
            "mismatch_count": len(mismatches),
            "mismatches_sample": mismatches[:10],
            "max_Main_abs_diff": max_main_diff,
            "max_MainLb_abs_diff": max_mainlb_diff,
            "max_S_abs_diff": max_s_diff,
            "per_k": per_k22,
            "note": "Exact adm/nu and Main_Q (=Phase22 main_trial_fixedQ), "
                    "MainLb_Q (=main_lb_fixedQ), S within 1e-9 at Q=10^6.",
        })
        del p22
    print(f"Phase22 comparison done ({time.time() - t0:.1f}s)", flush=True)

    # ---------------- verdict (predeclared rule; see parameters) -------------
    flags = {str(k): {"support_k": per_k[str(k)]["summary_at_corner"]["support_k_rule"],
                      "contradict_k": per_k[str(k)]["summary_at_corner"]["contradict_k_rule"],
                      "power_low": per_k[str(k)]["summary_at_corner"]["statistical_power_low_rule"]}
             for k in KS}
    n_support = sum(1 for v in flags.values() if v["support_k"])
    n_contra = sum(1 for v in flags.values() if v["contradict_k"])
    if n_support == len(KS):
        verdict_label = "SUPPORTS HT-AD heuristic (truncated)"
    elif n_contra >= 2:
        verdict_label = "CONTRADICTS (truncated)"
    else:
        verdict_label = "INCONCLUSIVE"
    verdict = {
        "label": verdict_label,
        "label_trunc_marker": TRUNC_LABEL,
        "at_corner": {"X": xmax, "QMAX": qmax},
        "ks_support": n_support, "ks_contradict": n_contra, "of_ks": len(KS),
        "per_k_flags": flags,
        "rule": ("support_k := |ratio_signed_Q|<=0.35 and cancellation_index_Q>=0.5 "
                 "and ratio_abs_Q>=0.5 at (XMAX,QMAX); contradict_k := "
                 "ratio_signed_Q<=-0.65 and cancellation_index_Q<0.35 and "
                 "|z_signed_Q|>2 (Dsum beyond sqrt(Main_Q) noise scale); "
                 "SUPPORTS iff all 3 support_k, CONTRADICTS (truncated) iff "
                 ">=2 contradict_k, else INCONCLUSIVE.  power_low flag "
                 "(Main_Q<10 or nuSum_Q<10 at corner) is reported separately "
                 "and does not enter the label."),
        "caveat": ("Truncated quantities only [COMPUTED truncated]. sum D^Q = "
                   "sum D_true - missing-term; missing term has approx. zero "
                   "mean under equidistribution with scale "
                   "sqrt(Main_true-Main_Q) >= sqrt(missing_lb_mass), both "
                   "unknown/only lower-bounded here.  Included-hit noise "
                   "scale is sqrt(Main_Q), which is O(1) at the accessible "
                   "Main_Q values, so a ratio_signed_Q bounded away from 0 "
                   "(or near 0) at these sizes does not decide the true "
                   "o(Main) claim in either direction.  MainLb-based signed "
                   "ratios are biased negative by construction (missing "
                   "main counted, missing nu omitted) and are sensitivity "
                   "only.  See PHASE29_HTAD_DIRECT.md."),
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
            "valuation_cap": VALUATION_CAP,
            "direct_enumeration_D_limit": DIRECT_D_LIMIT,
            "label": TRUNC_LABEL + " on every truncated sum in this file",
            "definitions": {
                "P_k": "odd primes p not dividing k with ord_p(k) = ord_p(4)",
                "d_p": "ord_p(4)",
                "a_p": "unique a in [0,d_p) with 4^a = k (mod p)",
                "omega(p)": "#{prime q | 4^p-k : q>p, q does not divide d_p} (true, unknown)",
                "nu(p)": "#{such q : q == a_p (mod d_p)} (true, unknown)",
                "main_p": "omega(p)/phi(d_p)",
                "Main(X)": "sum_{p in P_k, p<=X} main_p (true, unknown)",
                "HT-AD": "sum_{p in P_k, p<=X} (nu_p-main_p) = o(Main(X))",
                "nu_p^Q": "#{prime q in (p,Q] : q -| d_p, q | 4^p-k, q==a_p (mod d_p)} "
                          + TRUNC_LABEL + "; <= nu_p termwise",
                "omega_p^Q": "#{prime q in (p,Q] : q -| d_p, q | 4^p-k} "
                             + TRUNC_LABEL + "; <= omega(p) termwise",
                "main_p^Q": "omega_p^Q/phi(d_p) " + TRUNC_LABEL,
                "D_p^Q": "nu_p^Q - main_p^Q " + TRUNC_LABEL,
                "Dsum_Q": "sum_{p<=X} D_p^Q " + TRUNC_LABEL,
                "AbsD_Q": "sum_{p<=X} |D_p^Q| " + TRUNC_LABEL,
                "Main_Q": "sum_{p<=X} main_p^Q " + TRUNC_LABEL + "; <= Main(X)",
                "ratio_signed_Q": "Dsum_Q/Main_Q " + TRUNC_LABEL,
                "ratio_abs_Q": "AbsD_Q/Main_Q " + TRUNC_LABEL,
                "cancellation_index_Q": "1-|Dsum_Q|/AbsD_Q (1 = positive and "
                                        "negative D_p^Q masses equal; 0 = all "
                                        "one sign) " + TRUNC_LABEL,
                "omega_lb^Q": "omega_p^Q + 1_{rem_Q(p)>1 certified and Q>=p "
                              "and Q>=d_p} (Phase-17/22 formula); rigorous "
                              "lower bound for omega(p)",
                "MainLb_Q": "sum omega_lb^Q(p)/phi(d_p); rigorous lower bound "
                            "for Main(X)",
                "DsumLb_Q": "nuSum_Q - MainLb_Q; sensitivity only, biased "
                            "negative vs Dsum_Q by missing_lb_mass_Q",
                "missing_lb_mass_Q": "MainLb_Q-Main_Q (certified lower bound "
                                     "for Main(X)-Main_Q(X))",
                "z_signed_Q": "Dsum_Q/sqrt(Main_Q): signed sum in units of "
                              "the approx. included-hit equidistribution "
                              "noise scale sqrt(Main_Q) (variance bound)",
                "bias_identity": "sum D^Q = sum D_true - sum_{missing q} "
                                 "(1[q==a_p mod d_p] - 1/phi(d_p)); missing "
                                 "term mean approx. 0 under equidistribution, "
                                 "scale approx. sqrt(Main_true-Main_Q) >= "
                                 "sqrt(missing_lb_mass_Q) (scale proxy only)",
            },
            "verdict_rule": verdict["rule"],
        },
        "run_info": {
            "runtime_seconds": round(time.time() - t0, 3),
            "xmax": xmax,
            "QMAX_fixed": qmax,
            "adm_failures": adm_failures,
            "dlp_and_sweep_stats": dlp_stats,
            "crosscheck_direct": {
                "checked_pairs_p_le": args.crosscheck_p_max,
                "checked_pairs": cross["checked_pairs"],
                "hit_mismatch_count": len(cross["hit_mismatches"]),
                "hit_mismatches_sample": cross["hit_mismatches"][:5],
                "nu_mismatch_count": len(cross["nu_mismatches"]),
                "nu_mismatches_sample": cross["nu_mismatches"][:5],
                "thresholds_compared": thresholds,
                "note": "direct = [odd prime q <= QMAX : pow(4,p,q)==k%q]; "
                        "hit lists compared exactly, nu_p^T at every threshold T",
            },
            "valuation_capped_hits": capped_count,
            "phase20_comparison": phase20_cmp,
            "phase22_comparison": phase22_cmp,
            "qside_internal_checks": qside_internal_checks,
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
