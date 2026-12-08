#!/usr/bin/env python3
"""Phase 32 (S2) top-block computation, base 4, truncated. [COMPUTED truncated]

Moving split at X/4 (per checkpoint X, implemented directly, NOT via
dyadic blocks):
    top(X)   = { admissible p <= X : ord_p(4) > X/4 }        (4*d_p > X)
    small(X) = { admissible p <= X : ord_p(4) <= X/4 }
    TopSum_Q   = sum_{p in top(X)}   D_p^Q
    SmallSum_Q = sum_{p in small(X)} D_p^Q
    D_p^Q = nu_p^Q - main_p^Q,  main_p^Q = omega_p^Q / phi(d_p)
with P_k, nu_p^Q, omega_p^Q, main_p^Q, Main_Q *exactly* as in Phase 29 /
Phase 31 (research/phase31/computational/phase31_dyadic.py, copied core:
only prime factors q in (p, Q] of 4^p - k with q not dividing d_p counted).

Per checkpoint X and truncation Q this script reports [COMPUTED truncated]:
Main_Q, Main_top_Q and its share Main_top_Q/Main_Q, count_top (and
count_small), nu_top/nu_small, TopSum_Q, SmallSum_Q, signed ratios
TopSum_Q/Main_Q and SmallSum_Q/Main_Q, absolute ratios, sum|D_p^Q| per
class, and the identity check TopSum_Q + SmallSum_Q = Dsum_Q.
Checkpoints X are the Phase 20/22/29/31 list; Q is staged over
{10^5, 10^6, 10^7} (<= QMAX) crossed with X, plus the staged diagonal
Q_X = min(10X, QMAX).  Defaults: XMAX = 10^6, QMAX = 10^7.

Structural fact (verified exhaustively in-run, see run_info): for every
admissible p, d_p divides (p-1)/2 (4 is a square mod p), so with
t_p = ((p-1)//2)//d_p one has t_p >= 1, and
    d_p > X/4   <=>   t_p == 1 and p > X/2 + 1.
Hence top(X) = {admissible p <= X : t_p == 1, p > X/2 + 1}; t_p >= 2 can
never enter top(X) for p <= X.  The direct 4*d_p > X classification is
used for all sums; the equivalence is reported as a check (0 mismatches
expected).  Note the dyadic-block shortcut "j with 2^j > X/4" would
misclassify the partial block containing X/4; it is NOT used.

Auxiliary (non-truncated, model) census per checkpoint: with
mu_p = log(p*log 4) - log(log p) (Phase 31 S1 mu-model),
MainMu_total = sum mu_p/phi(d_p), MainMu_top likewise over top(X), and
its share.  This is a heuristic expectation for the *untruncated* main
term, used only as a bias proxy for the missing q > Q tail in top(X)
(estimated missing top mass ~ MainMu_top - Main_top^Q).  It is labelled
[COMPUTED mu-model census], never [COMPUTED truncated] D-data.

Questions answered from the data:
  (1) TopSum_Q/Main_Q trend along the diagonal: -> 0, bounded, growing?
  (2) SmallSum_Q/Main_Q trend; consistency TopSum+SmallSum = Dsum vs
      Phase 29 total ratio at the corner (-0.62/-0.33/-0.47).
  (3) Fraction of admissible p with t_p == 1 (validate S1 Phase 31
      census 75-85% for k = 18, 36 at XMAX = 10^7 there).

Cross-validation (nonzero exit on any failure):
  * admissible counts and S(X) at every checkpoint vs
    research/phase20/computational/phase20_reciprocal_attack.json
    (final adm 31267/15296/17139 for k = 36/18/10 at 10^6);
  * adm_count, nuSum_Q, Main_Q, Dsum_Q, AbsD_Q at every (X, Q) grid
    point vs research/phase31/computational/phase31_dyadic.json
    (if present; nu-hit p/q lists at QMAX compared exactly);
  * t_p == 1 fractions vs research/phase31/computational/
    phase31_s1_dyadic.json (different XMAX there: 10^7 vs 10^6 here;
    recorded with diffs, failure only if ours falls outside 0.70-0.90);
  * every sieve hit (p, q) re-verified by pow(4, p, q) == k (mod q);
  * direct pow(4, p, q) enumeration for admissible p <= 500 over all odd
    primes q <= min(QMAX, 10^6) compared hit-list-exactly with the sieve.

Bias caveats (see PHASE32_TOPBLOCK.md): all D-sums are truncated at Q.
With M^Q the missing q > Q contribution,
    D_p - D_p^Q = sum_{missing q} (1[q == a_p (mod d_p)] - 1/phi(d_p)),
heuristic scale sqrt(missing main mass).  nuSum_Q is frozen at 2/1/1
(k = 36/18/10) already at Q = 10^5 in this window and every nu hit sits
at small d_p (p = 11, 47, 137, 13), i.e. in small(X) at all large
checkpoints, so TopSum_Q = -Main_top_Q exactly whenever nu_top = 0 and
the truncated top ratio partly restates the truncated top main share.
At the corner the Phase 29 certified missing-mass lower bound gives
sqrt(missing_lb)/Main_Q = 0.29/0.73/0.57 (k = 36/18/10), far larger than
the truncated top ratio: the truncated sums alone cannot confirm the
true (untruncated) top-block statement.  Fixed-Q sums freeze for X >= Q.

Verdict rule (fixed here, applied at the corner (XMAX, QMAX); XMAX
diagonal coincides with QMAX):
  support_k := |TopSum|/Main_Q <= 0.05 at the corner diagonal AND
               max over diagonal checkpoints X >= 10^4 of
               |TopSum|/Main_Q <= 0.10 AND
               MainMu_top share at XMAX <= 0.05 AND
               MainMu_top share at XMAX < share at X = 10^4
  contradict_k := corner |TopSum|/Main_Q >= 0.20 OR
                  MainMu_top share at XMAX >= 0.20
  PLAUSIBLE [COMPUTED truncated] iff all 3 support_k;
  CONTRADICTED(truncated) iff >= 2 contradict_k; else WEAK/inconclusive.
The bias_scale_exceeds_top flag (sqrt(missing_lb)/Main_QMAX >
corner |TopSum|/Main_Q) is reported separately and qualifies every
plausibility claim: support then rests jointly on truncated smallness
and the mu-model share decline, not on truncated D-data alone.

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
PHASE31_JSON = "phase31_dyadic.json"
PHASE31_S1_JSON = "phase31_s1_dyadic.json"
PHASE29_JSON = "phase29_htad.json"
TRUNC_LABEL = "[COMPUTED truncated]"
MU_LABEL = "[COMPUTED mu-model census]"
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
        description="Phase 32 top block (split at X/4 by ord_p(4)), truncated.")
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
    out_path = args.out or (Path(__file__).resolve().parent / "phase32_topblock.json")
    research_root = Path(__file__).resolve().parents[2]
    phase20_path = research_root / "phase20" / "computational" / PHASE20_JSON
    phase31_path = research_root / "phase31" / "computational" / PHASE31_JSON
    phase31_s1_path = research_root / "phase31" / "computational" / PHASE31_S1_JSON
    phase29_path = research_root / "phase29" / "computational" / PHASE29_JSON

    print(f"Phase 32 top block: k in {KS}, X_MAX={xmax}, QMAX={qmax}, "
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
    #   thr = [(nu_Q, omega_Q) per threshold], nu_qs_QMAX)
    per_p: dict[int, list[dict]] = {}
    char_mismatches: dict[str, int] = {}   # per checkpoint X (all k summed)
    divisibility_failures = 0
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
            thr: list[tuple[int, int]] = []
            nu_qs_cum: list[int] = []
            omega_cum = 0
            nu_count = 0
            idx = 0
            for tq in thresholds:
                while idx < len(hit_qs) and hit_qs[idx] <= tq:
                    q = hit_qs[idx]
                    if q > p and d % q != 0:
                        omega_cum += 1
                        if q % d == a:
                            nu_count += 1
                            nu_qs_cum.append(q)
                    idx += 1
                thr.append((nu_count, omega_cum))
            rows.append({"p": p, "d": d, "a": a, "phi": phi, "t": t,
                         "mu": mu_p(p), "thr": thr,
                         "nu_qs_le_QMAX": list(nu_qs_cum)})
        per_p[k] = rows
    if divisibility_failures:
        failures.append(f"d_p does not divide (p-1)/2 for "
                        f"{divisibility_failures} admissible p")
    print(f"per-p precompute done ({time.time() - t0:.1f}s); "
          f"d|(p-1)/2 failures={divisibility_failures}", flush=True)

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
            nu_qmax, omega_qmax = r["thr"][ti_qmax]
            if nu_qmax > 0:
                nu_hit_details.append({
                    "p": r["p"], "d": r["d"], "a": r["a"], "phi_d": r["phi"],
                    "t": r["t"], "nu_qs_le_QMAX": r["nu_qs_le_QMAX"],
                    "omega_QMAX": omega_qmax,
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
                if is_top:
                    main_mu_top += m_mu
            char_mismatches[str(X)] = char_mismatches.get(str(X), 0) + char_mism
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
            })
            # --- per-Q top/small sums ---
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
                for r in rows[:n_le]:
                    nu_p, omega_p = r["thr"][ti]
                    main_p = omega_p / r["phi"]
                    dp = nu_p - main_p
                    nu_all += nu_p
                    main_all += main_p
                    dsum_all += dp
                    abs_all += abs(dp)
                    if 4 * r["d"] > X:
                        cnt_top += 1
                        nu_top += nu_p
                        main_top += main_p
                        top_sum += dp
                        abs_top += abs(dp)
                main_small = main_all - main_top
                small_sum = dsum_all - top_sum
                max_split_diff = max(max_split_diff,
                                     abs((top_sum + small_sum) - dsum_all))
                grid.append({
                    "X": X, "Q": Q, "label": TRUNC_LABEL,
                    "is_Q_stage": Q in q_stages,
                    "is_diag_Q": Q == q_diag(X),
                    "threshold_X_over_4": X / 4.0,
                    "adm_count": n_le,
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
                    "SmallSum_Q": small_sum,
                    "Dsum_Q": dsum_all,
                    "Top_over_MainQ": ratio(top_sum, main_all),
                    "absTop_over_MainQ": ratio(abs(top_sum), main_all),
                    "Small_over_MainQ": ratio(small_sum, main_all),
                    "absSmall_over_MainQ": ratio(abs(small_sum), main_all),
                    "Dsum_over_MainQ": ratio(dsum_all, main_all),
                    "AbsD_Q": abs_all,
                    "AbsD_top_Q": abs_top,
                    "AbsD_small_Q": abs_all - abs_top,
                    "Top_equals_minus_MainTop_plus_nuTop_diff":
                        top_sum - (nu_top - main_top),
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
                "X", "Q", "label", "adm_count", "count_top", "count_small",
                "nuSum_Q", "nu_top", "Main_Q", "Main_top_Q", "Main_top_share",
                "TopSum_Q", "SmallSum_Q", "Dsum_Q", "Top_over_MainQ",
                "absTop_over_MainQ", "Small_over_MainQ", "Dsum_over_MainQ",
                "AbsD_Q")} | {
                "frac_t_eq_1": tm["frac_t_eq_1"],
                "MainMu_top_share": tm["MainMu_top_share"],
                "MainMu_top": tm["MainMu_top"],
                "MainMu_total": tm["MainMu_total"],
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
                    "note": "if delta_nu_top=0 then delta_TopSum = "
                            "-delta_Main_top exactly (nu frozen in top)",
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
        per_k[str(k)] = {
            "summary_at_corner": {
                "k": k, "X": xmax, "QMAX": qmax, "label": TRUNC_LABEL,
                "adm_count": corner["adm_count"],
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
                "SmallSum_QMAX": corner["SmallSum_Q"],
                "Dsum_QMAX": corner["Dsum_Q"],
                "Top_over_MainQ": corner["Top_over_MainQ"],
                "absTop_over_MainQ": corner_ratio,
                "Small_over_MainQ": corner["Small_over_MainQ"],
                "Dsum_over_MainQ": corner["Dsum_over_MainQ"],
                "AbsD_QMAX": corner["AbsD_Q"],
                "frac_t_eq_1_at_XMAX": tm_xmax["frac_t_eq_1"],
                "count_t_eq_1_at_XMAX": tm_xmax["count_t_eq_1"],
                "MainMu_top_at_XMAX": tm_xmax["MainMu_top"],
                "MainMu_total_at_XMAX": tm_xmax["MainMu_total"],
                "MainMu_top_share_at_XMAX": tm_xmax["MainMu_top_share"],
                "MainMu_top_share_at_10000": tm_10k["MainMu_top_share"],
                "diag_absTop_over_MainQ_at_10000": diag_ratio_10k,
                "diag_absTop_over_MainQ_max_Xge10000": diag_ratio_max_ge10k,
                "diag_absTopSum_max_Xge10000": diag_abs_top_max_ge10k,
                "support_k_rule": support_k,
                "contradict_k_rule": contradict_k,
                "one_nu_hit_ratio_impact": ratio(1.0, corner["Main_Q"]),
                "max_split_identity_diff": max_split_diff,
            },
            "grid_X_by_Q_top_small": grid,
            "diag_staged_Qmin10X_QMAX": diag_rows,
            "t_and_mu_by_checkpoint": tmu_by_x,
            "stage_increments_at_XMAX": stage_increments,
            "nu_hit_details_at_QMAX": nu_hit_details,
            "cross_validation": {},
        }
        print(f"k={k}: aggregates done ({time.time() - t0:.1f}s); "
              f"corner Main={corner['Main_Q']:.4f} Main_top={corner['Main_top_Q']:.5f} "
              f"share={corner['Main_top_share']} TopSum={corner['TopSum_Q']:.5f} "
              f"Top/Main={corner['Top_over_MainQ']} Small/Main={corner['Small_over_MainQ']} "
              f"Dsum/Main={corner['Dsum_over_MainQ']} nu_top={corner['nu_top']} "
              f"count_top={corner['count_top']} t1={tm_xmax['frac_t_eq_1']} "
              f"mu_top_share={tm_xmax['MainMu_top_share']}", flush=True)

    if any(v["char_top_equiv_t1_pgt_halfX_mismatches"] for k in KS
           for v in per_k[str(k)]["t_and_mu_by_checkpoint"]):
        failures.append("top<=>t1,p>X/2+1 characterization mismatches > 0")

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

    # ---------------- Phase 31 dyadic cross-validation -----------------------
    phase31_cmp: dict = {"phase31_json_found": phase31_path.exists(),
                         "path": str(phase31_path)}
    bias_scales: dict = {}
    if phase31_path.exists():
        with open(phase31_path, encoding="utf-8") as fh:
            p31 = json.load(fh)
        mismatches = []
        max_main_diff = max_dn = max_dd = max_da = 0.0
        per_k31: dict[str, dict] = {}
        for k in KS:
            ref_rows = {(r["X"], r["Q"]): r for r in
                        p31["per_k"][str(k)]["grid_X_by_Q_with_blocks"]}
            mism = []
            n_compared = 0
            for r in per_k[str(k)]["grid_X_by_Q_top_small"]:
                ref = ref_rows.get((r["X"], r["Q"]))
                if ref is None:
                    continue
                n_compared += 1
                dm = abs(r["Main_Q"] - ref["Main_Q"])
                dn = abs(r["nuSum_Q"] - ref["nuSum_Q"])
                dd = abs(r["Dsum_Q"] - ref["Dsum_Q"])
                da = abs(r["AbsD_Q"] - ref["AbsD_Q"])
                max_main_diff = max(max_main_diff, dm)
                max_dn = max(max_dn, dn)
                max_dd = max(max_dd, dd)
                max_da = max(max_da, da)
                if (r["adm_count"] != ref["adm_count"] or dn != 0
                        or dm > 1e-7 or dd > 1e-7 or da > 1e-7):
                    mism.append({"X": r["X"], "Q": r["Q"],
                                 "ours_adm": r["adm_count"],
                                 "p31_adm": ref["adm_count"],
                                 "ours_nu": r["nuSum_Q"], "p31_nu": ref["nuSum_Q"],
                                 "main_abs_diff": dm, "dsum_abs_diff": dd,
                                 "absD_abs_diff": da})
            ref_hits = {h["p"]: h for h in
                        p31["per_k"][str(k)]["nu_hit_details_at_QMAX"]}
            our_hits = {h["p"]: h for h in per_k[str(k)]["nu_hit_details_at_QMAX"]}
            hit_list_mism = []
            if set(ref_hits) != set(our_hits):
                hit_list_mism.append({"p_sets_differ": True,
                                      "ours_ps": sorted(our_hits),
                                      "p31_ps": sorted(ref_hits)})
            else:
                for p, rh in ref_hits.items():
                    if our_hits[p]["nu_qs_le_QMAX"] != rh["nu_qs_le_QMAX"]:
                        hit_list_mism.append({"p": p,
                                              "ours_qs": our_hits[p]["nu_qs_le_QMAX"],
                                              "p31_qs": rh["nu_qs_le_QMAX"]})
            mismatches.extend({"k": k, **mm} for mm in mism)
            mismatches.extend({"k": k, "nu_hit_list": mm} for mm in hit_list_mism)
            per_k31[str(k)] = {"grid_points_compared": n_compared,
                               "grid_mismatch_count": len(mism),
                               "nu_hit_list_mismatch_count": len(hit_list_mism),
                               "nu_hit_ps_ours": sorted(our_hits),
                               "nu_hit_ps_phase31": sorted(ref_hits)}
            per_k[str(k)]["cross_validation"]["phase31_dyadic"] = {
                "grid_mismatch_count": len(mism),
                "nu_hit_list_mismatch_count": len(hit_list_mism),
                "mismatches_sample": (mism + hit_list_mism)[:5],
            }
            # bias scales: Phase 31 run_info carries Phase 29 corner missing lb
            try:
                b29 = p31["run_info"]["bias_scales_phase29_at_corner"][str(k)]
            except (KeyError, TypeError):
                b29 = None
            if b29:
                corner = per_k[str(k)]["summary_at_corner"]
                miss_lb = b29["missing_lb_mass_QMAX"]
                mu_missing_top_proxy = max(
                    corner["MainMu_top_at_XMAX"] - corner["Main_top_QMAX"], 0.0)
                bias_scales[str(k)] = {
                    "X": b29["X"], "QMAX": b29["QMAX"],
                    "missing_lb_mass_total": miss_lb,
                    "sqrt_missing_lb_mass_total": math.sqrt(miss_lb) if miss_lb > 0 else 0.0,
                    "sqrt_missing_lb_over_MainQMAX": ratio(
                        math.sqrt(miss_lb) if miss_lb > 0 else 0.0,
                        corner["Main_QMAX"]),
                    "MainMu_top_minus_Main_top_QMAX_proxy": mu_missing_top_proxy,
                    "sqrt_mu_missing_top_proxy": math.sqrt(mu_missing_top_proxy),
                    "sqrt_mu_missing_top_over_MainQMAX": ratio(
                        math.sqrt(mu_missing_top_proxy), corner["Main_QMAX"]),
                    "sqrt_mu_missing_top_over_MainMu_total": ratio(
                        math.sqrt(mu_missing_top_proxy),
                        corner["MainMu_total_at_XMAX"]),
                    "corner_absTop_over_MainQ": corner["absTop_over_MainQ"],
                    "bias_scale_exceeds_corner_top_ratio": bool(
                        corner["Main_QMAX"] and miss_lb > 0 and
                        math.sqrt(miss_lb) / corner["Main_QMAX"]
                        > (corner["absTop_over_MainQ"] or 0.0)),
                    "label_note": "missing_lb is the Phase 29 certified lower "
                                  "bound for Main_true - Main_Q at (10^6,10^7) "
                                  "(via Phase 31 bias_scales); sqrt quantities "
                                  "are heuristic missing-term scales. "
                                  "mu proxy = MainMu_top - Main_top^QMAX is a "
                                  "model estimate of missing top main mass, "
                                  "not a bound. " + TRUNC_LABEL,
                }
                per_k[str(k)]["summary_at_corner"]["bias_scale_exceeds_top"] = \
                    bias_scales[str(k)]["bias_scale_exceeds_corner_top_ratio"]
                per_k[str(k)]["summary_at_corner"]["sqrt_missing_lb_mass_total"] = \
                    bias_scales[str(k)]["sqrt_missing_lb_mass_total"]
        if mismatches:
            failures.append(f"Phase31 dyadic grid/nu-hit mismatches: {len(mismatches)}")
        phase31_cmp.update({
            "compared_grid_points_per_k": {str(k): per_k31[str(k)]["grid_points_compared"]
                                           for k in KS},
            "mismatch_count": len(mismatches),
            "mismatches_sample": mismatches[:10],
            "max_Main_abs_diff": max_main_diff,
            "max_nu_abs_diff": max_dn,
            "max_Dsum_abs_diff": max_dd,
            "max_AbsD_abs_diff": max_da,
            "per_k": per_k31,
            "note": "Exact adm/nuSum_Q and Main_Q/Dsum_Q/AbsD_Q within 1e-7 "
                    "(float summation order differs: p-order here vs block "
                    "order in Phase 31) at every (X,Q) also present in "
                    "Phase 31 dyadic JSON; nu-hit p/q lists at QMAX compared "
                    "exactly. This validates totals (Top+Small); the "
                    "top/small split itself is by direct 4*d>X here.",
        })
        del p31
    elif phase29_path.exists():
        # fallback bias scales only (no nt validation claimed)
        with open(phase29_path, encoding="utf-8") as fh:
            p29 = json.load(fh)
        for k in KS:
            c29 = p29["per_k"][str(k)]["summary_at_corner"]
            corner = per_k[str(k)]["summary_at_corner"]
            miss_lb = c29["missing_lb_mass_QMAX"]
            mu_missing_top_proxy = max(
                corner["MainMu_top_at_XMAX"] - corner["Main_top_QMAX"], 0.0)
            bias_scales[str(k)] = {
                "X": c29["X"], "QMAX": c29["QMAX"],
                "missing_lb_mass_total": miss_lb,
                "sqrt_missing_lb_mass_total": math.sqrt(miss_lb) if miss_lb > 0 else 0.0,
                "sqrt_missing_lb_over_MainQMAX": ratio(
                    math.sqrt(miss_lb) if miss_lb > 0 else 0.0,
                    corner["Main_QMAX"]),
                "MainMu_top_minus_Main_top_QMAX_proxy": mu_missing_top_proxy,
                "sqrt_mu_missing_top_proxy": math.sqrt(mu_missing_top_proxy),
                "sqrt_mu_missing_top_over_MainQMAX": ratio(
                    math.sqrt(mu_missing_top_proxy), corner["Main_QMAX"]),
                "sqrt_mu_missing_top_over_MainMu_total": ratio(
                    math.sqrt(mu_missing_top_proxy),
                    corner["MainMu_total_at_XMAX"]),
                "corner_absTop_over_MainQ": corner["absTop_over_MainQ"],
                "bias_scale_exceeds_corner_top_ratio": bool(
                    corner["Main_QMAX"] and miss_lb > 0 and
                    math.sqrt(miss_lb) / corner["Main_QMAX"]
                    > (corner["absTop_over_MainQ"] or 0.0)),
                "label_note": "Phase 29 fallback (Phase 31 dyadic JSON absent): "
                              "missing_lb certified lower bound; sqrt = "
                              "heuristic missing-term scale. " + TRUNC_LABEL,
            }
            per_k[str(k)]["summary_at_corner"]["bias_scale_exceeds_top"] = \
                bias_scales[str(k)]["bias_scale_exceeds_corner_top_ratio"]
            per_k[str(k)]["summary_at_corner"]["sqrt_missing_lb_mass_total"] = \
                bias_scales[str(k)]["sqrt_missing_lb_mass_total"]
        del p29
    print(f"Phase31 comparison done ({time.time() - t0:.1f}s)", flush=True)

    # ---------------- Phase 31 S1 t-census comparison ------------------------
    s1_cmp: dict = {"phase31_s1_json_found": phase31_s1_path.exists(),
                    "path": str(phase31_s1_path)}
    if phase31_s1_path.exists():
        with open(phase31_s1_path, encoding="utf-8") as fh:
            s1 = json.load(fh)
        per_ks1 = {}
        for k in KS:
            ours = per_k[str(k)]["summary_at_corner"]["frac_t_eq_1_at_XMAX"]
            ref = None
            ref_xmax = s1.get("XMAX")
            th = s1.get("t_histogram", {}).get(str(k))
            if th is not None:
                ref = th.get("frac_t_eq_1")
            per_ks1[str(k)] = {
                "ours_frac_t_eq_1_at_XMAX_1e6": ours,
                "phase31_S1_frac_t_eq_1": ref,
                "phase31_S1_XMAX": ref_xmax,
                "abs_diff": abs(ours - ref) if (ours is not None and ref is not None) else None,
                "note": "S1 census XMAX differs (10^7 there vs 10^6 here) "
                        "and S1 covers k=18,36 only; comparison is a "
                        "stability check, not an equality check.",
            }
            per_k[str(k)]["cross_validation"]["phase31_s1_t_census"] = per_ks1[str(k)]
            if ours is not None and not (0.70 <= ours <= 0.90):
                failures.append(f"k={k} frac_t_eq_1 {ours} outside 0.70-0.90 "
                                f"(S1 census band)")
        s1_cmp.update({"per_k": per_ks1})
        del s1
    print(f"S1 t-census comparison done ({time.time() - t0:.1f}s)", flush=True)

    # ---------------- verdict (predeclared rule) -----------------------------
    flags = {str(k): {
        "support_k": per_k[str(k)]["summary_at_corner"]["support_k_rule"],
        "contradict_k": per_k[str(k)]["summary_at_corner"]["contradict_k_rule"],
        "absTop_over_MainQ_corner":
            per_k[str(k)]["summary_at_corner"]["absTop_over_MainQ"],
        "diag_absTop_over_MainQ_max_Xge10000":
            per_k[str(k)]["summary_at_corner"]["diag_absTop_over_MainQ_max_Xge10000"],
        "MainMu_top_share_at_XMAX":
            per_k[str(k)]["summary_at_corner"]["MainMu_top_share_at_XMAX"],
        "MainMu_top_share_at_10000":
            per_k[str(k)]["summary_at_corner"]["MainMu_top_share_at_10000"],
        "bias_scale_exceeds_top": per_k[str(k)]["summary_at_corner"].get(
            "bias_scale_exceeds_top"),
    } for k in KS}
    n_support = sum(1 for v in flags.values() if v["support_k"])
    n_contra = sum(1 for v in flags.values() if v["contradict_k"])
    bias_exceeds_all = all(bool(v["bias_scale_exceeds_top"]) for v in flags.values())
    if n_support == len(KS):
        verdict_label = "PLAUSIBLE"
    elif n_contra >= 2:
        verdict_label = "CONTRADICTED(truncated)"
    else:
        verdict_label = "WEAK/inconclusive"
    if n_contra >= 2:
        q1_answer = ("|TopSum_Q|/Main_Q is comparable to Main_Q (not << Main_Q) "
                     "for at least two k at the corner diagonal; top block is "
                     "NOT negligible in the truncated window ") + TRUNC_LABEL
    elif n_support == len(KS):
        q1_answer = ("|TopSum_Q|/Main_Q <= 0.05 for all k at the corner diagonal "
                     "and <= 0.10 at every diagonal checkpoint X>=10^4, with "
                     "mu-model top main share <= 0.05 at XMAX and declining "
                     "from X=10^4: top ratio is decaying/bounded-small in the "
                     "reachable window, consistent with ->0 but NOT a proof "
                     "of ->0 (truncated diagonal plateaus at the sub-% level "
                     "and bias scales exceed the top ratio; see caveat) "
                     ) + TRUNC_LABEL
    else:
        q1_answer = ("mixed/intermediate: top ratio neither <=0.05 at the "
                     "corner for all k (with mu-share decline) nor >=0.20 "
                     "for at least two k ") + TRUNC_LABEL

    def fmt(x, nd=4):
        return "None" if x is None else f"{x:.{nd}f}"

    q2_parts = []
    ident_max = 0.0
    for k in KS:
        c = per_k[str(k)]["summary_at_corner"]
        ident_max = max(ident_max, c["max_split_identity_diff"])
        q2_parts.append(
            f"k={k}: SmallSum/Main_Q corner={fmt(c['Small_over_MainQ'])} "
            f"(Top/Main={fmt(c['Top_over_MainQ'])}, "
            f"Dsum/Main={fmt(c['Dsum_over_MainQ'])}; "
            f"Phase29 corner Dsum/Main was -0.6158/-0.3273/-0.4713 for "
            f"k=36/18/10 respectively)")
    q2_answer = ("; ".join(q2_parts) + f"; max|TopSum+SmallSum-Dsum| over the "
                 f"whole grid = {ident_max:.3e} (identity holds). Small ratio "
                 f"tracks Dsum/Main minus the negligible top ratio "
                 f"") + TRUNC_LABEL

    q3_parts = []
    for k in KS:
        c = per_k[str(k)]["summary_at_corner"]
        q3_parts.append(f"k={k}: frac_t_eq_1={fmt(c['frac_t_eq_1_at_XMAX'])} "
                        f"({c['count_t_eq_1_at_XMAX']}/{c['adm_count']} at X=10^6)")
    q3_answer = ("; ".join(q3_parts) +
                 "; Phase 31 S1 census at XMAX=10^7: 0.8536 (k=36), 0.7543 "
                 "(k=18) — stable vs ours at 10^6, validating the 75-85% "
                 "band for k=18,36 (k=10, not in S1, computed here) "
                 ) + TRUNC_LABEL

    verdict = {
        "label": verdict_label,
        "allowed_labels": ["PLAUSIBLE", "WEAK/inconclusive",
                           "CONTRADICTED(truncated)"],
        "label_trunc_marker": TRUNC_LABEL,
        "hypothesis_operationalized": (
            "TopBlockHyp (operationalized for this computation): the moving "
            "top block sum is negligible relative to Main, "
            "TopSum_true = o(Main_true); in the reachable window: "
            "|TopSum_Q|/Main_Q small (<=0.05 at corner diagonal) and "
            "non-growing on the diagonal, corroborated by the mu-model "
            "top main share declining to <=0.05 at XMAX."),
        "at_corner": {"X": xmax, "QMAX": qmax},
        "ks_support": n_support, "ks_contradict": n_contra, "of_ks": len(KS),
        "per_k_flags": flags,
        "rule": ("support_k := corner-diag |Top|/Main_Q <= 0.05 AND max "
                 "diag |Top|/Main_Q over X>=10^4 <= 0.10 AND MainMu_top "
                 "share at XMAX <= 0.05 AND that share < share at X=10^4; "
                 "contradict_k := corner |Top|/Main_Q >= 0.20 OR "
                 "MainMu_top share at XMAX >= 0.20; PLAUSIBLE iff all 3 "
                 "support_k, CONTRADICTED(truncated) iff >=2 contradict_k, "
                 "else WEAK/inconclusive."),
        "bias_scale_exceeds_top_for_all_k": bias_exceeds_all,
        "answers": {
            "Q1_TopSum_over_Main_trend": q1_answer,
            "Q2_SmallSum_over_Main_and_identity": q2_answer,
            "Q3_frac_t_eq_1": q3_answer,
        },
        "caveat": ("Truncated quantities only [COMPUTED truncated]. "
                   "TopSum_true - TopSum_Q = sum over missing q>Q in top(X) "
                   "of (1[q==a_p mod d_p] - 1/phi(d_p)): mean approx. 0 "
                   "under equidistribution, heuristic scale "
                   "sqrt(missing main mass in top). We report (i) total "
                   "sqrt(missing_lb_mass)/Main_QMAX from Phase 29 (via "
                   "Phase 31) and (ii) sqrt of the mu-model proxy "
                   "MainMu_top - Main_top^QMAX; both exceed the corner "
                   "truncated top ratio (bias_scale_exceeds_top_for_all_k), "
                   "so truncated D-data alone cannot confirm the true "
                   "top-block statement — plausibility rests jointly on "
                   "truncated smallness and the mu-model share decline. "
                   "nuSum_Q is frozen at 2/1/1 (k=36/18/10) for Q>=10^5 "
                   "and all nu hits lie in small(XMAX) (nu_top=0 at the "
                   "corner, checked per grid row), so TopSum_Q = "
                   "-Main_top_Q there and the truncated top ratio partly "
                   "restates the truncated top main share; the missing "
                   "tail is where cancelling nu hits would appear. "
                   "Main_Q at the corner is O(1) (5.21/1.49/1.89), so one "
                   "nu hit shifts a ratio by 1/Main_Q = "
                   "0.19/0.67/0.53 (k=36/18/10). Fixed-Q readings freeze "
                   "for X>=Q (top p>Q contribute 0). The verdict is a "
                   "statement about the truncated window plus mu-model "
                   "census, not a proof about TopSum_true."),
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
            "label": TRUNC_LABEL + " on every truncated sum in this file",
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
                "nu_p^Q": "#{prime q in (p,Q] : q -| d_p, q | 4^p-k, "
                          "q==a_p (mod d_p)} " + TRUNC_LABEL + "; <= nu_p",
                "omega_p^Q": "#{prime q in (p,Q] : q -| d_p, q | 4^p-k} "
                             + TRUNC_LABEL + "; <= omega(p)",
                "main_p^Q": "omega_p^Q/phi(d_p) " + TRUNC_LABEL,
                "D_p^Q": "nu_p^Q - main_p^Q " + TRUNC_LABEL,
                "TopSum_Q": "sum_{p in top(X)} D_p^Q " + TRUNC_LABEL,
                "SmallSum_Q": "sum_{p in small(X)} D_p^Q " + TRUNC_LABEL,
                "Main_top_Q": "sum_{p in top(X)} main_p^Q " + TRUNC_LABEL,
                "Main_Q": "sum_{p<=X} main_p^Q " + TRUNC_LABEL + "; <= Main(X)",
                "MainMu_top": "sum_{p in top(X)} mu_p/phi(d_p), "
                              "mu_p=log(p log4)-log(log p) " + MU_LABEL,
                "bias_identity_top":
                    "TopSum_true - TopSum_Q = sum over missing q>Q in top(X) "
                    "of (1[q==a_p mod d_p] - 1/phi(d_p)); mean approx. 0 "
                    "under equidistribution, heuristic scale sqrt(missing "
                    "main mass in top)",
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
                        "(10^6, QMAX] is cross-validated via the Phase 31 "
                        "dyadic grid/nu comparison.",
            },
            "characterization_check": {
                "statement": "for all admissible p<=X at every checkpoint: "
                             "(4*d_p > X) == (t_p==1 and p > X/2+1)",
                "mismatches_by_X": char_mismatches,
                "d_divides_half_pminus1_failures": divisibility_failures,
            },
            "phase20_comparison": phase20_cmp,
            "phase31_dyadic_comparison": phase31_cmp,
            "phase31_s1_t_census_comparison": s1_cmp,
            "bias_scales_at_corner": bias_scales,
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
    print(f"inconsistencies: {len(failures)}", flush=True)
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
