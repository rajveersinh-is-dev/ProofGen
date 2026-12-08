#!/usr/bin/env python3
"""Phase 31 (S2) dyadic-block computation, base 4, truncated. [COMPUTED truncated]

Dyadic blocks by d_p = ord_p(4):
    block_j(X, Q) = sum_{p in P_k, p <= X, 2^j <= d_p < 2^{j+1}} D_p^Q,
    D_p^Q = nu_p^Q - main_p^Q        [COMPUTED truncated]

with P_k, nu_p^Q, omega_p^Q, main_p^Q, Main_Q exactly as in Phase 29
(research/phase29/computational/phase29_htad.py; itself the Phase 17/22
admissible sets and fused DLP marking sieve): only prime factors
q in (p, Q] of 4^p - k with q not dividing d_p are counted.

Per checkpoint X and truncation Q this script reports [COMPUTED truncated]:
Main_Q, per-j block sums B_j, block main masses Main_j and shares
Main_j/Main_Q, max_j |B_j| / Main_Q, sum_j |B_j| / Main_Q, the summed
within-block absolute deviations sum_j sum_{p in block_j} |D_p^Q|, and
adm/nu/omega counts.  Checkpoints X are the Phase 20/22/29 list; Q is
staged over {10^5, 10^6, 10^7} (<= QMAX) crossed with X, plus the staged
diagonal Q_X = min(10X, QMAX).  Defaults: XMAX = 10^6, QMAX = 10^7
(Phase 29 ran the same sieve to 10^7 in 186s, so 10^7 is feasible here;
use --qmax 1000000 for the cheaper staged fallback).

Questions answered from the data:
  (1) Is max_j |B_j| << Main_Q or ~ Main_Q at reachable X?
  (2) Which dyadic blocks j carry the main mass?
  (3) Does sum_j |B_j| / Main_Q stay bounded or diverge over the
      reachable checkpoints (diagonal and fixed-Q readings)?

Cross-validation (nonzero exit on any failure):
  * admissible counts and S(X) at every checkpoint vs
    research/phase20/computational/phase20_reciprocal_attack.json;
  * adm_count, nuSum_Q, Main_Q, Dsum_Q, AbsD_Q at every (X, Q) grid
    point vs research/phase29/computational/phase29_htad.json, plus the
    exact nu-hit p/q lists at QMAX (recorded, not a failure, if absent);
  * every sieve hit (p, q) re-verified by pow(4, p, q) == k (mod q);
  * direct pow(4, p, q) enumeration for admissible p <= 500 over all odd
    primes q <= min(QMAX, 10^6) compared hit-list-exactly with the sieve.

Bias caveats (see PHASE31_DYADIC_BLOCKS.md): all quantities are truncated
at Q.  With M^Q the missing q > Q contribution,
    D_p - D_p^Q = sum_{missing q} (1[q == a_p (mod d_p)] - 1/phi(d_p)),
so per block B_j - B_j^Q is a mean-approx-0 term of heuristic scale
sqrt(missing main mass in block j); Nu is frozen in the Phase 29 window
(nuSum_Q = 2/1/1 for k = 36/18/10 already at Q = 10^5, hits only at
p = 11, 47, 137, 13), so blocks without a nu hit satisfy B_j^Q = -Main_j^Q
exactly and drift by -Delta Main_j^Q as Q grows.  Main_Q at the corner is
only 5.21/1.49/1.89, so one extra nu hit moves any ratio by
1/Main_Q = 0.19/0.67/0.53.  Fixed-Q sums freeze for X >= Q (p > Q give 0).

Verdict rule (fixed here, applied at the corner (XMAX, QMAX)):
  support_k     := max_j|B_j|/Main_Q <= 0.35 and sum_j|B_j|/Main_Q <= 2.0
  contradicted_k := max_j|B_j|/Main_Q >= 0.50   (largest block ~ Main_Q)
  SUPPORTED iff all 3 support_k; CONTRADICTED(truncated) iff >=2
  contradicted_k; else WEAK.  "Bounded sum" is reported separately:
  max over the diagonal checkpoints of sum_j|B_j|/Main_Q <= 2.0.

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
PHASE29_JSON = "phase29_htad.json"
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
            adm_by_k[k].append({"p": p, "d": d4, "a": a,
                                "phi": totient(d4, primes_all)})
    return adm_by_k, failures, notes


# ------------------------------------------- fused DLP marking + AP sweep
def compute_dlp_and_hits(xmax: int, qmax: int, primes_all: list[int],
                         adm_by_k, ks):
    """hits[k][p] = sorted list of odd primes q <= qmax with q | 4^p - k.

    Single ascending-q pass, identical in effect to Phase 29: for each odd
    prime q, D = ord_q(4); ks with k in <4> (mod q) get their smallest
    solution a of 4^a == k (mod q) (direct enumeration for D <= 4096,
    shared baby-step table otherwise), then p == a (mod D) is swept over
    admissible p <= xmax immediately."""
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


# --------------------------------------------------------------------- main
def main() -> int:
    ap = argparse.ArgumentParser(
        description="Phase 31 dyadic blocks by ord_p(4) (base 4, truncated).")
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
    n_blocks = max(1, xmax.bit_length())   # j = 0 .. n_blocks-1, 2^j <= d < 2^(j+1)
    out_path = args.out or (Path(__file__).resolve().parent / "phase31_dyadic.json")
    research_root = Path(__file__).resolve().parents[2]
    phase20_path = research_root / "phase20" / "computational" / PHASE20_JSON
    phase29_path = research_root / "phase29" / "computational" / PHASE29_JSON

    print(f"Phase 31 dyadic blocks: k in {KS}, X_MAX={xmax}, QMAX={qmax}, "
          f"checkpoints={checkpoints}, Q stages={q_stages}, "
          f"thresholds={thresholds}, blocks j=0..{n_blocks - 1}", flush=True)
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

    # ---------------- per-pair dyadic aggregation --------------------------
    # Accumulator layout per (threshold, block): [adm, nu, omega, Main_j, B_j, sum|D_p|, S_j]
    print("dyadic checkpoint aggregates ...", flush=True)
    n_x, n_t = len(checkpoints), len(thresholds)
    per_k: dict[str, dict] = {}
    for k in KS:
        def new_run():
            return [[[0, 0, 0, 0.0, 0.0, 0.0, 0.0] for _ in range(n_blocks)]
                    for _ in range(n_t)]

        run = new_run()
        # snapshots[ci][ti] = deep copy of run[ti] at checkpoint ci
        snapshots: list[list] = [[None] * n_t for _ in range(n_x)]

        def snapshot(ci: int):
            for ti in range(n_t):
                snapshots[ci][ti] = [row[:] for row in run[ti]]

        ci_next = 0
        nu_hit_details = []
        for rec in adm_by_k[k]:
            p, d, a, phi = rec["p"], rec["d"], rec["a"], rec["phi"]
            while ci_next < n_x and checkpoints[ci_next] < p:
                snapshot(ci_next)
                ci_next += 1
            hit_qs = hits[k][p]
            if hit_qs != sorted(hit_qs):
                failures.append(f"hits not sorted k={k} p={p}")
            j = d.bit_length() - 1
            if j < 0 or j >= n_blocks:
                failures.append(f"dyadic index out of range k={k} p={p} d={d}")
                continue
            inv_phi = 1.0 / phi
            # cumulative (nu, omega) at each threshold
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
            nu_qmax, omega_qmax = thr[ti_of_q[qmax]]
            if nu_qmax > 0:
                nu_hit_details.append({
                    "p": p, "d": d, "a": a, "phi_d": phi, "j": j,
                    "nu_qs_le_QMAX": list(nu_qs_cum),
                    "omega_QMAX": omega_qmax,
                    "D_p_QMAX": nu_qmax - omega_qmax * inv_phi,
                    "label": TRUNC_LABEL,
                })
            for ti in range(n_t):
                nu_p, omega_p = thr[ti]
                main_p = omega_p * inv_phi
                dp = nu_p - main_p
                cell = run[ti][j]
                cell[0] += 1
                cell[1] += nu_p
                cell[2] += omega_p
                cell[3] += main_p
                cell[4] += dp
                cell[5] += abs(dp)
                cell[6] += inv_phi
        while ci_next < n_x:
            snapshot(ci_next)
            ci_next += 1

        # build grid rows from snapshots
        grid: list[dict] = []
        for ci, X in enumerate(checkpoints):
            for ti, Q in enumerate(thresholds):
                snap = snapshots[ci][ti]
                blocks = []
                tot_adm = tot_nu = tot_omega = 0
                tot_main = tot_B = tot_absD = tot_S = 0.0
                for j in range(n_blocks):
                    adm_j, nu_j, om_j, main_j, b_j, absd_j, s_j = snap[j]
                    blocks.append({
                        "j": j,
                        "d_lo_inclusive": 1 << j,
                        "d_hi_exclusive": 1 << (j + 1),
                        "adm_j": int(adm_j),
                        "nu_j": int(nu_j),
                        "omega_j": int(om_j),
                        "Main_j": main_j,
                        "B_j": b_j,
                        "sumAbsD_j": absd_j,
                        "S_j": s_j,
                    })
                    tot_adm += adm_j; tot_nu += nu_j; tot_omega += om_j
                    tot_main += main_j; tot_B += b_j
                    tot_absD += absd_j; tot_S += s_j
                for b in blocks:
                    b["Main_share"] = ratio(b["Main_j"], tot_main)
                    b["B_over_MainQ"] = ratio(b["B_j"], tot_main)
                    b["absB_over_MainQ"] = ratio(abs(b["B_j"]), tot_main)
                nz = [b for b in blocks if b["adm_j"] > 0]
                if nz and tot_main > 0:
                    argmax_b = max(nz, key=lambda b: abs(b["B_j"]))
                    argmax_m = max(nz, key=lambda b: b["Main_j"])
                    sum_abs_block = sum(abs(b["B_j"]) for b in blocks)
                    max_abs_b = abs(argmax_b["B_j"])
                else:
                    argmax_b = argmax_m = None
                    sum_abs_block = 0.0
                    max_abs_b = 0.0
                grid.append({
                    "X": X, "Q": Q, "label": TRUNC_LABEL,
                    "is_Q_stage": Q in q_stages,
                    "is_diag_Q": Q == q_diag(X),
                    "adm_count": int(tot_adm), "S": tot_S,
                    "nuSum_Q": int(tot_nu), "omega_sum_Q": int(tot_omega),
                    "Main_Q": tot_main,
                    "Dsum_Q": tot_B,
                    "AbsD_Q": tot_absD,
                    "sum_abs_Bj": sum_abs_block,
                    "n_nonempty_blocks": len(nz),
                    "max_abs_Bj": max_abs_b,
                    "argmax_j": argmax_b["j"] if argmax_b else None,
                    "argmax_d_range": ([argmax_b["d_lo_inclusive"],
                                       argmax_b["d_hi_exclusive"]]
                                      if argmax_b else None),
                    "top_Main_j": argmax_m["j"] if argmax_m else None,
                    "top_Main_share": (argmax_m["Main_j"] / tot_main
                                       if argmax_m and tot_main > 0 else None),
                    "max_absB_over_MainQ": ratio(max_abs_b, tot_main),
                    "sum_absB_over_MainQ": ratio(sum_abs_block, tot_main),
                    "signed_over_MainQ": ratio(tot_B, tot_main),
                    "absD_over_MainQ": ratio(tot_absD, tot_main),
                    "sqrt_Main_Q": math.sqrt(tot_main) if tot_main > 0 else None,
                    "blocks": blocks,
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
            diag_rows.append({kk: r[kk] for kk in (
                "X", "Q", "adm_count", "S", "nuSum_Q", "Main_Q", "Dsum_Q",
                "AbsD_Q", "sum_abs_Bj", "max_abs_Bj", "argmax_j",
                "top_Main_j", "top_Main_share", "max_absB_over_MainQ",
                "sum_absB_over_MainQ", "signed_over_MainQ", "label")})

        # stage increments at XMAX: per-Q-stage deltas, totals and per block
        stage_increments = []
        prev = None
        for Q in q_stages:
            r = grid_row(xmax, Q)
            if prev is not None:
                dm = r["Main_Q"] - prev["Main_Q"]
                per_block_delta = []
                for b_new, b_old in zip(r["blocks"], prev["blocks"]):
                    if b_new["adm_j"] or b_old["adm_j"]:
                        per_block_delta.append({
                            "j": b_new["j"],
                            "delta_Main_j": b_new["Main_j"] - b_old["Main_j"],
                            "delta_B_j": b_new["B_j"] - b_old["B_j"],
                            "delta_nu_j": b_new["nu_j"] - b_old["nu_j"],
                        })
                stage_increments.append({
                    "X": xmax, "Q_from": prev["Q"], "Q_to": Q,
                    "label": TRUNC_LABEL,
                    "delta_Main_Q": dm,
                    "delta_nuSum_Q": r["nuSum_Q"] - prev["nuSum_Q"],
                    "delta_Dsum_Q": r["Dsum_Q"] - prev["Dsum_Q"],
                    "delta_sum_absB": r["sum_abs_Bj"] - prev["sum_abs_Bj"],
                    "per_block_delta": per_block_delta,
                    "note": "blocks with delta_nu_j=0 satisfy delta_B_j = "
                            "-delta_Main_j exactly (nu frozen)",
                })
            prev = r

        top_by_main = sorted([b for b in corner["blocks"] if b["adm_j"] > 0],
                             key=lambda b: -b["Main_j"])[:8]
        top_by_absB = sorted([b for b in corner["blocks"] if b["adm_j"] > 0],
                             key=lambda b: -abs(b["B_j"]))[:8]

        max_ratio = corner["max_absB_over_MainQ"]
        sum_ratio = corner["sum_absB_over_MainQ"]
        support_k = bool(max_ratio is not None and max_ratio <= 0.35
                         and sum_ratio is not None and sum_ratio <= 2.0)
        contradict_k = bool(max_ratio is not None and max_ratio >= 0.50)
        diag_sum_max = max((r["sum_absB_over_MainQ"] for r in diag_rows
                            if r["sum_absB_over_MainQ"] is not None), default=None)
        diag_max_ratio_first = diag_rows[0]["max_absB_over_MainQ"] if diag_rows else None
        per_k[str(k)] = {
            "summary_at_corner": {
                "k": k, "X": xmax, "QMAX": qmax, "label": TRUNC_LABEL,
                "adm_count": corner["adm_count"], "S": corner["S"],
                "nuSum_QMAX": corner["nuSum_Q"],
                "Main_QMAX": corner["Main_Q"],
                "Dsum_QMAX": corner["Dsum_Q"],
                "AbsD_QMAX": corner["AbsD_Q"],
                "signed_over_MainQ_MAX": corner["signed_over_MainQ"],
                "sum_abs_Bj_QMAX": corner["sum_abs_Bj"],
                "sum_absB_over_MainQ": sum_ratio,
                "max_abs_Bj_QMAX": corner["max_abs_Bj"],
                "argmax_j": corner["argmax_j"],
                "argmax_d_range": corner["argmax_d_range"],
                "max_absB_over_MainQ": max_ratio,
                "top_Main_j": corner["top_Main_j"],
                "top_Main_share": corner["top_Main_share"],
                "n_nonempty_blocks": corner["n_nonempty_blocks"],
                "support_k_rule": support_k,
                "contradict_k_rule": contradict_k,
                "diag_sum_absB_over_MainQ_max": diag_sum_max,
                "diag_max_absB_over_MainQ_at_first_checkpoint": diag_max_ratio_first,
                "one_nu_hit_ratio_impact": ratio(1.0, corner["Main_Q"]),
            },
            "grid_X_by_Q_with_blocks": grid,
            "diag_staged_Qmin10X_QMAX": diag_rows,
            "stage_increments_at_XMAX": stage_increments,
            "top_blocks_at_corner_by_Main_j": top_by_main,
            "top_blocks_at_corner_by_absB_j": top_by_absB,
            "nu_hit_details_at_QMAX": nu_hit_details,
            "cross_validation": {},
        }
        print(f"k={k}: aggregates done ({time.time() - t0:.1f}s); "
              f"Main_QMAX@Xmax={corner['Main_Q']:.4f} "
              f"nuSum={corner['nuSum_Q']} Dsum={corner['Dsum_Q']:.4f} "
              f"max|B_j|/Main={max_ratio} sum|B_j|/Main={sum_ratio} "
              f"argmax_j={corner['argmax_j']} topMain_j={corner['top_Main_j']}",
              flush=True)
        del snapshots, run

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
            our_by_x = {}
            for r in per_k[str(k)]["grid_X_by_Q_with_blocks"]:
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

    # ---------------- Phase 29 cross-validation ------------------------------
    phase29_cmp: dict = {"phase29_json_found": phase29_path.exists(),
                         "path": str(phase29_path)}
    phase29_corner_missing: dict = {}
    if phase29_path.exists():
        with open(phase29_path, encoding="utf-8") as fh:
            p29 = json.load(fh)
        mismatches = []
        max_main_diff = max_dn = max_dd = max_da = 0.0
        per_k29: dict[str, dict] = {}
        for k in KS:
            ref_rows = {(r["X"], r["Q"]): r for r in
                        p29["per_k"][str(k)]["grid_X_by_Q"]}
            mism = []
            n_compared = 0
            for r in per_k[str(k)]["grid_X_by_Q_with_blocks"]:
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
                        or dm > 1e-9 or dd > 1e-9 or da > 1e-9):
                    mism.append({"X": r["X"], "Q": r["Q"],
                                 "ours_adm": r["adm_count"],
                                 "p29_adm": ref["adm_count"],
                                 "ours_nu": r["nuSum_Q"], "p29_nu": ref["nuSum_Q"],
                                 "main_abs_diff": dm, "dsum_abs_diff": dd,
                                 "absD_abs_diff": da})
            # nu-hit lists at QMAX
            ref_hits = {h["p"]: h for h in
                        p29["per_k"][str(k)]["nu_hit_details_at_QMAX"]}
            our_hits = {h["p"]: h for h in per_k[str(k)]["nu_hit_details_at_QMAX"]}
            hit_list_mism = []
            if set(ref_hits) != set(our_hits):
                hit_list_mism.append({"p_sets_differ": True,
                                      "ours_ps": sorted(our_hits),
                                      "p29_ps": sorted(ref_hits)})
            else:
                for p, rh in ref_hits.items():
                    if our_hits[p]["nu_qs_le_QMAX"] != rh["nu_qs_le_QMAX"]:
                        hit_list_mism.append({"p": p,
                                              "ours_qs": our_hits[p]["nu_qs_le_QMAX"],
                                              "p29_qs": rh["nu_qs_le_QMAX"]})
            mismatches.extend({"k": k, **mm} for mm in mism)
            mismatches.extend({"k": k, "nu_hit_list": mm} for mm in hit_list_mism)
            per_k29[str(k)] = {"grid_points_compared": n_compared,
                               "grid_mismatch_count": len(mism),
                               "nu_hit_list_mismatch_count": len(hit_list_mism),
                               "nu_hit_ps_ours": sorted(our_hits),
                               "nu_hit_ps_phase29": sorted(ref_hits)}
            per_k[str(k)]["cross_validation"]["phase29"] = {
                "grid_mismatch_count": len(mism),
                "nu_hit_list_mismatch_count": len(hit_list_mism),
                "mismatches_sample": (mism + hit_list_mism)[:5],
            }
            # corner missing-mass lower bound from Phase 29 (bias scale proxy)
            c29 = p29["per_k"][str(k)]["summary_at_corner"]
            phase29_corner_missing[str(k)] = {
                "X": c29["X"], "QMAX": c29["QMAX"],
                "Main_QMAX_phase29": c29["Main_QMAX"],
                "MainLb_QMAX_phase29": c29["MainLb_QMAX"],
                "missing_lb_mass_QMAX": c29["missing_lb_mass_QMAX"],
                "sqrt_missing_lb_mass": math.sqrt(c29["missing_lb_mass_QMAX"])
                if c29["missing_lb_mass_QMAX"] > 0 else 0.0,
                "label_note": "Phase 29 values at (10^6, 10^7); missing_lb is a "
                              "certified lower bound for Main_true - Main_Q, "
                              "hence sqrt(missing_lb) a lower-bound proxy for "
                              "the heuristic missing-term scale " + TRUNC_LABEL,
            }
        if mismatches:
            failures.append(f"Phase29 grid/nu-hit mismatches: {len(mismatches)}")
        phase29_cmp.update({
            "compared_grid_points_per_k": {str(k): per_k29[str(k)]["grid_points_compared"]
                                           for k in KS},
            "mismatch_count": len(mismatches),
            "mismatches_sample": mismatches[:10],
            "max_Main_abs_diff": max_main_diff,
            "max_nu_abs_diff": max_dn,
            "max_Dsum_abs_diff": max_dd,
            "max_AbsD_abs_diff": max_da,
            "per_k": per_k29,
            "note": "Exact adm/nuSum_Q and Main_Q/Dsum_Q/AbsD_Q within 1e-9 "
                    "at every (X,Q) also present in Phase 29; nu-hit p/q lists "
                    "at QMAX compared exactly.",
        })
        del p29
    print(f"Phase29 comparison done ({time.time() - t0:.1f}s)", flush=True)

    # ---------------- verdict (predeclared rule) -----------------------------
    flags = {str(k): {
        "support_k": per_k[str(k)]["summary_at_corner"]["support_k_rule"],
        "contradict_k": per_k[str(k)]["summary_at_corner"]["contradict_k_rule"],
        "max_absB_over_MainQ_corner":
            per_k[str(k)]["summary_at_corner"]["max_absB_over_MainQ"],
        "sum_absB_over_MainQ_corner":
            per_k[str(k)]["summary_at_corner"]["sum_absB_over_MainQ"],
        "diag_sum_absB_over_MainQ_max":
            per_k[str(k)]["summary_at_corner"]["diag_sum_absB_over_MainQ_max"],
    } for k in KS}
    n_support = sum(1 for v in flags.values() if v["support_k"])
    n_contra = sum(1 for v in flags.values() if v["contradict_k"])
    if n_support == len(KS):
        verdict_label = "SUPPORTED"
    elif n_contra >= 2:
        verdict_label = "CONTRADICTED(truncated)"
    else:
        verdict_label = "WEAK"
    if n_contra >= 2:
        q1_answer = "max_j|B_j| is comparable to Main_Q (approx Main, not << Main) " \
                    "for at least two k at the corner " + TRUNC_LABEL
    elif n_support == len(KS):
        q1_answer = "max_j|B_j| << Main_Q (<= 0.35 Main_Q) for all k at the corner " \
                    + TRUNC_LABEL
    else:
        q1_answer = "intermediate/mixed: max_j|B_j|/Main_Q is neither <=0.35 for " \
                    "all k nor >=0.50 for at least two k at the corner " + TRUNC_LABEL
    bounded_all = all(v["diag_sum_absB_over_MainQ_max"] is not None
                      and v["diag_sum_absB_over_MainQ_max"] <= 2.0
                      for v in flags.values())
    q3_answer = ("sum_j|B_j|/Main_Q stays <= 2.0 at every diagonal checkpoint "
                 "for all k (bounded in the reachable window) "
                 if bounded_all else
                 "sum_j|B_j|/Main_Q exceeds 2.0 somewhere on the diagonal "
                 "(see per_k grid) ") + TRUNC_LABEL

    verdict = {
        "label": verdict_label,
        "allowed_labels": ["SUPPORTED", "WEAK", "CONTRADICTED(truncated)"],
        "label_trunc_marker": TRUNC_LABEL,
        "at_corner": {"X": xmax, "QMAX": qmax},
        "ks_support": n_support, "ks_contradict": n_contra, "of_ks": len(KS),
        "per_k_flags": flags,
        "rule": ("support_k := max_j|B_j|/Main_Q <= 0.35 and "
                 "sum_j|B_j|/Main_Q <= 2.0 at (XMAX,QMAX); contradict_k := "
                 "max_j|B_j|/Main_Q >= 0.50; SUPPORTED iff all 3 support_k, "
                 "CONTRADICTED(truncated) iff >=2 contradict_k, else WEAK."),
        "answers": {
            "Q1_max_block_vs_Main": q1_answer,
            "Q2_mass_blocks": {
                str(k): {
                    "top_Main_j": per_k[str(k)]["summary_at_corner"]["top_Main_j"],
                    "top_Main_share": per_k[str(k)]["summary_at_corner"]["top_Main_share"],
                    "argmax_absB_j": per_k[str(k)]["summary_at_corner"]["argmax_j"],
                    "top8_j_by_Main_j": [b["j"] for b in
                                         per_k[str(k)]["top_blocks_at_corner_by_Main_j"]],
                    "top8_j_by_absB_j": [b["j"] for b in
                                         per_k[str(k)]["top_blocks_at_corner_by_absB_j"]],
                } for k in KS},
            "Q3_sum_absB_bounded_on_diagonal": bounded_all,
            "Q3_note": q3_answer,
        },
        "caveat": ("Truncated quantities only [COMPUTED truncated]. "
                   "B_j^true = B_j^Q + missing_j, where missing_j sums "
                   "(1[q==a_p mod d_p] - 1/phi(d_p)) over missing prime "
                   "factors q > Q in block j; under equidistribution its "
                   "mean is approx. 0 with heuristic scale sqrt(missing "
                   "main mass in block j), total scale at least "
                   "sqrt(missing_lb_mass) from Phase 29 (see "
                   "bias_scales_phase29).  nuSum_Q is frozen at 2/1/1 "
                   "(k=36/18/10) throughout Q >= 10^5 in this window, so "
                   "most blocks satisfy B_j^Q = -Main_j^Q exactly and "
                   "|B_j^Q|/Main_Q partly just restates the block mass "
                   "share; the missing tail is precisely where the "
                   "cancelling nu hits would have to appear.  Main_Q at "
                   "the corner is O(1) (5.21/1.49/1.89), so ratios have "
                   "low statistical power: one nu hit shifts a ratio by "
                   "1/Main_Q.  Fixed-Q readings freeze for X >= Q.  The "
                   "verdict is therefore a statement about the truncated "
                   "dyadic sums in the reachable window, not about the "
                   "true UniDyadicHyp."),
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
            "n_dyadic_blocks": n_blocks,
            "crosscheck_p_max": args.crosscheck_p_max,
            "direct_q_max": q_direct_max,
            "direct_enumeration_D_limit": DIRECT_D_LIMIT,
            "label": TRUNC_LABEL + " on every truncated sum in this file",
            "definitions": {
                "P_k": "odd primes p not dividing k with ord_p(k) = ord_p(4)",
                "d_p": "ord_p(4)",
                "j_of_p": "unique j >= 0 with 2^j <= d_p < 2^(j+1) "
                          "(j = floor(log2 d_p); d_p=1 gives j=0)",
                "a_p": "unique a in [0,d_p) with 4^a = k (mod p)",
                "nu_p^Q": "#{prime q in (p,Q] : q -| d_p, q | 4^p-k, "
                          "q==a_p (mod d_p)} " + TRUNC_LABEL + "; <= nu_p",
                "omega_p^Q": "#{prime q in (p,Q] : q -| d_p, q | 4^p-k} "
                             + TRUNC_LABEL + "; <= omega(p)",
                "main_p^Q": "omega_p^Q/phi(d_p) " + TRUNC_LABEL,
                "D_p^Q": "nu_p^Q - main_p^Q " + TRUNC_LABEL,
                "B_j": "sum_{p in P_k, p<=X, 2^j<=d_p<2^(j+1)} D_p^Q "
                       + TRUNC_LABEL,
                "Main_j": "sum over block j of main_p^Q " + TRUNC_LABEL,
                "Main_Q": "sum_j Main_j = sum_{p<=X} main_p^Q " + TRUNC_LABEL
                          + "; <= Main(X)",
                "max_absB_over_MainQ": "max_j |B_j| / Main_Q " + TRUNC_LABEL,
                "sum_absB_over_MainQ": "sum_j |B_j| / Main_Q " + TRUNC_LABEL,
                "sumAbsD_total": "sum_j sumAbsD_j = sum_{p<=X} |D_p^Q| "
                                 + TRUNC_LABEL + " (within-block absolute sum; "
                                 ">= sum_j |B_j|)",
                "bias_identity_per_block":
                    "B_j^true - B_j^Q = sum over missing q>Q in block j of "
                    "(1[q==a_p mod d_p] - 1/phi(d_p)); mean approx. 0 under "
                    "equidistribution, heuristic scale sqrt(missing main "
                    "mass in block j)",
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
                        "(10^6, QMAX] is cross-validated via the Phase 29 "
                        "grid/nu comparison below.",
            },
            "phase20_comparison": phase20_cmp,
            "phase29_comparison": phase29_cmp,
            "bias_scales_phase29_at_corner": phase29_corner_missing,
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
