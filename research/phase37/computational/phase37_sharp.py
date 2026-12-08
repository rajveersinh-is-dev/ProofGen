#!/usr/bin/env python3
"""Phase 37 (S1) sharp-composite census, base 4. [COMPUTED truncated]

Exact supply criterion (Phase 36 S2): for even k, admissible prime p
(ord_p(4) = ord_p(k), p -| k), writing d_p = ord_p(4) and a_p for the
unique a in [0, d_p) with 4^a == k (mod p), if odd squarefree M > 1,
coprime to p, satisfies M | 4^p - k and M == a_p (mod d_p), and the
ord-Korselt ("sharp") condition

    ord_r(k) | M - 1   for every prime r | M,

holds, where ord_r(k) is the multiplicative order of k modulo r, then
2*p*M in A(k).  This sharp condition is weaker than the Phase 36
Carmichael/Korselt condition r - 1 | M - 1 (it follows from it, because
ord_r(k) | r - 1), so sharp hits are a superset of Carmichael hits.
For prime M = q the sharp condition is automatic (ord_q(k) | q - 1 by
Fermat), so prime sharp hits are exactly the Phase 29 prime hits
nu_p.  For |S| >= 2 the sharp condition is equivalent, for each
r in S, to ord_r(k) | (prod_{s in S, s != r} s) - 1, because
r == 1 (mod ord_r(k)); in particular size-2 subsets are NOT ruled out
(for S = {r, s} the conditions are ord_r(k) | s - 1 and
ord_s(k) | r - 1), unlike the Carmichael case of Phase 36.

This script reuses the Phase 36 marking machinery verbatim by import
(research/phase36/computational/phase36_comp.py: sieve, admissibility,
fused discrete-log + arithmetic-progression sweep).  For each odd
prime q <= QMAX, D = ord_q(4) and the solution a of 4^a == k (mod q)
in <4> give q | 4^p - k iff p == a (mod D), swept over admissible
p <= XMAX.  From the hit lists it forms, per admissible p,

    B_Q(p) = {prime q : p < q <= Q, q | 4^p - k, q -| d_p}
             [COMPUTED truncated]

(the condition q -| d_p is vacuous: d_p | p - 1, so d_p <= p - 1 < q)
and enumerates squarefree products M of every subset S of B_Q(p) with
|S| = 2..5, plus the |S| = 1 prime baseline, checking

    (i)   ord_r(k) | M - 1 for all r in S (ord-Korselt/sharp),
    (ii)  M == a_p (mod d_p),
    (iii) M coprime to p and odd (automatic: every q in B_Q(p)
          satisfies q > p > 2).

It counts, per admissible p,

    nu^{sharp,comp}_p(Q) = #{|S| >= 2 subsets satisfying (i),(ii)}
                            [COMPUTED truncated],
    nu^{sharp,tot}_p(Q)  = nu_p^Q (prime baseline) + nu^{sharp,comp}_p(Q),

and sums over admissible p <= X at checkpoints X crossed with
Q stages {10^5, 10^6, 10^7} (capped by QMAX).  It also tracks, for
comparison, the number of Carmichael subsets (r - 1 | M - 1) among the
same enumerated subsets (sharp counts must dominate them), the scales
sum_p (2^{omega_p^Q} - 1 - omega_p^Q)/phi(d_p) (the heuristic scale
requested for comparison) and sum_p #{sharp subsets}/phi(d_p) and
sum_p #{sharp subsets}/d_p, the number of p with
nu^{sharp,comp}_p > 0, and the number of such p with nu_p^Q = 0
("new p" at the same truncation Q).  Every counted sharp composite M
at QMAX is re-verified directly: pow(4, p, q) == k % q per prime
factor, ord_q(k) recomputed and its minimality checked, sharp and
congruence conditions by divisibility, and
pow(2, 2*p*M, 2*p*M) == k % (2*p*M).  Prime baseline hits at QMAX are
verified the same way.

Truncation: [COMPUTED truncated].  Missing prime divisors q > Q (and
subsets of size > 5, should any omega_p^Q > 5 occur) can only add
further qualifying M, so every nu^{sharp,Q} counted here satisfies
nu^{sharp,Q} <= nu^{sharp}(true): these are lower bounds.  Likewise
omega_p^Q <= omega_p and nu_p^Q <= nu_p.  "New p" is at the same
truncation Q: nu_p^Q = 0 does not exclude a prime hit with q > Q, so
the true-new-p count is <= the truncated-new-p count, while each
truncated sharp hit itself is a genuine M with 2*p*M in A(k)
(verified directly).

Cross-validation (nonzero exit on any failure):
  * admissible counts and S(X) = sum 1/phi(d_p) at every Phase 20
    checkpoint X <= XMAX vs research/phase20/computational/
    phase20_reciprocal_attack.json, for k in {36, 18, 10} (Phase 20
    has no a=4, k=6 track; k=6 is validated by the small-p brute
    check);
  * independent brute-force admissibility (orders by direct cycle
    iteration) for all p <= 2000, all four k;
  * B_Q aggregates vs Phase 36 JSON (research/phase36/computational/
    phase36_comp.json): adm counts, S, omega_sum_Q, Main_Q, nu_prime
    sums, omega histogram at QMAX, stored prime hits at QMAX,
    Carmichael subset counts, Phase-36-rule enumerated subset counts,
    and the 2^omega/phi and (2^omega-1-omega)/phi scales, at every
    (X, Q) grid cell.  (Phase 36 JSON does not store per-p B_Q lists,
    so B_Q is validated through these exact aggregates plus the
    direct powmod checks below);
  * direct pow(4, p, q) enumeration for admissible p <= 500 over all
    odd primes q <= CROSSCHECK_Q (default 10^6) vs the marking sieve;
  * every marking hit q <= QMAX (all p) re-checked by pow(4, p, q);
  * sharp counts dominate Carmichael counts cellwise (logical
    necessity), and sharp prime baseline = prime mod hits (Fermat).

Standard library only.  Defaults reproduce the delivered JSON:
k in {36, 18, 10, 6}, XMAX = 10^6, QMAX = 10^7.
"""
from __future__ import annotations

import argparse
import bisect
import itertools
import json
import math
import sys
import time
from pathlib import Path

# --- reuse Phase 36 computational machinery (verbatim import) -------------
_HERE = Path(__file__).resolve().parent
_RESEARCH = _HERE.parents[1]  # .../research  (computational -> phase37 -> research)
_PHASE36_COMP_DIR = _RESEARCH / "phase36" / "computational"
sys.path.insert(0, str(_PHASE36_COMP_DIR))
from phase36_comp import (  # noqa: E402
    brute_adm_small,
    compute_admissible,
    compute_dlp_and_hits,
    crosscheck_direct,
    factor_small,
    hit_soundness_all,
    order_mod_prime,
    sieve_primes,
)

KS: list[int] = [36, 18, 10, 6]
DEFAULT_XMAX = 1_000_000
DEFAULT_QMAX = 10 ** 7
DEFAULT_CROSSCHECK_P_MAX = 500
DEFAULT_CROSSCHECK_Q = 1_000_000
BRUTE_ADM_P_MAX = 2000
CHECKPOINTS: list[int] = [1000, 10000, 50000, 100000, 200000, 500000, 1000000]
Q_STAGES: list[int] = [100000, 1000000, 10000000]
SHARP_LIMIT = 5                # subsets of size 2..5 (plus size-1 baseline)
PHASE20_JSON = "phase20_reciprocal_attack.json"
PHASE36_JSON = "phase36_comp.json"
TRUNC_LABEL = "[COMPUTED truncated]"
MAX_STORED_SHARP_HITS = 2000
MAX_STORED_PRIME_HITS = 1000
MAX_STORED_SHARP_ONLY = 200


# --------------------------------------------------------------- ord_r(k)
def ord_of_k(k: int, r: int, primes_all: list[int],
             cache: dict[int, dict[int, int]]) -> int:
    """ord_r(k), cached per k.  Requires gcd(k, r) = 1 (true for r in B_Q)."""
    per_k = cache.setdefault(k, {})
    o = per_k.get(r)
    if o is None:
        o = order_mod_prime(k % r, r, factor_small(r - 1, primes_all))
        per_k[r] = o
    return o


def order_is_minimal(k: int, r: int, o: int, primes_all: list[int]) -> bool:
    """Independent check that o is the order of k modulo prime r:
    k^o == 1, o | r-1, and k^(o/l) != 1 for every prime l | o."""
    if o < 1 or (r - 1) % o != 0:
        return False
    if pow(k % r, o, r) != 1 % r:
        return False
    for ell in factor_small(o, primes_all):
        if pow(k % r, o // ell, r) == 1 % r:
            return False
    return True


def ratio(num, den):
    return (num / den) if den else None


# --------------------------------------------------------------------- main
def main() -> int:
    ap = argparse.ArgumentParser(
        description="Phase 37 sharp-composite census (base 4, truncated).")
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
    out_path = args.out or (_HERE / "phase37_sharp.json")
    phase20_path = _RESEARCH / "phase20" / "computational" / PHASE20_JSON
    phase36_path = _RESEARCH / "phase36" / "computational" / PHASE36_JSON

    print(f"Phase 37 sharp-composite census: k in {KS}, X_MAX={xmax}, "
          f"QMAX={qmax}, checkpoints={checkpoints}, Q stages={q_stages}, "
          f"crosscheck p<={args.crosscheck_p_max} q<={crosscheck_q}", flush=True)
    primes_all = sieve_primes(max(xmax, qmax))
    print(f"primes up to {max(xmax, qmax)}: {len(primes_all)} "
          f"({time.time() - t0:.1f}s)", flush=True)

    adm_by_k, adm_failures, adm_notes = compute_admissible(xmax, primes_all, KS)
    failures: list[str] = list(adm_notes)
    ord_cache: dict[int, dict[int, int]] = {}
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

    # ---------------- per-p sharp enumeration ------------------------------
    print("sharp subset enumeration per admissible p ...", flush=True)
    n_x, n_t = len(checkpoints), len(q_stages)
    per_k: dict[str, dict] = {}
    overall_max_omega = 0
    overall_max_enumerated_per_p = 0

    for k in KS:
        def new_cell() -> dict:
            return {"adm": 0, "S": 0.0, "omega_sum": 0, "Main_Q": 0.0,
                    "nu_prime": 0, "nu_comp": 0, "nu_tot": 0,
                    "enum_ge2": 0, "enum_ge2_p36": 0, "sharp_ge2": 0,
                    "mod_ge2": 0, "carm_ge2": 0,
                    "comp2": 0, "comp3": 0, "comp4": 0, "comp5": 0,
                    "sharp2": 0, "sharp3": 0, "sharp4": 0, "sharp5": 0,
                    "carm2": 0, "carm3": 0, "carm4": 0, "carm5": 0,
                    "n_p_prime_pos": 0, "n_p_comp_pos": 0,
                    "n_p_sharp_tot_pos": 0,
                    "n_p_new": 0, "n_p_both": 0,
                    "n_p_omega_ge2": 0, "n_p_omega_ge3": 0,
                    "n_p_omega_ge4": 0, "n_p_omega_ge5": 0,
                    "n_p_size_truncated": 0,
                    "scale_2omega_phi": 0.0, "scale_ge2_phi": 0.0,
                    "scale_ge2_over_d": 0.0, "scale_sharp_phi": 0.0,
                    "scale_sharp_over_d": 0.0, "scale_carm_phi": 0.0}
        cells = [[new_cell() for _ in range(n_t)] for _ in range(n_x)]
        sharp_hits_all: list[dict] = []      # composite sharp+mod at QMAX
        prime_hits_all: list[dict] = []      # prime baseline at QMAX
        sharp_only: list[dict] = []          # sharp but not mod, at QMAX (sample)
        omega_hist_qmax: dict[int, int] = {}
        max_omega_k = 0

        for rec in adm_by_k[k]:
            p, d, a, phi = rec["p"], rec["d"], rec["a"], rec["phi"]
            hit_qs = hits[k][p]
            if hit_qs != sorted(hit_qs):
                failures.append(f"hits not sorted k={k} p={p}")
            b_all = [q for q in hit_qs if q > p and d % q != 0]
            omega_all = len(b_all)
            max_omega_k = max(max_omega_k, omega_all)
            overall_max_omega = max(overall_max_omega, omega_all)
            omega_hist_qmax[omega_all] = omega_hist_qmax.get(omega_all, 0) + 1
            a_mod = a % d if d > 0 else 0

            per_stage = []
            for ti, Q in enumerate(q_stages):
                B = b_all if Q == qmax else [q for q in b_all if q <= Q]
                omega = len(B)
                ords = {r: ord_of_k(k, r, primes_all, ord_cache) for r in B}
                # prime baseline: mod condition + sharp (automatic by Fermat,
                # checked explicitly)
                prime_qs = [q for q in B
                            if ((q % d == a_mod) if d > 1 else True)
                            and (q - 1) % ords[q] == 0]
                nu_prime = len(prime_qs)
                limit36 = 5 if omega <= 10 else 4   # Phase 36 enumeration rule
                enum_ge2 = enum36 = sharp_ge2 = mod_ge2 = carm_ge2 = 0
                comp_by = {2: 0, 3: 0, 4: 0, 5: 0}
                sharp_by = {2: 0, 3: 0, 4: 0, 5: 0}
                carm_by = {2: 0, 3: 0, 4: 0, 5: 0}
                nu_comp_p = 0
                local_sharp_hits = []
                local_sharp_only = []
                for s in range(2, min(SHARP_LIMIT, omega) + 1):
                    for combo in itertools.combinations(B, s):
                        enum_ge2 += 1
                        if s <= limit36:
                            enum36 += 1
                        M = math.prod(combo)
                        is_sharp = all((M - 1) % ords[r] == 0 for r in combo)
                        is_mod = (M % d == a_mod) if d > 1 else True
                        is_carm = all((M - 1) % (r - 1) == 0 for r in combo)
                        if is_mod:
                            mod_ge2 += 1
                        if is_sharp:
                            sharp_by[s] += 1
                            sharp_ge2 += 1
                            if is_mod:
                                comp_by[s] += 1
                                nu_comp_p += 1
                                if ti == ti_max:
                                    local_sharp_hits.append({
                                        "k": k, "p": p, "d": d, "a": a,
                                        "phi_d": phi, "subset": list(combo),
                                        "M": M, "n_2pM": 2 * p * M, "size": s,
                                        "ord_r_k": {str(r): ords[r] for r in combo},
                                        "M_mod_d": (M % d if d > 1 else 0),
                                        "omega_p_QMAX": omega_all,
                                        "nu_prime_p_QMAX": nu_prime,
                                        "is_new_p_vs_prime_QMAX": nu_prime == 0,
                                        "label": TRUNC_LABEL})
                            elif ti == ti_max and len(sharp_only) + len(local_sharp_only) < MAX_STORED_SHARP_ONLY:
                                local_sharp_only.append({
                                    "k": k, "p": p, "d": d, "a": a,
                                    "phi_d": phi, "subset": list(combo),
                                    "M": M, "n_2pM": 2 * p * M, "size": s,
                                    "ord_r_k": {str(r): ords[r] for r in combo},
                                    "M_mod_d": (M % d if d > 1 else 0),
                                    "omega_p_QMAX": omega_all,
                                    "nu_prime_p_QMAX": nu_prime,
                                    "label": TRUNC_LABEL})
                        if is_carm:
                            carm_by[s] += 1
                            carm_ge2 += 1
                if enum_ge2 > overall_max_enumerated_per_p:
                    overall_max_enumerated_per_p = enum_ge2
                stage = {
                    "omega": omega, "nu_prime": nu_prime,
                    "prime_qs": prime_qs,
                    "nu_comp": nu_comp_p, "comp_by": comp_by,
                    "sharp_by": sharp_by, "carm_by": carm_by,
                    "sharp_ge2": sharp_ge2, "carm_ge2": carm_ge2,
                    "mod_ge2": mod_ge2, "enum_ge2": enum_ge2,
                    "enum36": enum36, "limit": SHARP_LIMIT,
                    "size_truncated": 1 if omega > SHARP_LIMIT else 0,
                    "local_sharp_hits": local_sharp_hits,
                    "local_sharp_only": local_sharp_only,
                }
                per_stage.append(stage)
                if ti == ti_max:
                    sharp_hits_all.extend(local_sharp_hits)
                    sharp_only.extend(local_sharp_only)
                    for q in prime_qs:
                        prime_hits_all.append({
                            "k": k, "p": p, "d": d, "a": a, "q": q,
                            "subset": [q], "M": q, "n_2pM": 2 * p * q,
                            "size": 1, "ord_r_k": {str(q): ords[q]},
                            "M_mod_d": (q % d if d > 1 else 0),
                            "omega_p_QMAX": omega_all,
                            "label": TRUNC_LABEL})

            inv_phi = 1.0 / phi
            inv_d = 1.0 / d if d > 0 else 0.0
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
                    cell["enum_ge2_p36"] += st["enum36"]
                    cell["sharp_ge2"] += st["sharp_ge2"]
                    cell["mod_ge2"] += st["mod_ge2"]
                    cell["carm_ge2"] += st["carm_ge2"]
                    for s in (2, 3, 4, 5):
                        cell[f"comp{s}"] += st["comp_by"][s]
                        cell[f"sharp{s}"] += st["sharp_by"][s]
                        cell[f"carm{s}"] += st["carm_by"][s]
                    if st["nu_prime"] > 0:
                        cell["n_p_prime_pos"] += 1
                    if st["nu_comp"] > 0:
                        cell["n_p_comp_pos"] += 1
                        if st["nu_prime"] == 0:
                            cell["n_p_new"] += 1
                        else:
                            cell["n_p_both"] += 1
                    if st["nu_prime"] > 0 or st["nu_comp"] > 0:
                        cell["n_p_sharp_tot_pos"] += 1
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
                    cell["scale_ge2_over_d"] += nsub_ge2 * inv_d
                    cell["scale_sharp_phi"] += st["sharp_ge2"] * inv_phi
                    cell["scale_sharp_over_d"] += st["sharp_ge2"] * inv_d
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
                    "nu_sharp_comp_sum_Q": c["nu_comp"],
                    "nu_sharp_comp_by_size": {"2": c["comp2"], "3": c["comp3"],
                                              "4": c["comp4"], "5": c["comp5"]},
                    "nu_sharp_incl_prime_sum_Q": c["nu_tot"],
                    "sharp_subsets_ge2_Q": c["sharp_ge2"],
                    "sharp_by_size": {"2": c["sharp2"], "3": c["sharp3"],
                                      "4": c["sharp4"], "5": c["sharp5"]},
                    "carmichael_subsets_ge2_Q": c["carm_ge2"],
                    "carmichael_by_size": {"2": c["carm2"], "3": c["carm3"],
                                           "4": c["carm4"], "5": c["carm5"]},
                    "mod_subsets_ge2_Q": c["mod_ge2"],
                    "enumerated_subsets_ge2_Q": c["enum_ge2"],
                    "enumerated_subsets_ge2_phase36limit_Q": c["enum_ge2_p36"],
                    "n_p_prime_pos_Q": c["n_p_prime_pos"],
                    "n_p_sharp_comp_pos_Q": c["n_p_comp_pos"],
                    "n_p_sharp_tot_pos_Q": c["n_p_sharp_tot_pos"],
                    "n_p_new_prime_zero_Q": c["n_p_new"],
                    "n_p_both_prime_and_sharpcomp_Q": c["n_p_both"],
                    "n_p_omega_ge2_Q": c["n_p_omega_ge2"],
                    "n_p_omega_ge3_Q": c["n_p_omega_ge3"],
                    "n_p_omega_ge4_Q": c["n_p_omega_ge4"],
                    "n_p_omega_ge5_Q": c["n_p_omega_ge5"],
                    "n_p_size_truncated_Q": c["n_p_size_truncated"],
                    "scale_2omega_over_phi_Q": c["scale_2omega_phi"],
                    "scale_ge2subsets_over_phi_Q": c["scale_ge2_phi"],
                    "scale_ge2subsets_over_d_Q": c["scale_ge2_over_d"],
                    "scale_sharp_over_phi_Q": c["scale_sharp_phi"],
                    "scale_sharp_over_d_Q": c["scale_sharp_over_d"],
                    "scale_carmichael_over_phi_Q": c["scale_carm_phi"],
                    "sharpcomp_over_scale_ge2_phi_Q": ratio(
                        c["nu_comp"], c["scale_ge2_phi"]),
                    "sharpcomp_over_scale_sharp_phi_Q": ratio(
                        c["nu_comp"], c["scale_sharp_phi"]),
                    "sharpcomp_over_scale_sharp_over_d_Q": ratio(
                        c["nu_comp"], c["scale_sharp_over_d"]),
                    "sharpcomp_over_Main_Q": ratio(c["nu_comp"], c["Main_Q"]),
                    "loglog_X": llx,
                    "sharpcomp_over_loglog_X": ratio(c["nu_comp"], llx or 0),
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
                    "nu_prime_sum_Q", "nu_sharp_comp_sum_Q",
                    "nu_sharp_incl_prime_sum_Q", "sharp_subsets_ge2_Q",
                    "carmichael_subsets_ge2_Q",
                    "n_p_sharp_comp_pos_Q", "n_p_new_prime_zero_Q",
                    "scale_ge2subsets_over_phi_Q",
                    "scale_sharp_over_phi_Q", "scale_sharp_over_d_Q",
                    "label")})

        stage_increments = []
        prev = None
        for Q in q_stages:
            r = grid_row(xmax, Q)
            if prev is not None:
                stage_increments.append({
                    "X": xmax, "Q_from": prev["Q"], "Q_to": Q,
                    "label": TRUNC_LABEL,
                    "delta_nu_sharp_comp": r["nu_sharp_comp_sum_Q"] - prev["nu_sharp_comp_sum_Q"],
                    "delta_nu_prime": r["nu_prime_sum_Q"] - prev["nu_prime_sum_Q"],
                    "delta_omega_sum": r["omega_sum_Q"] - prev["omega_sum_Q"],
                    "delta_sharp_ge2": r["sharp_subsets_ge2_Q"] - prev["sharp_subsets_ge2_Q"],
                    "delta_carmichael_ge2": (r["carmichael_subsets_ge2_Q"]
                                             - prev["carmichael_subsets_ge2_Q"]),
                    "delta_n_p_new": (r["n_p_new_prime_zero_Q"]
                                      - prev["n_p_new_prime_zero_Q"]),
                })
            prev = r

        # ---- logical necessity: sharp counts dominate Carmichael counts ---
        for r in grid:
            if r["sharp_subsets_ge2_Q"] < r["carmichael_subsets_ge2_Q"]:
                failures.append(
                    f"sharp<carmichael at k={k} X={r['X']} Q={r['Q']}: "
                    f"{r['sharp_subsets_ge2_Q']} < {r['carmichael_subsets_ge2_Q']}")

        # ---- verify EVERY counted sharp composite hit at QMAX -------------
        verif_checked = 0
        verif_failures = []
        order_minimality_cache: set[tuple[int, int]] = set()
        for hit in sharp_hits_all:
            p, M, subset = hit["p"], hit["M"], hit["subset"]
            d, a = hit["d"], hit["a"]
            ords_now = {r: ord_of_k(k, r, primes_all, ord_cache) for r in subset}
            for r in subset:
                if (r, ords_now[r]) not in order_minimality_cache:
                    ok_min = order_is_minimal(k, r, ords_now[r], primes_all)
                    hit.setdefault("verified_ord_minimality", {})[str(r)] = ok_min
                    order_minimality_cache.add((r, ords_now[r]))
                else:
                    hit.setdefault("verified_ord_minimality", {})[str(r)] = True
            ok_stored_ords = all(hit["ord_r_k"][str(r)] == ords_now[r] for r in subset)
            ok_factors = all(pow(4, p, q) == k % q for q in subset)
            ok_sharp = all((M - 1) % ords_now[r] == 0 for r in subset)
            ok_carm = all((M - 1) % (r - 1) == 0 for r in subset)
            ok_mod = (M % d == a % d) if d > 1 else True
            ok_sqf = len(set(subset)) == len(subset)
            ok_coprime = math.gcd(p, M) == 1
            ok_odd = M % 2 == 1
            n_elem = 2 * p * M
            ok_pow2 = pow(2, n_elem, n_elem) == k % n_elem
            verif_checked += 1
            hit["verified_prime_factors_pow4"] = ok_factors
            hit["verified_sharp_ordKorselt"] = ok_sharp
            hit["verified_carmichael"] = ok_carm
            hit["verified_M_mod_d_eq_a"] = ok_mod
            hit["verified_squarefree_distinct"] = ok_sqf
            hit["verified_coprime_p"] = ok_coprime
            hit["verified_odd_M"] = ok_odd
            hit["verified_stored_ords_match"] = ok_stored_ords
            hit["verified_pow2_2pM_mod_2pM_eq_k"] = ok_pow2
            hit["verified_all"] = bool(
                ok_factors and ok_sharp and ok_mod and ok_sqf and ok_coprime
                and ok_odd and ok_stored_ords and ok_pow2
                and all(hit["verified_ord_minimality"].values()))
            if not hit["verified_all"]:
                verif_failures.append({"p": p, "M": M, "subset": subset})
        if verif_failures:
            failures.append(f"sharp hit verification failures k={k}: "
                            f"{len(verif_failures)}")

        # ---- verify every prime baseline hit at QMAX ----------------------
        prime_verif_checked = 0
        prime_verif_failures = []
        for hit in prime_hits_all:
            p, q, M = hit["p"], hit["q"], hit["M"]
            d, a = hit["d"], hit["a"]
            o = ord_of_k(k, q, primes_all, ord_cache)
            ok_min = order_is_minimal(k, q, o, primes_all)
            ok_factors = pow(4, p, q) == k % q
            ok_sharp = (M - 1) % o == 0
            ok_mod = (M % d == a % d) if d > 1 else True
            n_elem = 2 * p * M
            ok_pow2 = pow(2, n_elem, n_elem) == k % n_elem
            prime_verif_checked += 1
            hit["verified_ord_minimality"] = {str(q): ok_min}
            hit["verified_prime_factor_pow4"] = ok_factors
            hit["verified_sharp_ordKorselt"] = ok_sharp
            hit["verified_M_mod_d_eq_a"] = ok_mod
            hit["verified_pow2_2pM_mod_2pM_eq_k"] = ok_pow2
            hit["verified_all"] = bool(ok_factors and ok_sharp and ok_mod
                                       and ok_pow2 and ok_min)
            if not hit["verified_all"]:
                prime_verif_failures.append({"p": p, "q": q})
        if prime_verif_failures:
            failures.append(f"prime hit verification failures k={k}: "
                            f"{len(prime_verif_failures)}")

        stored_sharp_hits = sharp_hits_all[:MAX_STORED_SHARP_HITS]
        by_p = sorted(sharp_hits_all, key=lambda h: (h["p"], h["M"]))
        by_M = sorted(sharp_hits_all, key=lambda h: (h["M"], h["p"]))
        by_n = sorted(sharp_hits_all, key=lambda h: (h["n_2pM"], h["p"]))
        new_p_hits = [h for h in by_p if h["is_new_p_vs_prime_QMAX"]]
        prime_by_p = sorted(prime_hits_all, key=lambda h: (h["p"], h["q"]))

        per_k[str(k)] = {
            "summary_at_corner": {
                "k": k, "X": xmax, "QMAX": qmax, "label": TRUNC_LABEL,
                "adm_count": corner["adm_count"], "S": corner["S"],
                "omega_sum_QMAX": corner["omega_sum_Q"],
                "Main_QMAX": corner["Main_Q"],
                "nu_prime_sum_QMAX": corner["nu_prime_sum_Q"],
                "nu_sharp_comp_sum_QMAX": corner["nu_sharp_comp_sum_Q"],
                "nu_sharp_comp_by_size_QMAX": corner["nu_sharp_comp_by_size"],
                "nu_sharp_incl_prime_sum_QMAX": corner["nu_sharp_incl_prime_sum_Q"],
                "sharp_subsets_ge2_QMAX": corner["sharp_subsets_ge2_Q"],
                "sharp_by_size_QMAX": corner["sharp_by_size"],
                "carmichael_subsets_ge2_QMAX": corner["carmichael_subsets_ge2_Q"],
                "carmichael_by_size_QMAX": corner["carmichael_by_size"],
                "mod_subsets_ge2_QMAX": corner["mod_subsets_ge2_Q"],
                "enumerated_subsets_ge2_QMAX": corner["enumerated_subsets_ge2_Q"],
                "enumerated_subsets_ge2_phase36limit_QMAX": corner["enumerated_subsets_ge2_phase36limit_Q"],
                "n_p_prime_pos_QMAX": corner["n_p_prime_pos_Q"],
                "n_p_sharp_comp_pos_QMAX": corner["n_p_sharp_comp_pos_Q"],
                "n_p_sharp_tot_pos_QMAX": corner["n_p_sharp_tot_pos_Q"],
                "n_p_new_prime_zero_QMAX": corner["n_p_new_prime_zero_Q"],
                "n_p_both_prime_and_sharpcomp_QMAX": corner["n_p_both_prime_and_sharpcomp_Q"],
                "n_p_omega_ge2_QMAX": corner["n_p_omega_ge2_Q"],
                "n_p_omega_ge3_QMAX": corner["n_p_omega_ge3_Q"],
                "n_p_omega_ge4_QMAX": corner["n_p_omega_ge4_Q"],
                "n_p_omega_ge5_QMAX": corner["n_p_omega_ge5_Q"],
                "n_p_size_truncated_QMAX": corner["n_p_size_truncated_Q"],
                "max_omega_p_QMAX": max_omega_k,
                "scale_2omega_over_phi_QMAX": corner["scale_2omega_over_phi_Q"],
                "scale_ge2subsets_over_phi_QMAX": corner["scale_ge2subsets_over_phi_Q"],
                "scale_ge2subsets_over_d_QMAX": corner["scale_ge2subsets_over_d_Q"],
                "scale_sharp_over_phi_QMAX": corner["scale_sharp_over_phi_Q"],
                "scale_sharp_over_d_QMAX": corner["scale_sharp_over_d_Q"],
                "scale_carmichael_over_phi_QMAX": corner["scale_carmichael_over_phi_Q"],
                "sharpcomp_over_scale_ge2_phi_QMAX": corner["sharpcomp_over_scale_ge2_phi_Q"],
                "sharpcomp_over_scale_sharp_phi_QMAX": corner["sharpcomp_over_scale_sharp_phi_Q"],
                "sharpcomp_over_scale_sharp_over_d_QMAX": corner["sharpcomp_over_scale_sharp_over_d_Q"],
                "sharpcomp_over_Main_QMAX": corner["sharpcomp_over_Main_Q"],
                "has_sharp_comp_hit_QMAX": corner["nu_sharp_comp_sum_Q"] > 0,
                "has_new_p_QMAX": corner["n_p_new_prime_zero_Q"] > 0,
            },
            "grid_X_by_Q": grid,
            "diag_staged_Qmin10X": diag_rows,
            "stage_increments_at_XMAX": stage_increments,
            "omega_histogram_at_QMAX": {str(v): omega_hist_qmax[v]
                                        for v in sorted(omega_hist_qmax)},
            "smallest_sharp_hits_by_p_at_QMAX": by_p[:20],
            "smallest_sharp_hits_by_M_at_QMAX": by_M[:20],
            "smallest_sharp_hits_by_n2pM_at_QMAX": by_n[:20],
            "sharp_hits_at_new_p_prime_zero_QMAX": new_p_hits[:100],
            "n_sharp_hits_at_new_p_QMAX": len(new_p_hits),
            "sharp_hits_all_at_QMAX_capped2000": stored_sharp_hits,
            "n_sharp_hits_at_QMAX_total": len(sharp_hits_all),
            "sharp_hits_verification_truncated_in_listing": len(sharp_hits_all) > MAX_STORED_SHARP_HITS,
            "prime_hits_at_QMAX": prime_by_p[:MAX_STORED_PRIME_HITS],
            "n_prime_hits_at_QMAX": len(prime_hits_all),
            "n_prime_hits_at_QMAX_stored": min(len(prime_hits_all), MAX_STORED_PRIME_HITS),
            "sharp_only_near_misses_at_QMAX_stored": sharp_only,
            "n_sharp_only_near_misses_stored": len(sharp_only),
            "verification_at_QMAX": {
                "sharp_comp_checked": verif_checked,
                "sharp_comp_failures": verif_failures,
                "prime_checked": prime_verif_checked,
                "prime_failures": prime_verif_failures,
                "note": "every counted sharp composite hit and every prime "
                        "baseline hit at QMAX: pow(4,p,q)==k%q per factor, "
                        "ord_q(k) recomputed with minimality check, "
                        "sharp/mod/squarefree/coprime/odd re-checked, and "
                        "pow(2,2*p*M,2*p*M)==k%(2*p*M). Verification covers "
                        "ALL counted hits; only the JSON hit listing is "
                        "capped (see sharp_hits_verification_truncated_in_listing).",
            },
            "cross_validation": {},
        }
        print(f"k={k}: enumeration done ({time.time() - t0:.1f}s); "
              f"nu_sharp_comp_QMAX={corner['nu_sharp_comp_sum_Q']} "
              f"by_size={corner['nu_sharp_comp_by_size']} "
              f"nu_prime_QMAX={corner['nu_prime_sum_Q']} "
              f"sharp_ge2={corner['sharp_subsets_ge2_Q']} "
              f"carm_ge2={corner['carmichael_subsets_ge2_Q']} "
              f"n_new={corner['n_p_new_prime_zero_Q']} "
              f"max_omega={max_omega_k}", flush=True)
        del cells

    # ---------------- Phase 20 cross-validation ----------------------------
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

    # ---------------- Phase 36 cross-validation ----------------------------
    # Phase 36 JSON stores no per-p B_Q lists; compare every exact aggregate
    # it does store on the (X, Q) grid, the omega histogram, and stored
    # prime hits.  Any mismatch is a hard failure.
    phase36_cmp: dict = {"phase36_json_found": phase36_path.exists(),
                         "path": str(phase36_path)}
    if phase36_path.exists():
        with open(phase36_path, encoding="utf-8") as fh:
            p36 = json.load(fh)
        mismatches36: list[dict] = []
        max_abs_diff = 0.0
        per_k36: dict[str, dict] = {}
        p36_corner = {}
        for k in KS:
            ref_k = p36.get("per_k", {}).get(str(k))
            if ref_k is None:
                mismatches36.append({"k": k, "issue": "missing per_k in Phase36 JSON"})
                continue
            ref_grid = {(r["X"], r["Q"]): r for r in ref_k["grid_X_by_Q"]}
            ref_summary0 = ref_k.get("summary_at_corner", {})
            ref_xmax = ref_summary0.get("X")
            ref_qmax = ref_summary0.get("QMAX")
            corner_aligned = (xmax == ref_xmax and qmax == ref_qmax)
            cell_mism = []
            for r in per_k[str(k)]["grid_X_by_Q"]:
                ref = ref_grid.get((r["X"], r["Q"]))
                if ref is None:
                    continue  # non-overlapping (X, Q) cell: not comparable
                checks_exact = [
                    ("adm_count", r["adm_count"], ref["adm_count"]),
                    ("omega_sum_Q", r["omega_sum_Q"], ref["omega_sum_Q"]),
                    ("nu_prime_sum_Q", r["nu_prime_sum_Q"], ref["nu_prime_sum_Q"]),
                    ("enumerated_phase36limit", r["enumerated_subsets_ge2_phase36limit_Q"],
                     ref["enumerated_subsets_ge2_Q"]),
                    ("carmichael_subsets_ge2_Q", r["carmichael_subsets_ge2_Q"],
                     ref["carmichael_subsets_ge2_Q"]),
                ]
                for name, ours_v, ref_v in checks_exact:
                    if ours_v != ref_v:
                        cell_mism.append({"X": r["X"], "Q": r["Q"], "field": name,
                                          "ours": ours_v, "phase36": ref_v})
                checks_tol = [
                    ("S", r["S"], ref["S"]),
                    ("Main_Q", r["Main_Q"], ref["Main_Q"]),
                    ("scale_2omega_over_phi_Q", r["scale_2omega_over_phi_Q"],
                     ref["scale_2omega_over_phi_Q"]),
                    ("scale_ge2subsets_over_phi_Q", r["scale_ge2subsets_over_phi_Q"],
                     ref["scale_ge2subsets_over_phi_Q"]),
                ]
                for name, ours_v, ref_v in checks_tol:
                    diff = abs(ours_v - ref_v)
                    max_abs_diff = max(max_abs_diff, diff)
                    if diff > 1e-9:
                        cell_mism.append({"X": r["X"], "Q": r["Q"], "field": name,
                                          "ours": ours_v, "phase36": ref_v,
                                          "abs_diff": diff})
            # omega histogram at QMAX (comparable only at the aligned corner)
            hist_mism = (corner_aligned and
                         per_k[str(k)]["omega_histogram_at_QMAX"]
                         != ref_k.get("omega_histogram_at_QMAX"))
            if hist_mism:
                cell_mism.append({"issue": "omega_histogram_at_QMAX mismatch",
                                  "ours": per_k[str(k)]["omega_histogram_at_QMAX"],
                                  "phase36": ref_k.get("omega_histogram_at_QMAX")})
            # stored prime hits at QMAX: exact set of (p, q)
            ours_prime = {(h["p"], h["q"]) for h in per_k[str(k)]["prime_hits_at_QMAX"]}
            ref_prime = {(h["p"], h["q"]) for h in ref_k.get("prime_hits_at_QMAX_stored", [])}
            # Phase 36 stored at most MAX_STORED_PRIME_HITS=1000; compare full
            # set only when both sides are uncapped relative to their totals.
            prime_total_ours = per_k[str(k)]["n_prime_hits_at_QMAX"]
            prime_total_ref = ref_k.get("n_prime_hits_at_QMAX_stored")
            prime_comparable = (corner_aligned
                                and prime_total_ours == len(ours_prime)
                                and prime_total_ref == len(ref_prime))
            prime_mism = bool(prime_comparable and ours_prime != ref_prime)
            if prime_mism:
                cell_mism.append({"issue": "prime_hits_QMAX (p,q) set mismatch",
                                  "ours_only_sample": sorted(ours_prime - ref_prime)[:5],
                                  "phase36_only_sample": sorted(ref_prime - ours_prime)[:5]})
            ref_summary = ref_k.get("summary_at_corner", {})
            p36_corner[str(k)] = {
                "nu_comp_carmichael_QMAX": ref_summary.get("nu_comp_sum_QMAX"),
                "carmichael_subsets_ge2_QMAX": ref_summary.get("carmichael_subsets_ge2_QMAX"),
                "scale_ge2subsets_over_phi_QMAX": ref_summary.get("scale_ge2subsets_over_phi_QMAX"),
                "scale_2omega_over_phi_QMAX": ref_summary.get("scale_2omega_over_phi_QMAX"),
                "nu_prime_sum_QMAX": ref_summary.get("nu_prime_sum_QMAX"),
                "omega_sum_QMAX": ref_summary.get("omega_sum_QMAX"),
                "max_omega_p_QMAX": ref_summary.get("max_omega_p_QMAX"),
            }
            mismatches36.extend({"k": k, **mm} for mm in cell_mism)
            per_k36[str(k)] = {
                "grid_cell_mismatch_count": len(cell_mism),
                "omega_histogram_match_QMAX": (not hist_mism) if corner_aligned else None,
                "prime_hits_set_match_QMAX": (not prime_mism) if prime_comparable else None,
                "phase36_corner": p36_corner[str(k)],
            }
            per_k[str(k)]["cross_validation"]["phase36"] = {
                "grid_cell_mismatch_count": len(cell_mism),
                "mismatches_sample": cell_mism[:10],
                "omega_histogram_match_QMAX": (not hist_mism) if corner_aligned else None,
                "prime_hits_set_match_QMAX": (not prime_mism) if prime_comparable else None,
                "phase36_corner_nu_comp_carmichael_QMAX": p36_corner[str(k)]["nu_comp_carmichael_QMAX"],
            }
        if mismatches36:
            failures.append(f"Phase36 B_Q aggregate mismatches: {len(mismatches36)}")
        phase36_cmp.update({
            "mismatch_count": len(mismatches36),
            "mismatches_sample": mismatches36[:10],
            "max_abs_diff_float_fields": max_abs_diff,
            "per_k": per_k36,
            "note": "Phase 36 JSON stores no per-p B_Q(p) lists. B_Q is "
                    "cross-validated through every exact aggregate Phase 36 "
                    "does store on the (X,Q) grid (adm, S, omega_sum, Main, "
                    "nu_prime, Phase-36-rule enumerated subsets, Carmichael "
                    "subsets, 2^omega/phi and (2^omega-1-omega)/phi scales), "
                    "the omega histogram at QMAX, the stored prime-hit "
                    "(p,q) set at QMAX, max omega per k, plus the direct "
                    "pow(4,p,q) cross-checks in run_info.",
        })
    else:
        failures.append("Phase36 JSON not found; B_Q cross-validation skipped")
    print(f"Phase36 comparison done ({time.time() - t0:.1f}s)", flush=True)

    # ---------------- verdict (predeclared rule) ---------------------------
    flags = {}
    for k in KS:
        s = per_k[str(k)]["summary_at_corner"]
        flags[str(k)] = {
            "has_sharp_comp_hit_QMAX": s["has_sharp_comp_hit_QMAX"],
            "n_p_new_prime_zero_QMAX": s["n_p_new_prime_zero_QMAX"],
            "nu_sharp_comp_sum_QMAX": s["nu_sharp_comp_sum_QMAX"],
            "nu_sharp_comp_by_size_QMAX": s["nu_sharp_comp_by_size_QMAX"],
            "nu_prime_sum_QMAX": s["nu_prime_sum_QMAX"],
            "sharp_subsets_ge2_QMAX": s["sharp_subsets_ge2_QMAX"],
            "carmichael_subsets_ge2_QMAX": s["carmichael_subsets_ge2_QMAX"],
            "phase36_nu_comp_carmichael_QMAX": (
                phase36_cmp.get("per_k", {}).get(str(k), {}).get(
                    "phase36_corner", {}).get("nu_comp_carmichael_QMAX")),
            "has_new_p_QMAX": s["has_new_p_QMAX"],
        }
    total_new_p = sum(v["n_p_new_prime_zero_QMAX"] for v in flags.values())
    total_comp = sum(v["nu_sharp_comp_sum_QMAX"] for v in flags.values())
    if total_comp > 0:
        verdict_tok = "FOUND examples"
    else:
        verdict_tok = "NONE"
    if total_new_p > 0:
        verdict_label = (f"FOUND examples: {total_comp} verified sharp "
                         f"composite hit(s) at QMAX, including new-p supply "
                         f"at {total_new_p} p (nu_prime=0 at same Q) "
                         f"[COMPUTED truncated]")
    elif total_comp > 0:
        verdict_label = (f"FOUND examples (composite sharp only at "
                         f"prime-positive p; no NEW p): {total_comp} verified "
                         f"sharp composite hit(s) at QMAX "
                         f"[COMPUTED truncated]")
    else:
        verdict_label = ("NONE: no sharp composite hits observed in box "
                         "[COMPUTED truncated]")
    verdict = {
        "label": verdict_label,
        "token": verdict_tok,
        "new_supply_p_found": total_new_p > 0,
        "any_sharp_comp_found": total_comp > 0,
        "label_trunc_marker": TRUNC_LABEL,
        "at_corner": {"X": xmax, "QMAX": qmax},
        "total_nu_sharp_comp_QMAX_all_k": total_comp,
        "total_n_p_new_prime_zero_QMAX_all_k": total_new_p,
        "per_k_flags": flags,
        "rule": ("FOUND examples iff any verified sharp composite hit "
                 "(nu_sharp_comp > 0 at QMAX) exists in the box; NONE "
                 "otherwise. 'New p' sharpening: n_p_new_prime_zero > 0 "
                 "iff some counted sharp composite M sits at an admissible "
                 "p with nu_p^QMAX = 0 (same truncation QMAX; a prime hit "
                 "q > QMAX at that p is not excluded). Every counted hit "
                 "is verified directly (pow(2,2*p*M,2*p*M)==k%(2*p*M))."),
        "caveat": ("Truncated quantities only [COMPUTED truncated]: "
                   "nu_sharp^Q <= nu_sharp(true) and omega^Q/nu^Q <= true "
                   "values, since prime divisors q > QMAX and subsets of "
                   "size > 5 are omitted and can only add hits. A zero "
                   "count is a lower bound (0), not nonexistence. For "
                   "fixed Q the counts saturate as X grows past Q; the "
                   "Q-stage increments at XMAX and the staged diagonal "
                   "Q = min(10X, QMAX) are the informative growth "
                   "readings. See PHASE37_SHARP_CENSUS.md."),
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
            "subset_size_rule": (
                f"|subset| in 2..{SHARP_LIMIT} for composite sharp hits; "
                f"|subset| = 1 prime baseline counted separately (sharp "
                f"condition automatic by Fermat)"),
            "machinery": ("sieve / admissibility / DLP marking imported "
                          "verbatim from research/phase36/computational/"
                          "phase36_comp.py"),
            "label": TRUNC_LABEL + " on every truncated count in this file",
            "definitions": {
                "P_k": "odd primes p not dividing k with ord_p(k) = ord_p(4)",
                "d_p": "ord_p(4)",
                "a_p": "unique a in [0,d_p) with 4^a == k (mod p)",
                "B_Q(p)": "{prime q : p < q <= Q, q | 4^p-k, q -| d_p} "
                          + TRUNC_LABEL + " (q -| d_p vacuous: d_p <= p-1 < q)",
                "omega_p^Q": "|B_Q(p)| " + TRUNC_LABEL + "; <= omega_p(true)",
                "ord_r(k)": "multiplicative order of k modulo prime r "
                            "(r in B_Q(p) never divides k: r | 4^p-k, r odd)",
                "sharp_condition": "forall r | M: ord_r(k) | M-1 "
                                   "(ord-Korselt). Equivalent per r to "
                                   "ord_r(k) | (M/r)-1 since r == 1 mod ord_r(k). "
                                   "Weaker than Carmichael r-1 | M-1 because "
                                   "ord_r(k) | r-1. Size-2 possible: "
                                   "ord_r(k) | s-1 and ord_s(k) | r-1.",
                "nu_p^Q": "#{q in B_Q(p) : q == a_p (mod d_p)} prime baseline "
                          "(sharp automatic: ord_q(k) | q-1) " + TRUNC_LABEL
                          + "; <= nu_p(true)",
                "nu_sharp_comp_p^Q": ("#{squarefree M: M is a product of "
                                      "2..5 distinct primes from B_Q(p), "
                                      "sharp condition holds, "
                                      "M == a_p (mod d_p)} " + TRUNC_LABEL
                                      + "; <= nu_sharp_comp_p(true): prime "
                                        "factors q > Q and subsets of size "
                                        "> 5 omitted can only add hits"),
                "nu_sharp_tot_p^Q": "nu_p^Q + nu_sharp_comp_p^Q " + TRUNC_LABEL,
                "n_p_new_Q": ("# admissible p <= X with nu_sharp_comp_p^Q > 0 "
                              "and nu_p^Q = 0, at the same Q " + TRUNC_LABEL),
                "scale_ge2subsets_over_phi_Q":
                    "sum_p (2^{omega_p^Q}-1-omega_p^Q)/phi(d_p) "
                    + TRUNC_LABEL + " (requested heuristic comparison scale)",
                "scale_sharp_over_phi_Q":
                    "sum_p #{sharp subsets of B_Q(p), size 2..5}/phi(d_p) "
                    + TRUNC_LABEL,
                "scale_sharp_over_d_Q":
                    "sum_p #{sharp subsets of B_Q(p), size 2..5}/d_p "
                    + TRUNC_LABEL + " (uniform-mod-residue expected-hit scale)",
                "scale_2omega_over_phi_Q": "sum_p 2^{omega_p^Q}/phi(d_p) "
                                           + TRUNC_LABEL,
                "Main_Q": "sum_p omega_p^Q/phi(d_p) " + TRUNC_LABEL,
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
            "phase36_comparison": phase36_cmp,
            "max_omega_p_QMAX_overall": overall_max_omega,
            "max_enumerated_subsets_ge2_per_p_any_Q": overall_max_enumerated_per_p,
            "distinct_ord_rk_computed": {str(k): len(v) for k, v in ord_cache.items()},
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
