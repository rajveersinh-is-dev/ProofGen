#!/usr/bin/env python3
"""Phase 38 (S1) all-squarefree divisor census, base 4. [COMPUTED truncated]

For even k, admissible prime p (ord_p(4) = ord_p(k) =: d_p, p -| k),
a_p in [0, d_p) with 4^a_p == k (mod p) (gcd(a_p, d_p) = 1), this script
counts squarefree divisors M of 4^p - k in the residue class a_p mod d_p
with NO further condition: no oddness, no coprimality to p, no sharp /
Carmichael / Korselt condition.  Two truncated variants are computed,
at Q stages {10^5, 10^6, 10^7} (capped by QMAX) crossed with X checkpoints:

PRIMARY (literal B_Q task definition, Phase 36/37 marking):
    B_Q(p) = {prime q : p < q <= Q, q | 4^p - k, q -| d_p}
             [COMPUTED truncated]
    (q -| d_p is vacuous: d_p <= p-1 < q.)  All 2^omega subsets are
    enumerated, omega^Q_p = |B_Q(p)|:
    nu^{all,Q}_p = #{S subseteq B_Q(p) : M_S == a_p (mod d_p)}
                   [COMPUTED truncated]
    E^Q_p = 2^{omega^Q_p} / phi(d_p)         [COMPUTED truncated]
    The empty subset M = 1 is included in the enumeration and counts
    iff 1 == a_p (mod d_p) (i.e. a_p = 1, or d_p = 1 where a_p = 0).

SUPPLEMENTARY (faithful full-divisor definition, incl. the factor 2
and prime divisors q <= p; the context paragraph of the task):
    A'_Q(p) = {prime q <= Q : q | 4^p - k, q does not divide d_p}
              [COMPUTED truncated]
    (2 is included iff 2 | 4^p - k -- always for even k, p >= 1 --
    and 2 does not divide d_p.)  Enumerating subsets of A'_Q(p) counts
    exactly the same hits as enumerating subsets of the full truncated
    divisor set {q <= Q : q | 4^p - k}: any M divisible by a prime
    q | d_p satisfies q | M and M == a_p (mod d_p), hence q | a_p,
    contradicting gcd(a_p, d_p) = 1.  (This equality is also checked
    computationally for p <= 2000 in fullset_validation.)
    nu^{allFull,Q}_p (over A'_Q), omega'^Q_p = |A'_Q(p)|, and
    E'^Q_p = 2^{omega'^Q_p} / phi(d_p) -- the task's omega'_p expected
    main term, truncated: #squarefree divisors coprime to d_p is
    2^{omega'_p} and only coprime-to-d_p divisors can lie in the unit
    class a_p.                                    [COMPUTED truncated]

Note d_p need not be odd (e.g. p = 5 has d_p = 2); the class condition
mod d_p and phi(d_p) are used as stated regardless of parity.  When
d_p is even, a_p is odd, 2 | d_p, so 2 is excluded from A'_Q and no
even M can hit; when d_p is odd, even M (via the factor 2) can hit.
Both variants are handled by direct congruence enumeration, so parity
needs no special casing.

Counts include ALL subset sizes (size 0 = M = 1 included as above).
Enumeration is by mask over the prime list when omega <= ENUM_CAP
(= 12; 2^12 masks per p); for omega > ENUM_CAP an exact residue-DP
counts the hits without enumerating M values, the p is flagged
(n_p_capped_*), and its record is stored (cap-and-report).  Expected
and counted quantities are decomposed by omega (0 / 1 / >=2), because
the omega = 0 component is structurally special: there the only
subset is M = 1, which hits iff a_p == 1 (mod d_p), an event governed
by p | k - 4 (or d_p = 1), not by a 1/phi(d_p) chance -- so the
omega = 0 part of E^Q is an expected value that the count essentially
never realises except at the few p with a_p == 1.

Every counted M at QMAX (non-capped p) is re-verified directly:
pow(4, p, q) == k % q per prime factor, M == a_p (mod d_p) by
divisibility, distinctness (squarefree by construction), and
gcd(M, d_p) = 1.  Additionally pow(2, 2*p*M, 2*p*M) == k % (2*p*M)
is recorded for every counted M (spot check at full scale: it is
computed for ALL counted M, not a sample).  This is NOT asserted:
with no sharpness condition, 2*p*M in A(k) is not expected in
general; the pow2 flag is recorded only.

Truncation: [COMPUTED truncated].  Missing prime divisors q > Q can
only add qualifying M (both nu^Q quantities are <= their true values)
and can only increase omega^Q, hence E^Q <= E(true) as well.  The
ratio nu^Q / E^Q is therefore a truncated-scale equidistribution
diagnostic, not a bound on the true ratio.  For fixed Q the counts
saturate as X grows past Q; the informative growth readings are the
Q-stage increments at XMAX and the staged diagonal Q = min(10X, QMAX).

Cross-validation (nonzero exit on any failure):
  * admissible counts and S(X) = sum 1/phi(d_p) at every Phase 20
    checkpoint X <= XMAX vs research/phase20/computational/
    phase20_reciprocal_attack.json, for k in {36, 18, 10} (Phase 20
    has no a=4, k=6 track; k=6 is validated by the small-p brute
    check);
  * independent brute-force admissibility (orders by direct cycle
    iteration) for all p <= 2000, all four k;
  * B_Q aggregates vs BOTH Phase 36 (phase36_comp.json) and Phase 37
    (phase37_sharp.json) JSONs: adm counts, S, omega_sum_Q, Main_Q,
    nu_prime sums (our B size-1 hits), the 2^omega/phi scale (our
    E^Q_B), omega histogram at QMAX, and stored prime-hit (p, q)
    sets at QMAX, at every (X, Q) grid cell (Phase 36/37 JSONs store
    no per-p B_Q lists, so B_Q is validated through these exact
    aggregates plus the direct powmod checks);
  * direct pow(4, p, q) enumeration for admissible p <= crosscheck
    (default 500) over all odd primes q <= 10^6 vs the marking sieve;
  * every marking hit q <= QMAX (all p) re-checked by pow(4, p, q)
    (hit_soundness_all), plus the factor-2 divisor check per p;
  * full-divisor-set vs A'_Q hit-count equality for p <= 2000;
  * size-0 (M = 1) hit count equals #{admissible p : a_p == 1 (mod d_p)}
    at the corner, for both variants.

Verdict rule (predeclared): pooled over k at (XMAX, QMAX), for each
variant separately, ratio in [0.5, 2.0] with nu >= 10 is reported as
tracking E within a factor-2 band; ratio outside [0.5, 2.0] with
E >= 20 is reported as deviating beyond a factor 2; otherwise the
variant is inconclusive at this truncated scale (small counts).
The omega >= 1 sub-ratio (excluding the structural omega = 0
component) is reported alongside.  See PHASE38_DIV_CENSUS.md.

Standard library only.  Machinery (sieve, admissibility, fused
discrete-log + arithmetic-progression marking) is imported verbatim
from research/phase36/computational/phase36_comp.py.
Defaults reproduce the delivered JSON: k in {36, 18, 10, 6},
XMAX = 10^6, QMAX = 10^7.
"""
from __future__ import annotations

import argparse
import bisect
import json
import math
import sys
import time
from pathlib import Path

# --- reuse Phase 36 computational machinery (verbatim import) -------------
_HERE = Path(__file__).resolve().parent
_RESEARCH = _HERE.parents[1]  # .../research (computational -> phase38 -> research)
_PHASE36_COMP_DIR = _RESEARCH / "phase36" / "computational"
sys.path.insert(0, str(_PHASE36_COMP_DIR))
from phase36_comp import (  # noqa: E402
    brute_adm_small,
    compute_admissible,
    compute_dlp_and_hits,
    crosscheck_direct,
    hit_soundness_all,
    sieve_primes,
)

KS: list[int] = [36, 18, 10, 6]
DEFAULT_XMAX = 1_000_000
DEFAULT_QMAX = 10 ** 7
DEFAULT_CROSSCHECK_P_MAX = 500
DEFAULT_CROSSCHECK_Q = 1_000_000
BRUTE_ADM_P_MAX = 2000
FULLSET_VALIDATION_P_MAX = 2000
CHECKPOINTS: list[int] = [1000, 10000, 50000, 100000, 200000, 500000, 1000000]
Q_STAGES: list[int] = [100000, 1000000, 10000000]
ENUM_CAP = 12                      # mask enumeration iff omega <= this
PHASE20_JSON = "phase20_reciprocal_attack.json"
PHASE36_JSON = "phase36_comp.json"
PHASE37_JSON = "phase37_sharp.json"
TRUNC_LABEL = "[COMPUTED truncated]"
MAX_STORED_HITS = 2000
MAX_STORED_CAPPED_RECORDS = 200


# ------------------------------------------------------- subset counting
def count_all_subsets(plist, d, a_mod, want_hits=False):
    """Count subsets S of plist with prod(S) == a_mod (mod d).

    Includes the empty subset (M = 1).  Returns
    (nu, by_size {size: count}, hits or None, capped_flag).
    hits entries are (subset_list, M, size); only built when want_hits
    and not capped.  For omega > ENUM_CAP an exact residue DP by
    (size, residue) gives the same nu/by_size without enumerating M.
    """
    n = len(plist)
    if n <= ENUM_CAP:
        total_masks = 1 << n
        prod_mod = [0] * total_masks
        prod_mod[0] = 1 % d
        by_size: dict[int, int] = {}
        hits = [] if want_hits else None
        nu = 0
        for mask in range(total_masks):
            if mask:
                lsb = mask & -mask
                bit = lsb.bit_length() - 1
                prev = mask ^ lsb
                prod_mod[mask] = (prod_mod[prev] * (plist[bit] % d)) % d
            if prod_mod[mask] == a_mod:
                nu += 1
                s = mask.bit_count()
                by_size[s] = by_size.get(s, 0) + 1
                if want_hits:
                    subset = [plist[i] for i in range(n) if (mask >> i) & 1]
                    M = math.prod(subset) if subset else 1
                    hits.append((subset, M, s))
        return nu, by_size, hits, False
    # exact residue DP fallback (cap-and-report path)
    dp: list[dict[int, int]] = [dict() for _ in range(n + 1)]
    dp[0][1 % d] = 1
    for q in plist:
        qq = q % d
        for s in range(n - 1, -1, -1):
            if not dp[s]:
                continue
            nd = dp[s + 1]
            for r, c in dp[s].items():
                nr = (r * qq) % d
                nd[nr] = nd.get(nr, 0) + c
    by_size = {}
    nu = 0
    for s in range(n + 1):
        c = dp[s].get(a_mod, 0)
        if c:
            by_size[s] = c
            nu += c
    return nu, by_size, None, True


def ratio(num, den):
    return (num / den) if den else None


# ------------------------------------------------- full-set validation
def fullset_validation(adm_by_k, hits, ks, qval, p_max):
    """For p <= p_max: hit count over the full truncated divisor set
    F = {q <= qval : q | 4^p - k} (incl. 2 when it divides) equals the
    hit count over A' = {q in F : q -| d_p}, because any M divisible
    by a prime q | d_p cannot be == a_p (mod d_p) (gcd(a_p,d_p)=1)."""
    per_k = {}
    mismatches = []
    for k in ks:
        checked = 0
        mism = []
        for rec in adm_by_k[k]:
            p, d, a = rec["p"], rec["d"], rec["a"]
            if p > p_max:
                continue
            a_mod = a % d
            odd_hits = [q for q in hits[k][p] if q <= qval]
            full = ([2] if pow(4, p, 2) == k % 2 else []) + odd_hits
            aprime = [q for q in full if d % q != 0]
            nu_full, _, _, cap_full = count_all_subsets(full, d, a_mod)
            nu_ap, _, _, cap_ap = count_all_subsets(aprime, d, a_mod)
            checked += 1
            if nu_full != nu_ap:
                mm = {"k": k, "p": p, "d": d, "a": a,
                      "nu_full": nu_full, "nu_aprime": nu_ap,
                      "full_set": full, "aprime_set": aprime}
                mism.append(mm)
                mismatches.append(mm)
        per_k[str(k)] = {"checked_p_le": p_max, "qval": qval,
                         "checked": checked, "mismatch_count": len(mism),
                         "mismatches_sample": mism[:5]}
    return {"p_max": p_max, "qval": qval, "per_k": per_k,
            "mismatch_count": len(mismatches)}


# ------------------------------------------------------------ hit verify
def verify_counted_hits(hit_list, k):
    """Re-verify every counted M.  Pow2 (2*p*M in A(k) test) is recorded,
    never asserted.  Returns (checked, failures_sample, n_pow2_true)."""
    checked = 0
    failures = []
    n_pow2_true = 0
    for hit in hit_list:
        p, M, subset = hit["p"], hit["M"], hit["subset"]
        d, a = hit["d"], hit["a"]
        ok_factors = all(pow(4, p, q) == k % q for q in subset)
        ok_mod = (M % d == a % d)
        ok_sqf = len(set(subset)) == len(subset)
        g = math.gcd(M, d)
        ok_gcd = (g == 1)
        n_elem = 2 * p * M
        ok_pow2 = pow(2, n_elem, n_elem) == k % n_elem
        checked += 1
        if ok_pow2:
            n_pow2_true += 1
        hit["verified_prime_factors_pow4"] = ok_factors
        hit["verified_M_mod_d_eq_a"] = ok_mod
        hit["verified_squarefree_distinct"] = ok_sqf
        hit["gcd_M_d"] = g
        hit["verified_gcd_M_d_eq_1"] = ok_gcd
        hit["pow2_2pM_eq_k_recorded"] = ok_pow2
        hit["verified_counted_classification"] = bool(
            ok_factors and ok_mod and ok_sqf and ok_gcd)
        if not hit["verified_counted_classification"]:
            failures.append({"p": p, "M": M, "subset": subset})
    return checked, failures, n_pow2_true


# --------------------------------------------------------------------- main
def main() -> int:
    ap = argparse.ArgumentParser(
        description="Phase 38 all-squarefree divisor census (base 4, truncated).")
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
    out_path = args.out or (_HERE / "phase38_div.json")
    phase20_path = _RESEARCH / "phase20" / "computational" / PHASE20_JSON
    phase36_path = _RESEARCH / "phase36" / "computational" / PHASE36_JSON
    phase37_path = _RESEARCH / "phase37" / "computational" / PHASE37_JSON

    print(f"Phase 38 all-squarefree divisor census: k in {KS}, X_MAX={xmax}, "
          f"QMAX={qmax}, checkpoints={checkpoints}, Q stages={q_stages}, "
          f"enum_cap={ENUM_CAP}, crosscheck p<={args.crosscheck_p_max} "
          f"q<={crosscheck_q}", flush=True)
    primes_all = sieve_primes(max(xmax, qmax))
    print(f"primes up to {max(xmax, qmax)}: {len(primes_all)} "
          f"({time.time() - t0:.1f}s)", flush=True)

    adm_by_k, adm_failures, adm_notes = compute_admissible(xmax, primes_all, KS)
    failures: list[str] = list(adm_notes)
    for k in KS:
        print(f"k={k}: admissible count <= {xmax}: {len(adm_by_k[k])} "
              f"({time.time() - t0:.1f}s)", flush=True)

    # gcd(a_p, d_p) = 1 for every admissible p (compute_admissible already
    # enforces it; re-assert here because the A'_Q = full-set equality
    # and the gcd(M, d_p) = 1 forcing for hits rest on it), and the
    # M = 1 hit indicator a_p == 1 (mod d_p).
    a1_count_by_k: dict[int, int] = {}
    gcd_bad = 0
    for k in KS:
        c1 = 0
        for rec in adm_by_k[k]:
            if math.gcd(rec["a"], rec["d"]) != 1:
                gcd_bad += 1
            if rec["a"] % rec["d"] == 1 % rec["d"]:
                c1 += 1
        a1_count_by_k[k] = c1
    if gcd_bad:
        failures.append(f"gcd(a_p,d_p)!=1 for {gcd_bad} admissible p")
    print(f"gcd(a,d)==1 checked all adm (bad={gcd_bad}); "
          f"M=1-hit p counts per k: {a1_count_by_k} "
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

    # factor-2 divisor check: 2 | 4^p - k iff pow(4,p,2) == k % 2.
    two_divides_count = 0
    two_divides_total = 0
    for k in KS:
        for rec in adm_by_k[k]:
            two_divides_total += 1
            if pow(4, rec["p"], 2) == k % 2:
                two_divides_count += 1
    print(f"factor 2 divides 4^p-k for {two_divides_count}/{two_divides_total} "
          f"admissible (k,p) ({time.time() - t0:.1f}s)", flush=True)

    qval_full = min(qmax, 100000)
    fullset = fullset_validation(adm_by_k, hits, KS, qval_full,
                                 FULLSET_VALIDATION_P_MAX)
    if fullset["mismatch_count"]:
        failures.append(f"full-set vs A' validation mismatches: "
                        f"{fullset['mismatch_count']}")
    print(f"full-set vs A' validation p<={FULLSET_VALIDATION_P_MAX} "
          f"Q={qval_full}: checked per k "
          f"{ {kk: v['checked'] for kk, v in fullset['per_k'].items()} }, "
          f"mismatches={fullset['mismatch_count']} "
          f"({time.time() - t0:.1f}s)", flush=True)

    # ---------------- per-p all-subset enumeration -------------------------
    print("all-subset enumeration (B_Q primary, A'_Q supplementary) ...",
          flush=True)
    n_x, n_t = len(checkpoints), len(q_stages)
    per_k: dict[str, dict] = {}
    overall_max_omega_b = 0
    overall_max_omega_a = 0

    for k in KS:
        def new_cell() -> dict:
            return {"adm": 0, "S": 0.0,
                    "omegaB_sum": 0, "omegaA_sum": 0, "Main_Q": 0.0,
                    "nuB": 0, "EB": 0.0, "nuA": 0, "EA": 0.0,
                    "nu_prime": 0,
                    "n_p_pos_B": 0, "n_p_pos_A": 0,
                    "n_p_capped_B": 0, "n_p_capped_A": 0,
                    "Bsz": [0] * 8, "Asz": [0] * 8,   # idx 7 := size >= 7
                    "Ew0B": 0.0, "nuw0B": 0, "Ew1B": 0.0, "nuw1B": 0,
                    "Ewge2B": 0.0, "nuwge2B": 0,
                    "Ew0A": 0.0, "nuw0A": 0, "Ew1A": 0.0, "nuw1A": 0,
                    "Ewge2A": 0.0, "nuwge2A": 0}
        cells = [[new_cell() for _ in range(n_t)] for _ in range(n_x)]
        hits_b_all: list[dict] = []
        hits_a_all: list[dict] = []
        capped_b_records: list[dict] = []
        capped_a_records: list[dict] = []
        omega_hist_b: dict[int, int] = {}
        omega_hist_a: dict[int, int] = {}
        max_omega_b_k = 0
        max_omega_a_k = 0

        for rec in adm_by_k[k]:
            p, d, a, phi = rec["p"], rec["d"], rec["a"], rec["phi"]
            hit_qs = hits[k][p]
            if hit_qs != sorted(hit_qs):
                failures.append(f"hits not sorted k={k} p={p}")
            a_mod = a % d
            two_divides = (pow(4, p, 2) == k % 2)
            inv_phi = 1.0 / phi

            per_stage = []
            for ti, Q in enumerate(q_stages):
                is_max_stage = (ti == ti_max)
                B = [q for q in hit_qs if p < q <= Q and d % q != 0]
                aprime = [q for q in hit_qs if q <= Q and d % q != 0]
                if two_divides and Q >= 2 and d % 2 != 0:
                    aprime = [2] + aprime
                omega_b, omega_a = len(B), len(aprime)
                nu_b, by_b, loc_hits_b, cap_b = count_all_subsets(
                    B, d, a_mod, want_hits=is_max_stage)
                nu_a, by_a, loc_hits_a, cap_a = count_all_subsets(
                    aprime, d, a_mod, want_hits=is_max_stage)
                if is_max_stage:
                    max_omega_b_k = max(max_omega_b_k, omega_b)
                    max_omega_a_k = max(max_omega_a_k, omega_a)
                    overall_max_omega_b = max(overall_max_omega_b, omega_b)
                    overall_max_omega_a = max(overall_max_omega_a, omega_a)
                    omega_hist_b[omega_b] = omega_hist_b.get(omega_b, 0) + 1
                    omega_hist_a[omega_a] = omega_hist_a.get(omega_a, 0) + 1
                    if loc_hits_b:
                        for subset, M, sz in loc_hits_b:
                            hits_b_all.append({
                                "k": k, "p": p, "d": d, "a": a, "phi_d": phi,
                                "variant": "B_Q_primary", "subset": subset,
                                "M": M, "size": sz,
                                "M_mod_d": M % d,
                                "omegaB_p_QMAX": omega_b,
                                "omegaAprime_p_QMAX": omega_a,
                                "is_M1": sz == 0,
                                "label": TRUNC_LABEL})
                    if loc_hits_a:
                        for subset, M, sz in loc_hits_a:
                            hits_a_all.append({
                                "k": k, "p": p, "d": d, "a": a, "phi_d": phi,
                                "variant": "Aprime_full_q_not_div_d",
                                "subset": subset, "M": M, "size": sz,
                                "M_mod_d": M % d,
                                "omegaB_p_QMAX": omega_b,
                                "omegaAprime_p_QMAX": omega_a,
                                "is_M1": sz == 0,
                                "includes_factor_2": (2 in subset),
                                "n_factors_le_p": sum(1 for q in subset if q <= p),
                                "n_factors_eq_p": sum(1 for q in subset if q == p),
                                "label": TRUNC_LABEL})
                    if cap_b and len(capped_b_records) < MAX_STORED_CAPPED_RECORDS:
                        capped_b_records.append({
                            "k": k, "p": p, "d": d, "a": a, "variant": "B_Q",
                            "omega": omega_b, "nu": nu_b,
                            "by_size": {str(s): c for s, c in sorted(by_b.items())},
                            "note": "omega > ENUM_CAP: count via exact "
                                    "residue DP; individual M not enumerated "
                                    "or listed/verified " + TRUNC_LABEL})
                    if cap_a and len(capped_a_records) < MAX_STORED_CAPPED_RECORDS:
                        capped_a_records.append({
                            "k": k, "p": p, "d": d, "a": a, "variant": "Aprime_Q",
                            "omega": omega_a, "nu": nu_a,
                            "by_size": {str(s): c for s, c in sorted(by_a.items())},
                            "note": "omega > ENUM_CAP: count via exact "
                                    "residue DP; individual M not enumerated "
                                    "or listed/verified " + TRUNC_LABEL})
                per_stage.append({
                    "omegaB": omega_b, "omegaA": omega_a,
                    "nuB": nu_b, "byB": by_b, "capB": cap_b,
                    "E_B": (2.0 ** omega_b) * inv_phi,
                    "nuA": nu_a, "byA": by_a, "capA": cap_a,
                    "E_A": (2.0 ** omega_a) * inv_phi,
                })

            ci_start = bisect.bisect_left(checkpoints, p)
            for ci in range(ci_start, n_x):
                for ti in range(n_t):
                    st = per_stage[ti]
                    cell = cells[ci][ti]
                    cell["adm"] += 1
                    cell["S"] += inv_phi
                    cell["omegaB_sum"] += st["omegaB"]
                    cell["omegaA_sum"] += st["omegaA"]
                    cell["Main_Q"] += st["omegaB"] * inv_phi
                    cell["nuB"] += st["nuB"]
                    cell["EB"] += st["E_B"]
                    cell["nuA"] += st["nuA"]
                    cell["EA"] += st["E_A"]
                    cell["nu_prime"] += st["byB"].get(1, 0)
                    if st["nuB"] > 0:
                        cell["n_p_pos_B"] += 1
                    if st["nuA"] > 0:
                        cell["n_p_pos_A"] += 1
                    if st["capB"]:
                        cell["n_p_capped_B"] += 1
                    if st["capA"]:
                        cell["n_p_capped_A"] += 1
                    for s, c in st["byB"].items():
                        cell["Bsz"][s if s < 7 else 7] += c
                    for s, c in st["byA"].items():
                        cell["Asz"][s if s < 7 else 7] += c
                    # omega decomposition (structural omega=0 component)
                    if st["omegaB"] == 0:
                        cell["Ew0B"] += st["E_B"]; cell["nuw0B"] += st["nuB"]
                    elif st["omegaB"] == 1:
                        cell["Ew1B"] += st["E_B"]; cell["nuw1B"] += st["nuB"]
                    else:
                        cell["Ewge2B"] += st["E_B"]; cell["nuwge2B"] += st["nuB"]
                    if st["omegaA"] == 0:
                        cell["Ew0A"] += st["E_A"]; cell["nuw0A"] += st["nuA"]
                    elif st["omegaA"] == 1:
                        cell["Ew1A"] += st["E_A"]; cell["nuw1A"] += st["nuA"]
                    else:
                        cell["Ewge2A"] += st["E_A"]; cell["nuwge2A"] += st["nuA"]

        def size_dict(arr):
            out = {str(i): arr[i] for i in range(7)}
            out["7+"] = arr[7]
            return out

        grid: list[dict] = []
        for ci, X in enumerate(checkpoints):
            llx = math.log(math.log(X)) if X > math.e ** math.e else None
            for ti, Q in enumerate(q_stages):
                c = cells[ci][ti]
                grid.append({
                    "X": X, "Q": Q, "label": TRUNC_LABEL,
                    "adm_count": c["adm"], "S": c["S"],
                    # B_Q aggregates under Phase 36/37 field names
                    "omega_sum_Q": c["omegaB_sum"], "Main_Q": c["Main_Q"],
                    "nu_prime_sum_Q": c["nu_prime"],
                    "scale_2omega_over_phi_Q": c["EB"],
                    # primary all-subset census (B_Q)
                    "nu_allB_sum_Q": c["nuB"], "E_B_sum_Q": c["EB"],
                    "ratio_B_nu_over_E_Q": ratio(c["nuB"], c["EB"]),
                    "n_p_nuB_pos_Q": c["n_p_pos_B"],
                    "n_p_capped_B_Q": c["n_p_capped_B"],
                    "nu_allB_by_size_Q": size_dict(c["Bsz"]),
                    "E_B_omega0_Q": c["Ew0B"], "nu_B_omega0_Q": c["nuw0B"],
                    "E_B_omega1_Q": c["Ew1B"], "nu_B_omega1_Q": c["nuw1B"],
                    "E_B_omega_ge2_Q": c["Ewge2B"], "nu_B_omega_ge2_Q": c["nuwge2B"],
                    "ratio_B_omega_ge1_Q": ratio(c["nuB"] - c["nuw0B"],
                                                 c["EB"] - c["Ew0B"]),
                    "omegaB_sum_Q": c["omegaB_sum"],
                    # supplementary full-divisor census (A'_Q, incl. 2/small q)
                    "nu_allA_sum_Q": c["nuA"], "E_A_sum_Q": c["EA"],
                    "ratio_A_nu_over_E_Q": ratio(c["nuA"], c["EA"]),
                    "n_p_nuA_pos_Q": c["n_p_pos_A"],
                    "n_p_capped_A_Q": c["n_p_capped_A"],
                    "omegaAprime_sum_Q": c["omegaA_sum"],
                    "nu_allA_by_size_Q": size_dict(c["Asz"]),
                    "E_A_omega0_Q": c["Ew0A"], "nu_A_omega0_Q": c["nuw0A"],
                    "E_A_omega1_Q": c["Ew1A"], "nu_A_omega1_Q": c["nuw1A"],
                    "E_A_omega_ge2_Q": c["Ewge2A"], "nu_A_omega_ge2_Q": c["nuwge2A"],
                    "ratio_A_omega_ge1_Q": ratio(c["nuA"] - c["nuw0A"],
                                                 c["EA"] - c["Ew0A"]),
                    "loglog_X": llx,
                })

        def grid_row(X: int, Q: int) -> dict:
            for r in grid:
                if r["X"] == X and r["Q"] == Q:
                    return r
            raise KeyError((X, Q))

        corner = grid_row(xmax, qmax)
        if corner["nu_allB_by_size_Q"]["0"] != a1_count_by_k[k]:
            failures.append(f"k={k}: B size0 corner count "
                            f"{corner['nu_allB_by_size_Q']['0']} != "
                            f"#{{a_p==1 mod d_p}}={a1_count_by_k[k]}")
        if corner["nu_allA_by_size_Q"]["0"] != a1_count_by_k[k]:
            failures.append(f"k={k}: A size0 corner count "
                            f"{corner['nu_allA_by_size_Q']['0']} != "
                            f"#{{a_p==1 mod d_p}}={a1_count_by_k[k]}")

        diag_rows = []
        for X in checkpoints:
            Qd = min(10 * X, qmax)
            if Qd in q_stages:
                r = grid_row(X, Qd)
                diag_rows.append({kk: r[kk] for kk in (
                    "X", "Q", "adm_count", "omega_sum_Q", "omegaAprime_sum_Q",
                    "nu_allB_sum_Q", "E_B_sum_Q", "ratio_B_nu_over_E_Q",
                    "n_p_nuB_pos_Q", "nu_allA_sum_Q", "E_A_sum_Q",
                    "ratio_A_nu_over_E_Q", "n_p_nuA_pos_Q",
                    "ratio_B_omega_ge1_Q", "ratio_A_omega_ge1_Q", "label")})

        stage_increments = []
        prev = None
        for Q in q_stages:
            r = grid_row(xmax, Q)
            if prev is not None:
                stage_increments.append({
                    "X": xmax, "Q_from": prev["Q"], "Q_to": Q,
                    "label": TRUNC_LABEL,
                    "delta_nu_allB": r["nu_allB_sum_Q"] - prev["nu_allB_sum_Q"],
                    "delta_E_B": r["E_B_sum_Q"] - prev["E_B_sum_Q"],
                    "delta_omegaB_sum": r["omega_sum_Q"] - prev["omega_sum_Q"],
                    "delta_nu_allA": r["nu_allA_sum_Q"] - prev["nu_allA_sum_Q"],
                    "delta_E_A": r["E_A_sum_Q"] - prev["E_A_sum_Q"],
                    "delta_omegaAprime_sum": (r["omegaAprime_sum_Q"]
                                              - prev["omegaAprime_sum_Q"]),
                    "delta_n_p_nuB_pos": r["n_p_nuB_pos_Q"] - prev["n_p_nuB_pos_Q"],
                    "delta_n_p_nuA_pos": r["n_p_nuA_pos_Q"] - prev["n_p_nuA_pos_Q"],
                })
            prev = r

        # ---- verify EVERY counted M at QMAX (pow2 recorded, not asserted)
        chk_b, fail_b, pow2_b = verify_counted_hits(hits_b_all, k)
        chk_a, fail_a, pow2_a = verify_counted_hits(hits_a_all, k)
        if fail_b:
            failures.append(f"B hit verification failures k={k}: {len(fail_b)}")
        if fail_a:
            failures.append(f"A' hit verification failures k={k}: {len(fail_a)}")
        # counts from capped p are in the grid sums but have no listed M;
        # cross-check: listed hits + capped-p nu must reproduce corner nu.
        capped_nu_b = sum(rec["nu"] for rec in capped_b_records)
        capped_nu_a = sum(rec["nu"] for rec in capped_a_records)
        # (capped records list itself is capped; use cell counters instead)
        n_capped_b_corner = corner["n_p_capped_B_Q"]
        n_capped_a_corner = corner["n_p_capped_A_Q"]

        by_p_b = sorted(hits_b_all, key=lambda h: (h["p"], h["M"]))
        by_p_a = sorted(hits_a_all, key=lambda h: (h["p"], h["M"]))
        prime_hits_b = [h for h in by_p_b if h["size"] == 1]

        per_k[str(k)] = {
            "summary_at_corner": {
                "k": k, "X": xmax, "QMAX": qmax, "label": TRUNC_LABEL,
                "adm_count": corner["adm_count"], "S": corner["S"],
                "omegaB_sum_QMAX": corner["omega_sum_Q"],
                "omegaAprime_sum_QMAX": corner["omegaAprime_sum_Q"],
                "Main_QMAX": corner["Main_Q"],
                "nu_prime_sum_QMAX": corner["nu_prime_sum_Q"],
                "nu_allB_sum_QMAX": corner["nu_allB_sum_Q"],
                "E_B_sum_QMAX": corner["E_B_sum_Q"],
                "ratio_B_QMAX": corner["ratio_B_nu_over_E_Q"],
                "n_p_nuB_pos_QMAX": corner["n_p_nuB_pos_Q"],
                "nu_allB_by_size_QMAX": corner["nu_allB_by_size_Q"],
                "E_B_omega0_QMAX": corner["E_B_omega0_Q"],
                "nu_B_omega0_QMAX": corner["nu_B_omega0_Q"],
                "E_B_omega1_QMAX": corner["E_B_omega1_Q"],
                "nu_B_omega1_QMAX": corner["nu_B_omega1_Q"],
                "E_B_omega_ge2_QMAX": corner["E_B_omega_ge2_Q"],
                "nu_B_omega_ge2_QMAX": corner["nu_B_omega_ge2_Q"],
                "ratio_B_omega_ge1_QMAX": corner["ratio_B_omega_ge1_Q"],
                "nu_allA_sum_QMAX": corner["nu_allA_sum_Q"],
                "E_A_sum_QMAX": corner["E_A_sum_Q"],
                "ratio_A_QMAX": corner["ratio_A_nu_over_E_Q"],
                "n_p_nuA_pos_QMAX": corner["n_p_nuA_pos_Q"],
                "nu_allA_by_size_QMAX": corner["nu_allA_by_size_Q"],
                "E_A_omega0_QMAX": corner["E_A_omega0_Q"],
                "nu_A_omega0_QMAX": corner["nu_A_omega0_Q"],
                "E_A_omega1_QMAX": corner["E_A_omega1_Q"],
                "nu_A_omega1_QMAX": corner["nu_A_omega1_Q"],
                "E_A_omega_ge2_QMAX": corner["E_A_omega_ge2_Q"],
                "nu_A_omega_ge2_QMAX": corner["nu_A_omega_ge2_Q"],
                "ratio_A_omega_ge1_QMAX": corner["ratio_A_omega_ge1_Q"],
                "n_M1_hit_p": a1_count_by_k[k],
                "max_omegaB_p_QMAX": max_omega_b_k,
                "max_omegaAprime_p_QMAX": max_omega_a_k,
                "n_p_capped_B_QMAX": n_capped_b_corner,
                "n_p_capped_A_QMAX": n_capped_a_corner,
            },
            "grid_X_by_Q": grid,
            "diag_staged_Qmin10X": diag_rows,
            "stage_increments_at_XMAX": stage_increments,
            "omegaB_histogram_at_QMAX": {str(v): omega_hist_b[v]
                                         for v in sorted(omega_hist_b)},
            "omegaAprime_histogram_at_QMAX": {str(v): omega_hist_a[v]
                                              for v in sorted(omega_hist_a)},
            "smallest_B_hits_by_p_at_QMAX": by_p_b[:20],
            "smallest_A_hits_by_p_at_QMAX": by_p_a[:20],
            "B_hits_at_QMAX_capped2000": by_p_b[:MAX_STORED_HITS],
            "n_B_hits_at_QMAX_enumerated": len(hits_b_all),
            "A_hits_at_QMAX_capped2000": by_p_a[:MAX_STORED_HITS],
            "n_A_hits_at_QMAX_enumerated": len(hits_a_all),
            "prime_hits_B_at_QMAX": prime_hits_b[:MAX_STORED_HITS],
            "n_prime_hits_B_at_QMAX": len(prime_hits_b),
            "capped_B_records_at_QMAX_stored": capped_b_records,
            "capped_A_records_at_QMAX_stored": capped_a_records,
            "capped_nu_from_stored_records_B": capped_nu_b,
            "capped_nu_from_stored_records_A": capped_nu_a,
            "verification_at_QMAX": {
                "B_checked": chk_b, "B_failures": fail_b,
                "B_pow2_true_recorded": pow2_b,
                "A_checked": chk_a, "A_failures": fail_a,
                "A_pow2_true_recorded": pow2_a,
                "note": "every enumerated counted M at QMAX: "
                        "pow(4,p,q)==k%q per factor, M==a_p (mod d_p), "
                        "squarefree distinctness, gcd(M,d_p)==1 re-checked "
                        "(verified_counted_classification); "
                        "pow(2,2*p*M,2*p*M)==k%(2*p*M) recorded in "
                        "pow2_2pM_eq_k_recorded and NOT asserted (no "
                        "sharpness imposed, 2*p*M in A(k) not expected in "
                        "general). Counts contributed by capped p "
                        "(omega > ENUM_CAP, exact DP) have no individual M "
                        "to verify; see capped_*_records and "
                        "n_p_capped_*_QMAX. Only the JSON hit listing is "
                        "capped at 2000 per k; verification covers all "
                        "enumerated hits.",
            },
            "cross_validation": {},
        }
        print(f"k={k}: done ({time.time() - t0:.1f}s); "
              f"B: nu={corner['nu_allB_sum_Q']} E={corner['E_B_sum_Q']:.4f} "
              f"ratio={corner['ratio_B_nu_over_E_Q']} "
              f"n_p_pos={corner['n_p_nuB_pos_Q']} capped={n_capped_b_corner} "
              f"max_omegaB={max_omega_b_k} | "
              f"A': nu={corner['nu_allA_sum_Q']} E={corner['E_A_sum_Q']:.4f} "
              f"ratio={corner['ratio_A_nu_over_E_Q']} "
              f"n_p_pos={corner['n_p_nuA_pos_Q']} capped={n_capped_a_corner} "
              f"max_omegaA={max_omega_a_k} | "
              f"pow2_true B={pow2_b} A={pow2_a}", flush=True)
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

    # ---------------- Phase 36 / 37 B_Q cross-validation -------------------
    def compare_b_grid(ref_path, ref_prime_key, ref_name):
        cmp_out: dict = {"json_found": ref_path.exists(), "path": str(ref_path)}
        mismatches_all: list[dict] = []
        max_abs_diff = 0.0
        per_k_ref: dict[str, dict] = {}
        if not ref_path.exists():
            failures.append(f"{ref_name} JSON not found; B_Q cross-validation skipped")
            cmp_out["mismatch_count"] = None
            return cmp_out
        with open(ref_path, encoding="utf-8") as fh:
            ref = json.load(fh)
        for k in KS:
            ref_k = ref.get("per_k", {}).get(str(k))
            if ref_k is None:
                mismatches_all.append({"k": k, "issue": f"missing per_k in {ref_name} JSON"})
                continue
            ref_grid = {(r["X"], r["Q"]): r for r in ref_k["grid_X_by_Q"]}
            ref_summary0 = ref_k.get("summary_at_corner", {})
            corner_aligned = (xmax == ref_summary0.get("X")
                              and qmax == ref_summary0.get("QMAX"))
            cell_mism = []
            for r in per_k[str(k)]["grid_X_by_Q"]:
                refr = ref_grid.get((r["X"], r["Q"]))
                if refr is None:
                    continue
                for name, ours_v, ref_v in [
                        ("adm_count", r["adm_count"], refr["adm_count"]),
                        ("omega_sum_Q", r["omega_sum_Q"], refr["omega_sum_Q"]),
                        ("nu_prime_sum_Q", r["nu_prime_sum_Q"], refr["nu_prime_sum_Q"])]:
                    if ours_v != ref_v:
                        cell_mism.append({"X": r["X"], "Q": r["Q"], "field": name,
                                          "ours": ours_v, "ref": ref_v})
                for name, ours_v, ref_v in [
                        ("S", r["S"], refr["S"]),
                        ("Main_Q", r["Main_Q"], refr["Main_Q"]),
                        ("scale_2omega_over_phi_Q", r["scale_2omega_over_phi_Q"],
                         refr["scale_2omega_over_phi_Q"])]:
                    diff = abs(ours_v - ref_v)
                    max_abs_diff = max(max_abs_diff, diff)
                    if diff > 1e-9:
                        cell_mism.append({"X": r["X"], "Q": r["Q"], "field": name,
                                          "ours": ours_v, "ref": ref_v,
                                          "abs_diff": diff})
            hist_mism = (corner_aligned and
                         per_k[str(k)]["omegaB_histogram_at_QMAX"]
                         != ref_k.get("omega_histogram_at_QMAX"))
            if hist_mism:
                cell_mism.append({"issue": "omega_histogram_at_QMAX mismatch",
                                  "ours": per_k[str(k)]["omegaB_histogram_at_QMAX"],
                                  "ref": ref_k.get("omega_histogram_at_QMAX")})
            ours_prime = {(h["p"], h["subset"][0])
                          for h in per_k[str(k)]["prime_hits_B_at_QMAX"]}
            ref_prime_list = ref_k.get(ref_prime_key, [])
            ref_prime = {(h["p"], h["q"]) for h in ref_prime_list}
            prime_total_ours = per_k[str(k)]["n_prime_hits_B_at_QMAX"]
            prime_total_ref = ref_k.get("n_prime_hits_at_QMAX_stored",
                                        ref_k.get("n_prime_hits_at_QMAX"))
            prime_comparable = (corner_aligned
                                and prime_total_ours == len(ours_prime)
                                and prime_total_ref == len(ref_prime))
            prime_mism = bool(prime_comparable and ours_prime != ref_prime)
            if prime_mism:
                cell_mism.append({"issue": "prime_hits_QMAX (p,q) set mismatch",
                                  "ours_only_sample": sorted(ours_prime - ref_prime)[:5],
                                  "ref_only_sample": sorted(ref_prime - ours_prime)[:5]})
            mismatches_all.extend({"k": k, **mm} for mm in cell_mism)
            per_k_ref[str(k)] = {
                "grid_cell_mismatch_count": len(cell_mism),
                "omega_histogram_match_QMAX": (not hist_mism) if corner_aligned else None,
                "prime_hits_set_match_QMAX": (not prime_mism) if prime_comparable else None,
                "corner_aligned": corner_aligned,
            }
            per_k[str(k)]["cross_validation"][ref_name.lower()] = {
                "grid_cell_mismatch_count": len(cell_mism),
                "mismatches_sample": cell_mism[:10],
                "omega_histogram_match_QMAX": (not hist_mism) if corner_aligned else None,
                "prime_hits_set_match_QMAX": (not prime_mism) if prime_comparable else None,
            }
        if mismatches_all:
            failures.append(f"{ref_name} B_Q aggregate mismatches: "
                            f"{len(mismatches_all)}")
        cmp_out.update({
            "mismatch_count": len(mismatches_all),
            "mismatches_sample": mismatches_all[:10],
            "max_abs_diff_float_fields": max_abs_diff,
            "per_k": per_k_ref,
            "note": (f"{ref_name} JSON stores no per-p B_Q(p) lists. B_Q is "
                     f"cross-validated through every exact aggregate it "
                     f"stores on the (X,Q) grid (adm, S, omega_sum, Main, "
                     f"nu_prime = our B size-1 hits, 2^omega/phi scale = "
                     f"our E^Q_B), the omega histogram at QMAX, and the "
                     f"stored prime-hit (p,q) set at QMAX, plus the direct "
                     f"pow(4,p,q) cross-checks in run_info."),
        })
        del ref
        return cmp_out

    phase36_cmp = compare_b_grid(phase36_path, "prime_hits_at_QMAX_stored", "Phase36")
    print(f"Phase36 comparison done ({time.time() - t0:.1f}s)", flush=True)
    phase37_cmp = compare_b_grid(phase37_path, "prime_hits_at_QMAX", "Phase37")
    print(f"Phase37 comparison done ({time.time() - t0:.1f}s)", flush=True)

    # ---------------- verdict (predeclared rule) ---------------------------
    def pooled(field):
        return sum(per_k[str(k)]["summary_at_corner"][field] for k in KS)

    pooled_b = {"nu": pooled("nu_allB_sum_QMAX"), "E": pooled("E_B_sum_QMAX"),
                "nu_w0": pooled("nu_B_omega0_QMAX"), "E_w0": pooled("E_B_omega0_QMAX"),
                "nu_w1": pooled("nu_B_omega1_QMAX"), "E_w1": pooled("E_B_omega1_QMAX"),
                "nu_wge2": pooled("nu_B_omega_ge2_QMAX"),
                "E_wge2": pooled("E_B_omega_ge2_QMAX"),
                "n_p_pos": pooled("n_p_nuB_pos_QMAX"),
                "pow2_true": sum(per_k[str(k)]["verification_at_QMAX"]["B_pow2_true_recorded"]
                                 for k in KS)}
    pooled_a = {"nu": pooled("nu_allA_sum_QMAX"), "E": pooled("E_A_sum_QMAX"),
                "nu_w0": pooled("nu_A_omega0_QMAX"), "E_w0": pooled("E_A_omega0_QMAX"),
                "nu_w1": pooled("nu_A_omega1_QMAX"), "E_w1": pooled("E_A_omega1_QMAX"),
                "nu_wge2": pooled("nu_A_omega_ge2_QMAX"),
                "E_wge2": pooled("E_A_omega_ge2_QMAX"),
                "n_p_pos": pooled("n_p_nuA_pos_QMAX"),
                "pow2_true": sum(per_k[str(k)]["verification_at_QMAX"]["A_pow2_true_recorded"]
                                 for k in KS)}
    for pool in (pooled_b, pooled_a):
        pool["ratio"] = ratio(pool["nu"], pool["E"])
        pool["ratio_wge1"] = ratio(pool["nu"] - pool["nu_w0"], pool["E"] - pool["E_w0"])
        pool["ratio_w0"] = ratio(pool["nu_w0"], pool["E_w0"])
        pool["ratio_w1"] = ratio(pool["nu_w1"], pool["E_w1"])
        pool["ratio_wge2"] = ratio(pool["nu_wge2"], pool["E_wge2"])

    def classify(pool):
        r, nu, E = pool["ratio"], pool["nu"], pool["E"]
        if r is None or E <= 0:
            return "INCONCLUSIVE (no expected mass)"
        if nu >= 10 and 0.5 <= r <= 2.0:
            return "TRACKS E within factor-2 band"
        if E >= 20 and (r < 0.5 or r > 2.0):
            return "DEVIATES from E beyond factor-2 band"
        return "INCONCLUSIVE at this truncated scale (small counts)"

    cls_b, cls_a = classify(pooled_b), classify(pooled_a)
    # pooled staged diagonal (Q = min(10X, QMAX) in stages), summed over k
    pooled_diag = []
    for X in checkpoints:
        Qd = min(10 * X, qmax)
        if Qd not in q_stages:
            continue
        nb = sum(r["nu_allB_sum_Q"] for k in KS for r in per_k[str(k)]["grid_X_by_Q"]
                 if r["X"] == X and r["Q"] == Qd)
        eb = sum(r["E_B_sum_Q"] for k in KS for r in per_k[str(k)]["grid_X_by_Q"]
                 if r["X"] == X and r["Q"] == Qd)
        na = sum(r["nu_allA_sum_Q"] for k in KS for r in per_k[str(k)]["grid_X_by_Q"]
                 if r["X"] == X and r["Q"] == Qd)
        ea = sum(r["E_A_sum_Q"] for k in KS for r in per_k[str(k)]["grid_X_by_Q"]
                 if r["X"] == X and r["Q"] == Qd)
        pooled_diag.append({"X": X, "Q": Qd, "label": TRUNC_LABEL,
                            "nuB_pooled": nb, "E_B_pooled": eb,
                            "ratio_B_pooled": ratio(nb, eb),
                            "nuA_pooled": na, "E_A_pooled": ea,
                            "ratio_A_pooled": ratio(na, ea)})

    verdict_label = (f"B_Q primary: {cls_b}; A'_Q full-divisor: {cls_a} "
                     f"[COMPUTED truncated]")
    verdict = {
        "label": verdict_label,
        "label_trunc_marker": TRUNC_LABEL,
        "at_corner": {"X": xmax, "QMAX": qmax},
        "pooled_B_primary": pooled_b,
        "pooled_A_supplementary": pooled_a,
        "classification_B": cls_b,
        "classification_A": cls_a,
        "pooled_diag_staged": pooled_diag,
        "per_k_ratio_B_QMAX": {str(k): per_k[str(k)]["summary_at_corner"]["ratio_B_QMAX"]
                               for k in KS},
        "per_k_ratio_A_QMAX": {str(k): per_k[str(k)]["summary_at_corner"]["ratio_A_QMAX"]
                               for k in KS},
        "rule": ("Pooled over k at (XMAX, QMAX), per variant: ratio "
                 "nu/E in [0.5, 2.0] with nu >= 10 -> TRACKS E within "
                 "factor-2 band; ratio outside [0.5, 2.0] with E >= 20 "
                 "-> DEVIATES beyond factor-2 band; otherwise "
                 "INCONCLUSIVE at this truncated scale (small counts). "
                 "Ratios are of truncated quantities only: missing prime "
                 "divisors q > QMAX are absent from BOTH nu^Q and the "
                 "omega^Q inside E^Q, so nu^Q/E^Q diagnoses "
                 "equidistribution at truncated scale only and bounds "
                 "nothing about the true ratio. Per-k ratios (expected "
                 "masses of a few units) are descriptive only."),
        "omega0_caveat": ("The omega=0 component (only M=1) is structural: "
                         "it hits iff a_p == 1 (mod d_p), i.e. essentially "
                         "p | k-4 or d_p = 1, and its E share (1/phi(d_p) "
                         "per such p) is almost never realised. The "
                         "omega>=1 sub-ratio is reported in the pooled "
                         "blocks (ratio_wge1) so the verdict can be read "
                         "with and without that component."),
        "pow2_note": ("pow(2,2*p*M,2*p*M)==k%(2*p*M) is recorded for every "
                      "counted M at QMAX and never asserted: no sharpness "
                      "condition is imposed in this census, so 2*p*M in "
                      "A(k) is not expected in general (see "
                      "pow2_true counts in the pooled blocks and per-hit "
                      "pow2_2pM_eq_k_recorded flags)."),
        "caveat": ("Truncated quantities only [COMPUTED truncated]: "
                   "nu^{all,Q} <= nu^{all}(true) and omega^Q <= omega(true) "
                   "(hence E^Q <= E(true)) since prime divisors q > QMAX "
                   "are omitted and can only add subsets. For fixed Q the "
                   "counts saturate as X grows past Q; the Q-stage "
                   "increments at XMAX and the staged diagonal "
                   "Q = min(10X, QMAX) are the informative growth "
                   "readings. See PHASE38_DIV_CENSUS.md."),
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
            "fullset_validation_p_max": FULLSET_VALIDATION_P_MAX,
            "fullset_validation_Q": qval_full,
            "enum_cap_omega": ENUM_CAP,
            "enum_rule": (f"mask enumeration of all 2^omega subsets "
                          f"(incl. empty, M=1) iff omega <= {ENUM_CAP}; above "
                          f"that an exact (size,residue) DP counts hits and "
                          f"the p is flagged n_p_capped_* (cap-and-report)"),
            "machinery": ("sieve / admissibility / DLP marking imported "
                          "verbatim from research/phase36/computational/"
                          "phase36_comp.py"),
            "label": TRUNC_LABEL + " on every truncated count in this file",
            "definitions": {
                "P_k": "odd primes p not dividing k with ord_p(k) = ord_p(4)",
                "d_p": "ord_p(4) (not necessarily odd)",
                "a_p": "unique a in [0,d_p) with 4^a == k (mod p); gcd(a_p,d_p)=1",
                "B_Q(p)": "{prime q : p < q <= Q, q | 4^p-k, q -| d_p} "
                          + TRUNC_LABEL + " (q -| d_p vacuous: d_p <= p-1 < q) "
                          "[PRIMARY variant]",
                "A'_Q(p)": "{prime q <= Q : q | 4^p-k, q does not divide d_p} "
                           + TRUNC_LABEL + " (incl. 2 when 2|4^p-k and 2-|d_p, "
                           "and odd q <= p; q | d_p excluded) "
                           "[SUPPLEMENTARY full-divisor variant]",
                "omega_p^Q": "|B_Q(p)| " + TRUNC_LABEL,
                "omega'_p^Q": "|A'_Q(p)| " + TRUNC_LABEL,
                "nu_all_p^Q (primary)": ("#{S subseteq B_Q(p) : prod(S) == a_p "
                                         "(mod d_p)}, empty S (M=1) included, "
                                         "counts iff a_p == 1 (mod d_p) "
                                         + TRUNC_LABEL),
                "nu_allFull_p^Q (supplementary)": ("same count over A'_Q(p); "
                                                   "equals the count over the "
                                                   "full truncated divisor set "
                                                   "{q<=Q: q|4^p-k} since hits "
                                                   "containing q|d_p would force "
                                                   "q|a_p, contradicting "
                                                   "gcd(a_p,d_p)=1 " + TRUNC_LABEL),
                "E_p^Q (primary)": "2^{omega_p^Q}/phi(d_p) " + TRUNC_LABEL,
                "E'_p^Q (supplementary)": "2^{omega'_p^Q}/phi(d_p) "
                                          "(task omega'_p main term, truncated) "
                                          + TRUNC_LABEL,
                "M1_inclusion": ("M=1 (empty subset) is included in both "
                                 "counts for every p and counts iff "
                                 "1 == a_p (mod d_p) (a_p=1, or d_p=1 with "
                                 "a_p=0); size-0 hit totals equal "
                                 "#{{p admissible: a_p == 1 (mod d_p)}}"),
                "gcd_forcing": ("a hit M == a_p (mod d_p) with gcd(a_p,d_p)=1 "
                                "forces gcd(M,d_p)=1 automatically; divisors "
                                "sharing a factor with d_p are never counted"),
                "pow2_recorded": ("pow(2,2*p*M,2*p*M)==k%(2*p*M) recorded for "
                                  "every counted M at QMAX, never asserted "
                                  "(no sharpness; 2*p*M in A(k) not expected)"),
            },
            "verdict_rule": verdict["rule"],
        },
        "run_info": {
            "runtime_seconds": round(time.time() - t0, 3),
            "xmax": xmax,
            "QMAX_fixed": qmax,
            "adm_failures": adm_failures,
            "gcd_a_d_bad_count": gcd_bad,
            "M1_hit_p_count_per_k": {str(k): a1_count_by_k[k] for k in KS},
            "factor2_divides_count": two_divides_count,
            "factor2_divides_total_adm_pairs": two_divides_total,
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
            "fullset_vs_aprime_validation": fullset,
            "phase20_comparison": phase20_cmp,
            "phase36_B_comparison": phase36_cmp,
            "phase37_B_comparison": phase37_cmp,
            "max_omegaB_p_QMAX_overall": overall_max_omega_b,
            "max_omegaAprime_p_QMAX_overall": overall_max_omega_a,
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
