#!/usr/bin/env python3
"""Phase 43 S2 (Split-Density Computer): empirical level densities c_{m,n}
and the exact FinPass inclusion--exclusion identity, for k in {36,18,10,6}.

Definitions (exactly as in ProofGen/Erdos479/Phase41UB.lean):
  levelCountFour k X m n  (lines 135-138)
    = #{3<=p<=X prime : m|t_p, n|t_p, 4^(t_p/m)==1, k^(t_p/n)==1 (mod p)},
    t_p=(p-1)/2.
  finPassFour k X y0  (lines 354-359)
    = #{3<=p<=X prime : 4^t_p==1, k^t_p==1, and for every prime ell<=y0,
       NOT(ell|t_p and 4^(t_p/ell)==1) and NOT(ell|t_p and k^(t_p/ell)==1)}.

Computed here, at checkpoints X in {10^3,10^4,10^5,10^6,10^7}:
  * levelCountFour(X,m,n) for the REQUIRED levels
      M_req = {odd squarefree m<=30} union {1,2,6,10,14,15,21,22,26}
            = [1,2,3,5,6,7,10,11,13,14,15,17,19,21,22,23,26,29]  (18 values);
  * plus, as a strict superset needed for the exact identity below, every
    level in M_union = M_req union Rad13, where
      Rad13 = {product of a subset of {2,3,5,7,11,13}}  (64 squarefree values,
              up to 30030), so M_union has 68 values;
  * empirical c_{m,n}(X) = levelCountFour(X,m,n)/pi_odd(X) with
    pi_odd(X)=#{odd primes<=X} (pi_all(X)=pi_odd(X)+1 is also recorded and
    c with the pi_all denominator is stored for M_req);
  * FinPass direct counts (own literal pass, see finpass_direct_pass) for
    y0 in {3,5,7,11,13};
  * the inclusion--exclusion sums
      S_full(y0) = sum_{S4,Sk subseteq primes<=y0} (-1)^(|S4|+|Sk|)
                     levelCountFour(X, rad(S4), rad(Sk)),
    rad(empty)=1, rad(S)=product of S,
    and its empirical density delta^emp(y0)=S_full(y0)/pi_odd(X).
    The identity S_full(y0) == |finPassFour k X y0| is asserted EXACTLY
    (integer equality) at every (k,X,y0).  Why it holds: for distinct
    primes ell_1,...,ell_r and m=rad=prod ell_i, with ord=ord_p(a) (p∤a),
    a^(t/ell_i)==1 for all i iff ord|gcd_i(t/ell_i)=t/lcm_i(ell_i)=t/m;
    if p|a both sides are false for every exponent>=1.  So the intersection
    of the bad events A_ell (resp. B_ell) over S4 (resp. Sk), intersected
    with the base conditions 4^t==k^t==1 that finPassFour imposes, is
    exactly the levelCountFour(rad(S4),rad(Sk)) set (the level conditions
    already imply the base conditions).  Inclusion--exclusion over the
    bad events then gives the identity.  NOTE (load-bearing): the sum must
    range over ALL subset radicals.  Restricting rad(S4),rad(Sk) to M_req
    already drops rad=30 terms at y0=5 (and rad=35,42,... at y0=7), so the
    M_req-truncated sum differs from FinPass; the discrepancy counts are
    recorded in the JSON (sum_truncated_to_required_mn) for transparency.

Method (sieve + powmod, Phase 41/42 patterns; stdlib only):
  1. Bytearray slice sieve for primes <= 10^7 (as Phase42).
  2. Divisibility masks via one gcd.  Let Q=[2,3,5,7,11,13,17,19,23,29] (all
     prime factors of M_union levels) and L=prod Q (squarefree).  For t>=1,
     gcd(t,L) is a squarefree divisor of L encoding exactly which q in Q
     divide t.  Every m in M_union is squarefree with prime factors in Q, so
     m|t iff every prime factor of m divides gcd(t,L).  A precomputed table
     maps the 10-bit mask of gcd(t,L) to the list of (index,m) with m|t
     (1024 masks).  Validated against brute-force divisibility for t<=5000.
  3. Main pass over odd primes p in increasing order.  For m|t compute
     pow(4,t//m,p); for n|t compute pow(k,t//n,p), with the exact shortcut
     that if pow(k,t,p)!=1 then pow(k,t//n,p)!=1 for every n|t>=1, because
     (k^(t/n))^n=k^t in ZMod p (so a passing t/n power would force k^t==1;
     this also covers p|k, where both powers are 0).  levelCountFour pairs
     are exactly the (m|t with 4-power, n|t with k-power) index pairs, so
     counters are incremented by those pairs only.  Snapshots at each
     checkpoint give all checkpoint counts in this one pass.
  4. FinPass direct pass (independent loop, literal Phase41UB conditions):
     per p, pow(4,t,p), pow(k,t,p), and for each prime ell<=13 with ell|t
     the literal pow(4,t//ell,p)/pow(k,t//ell,p) bad-event tests; counted
     for a y0 iff no bad event at any prime ell<=y0.  (pow(4,t//ell,p) is
     evaluated once per (p,ell) and shared across k -- it is the same
     literal test; nothing is derived from level counters or orders.)
  5. Brute-force validation: levelCountFour at X=1000 recomputed by the
     literal per-(p,m,n) definition for ALL M_union pairs and all k, and
     asserted equal to the main-pass snapshot at X=1000.

Predicted comparison: the task's S1 theory file
research/phase43/PHASE43_SPLIT_THEORY.md is checked at runtime
(s1_theory_present in the JSON).  If absent (as expected when this script
was run for the report), no 1/[K_{m,n}:Q] comparison is made and only the
empirical c_{m,n} table is reported, per the task instruction.  The
delta_{k,2} targets quoted in the task context ({36:0.34004, 18:0.14735,
10:0.18783, 6:0.19836}) are recorded for comparison with delta^emp(y0).

Stdlib only.  Writes phase43_split.json next to this file.
"""

import json
import math
import sys
import time
from bisect import bisect_right
from pathlib import Path

KS = [36, 18, 10, 6]
CHECKPOINTS = [10**3, 10**4, 10**5, 10**6, 10**7]
X_MAX = max(CHECKPOINTS)
KNOWN_PI = {10**3: 168, 10**4: 1229, 10**5: 9592, 10**6: 78498, 10**7: 664579}
Y0S = [3, 5, 7, 11, 13]
PRIMES_LE13 = [2, 3, 5, 7, 11, 13]
TARGET_DELTA_K2 = {36: 0.34004, 18: 0.14735, 10: 0.18783, 6: 0.19836}

OUT_PATH = Path(__file__).resolve().with_name("phase43_split.json")
S1_PATH = Path(__file__).resolve().parents[1] / "PHASE43_SPLIT_THEORY.md"


# ---------------------------------------------------------------------------
# Small helpers / level sets
# ---------------------------------------------------------------------------

def is_squarefree(n: int) -> bool:
    d = 2
    while d * d <= n:
        if n % (d * d) == 0:
            return False
        d += 1
    return True


def subset_products(primes) -> list[int]:
    """All subset products (empty product 1), in subset-mask order."""
    out = []
    for mask in range(1 << len(primes)):
        v = 1
        for i, q in enumerate(primes):
            if (mask >> i) & 1:
                v *= q
        out.append(v)
    return out


M_ODD_SQF30 = [m for m in range(1, 31) if m % 2 == 1 and is_squarefree(m)]
M_EVEN_SET = [1, 2, 6, 10, 14, 15, 21, 22, 26]
M_REQ = sorted(set(M_ODD_SQF30) | set(M_EVEN_SET))
RAD13 = sorted(set(subset_products(PRIMES_LE13)))
M_UNION = sorted(set(M_REQ) | set(RAD13))
M_REQ_SET = set(M_REQ)
QPRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
assert all(is_squarefree(m) for m in M_UNION)
# Every union level's prime factors lie in QPRIMES (it is squarefree).
for _m in M_UNION:
    _prod = 1
    for _q in QPRIMES:
        if _m % _q == 0:
            _prod *= _q
    assert _prod == _m, (_m, _prod)

L_UNION = 1
for _q in QPRIMES:
    L_UNION *= _q

# gcd(t, L_UNION) value -> 10-bit mask over QPRIMES.
GCD_TO_MASK = {}
for _mask in range(1 << len(QPRIMES)):
    _v = 1
    for _i, _q in enumerate(QPRIMES):
        if (_mask >> _i) & 1:
            _v *= _q
    GCD_TO_MASK[_v] = _mask

# m-index -> bitmask of its prime factors over QPRIMES.
M_MASKS = []
for _m in M_UNION:
    _mm = 0
    for _i, _q in enumerate(QPRIMES):
        if _m % _q == 0:
            _mm |= 1 << _i
    M_MASKS.append(_mm)

# t-mask -> list of (m_index, m) with m|t whenever t has exactly that mask.
DIVS_BY_TMASK = []
for _tmask in range(1 << len(QPRIMES)):
    DIVS_BY_TMASK.append(
        [(mi, m) for mi, m in enumerate(M_UNION) if M_MASKS[mi] & ~_tmask == 0]
    )

UNION_INDEX = {m: i for i, m in enumerate(M_UNION)}


def primes_upto(n: int) -> list[int]:
    """All primes <= n via a bytearray slice sieve (Phase42 pattern)."""
    if n < 2:
        return []
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n**0.5) + 1):
        if sieve[i]:
            start = i * i
            sieve[start:n + 1:i] = b"\x00" * ((n - start) // i + 1)
    return [i for i in range(2, n + 1) if sieve[i]]


def validate_masks(upto: int = 5000) -> None:
    """gcd-mask divisibility vs brute force m|t, for all t<=upto, all m."""
    for t in range(1, upto + 1):
        mask = GCD_TO_MASK[math.gcd(t, L_UNION)]
        brute_mask = 0
        for i, q in enumerate(QPRIMES):
            if t % q == 0:
                brute_mask |= 1 << i
        assert mask == brute_mask, (t, mask, brute_mask)
        from_mask = [m for _, m in DIVS_BY_TMASK[mask]]
        brute = [m for m in M_UNION if t % m == 0]
        assert from_mask == brute, (t, from_mask, brute)


def subsets_rad_sign(primes_le_y0):
    """[(rad, sign)] over subsets of the given primes; sign=(-1)^|subset|."""
    out = []
    for mask in range(1 << len(primes_le_y0)):
        rad = 1
        bits = 0
        for i, q in enumerate(primes_le_y0):
            if (mask >> i) & 1:
                rad *= q
                bits += 1
        out.append((rad, -1 if bits % 2 else 1))
    return out


# ---------------------------------------------------------------------------
# Main pass: levelCountFour snapshots (sieve + powmod)
# ---------------------------------------------------------------------------

def main_level_pass(primes):
    U = len(M_UNION)
    counts = [[[0] * U for _ in range(U)] for _ in KS]
    snapshots = {}
    cp_i = 0
    _pow = pow
    _gcd = math.gcd
    for p in primes:
        if p < 3:
            continue
        while cp_i < len(CHECKPOINTS) and p > CHECKPOINTS[cp_i]:
            X = CHECKPOINTS[cp_i]
            snapshots[X] = [[row[:] for row in cntk] for cntk in counts]
            cp_i += 1
        t = (p - 1) // 2
        divs = DIVS_BY_TMASK[GCD_TO_MASK[_gcd(t, L_UNION)]]
        # divs[0] is m=1 (index 0); A-indices: m|t with 4^(t/m)==1.
        a_idx = []
        for mi, m in divs:
            if _pow(4, t // m, p) == 1:
                a_idx.append(mi)
        for ki, k in enumerate(KS):
            if _pow(k, t, p) != 1:
                continue  # then no n|t can give k^(t/n)==1 (see docstring)
            b_idx = [0]  # n=1, already verified by the pow above
            for ni, n in divs[1:]:
                if _pow(k, t // n, p) == 1:
                    b_idx.append(ni)
            cntk = counts[ki]
            for mi in a_idx:
                row = cntk[mi]
                for ni in b_idx:
                    row[ni] += 1
    while cp_i < len(CHECKPOINTS):
        X = CHECKPOINTS[cp_i]
        snapshots[X] = [[row[:] for row in cntk] for cntk in counts]
        cp_i += 1
    return snapshots


# ---------------------------------------------------------------------------
# Direct FinPass pass (literal Phase41UB finPassFour conditions)
# ---------------------------------------------------------------------------

def finpass_direct_pass(primes):
    counts = [[0] * len(Y0S) for _ in KS]  # counts[ki][y0_index]
    snapshots = {}
    cp_i = 0
    # number of primes in PRIMES_LE13 that are <= y0, per y0 (prefix lengths)
    prefix_len = [sum(1 for q in PRIMES_LE13 if q <= y0) for y0 in Y0S]
    _pow = pow
    for p in primes:
        if p < 3:
            continue
        while cp_i < len(CHECKPOINTS) and p > CHECKPOINTS[cp_i]:
            X = CHECKPOINTS[cp_i]
            snapshots[X] = [row[:] for row in counts]
            cp_i += 1
        t = (p - 1) // 2
        if _pow(4, t, p) != 1:
            continue
        bad4 = None  # lazily computed list over PRIMES_LE13
        for ki, k in enumerate(KS):
            if _pow(k, t, p) != 1:
                continue
            if bad4 is None:
                bad4 = [
                    (t % ell == 0 and _pow(4, t // ell, p) == 1)
                    for ell in PRIMES_LE13
                ]
            badk = [
                (t % ell == 0 and _pow(k, t // ell, p) == 1)
                for ell in PRIMES_LE13
            ]
            row = counts[ki]
            for yi, plen in enumerate(prefix_len):
                ok = True
                for j in range(plen):
                    if bad4[j] or badk[j]:
                        ok = False
                        break
                if ok:
                    row[yi] += 1
    while cp_i < len(CHECKPOINTS):
        X = CHECKPOINTS[cp_i]
        snapshots[X] = [row[:] for row in counts]
        cp_i += 1
    return snapshots


# ---------------------------------------------------------------------------
# Brute-force literal validation at X=1000
# ---------------------------------------------------------------------------

def brute_level_at_1000(primes, main_snapshot_1000):
    small = [(p, (p - 1) // 2) for p in primes if 3 <= p <= 1000]
    max_abs_diff = 0
    checked = 0
    for ki, k in enumerate(KS):
        for mi, m in enumerate(M_UNION):
            for ni, n in enumerate(M_UNION):
                cnt = 0
                for p, t in small:
                    if (
                        t % m == 0
                        and t % n == 0
                        and pow(4, t // m, p) == 1
                        and pow(k, t // n, p) == 1
                    ):
                        cnt += 1
                checked += 1
                diff = cnt - main_snapshot_1000[ki][mi][ni]
                if diff:
                    max_abs_diff = max(max_abs_diff, abs(diff))
                assert diff == 0, (k, m, n, cnt, main_snapshot_1000[ki][mi][ni])
    return {"pairs_checked_k_times_mn": checked, "max_abs_diff": max_abs_diff,
            "all_match": max_abs_diff == 0}


# ---------------------------------------------------------------------------

def main() -> None:
    t_all = time.time()
    timings = {}
    s1_present = S1_PATH.exists()

    t0 = time.time()
    primes = primes_upto(X_MAX)
    timings["sieve_primes_up_to_1e7_s"] = round(time.time() - t0, 3)

    pi_info = {}
    for X in CHECKPOINTS:
        pi_all = bisect_right(primes, X)
        pi_info[X] = {"pi_all": pi_all, "pi_odd": pi_all - 1,
                      "pi_known": KNOWN_PI[X], "match": pi_all == KNOWN_PI[X]}
        assert pi_info[X]["match"], (X, pi_all, KNOWN_PI[X])

    t0 = time.time()
    validate_masks()
    timings["mask_validation_t_le_5000_s"] = round(time.time() - t0, 3)

    t0 = time.time()
    level_snaps = main_level_pass(primes)
    timings["main_level_pass_s"] = round(time.time() - t0, 3)
    print(f"main level pass done ({timings['main_level_pass_s']}s)", flush=True)

    t0 = time.time()
    fin_snaps = finpass_direct_pass(primes)
    timings["finpass_direct_pass_s"] = round(time.time() - t0, 3)
    print(f"finpass direct pass done ({timings['finpass_direct_pass_s']}s)",
          flush=True)

    t0 = time.time()
    brute_val = brute_level_at_1000(primes, level_snaps[1000])
    timings["brute_validation_at_1000_s"] = round(time.time() - t0, 3)
    print(f"brute validation at X=1000: {brute_val}", flush=True)

    # Inclusion--exclusion sums and per-checkpoint assembly.
    req_idx = [UNION_INDEX[m] for m in M_REQ]
    subsets_by_y0 = {
        y0: subsets_rad_sign([q for q in PRIMES_LE13 if q <= y0]) for y0 in Y0S
    }
    per_k = {str(k): {"checkpoints": {}} for k in KS}
    identity_all_exact = True
    max_trunc_abs_diff_at_1e7 = 0
    for ki, k in enumerate(KS):
        for X in CHECKPOINTS:
            pi_all = pi_info[X]["pi_all"]
            pi_odd = pi_info[X]["pi_odd"]
            mat = level_snaps[X][ki]
            c_req_odd = [[mat[mi][ni] / pi_odd for ni in req_idx] for mi in req_idx]
            c_req_all = [[mat[mi][ni] / pi_all for ni in req_idx] for mi in req_idx]
            fin_counts = fin_snaps[X][ki]
            ie = {}
            for yi, y0 in enumerate(Y0S):
                subs = subsets_by_y0[y0]
                s_full = 0
                s_trunc = 0
                for rad4, s4 in subs:
                    i4 = UNION_INDEX[rad4]
                    row = mat[i4]
                    in_req4 = rad4 in M_REQ_SET
                    for radk, sk in subs:
                        term = s4 * sk * row[UNION_INDEX[radk]]
                        s_full += term
                        if in_req4 and radk in M_REQ_SET:
                            s_trunc += term
                fin_c = fin_counts[yi]
                diff_full = s_full - fin_c
                if diff_full != 0:
                    identity_all_exact = False
                diff_trunc = s_trunc - fin_c
                if X == 10**7:
                    max_trunc_abs_diff_at_1e7 = max(
                        max_trunc_abs_diff_at_1e7, abs(diff_trunc))
                ie[str(y0)] = {
                    "sum_full_radical_levelcounts": s_full,
                    "finpass_direct_count": fin_c,
                    "diff_full_minus_finpass": diff_full,
                    "delta_emp_odd_denom": s_full / pi_odd,
                    "delta_emp_all_denom": s_full / pi_all,
                    "sum_truncated_to_required_mn": s_trunc,
                    "diff_truncated_minus_finpass": diff_trunc,
                    "target_delta_k2_from_task_context": TARGET_DELTA_K2[k],
                    "delta_emp_odd_minus_target_delta_k2":
                        s_full / pi_odd - TARGET_DELTA_K2[k],
                    "terms_full_radical_pairs": len(subs) * len(subs),
                }
            per_k[str(k)]["checkpoints"][str(X)] = {
                "X": X,
                "pi_all": pi_all,
                "pi_odd": pi_odd,
                "level_count_union_matrix_rows_m_cols_n_in_union_order":
                    [row[:] for row in mat],
                "empirical_c_required_odd_denom_matrix_rows_m_cols_n_in_required_order":
                    c_req_odd,
                "empirical_c_required_all_denom_matrix_rows_m_cols_n_in_required_order":
                    c_req_all,
                "finpass_direct_counts_by_y0":
                    {str(y0): fin_counts[yi] for yi, y0 in enumerate(Y0S)},
                "inclusion_exclusion_by_y0": ie,
            }
        # Convergence of empirical c over required pairs.
        conv = {}
        abs_changes_last = []
        for ri, m in enumerate(M_REQ):
            for rj, n in enumerate(M_REQ):
                cs = {
                    str(X): per_k[str(k)]["checkpoints"][str(X)][
                        "empirical_c_required_odd_denom_matrix_rows_m_cols_n_in_required_order"
                    ][ri][rj]
                    for X in CHECKPOINTS
                }
                key = f"{m},{n}"
                conv[key] = {
                    "c_odd_by_checkpoint": cs,
                    "abs_change_1e6_to_1e7": abs(cs["10000000"] - cs["1000000"]),
                    "abs_change_1e4_to_1e7": abs(cs["10000000"] - cs["10000"]),
                }
                abs_changes_last.append(conv[key]["abs_change_1e6_to_1e7"])
        per_k[str(k)]["convergence_required_pairs"] = conv
        per_k[str(k)]["convergence_summary_required_pairs"] = {
            "n_required_pairs": len(M_REQ) * len(M_REQ),
            "max_abs_change_c_1e6_to_1e7": max(abs_changes_last),
            "mean_abs_change_c_1e6_to_1e7":
                sum(abs_changes_last) / len(abs_changes_last),
        }
        # delta^emp(y0) sequence at X=10^7 (odd denominator), vs target.
        per_k[str(k)]["delta_emp_at_1e7"] = {
            str(y0): per_k[str(k)]["checkpoints"]["10000000"][
                "inclusion_exclusion_by_y0"][str(y0)]["delta_emp_odd_denom"]
            for y0 in Y0S
        }
        print(f"k={k}: delta_emp(1e7) by y0=" +
              ", ".join(f"{y0}:{per_k[str(k)]['delta_emp_at_1e7'][str(y0)]:.5f}"
                        for y0 in Y0S) +
              f" target={TARGET_DELTA_K2[k]}", flush=True)

    assert identity_all_exact, "full inclusion--exclusion identity failed"
    assert brute_val["all_match"]

    verdict = (
        "[identity exact] FinPass(k,X,y0) == sum_{S4,Sk subseteq primes<=y0} "
        "(-1)^(|S4|+|Sk|) levelCountFour(k,X,rad(S4),rad(Sk)) held EXACTLY "
        "(integer equality, diff 0) at every k in {36,18,10,6}, every "
        "checkpoint X in {10^3,10^4,10^5,10^6,10^7}, and every "
        "y0 in {3,5,7,11,13} (100 combinations), with FinPass counted by an "
        "independent literal pass.  Empirical c_{m,n} table is in the JSON "
        "(odd-prime denominator; all-prime denominator matrices also stored "
        "for M_req) and in PHASE43_SPLIT_DATA.md at X=10^7.  Caveat, recorded "
        "in the JSON: the sum truncated to rad in M_req only is NOT exact "
        f"for y0>=5 (max |truncated-FinPass| at X=10^7 is "
        f"{max_trunc_abs_diff_at_1e7} counts); the full radical sum above "
        "is the exact identity.  S1 theory file present at runtime: "
        f"{s1_present}; if absent, no 1/[K:Q] comparison is made (per task)."
    )

    timings["total_s"] = round(time.time() - t_all, 3)
    results = {
        "phase": 43,
        "role": "S2 Split-Density Computer",
        "task": "levelCountFour(X,m,n) for k in {36,18,10,6} and required "
                "levels M_req at checkpoints up to 10^7; empirical "
                "c_{m,n}(X)=levelCount/pi_odd(X) and convergence; "
                "delta^emp(y0) by inclusion--exclusion vs direct FinPass "
                "counts, exact identity check; 1/[K:Q] comparison only if "
                "S1 theory file present.",
        "definitions_lean": "ProofGen/Erdos479/Phase41UB.lean:135-138 "
                            "levelCountFour; :354-359 finPassFour.",
        "ks": KS,
        "checkpoints": CHECKPOINTS,
        "y0s": Y0S,
        "primes_le_13": PRIMES_LE13,
        "m_odd_squarefree_le_30": M_ODD_SQF30,
        "m_even_set_requested": M_EVEN_SET,
        "m_required_order": M_REQ,
        "rad13_values_order": RAD13,
        "m_union_order": M_UNION,
        "target_delta_k2_from_task_context":
            {str(k): v for k, v in TARGET_DELTA_K2.items()},
        "s1_theory_present_at_runtime": s1_present,
        "s1_theory_path_checked": str(S1_PATH),
        "python_version": sys.version.split()[0],
        "method": {
            "sieve": "bytearray slice sieve for primes <= 10^7",
            "divisibility_masks": "one math.gcd(t,L) per prime, L=prod "
                                  "[2,3,5,7,11,13,17,19,23,29]; precomputed "
                                  "1024-mask table of union levels dividing t; "
                                  "validated vs brute force for t<=5000",
            "main_level_pass": "per odd prime: pow(4,t//m,p) for m|t in union; "
                               "pow(k,t//n,p) for n|t with exact shortcut "
                               "pow(k,t,p)!=1 => all zero; pair increments; "
                               "checkpoint snapshots in one pass",
            "finpass_direct_pass": "separate literal pass: pow(4,t,p), "
                                   "pow(k,t,p), per prime ell<=13 with ell|t "
                                   "pow(4,t//ell,p) and pow(k,t//ell,p) bad "
                                   "tests, no bad ell<=y0",
            "brute_validation": "literal per-(p,m,n) levelCountFour at "
                                "X=1000 for all union pairs x all k vs main "
                                "snapshot",
            "inclusion_exclusion": "full sum over all subset radicals of "
                                   "primes<=y0 (rad up to prod primes<=y0); "
                                   "M_req-truncated sum also recorded",
            "denominators": "primary pi_odd(X)=pi_all(X)-1 (odd primes, the "
                            "sampling frame of levelCountFour); pi_all "
                            "matrices for M_req also stored",
        },
        "pi_validation": {str(X): pi_info[X] for X in CHECKPOINTS},
        "mask_validation": {"tested_t_up_to": 5000, "all_match": True},
        "brute_validation_at_1000": brute_val,
        "identity_full_sum_exact_all_combinations": identity_all_exact,
        "max_abs_truncated_required_diff_at_1e7": max_trunc_abs_diff_at_1e7,
        "per_k": per_k,
        "verdict": verdict,
        "runtime_seconds": timings,
    }
    with open(OUT_PATH, "w") as f:
        json.dump(results, f, indent=1)
    print(f"wrote {OUT_PATH} (total {timings['total_s']}s, "
          f"identity_exact={identity_all_exact}, "
          f"brute_match={brute_val['all_match']}, "
          f"s1_present={s1_present})", flush=True)


if __name__ == "__main__":
    main()
