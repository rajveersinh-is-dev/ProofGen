#!/usr/bin/env python3
"""Phase 21 (S3) equidistribution proxy experiment, base 4, even k.

Question: is the error clause of HDPrimeHalf (Phase15HDBridge.lean:104-106),
    eventually  errSumFour k X <= (1/2) * mainFour k X,
plausible?  Direct computation of errFour is infeasible at scale: it needs
ALL prime divisors q > p of 4^p - k (full factorisation of a ~2p-bit integer)
and a sum over all Dirichlet characters mod d_p = ord_p(4).

Feasible proxy (this script).  For q <= Q (default Q = 10^6, as in Phase 17)
use the DLP marking sieve of Phase 17/18: for each odd prime q let
D_q = ord_q(4) and a_q(k) be defined by 4^{a_q(k)} == k (mod q) when k lies
in <4> mod q; then  q | 4^p - k  iff  p == a_q(k) (mod D_q).  Sweeping these
congruences over the admissible primes p <= X (default X = 10^5) gives, for
each admissible p, the truncated divisor set
    B_Q(p) = {q prime <= Q : q | 4^p-k, q > p, q not dividing d_p},
    omega_Q(p) = |B_Q(p)|,   nu_Q(p) = #{q in B_Q(p) : q == a_p (mod d_p)},
    main_Q(p)  = omega_Q(p) / phi(d_p),
where a_p is the discrete log 4^{a_p} == k (mod p), gcd(a_p, d_p) = 1.
Applying the SAME finite character orthogonality to the truncated set gives
the exact identity (truncated analogue of mainTermFour_sub_errFour_le)
    nu_Q(p) - main_Q(p)
      = (1/phi(d_p)) * sum_{chi != 1 (mod d_p)} chi(a_p)^{-1} T_Q,p(chi),
    T_Q,p(chi) = sum_{q in B_Q(p)} chi(q mod d_p),
hence the RIGOROUS truncated bounds
    |nu_Q(p) - main_Q(p)| <= err_Q(p)
      := (1/phi(d_p)) * sum_{chi != 1} |T_Q,p(chi)|,
and, by Parseval (sum_chi |T_chi|^2 = phi * sum_b N_b^2, N_b the class
counts of B_Q(p) mod d_p),
    err_Q(p) >= sqrt(max(phi*sum_b N_b^2 - omega_Q^2, 0)) / phi  =: L2lb_Q(p)
              >= sqrt(max(phi*omega_Q - omega_Q^2, 0)) / phi.
So  DevRatio_Q := sum_p |nu_Q-main_Q| / sum_p main_Q  and
    L2Ratio_Q  := sum_p L2lb_Q(p)      / sum_p main_Q
are rigorously <= errSum_Q/mainSum_Q for the TRUNCATED problem.  They are
reported as a [COMPUTED lower-bound proxy] for the full errSum/mainSum
ratio: the full divisor set adds the prime factors > Q of the cofactor of
4^p-k (at least one, by the rem>1 test below), which change omega, nu and
err simultaneously, so DevRatio_Q is NOT a rigorous lower bound for the
full ratio.  See PHASE21_EQUIDISTRIBUTION_AUDIT.md SS2 for the caveats and
for the L2 obstruction to the full err<=main/2 clause.

omega_lb(p) (Phase 17 rigorous lower bound for the true omega(p)):
    omega_lb = omega_Q(p) + 1_{rem > 1},
where rem is 4^p-k after removing 2 (exact v2 = v2(k) for even k) and every
sieve hit q <= Q with its exact exponent (successive powmod valuation
tests).  If the trial part T satisfies bit_length(T) < bit_length(4^p-k)
then T | 4^p-k and T < 4^p-k, hence rem > 1 (a proper divisor of N is
<= N/2).  This reproduces Phase 17's main_lower_bound for p <= 10^5
(cross-checked against the Phase 17 JSON when present).

Also reported: the Q' = 10^5 truncation of the same hit lists (sensitivity
in Q), phi(d_p)-bucket breakdowns, nu_Q/omega_Q distributions, and the
relative-class distribution of hits: for q in B_Q(p) the unit
u = q * a_p^{-1} mod d_p (u == 1 iff q is a hit) and its multiplicative
order mod d_p.

Defaults: X = 10^5, Q = 10^6, k in {18, 36, 10} (even, Phase 17 tracks).
Standard library only.  Exit code nonzero iff an internal verification
fails (admissible a_p, DLP hit powmod, direct-trial cross-check).
"""
from __future__ import annotations

import argparse
import json
import math
import time
from collections import Counter
from pathlib import Path

KS_DEFAULT = [18, 36, 10]
XMAX_DEFAULT = 100_000
QMAX_DEFAULT = 1_000_000
QCUT_DEFAULT = 100_000
CHECKPOINTS_DEFAULT = [1_000, 10_000, 50_000, 100_000]
DIRECT_D_LIMIT = 256          # below: enumerate <4> mod q directly
VALUATION_CAP = 64
CROSSCHECK_P_MAX = 500
PHI_BUCKETS = [(1, 2), (3, 10), (11, 100), (101, 1000), (1001, 10000), (10001, 10**18)]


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


def bsgs_multi(base: int, targets: dict[int, int], mod: int, d: int) -> dict[int, int]:
    """{k: smallest a in [0,d): base^a == target_k (mod mod)} for existing."""
    if d == 1:
        return {k: 0 for k, t in targets.items() if t % mod == 1}
    m = math.isqrt(d) + 1
    baby: dict[int, int] = {}
    val = 1
    for j in range(m):
        if val not in baby:
            baby[val] = j
        val = val * base % mod
    inv_factor = pow(pow(base, m, mod), mod - 2, mod)
    out: dict[int, int] = {}
    for k, t in targets.items():
        h = t % mod
        if h == 0 or pow(h, d, mod) != 1:
            continue  # target not in <base> (subgroup of order d)
        cur = h
        found = None
        for i in range(m + 1):
            j = baby.get(cur)
            if j is not None:
                cand = i * m + j
                if cand < d and pow(base, cand, mod) == h:
                    found = cand
                    break
            cur = cur * inv_factor % mod
        if found is not None:
            out[k] = found
    return out


# ------------------------------------------------------------- admissible set
def compute_admissible(xmax: int, primes_all: list[int], ks: list[int], failures: list[str]):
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


# ------------------------------------------------------------- DLP solutions
def compute_dlp_solutions(trial_limit: int, primes_all: list[int], ks: list[int], t0: float):
    """List of (q, D_q, {k: a_q(k)}) for odd primes q <= trial_limit with a solution."""
    out: list[tuple[int, int, dict[int, int]]] = []
    primes_trial = [q for q in primes_all if 3 <= q <= trial_limit]
    for qi, q in enumerate(primes_trial):
        if qi % 10000 == 0:
            print(f"  DLP precompute: {qi}/{len(primes_trial)} q={q} ({time.time()-t0:.1f}s)", flush=True)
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
            solutions = bsgs_multi(4, {k: k % q for k in ks}, q, D)
        if solutions:
            out.append((q, D, solutions))
    return out


def compute_trial_hits(xmax: int, solutions_all, adm_by_k, ks):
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


def crosscheck_direct(adm_by_k, hits, ks, trial_limit, p_max, failures):
    odd_primes = [q for q in sieve_primes(trial_limit) if q >= 3]
    checked = 0
    mismatches = []
    for k in ks:
        for rec in adm_by_k[k]:
            p = rec["p"]
            if p > p_max:
                continue
            checked += 1
            direct = [q for q in odd_primes if pow(4, p, q) == k % q]
            if direct != hits[k][p]:
                mismatches.append({"k": k, "p": p})
                failures.append(f"direct crosscheck mismatch k={k} p={p}")
    return {"checked_pairs": checked, "mismatch_count": len(mismatches)}


# ---------------------------------------------------------------- valuations
def q_valuation(p: int, k: int, q: int, cap: int) -> tuple[int, bool]:
    e = 0
    while e < cap:
        mod = q ** (e + 1)
        if pow(4, p, mod) == k % mod:
            e += 1
        else:
            break
    return e, (e >= cap)


def rem_gt_1(k: int, p: int, hit_qs: list[int]) -> tuple[bool | None, bool]:
    """(rem>1 or None if valuation capped, capped?).  Exact via trial part T."""
    if k % 2 != 0:
        return None, True  # v2 formula below is for even k (our ks are even)
    s = (k & -k).bit_length() - 1  # v2(k); hereands 2p > s on all our ranges
    T = 1 << s
    for q in hit_qs:
        e, capped = q_valuation(p, k, q, VALUATION_CAP)
        if capped:
            return None, True
        if e:
            T *= q ** e
    n_bits = 2 * p if k > 0 else 2 * p + 1  # bit_length(4^p - k), |k| << 4^p
    return (T.bit_length() < n_bits), False


def mult_order_unit(u: int, d: int, phi_d: int, primes_all: list[int]) -> int:
    if d <= 2:
        return 1
    u %= d
    order = phi_d
    for q, e in factor_small(phi_d, primes_all).items():
        for _ in range(e):
            if pow(u, order // q, d) == 1:
                order //= q
            else:
                break
    return order


# ------------------------------------------------------------------ records
def build_records(k: int, adm_recs, hits_k, qcut: int, primes_all, failures) -> list[dict]:
    records = []
    for rec in adm_recs:
        p, d, a, phi = rec["p"], rec["d"], rec["a"], rec["phi"]
        hit_qs = hits_k[p]
        for q in hit_qs:
            if pow(4, p, q) != k % q:
                failures.append(f"hit verification failed k={k} p={p} q={q}")
        reduced = [q for q in hit_qs if q > p and d % q != 0]
        omega_q = len(reduced)
        nu_q = sum(1 for q in reduced if q % d == a)
        main_q = omega_q / phi if phi else 0.0
        classes = Counter(q % d for q in reduced) if d > 1 else Counter({0: omega_q})
        sum_n2 = sum(c * c for c in classes.values())
        l2lb = math.sqrt(max(phi * sum_n2 - omega_q * omega_q, 0)) / phi if phi else 0.0
        # Qcut truncation of the same hit list
        reduced_c = [q for q in reduced if q <= qcut]
        omega_c = len(reduced_c)
        nu_c = sum(1 for q in reduced_c if q % d == a)
        main_c = omega_c / phi if phi else 0.0
        classes_c = Counter(q % d for q in reduced_c) if d > 1 else Counter({0: omega_c})
        sum_n2_c = sum(c * c for c in classes_c.values())
        l2lb_c = math.sqrt(max(phi * sum_n2_c - omega_c * omega_c, 0)) / phi if phi else 0.0
        # rigorous omega lower bound (Phase 17)
        rem_gt1, capped = rem_gt_1(k, p, hit_qs)
        omega_lb = omega_q + (1 if rem_gt1 else 0)
        # relative class orders for hits in B_Q(p): u = q * a^{-1} mod d
        rel_orders = []
        if d > 2 and math.gcd(a, d) == 1:
            ainv = pow(a, -1, d)
            for q in reduced:
                u = (q % d) * ainv % d
                rel_orders.append(mult_order_unit(u, d, phi, primes_all))
        records.append({
            "p": p, "d": d, "a": a, "phi": phi,
            "omega_q": omega_q, "nu_q": nu_q, "main_q": main_q,
            "dev_q": abs(nu_q - main_q), "l2lb_q": l2lb, "sum_n2": sum_n2,
            "omega_cut": omega_c, "nu_cut": nu_c, "main_cut": main_c,
            "dev_cut": abs(nu_c - main_c), "l2lb_cut": l2lb_c,
            "rem_gt_1": rem_gt1, "valuation_capped": capped,
            "omega_lb": omega_lb, "main_lb": omega_lb / phi if phi else 0.0,
            "rel_orders": rel_orders,
        })
    return records


def ratio(num: float, den: float):
    return (num / den) if den else None


def snapshot(records: list[dict], X: int) -> dict:
    recs = [r for r in records if r["p"] <= X]
    phi_buckets = []
    for lo, hi in PHI_BUCKETS:
        sub = [r for r in recs if lo <= r["phi"] <= hi]
        if not sub:
            continue
        phi_buckets.append({
            "phi_range": [lo, hi if hi < 10**17 else None],
            "count": len(sub),
            "S": sum(1.0 / r["phi"] for r in sub),
            "main_q": sum(r["main_q"] for r in sub),
            "main_lb": sum(r["main_lb"] for r in sub),
            "nu_q": sum(r["nu_q"] for r in sub),
            "dev_q": sum(r["dev_q"] for r in sub),
            "l2lb_q": sum(r["l2lb_q"] for r in sub),
            "dev_over_main_q": ratio(sum(r["dev_q"] for r in sub), sum(r["main_q"] for r in sub)),
            "l2_over_main_q": ratio(sum(r["l2lb_q"] for r in sub), sum(r["main_q"] for r in sub)),
        })
    rel_counter = Counter()
    for r in recs:
        for o in r["rel_orders"]:
            rel_counter[o] += 1
    main_q = sum(r["main_q"] for r in recs)
    main_lb = sum(r["main_lb"] for r in recs)
    main_cut = sum(r["main_cut"] for r in recs)
    return {
        "X": X,
        "adm_count": len(recs),
        "S": sum(1.0 / r["phi"] for r in recs),
        "phi_median": sorted(r["phi"] for r in recs)[len(recs) // 2] if recs else None,
        "phi_min": min((r["phi"] for r in recs), default=None),
        "main_q": main_q,
        "main_lb": main_lb,
        "main_cut_q1e5": main_cut,
        "nu_q_sum": sum(r["nu_q"] for r in recs),
        "nu_cut_sum": sum(r["nu_cut"] for r in recs),
        # task proxy: [COMPUTED lower-bound proxy] for truncated err/main
        "dev_q_sum": sum(r["dev_q"] for r in recs),
        "dev_over_main_q": ratio(sum(r["dev_q"] for r in recs), main_q),
        "dev_over_main_lb": ratio(sum(r["dev_q"] for r in recs), main_lb),
        "dev_cut_over_main_cut": ratio(sum(r["dev_cut"] for r in recs), main_cut),
        "l2lb_q_sum": sum(r["l2lb_q"] for r in recs),
        "l2_over_main_q": ratio(sum(r["l2lb_q"] for r in recs), main_q),
        "l2_cut_over_main_cut": ratio(sum(r["l2lb_cut"] for r in recs), main_cut),
        "sum_sqrt_main_lb": sum(math.sqrt(r["main_lb"]) for r in recs if r["main_lb"] > 0),
        "sqrtmainlb_over_main_lb": ratio(
            sum(math.sqrt(r["main_lb"]) for r in recs if r["main_lb"] > 0), main_lb),
        "sum_n2": sum(r["sum_n2"] for r in recs),
        "sum_omega_q": sum(r["omega_q"] for r in recs),
        "sum_omega_q_sq_over_phi": sum(r["omega_q"] ** 2 / r["phi"] for r in recs if r["phi"]),
        "nu_q_distribution": {
            "0": sum(1 for r in recs if r["nu_q"] == 0),
            "1": sum(1 for r in recs if r["nu_q"] == 1),
            "2": sum(1 for r in recs if r["nu_q"] == 2),
            ">=3": sum(1 for r in recs if r["nu_q"] >= 3),
        },
        "omega_q_distribution": {
            "0": sum(1 for r in recs if r["omega_q"] == 0),
            "1": sum(1 for r in recs if r["omega_q"] == 1),
            "2": sum(1 for r in recs if r["omega_q"] == 2),
            "3": sum(1 for r in recs if r["omega_q"] == 3),
            ">=4": sum(1 for r in recs if r["omega_q"] >= 4),
        },
        "max_main_q": max((r["main_q"] for r in recs), default=0.0),
        "max_main_lb": max((r["main_lb"] for r in recs), default=0.0),
        "count_main_lb_ge_1": sum(1 for r in recs if r["main_lb"] >= 1),
        "count_main_lb_ge_half": sum(1 for r in recs if r["main_lb"] >= 0.5),
        "count_main_q_ge_1": sum(1 for r in recs if r["main_q"] >= 1),
        "rem_gt_1_count": sum(1 for r in recs if r["rem_gt_1"]),
        "valuation_capped_count": sum(1 for r in recs if r["valuation_capped"]),
        "rel_class_order_counts": {
            "order_1_hits": rel_counter.get(1, 0),
            "order_2": rel_counter.get(2, 0),
            "order_3_to_10": sum(v for o, v in rel_counter.items() if 3 <= o <= 10),
            "order_gt_10": sum(v for o, v in rel_counter.items() if o > 10),
            "total_reduced_hits_with_order": sum(rel_counter.values()),
        },
        "phi_buckets": phi_buckets,
    }


def phase17_crosscheck(records_by_k, ks, xmax, path17: Path):
    if not path17.exists():
        return {"available": False}
    data = json.loads(path17.read_text(encoding="utf-8"))
    out = {"available": True, "per_k": {}}
    for k in ks:
        recs17 = {r["p"]: r for r in data["per_k"][str(k)]["records"] if r["p"] <= xmax}
        mine = {r["p"]: r for r in records_by_k[k]}
        common = sorted(set(recs17) & set(mine))
        mism = {"omega_trial": 0, "nu_trial": 0, "omega_lb": 0, "phi": 0}
        examples = []
        for p in common:
            a, b = mine[p], recs17[p]
            diffs = []
            if a["omega_q"] != b["omega_trial"]:
                mism["omega_trial"] += 1; diffs.append("omega_trial")
            if a["nu_q"] != b["nu_trial"]:
                mism["nu_trial"] += 1; diffs.append("nu_trial")
            if a["omega_lb"] != b["omega_lb"]:
                mism["omega_lb"] += 1; diffs.append("omega_lb")
            if a["phi"] != b["phi_d"]:
                mism["phi"] += 1; diffs.append("phi")
            if diffs and len(examples) < 10:
                examples.append({"p": p, "diffs": diffs,
                                   "mine": [a["omega_q"], a["nu_q"], a["omega_lb"], a["phi"]],
                                   "phase17": [b["omega_trial"], b["nu_trial"], b["omega_lb"], b["phi_d"]]})
        out["per_k"][str(k)] = {
            "common_p": len(common), "mismatches": mism,
            "note_omega_lb": ("mine is omega_trial+1_{rem>1} always; Phase 17 uses the true "
                              "omega when its bounded Pollard path completes (p<=10000), so "
                              "omega_lb mismatches are expected exactly at complete cases"),
            "examples": examples,
        }
    return out


# --------------------------------------------------------------------- main
def main() -> int:
    ap = argparse.ArgumentParser(description="Phase 21 equidistribution proxy (base 4).")
    ap.add_argument("--xmax", type=int, default=XMAX_DEFAULT)
    ap.add_argument("--trial-limit", type=int, default=QMAX_DEFAULT)
    ap.add_argument("--qcut", type=int, default=QCUT_DEFAULT)
    ap.add_argument("--ks", type=int, nargs="+", default=KS_DEFAULT)
    ap.add_argument("--crosscheck-p-max", type=int, default=CROSSCHECK_P_MAX)
    ap.add_argument("--no-phase17-crosscheck", action="store_true")
    ap.add_argument("--out", type=Path, default=None)
    args = ap.parse_args()

    t0 = time.time()
    ks = args.ks
    xmax, trial_limit, qcut = args.xmax, args.trial_limit, args.qcut
    checkpoints = [c for c in CHECKPOINTS_DEFAULT if c <= xmax]
    if not checkpoints or checkpoints[-1] != xmax:
        checkpoints.append(xmax)
    out_path = args.out or (Path(__file__).resolve().parent / "phase21_equidistribution_proxy.json")
    path17 = Path(__file__).resolve().parents[2] / "research" / "phase17" / "computational" / "phase17_hd_divergence2.json"

    print(f"Phase21 proxy: ks={ks} X={xmax} Q={trial_limit} Qcut={qcut}", flush=True)
    primes_all = sieve_primes(max(xmax, trial_limit))
    failures: list[str] = []
    adm_by_k = compute_admissible(xmax, primes_all, ks, failures)
    for k in ks:
        print(f"k={k}: admissible <= {xmax}: {len(adm_by_k[k])} ({time.time()-t0:.1f}s)", flush=True)

    solutions_all = compute_dlp_solutions(trial_limit, primes_all, ks, t0)
    print(f"DLP done: {len(solutions_all)} q with solutions ({time.time()-t0:.1f}s)", flush=True)
    hits = compute_trial_hits(xmax, solutions_all, adm_by_k, ks)
    print(f"sweep done ({time.time()-t0:.1f}s)", flush=True)

    cross = crosscheck_direct(adm_by_k, hits, ks, trial_limit, args.crosscheck_p_max, failures)
    print(f"direct cross-check: {cross} ({time.time()-t0:.1f}s)", flush=True)

    records_by_k: dict[int, list[dict]] = {}
    per_k: dict[str, dict] = {}
    for k in ks:
        recs = build_records(k, adm_by_k[k], hits[k], qcut, primes_all, failures)
        records_by_k[k] = recs
        snaps = [snapshot(recs, X) for X in checkpoints]
        per_k[str(k)] = {"checkpoints": snaps, "final": snaps[-1]}
        f = snaps[-1]
        print(f"k={k}: final X={xmax} adm={f['adm_count']} S={f['S']:.6f} "
              f"MainQ={f['main_q']:.6f} MainLb={f['main_lb']:.6f} nuQ={f['nu_q_sum']} "
              f"Dev/MainQ={f['dev_over_main_q']} L2/MainQ={f['l2_over_main_q']} "
              f"({time.time()-t0:.1f}s)", flush=True)

    xcheck17 = ({"available": False, "skipped": True} if args.no_phase17_crosscheck
                else phase17_crosscheck(records_by_k, ks, xmax, path17))
    if xcheck17.get("available"):
        print(f"Phase17 cross-check done ({time.time()-t0:.1f}s)", flush=True)

    payload = {
        "parameters": {
            "ks": ks, "xmax": xmax, "trial_limit_Q": trial_limit, "qcut": qcut,
            "checkpoints": checkpoints, "direct_d_limit": DIRECT_D_LIMIT,
            "crosscheck_p_max": args.crosscheck_p_max,
            "definitions": {
                "P_k": "odd primes p not dividing k with ord_p(k)=ord_p(4)",
                "d_p": "ord_p(4)", "a_p": "0<=a<d_p with 4^a==k (mod p)",
                "B_Q(p)": "prime q<=Q, q>p, q|4^p-k, q not dividing d_p",
                "omega_Q_nu_Q_main_Q": "truncated counts/main term (see docstring)",
                "dev_q": "|nu_Q - main_Q| <= err_Q(p) (truncated orthogonality)",
                "l2lb_q": "sqrt(max(phi*sum_b N_b^2-omega_Q^2,0))/phi <= err_Q(p) (Parseval)",
                "omega_lb": "omega_Q + 1_{rem>1} <= true omega(p) (Phase 17)",
                "label": "[COMPUTED lower-bound proxy] for truncated err/main; NOT a rigorous lower bound for the full errFour ratio",
            },
        },
        "run_info": {
            "runtime_seconds": round(time.time() - t0, 3),
            "direct_crosscheck": cross,
            "inconsistencies": len(failures),
            "failure_notes_sample": failures[:50],
        },
        "phase17_crosscheck": xcheck17,
        "per_k": per_k,
    }
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(payload, indent=1) + "\n", encoding="utf-8")
    print(f"JSON written to {out_path} ({time.time()-t0:.1f}s)", flush=True)
    print(f"inconsistencies: {len(failures)}", flush=True)
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
