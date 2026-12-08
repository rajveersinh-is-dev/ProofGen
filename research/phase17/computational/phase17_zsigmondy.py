#!/usr/bin/env python3
"""Phase 17 (S5) Zsigmondy-route experiment, base 4, even k.

For each k in {18, 36, 10, -30} and admissible primes
  P_k = {p prime, p > 2, p does not divide k, ord_p(k) = ord_p(4)},
put d_p = ord_p(4), N_p = 4^p - k, and
  omega(p) = #{prime q | N_p : q > p}.
(q not dividing d_p is redundant for admissible p, since d_p | (p-1)/2 < p < q.)

For every odd prime q | N_p (then automatically q does not divide k or 4),
with e_q = ord_q(4), the order formula ord_q(k) = e_q / gcd(e_q, p) partitions
the divisors into exactly two types:

  type A (admissible-type):  p does not divide e_q, gcd(e_q, p) = 1,
                            ord_q(k) = e_q, i.e. q in P_k;
  type B (1 mod p type):     p divides e_q, ord_q(k) = e_q / p,
                            p | q-1 (so q == 1 mod p and q >= 2p+1 > p).

This script counts, for admissible p <= XMAX (default 200000), the
trial-visible prime divisors q of N_p with p < q <= TRIAL_LIMIT
(default 10^6), split by type A / type B, and in addition records whether
each of the classes holds for that p.  Trial divisors are found by the
DLP sieve: for each odd prime q <= TRIAL_LIMIT and each k, solve
4^a == k (mod q) once (direct enumeration of <4> for small ord_q(4),
baby-step giant-step otherwise, with the membership certificate
k^{e_q} == 1 mod q used to skip non-members); then
q | 4^p - k  iff  p == a (mod e_q), so admissible p in that arithmetic
progression are marked in one sweep.  Every reported hit is re-verified
with pow(4, p, q) == k % q, every trial type-A/B classification is
re-verified by an independent order computation ord_q(k), and the sieve
is cross-checked against direct powmod trial division for admissible
p <= CROSSCHECK_P_MAX.

As in Phase 16, the found trial primes (and 2) are divided out of N_p
exactly.  If the cofactor rem > 1 then rem (all of whose prime factors
exceed TRIAL_LIMIT >= p) has a prime factor q > p counted by the true
omega(p) but invisible to trial division; its type is NOT determined
here.  omega_lb(p) = #{trial q > p} + 1_{rem > 1} (when TRIAL_LIMIT >= p)
is therefore a rigorous lower bound for true omega(p), and
omega_lb(p) = 0 implies omega(p) = 0.  If rem == 1 the factorisation is
complete at the trial level and the trial count is the true omega(p).

Standard library only.  Exit code is nonzero iff any internal
verification fails.
"""
from __future__ import annotations

import argparse
import json
import math
import time
from pathlib import Path

KS: list[int] = [18, 36, 10, -30]
DEFAULT_XMAX = 200_000
DEFAULT_TRIAL_LIMIT = 10 ** 6
DIRECT_E_LIMIT = 4096
DEFAULT_CROSSCHECK_P_MAX = 200
BUCKETS: list[tuple[int, int]] = [
    (0, 1000), (1001, 5000), (5001, 20000),
    (20001, 50000), (50001, 100000), (100001, 200000),
]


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
    adm_by_k: dict[int, list[dict]] = {k: [] for k in ks}
    failures: list[str] = []
    primes_le = [p for p in primes_all if 2 < p <= xmax]
    fac_pm1 = {p: factor_small(p - 1, primes_all) for p in primes_le}
    ord4_by_p = {p: order_mod_prime(4, p, fac_pm1[p]) for p in primes_le}
    for k in ks:
        for p in primes_le:
            if k % p == 0:
                continue
            d4 = ord4_by_p[p]
            if order_mod_prime(k % p, p, fac_pm1[p]) != d4:
                continue
            a = bsgs(4, k % p, p, d4)
            if a is None or pow(4, a, p) != k % p or math.gcd(a, d4) != 1:
                failures.append(f"a_p verification failed k={k} p={p} a={a} d={d4}")
                continue
            adm_by_k[k].append({"p": p, "d": d4, "a": a})
    return adm_by_k, failures


# ------------------------------------------------- trial-divisor sieve (DLP)
def compute_trial_hits(xmax: int, trial_limit: int, adm_by_k, primes_all, ks):
    """hits[k][p] = list of (q, e_q, alpha_q) with q odd prime <= trial_limit,
    q | 4^p - k, alpha_q the log_4(k) mod q in [0, e_q)."""
    hits: dict[int, dict[int, list[tuple[int, int, int]]]] = {
        k: {rec["p"]: [] for rec in adm_by_k[k]} for k in ks
    }
    adm_sets = {k: set(hits[k]) for k in ks}
    primes_trial = [q for q in sieve_primes(trial_limit) if q >= 3]
    n_q = len(primes_trial)
    for qi, q in enumerate(primes_trial):
        if qi % 10000 == 0:
            print(f"  trial sieve: q index {qi}/{n_q} (q={q})", flush=True)
        e_q = order_mod_prime(4, q, factor_small(q - 1, primes_all))
        solutions: dict[int, int] = {}
        if e_q <= DIRECT_E_LIMIT:
            table: dict[int, int] = {}
            val = 1
            for exp in range(e_q):
                if val not in table:
                    table[val] = exp
                val = val * 4 % q
            for k in ks:
                a = table.get(k % q)
                if a is not None:
                    solutions[k] = a
        else:
            m = math.isqrt(e_q) + 1
            baby: dict[int, int] = {}
            val = 1
            for j in range(m):
                if val not in baby:
                    baby[val] = j
                val = val * 4 % q
            inv_factor = pow(pow(4, m, q), q - 2, q)
            for k in ks:
                target = k % q
                if target == 0 or pow(target, e_q, q) != 1:
                    continue  # k not in the unique subgroup <4> of order e_q
                cur = target
                found = None
                for i in range(m + 1):
                    j = baby.get(cur)
                    if j is not None:
                        cand = i * m + j
                        if cand < e_q and pow(4, cand, q) == target:
                            found = cand
                            break
                    cur = cur * inv_factor % q
                if found is not None:
                    solutions[k] = found
        for k, alpha in solutions.items():
            if pow(4, alpha, q) != k % q:  # DLP solution certificate
                raise AssertionError(f"bad DLP solution k={k} q={q} alpha={alpha}")
            adm_set = adm_sets[k]
            hitlist = hits[k]
            start = alpha
            if start < 3:
                start += e_q * ((3 - start + e_q - 1) // e_q)
            for pcand in range(start, xmax + 1, e_q):
                if pcand in adm_set:
                    hitlist[pcand].append((q, e_q, alpha))
    return hits


def crosscheck_trial_hits(adm_by_k, hits, trial_limit, ks, crosscheck_p_max):
    if crosscheck_p_max <= 0:
        return {"checked_pairs": 0, "mismatches": []}
    odd_primes = [q for q in sieve_primes(trial_limit) if q >= 3]
    checked = 0
    mismatches: list[dict] = []
    for k in ks:
        for rec in adm_by_k[k]:
            p = rec["p"]
            if p > crosscheck_p_max:
                continue
            checked += 1
            direct = [q for q in odd_primes if pow(4, p, q) == k % q]
            sieve = [q for (q, _e, _a) in hits[k][p]]
            if direct != sieve:
                mismatches.append({"k": k, "p": p, "sieve": sieve, "direct": direct})
    return {"checked_pairs": checked, "mismatches": mismatches}


# ------------------------------------------------------------ classification
def empty_bucket() -> dict:
    return {
        "adm_count": 0,
        "p_with_trial_A": 0, "p_with_trial_B": 0,
        "p_with_both_trial": 0, "p_with_either_trial": 0,
        "p_with_neither_trial": 0,
        "p_with_rem_gt1": 0, "p_with_rem_eq1": 0,
        "p_with_rem_gt1_and_no_trial_divisor": 0,
        "omega_lb_ge1": 0, "omega_lb_zero": 0,
        "exact_omega_zero_count": 0,
        "trial_A_incidences": 0, "trial_B_incidences": 0,
        "trial_A_and_1modp": 0, "trial_A_not_1modp": 0,
        "trial_B_and_1modp": 0, "trial_B_not_1modp": 0,
    }


def process_k(k, adm_by_k_k, hits_k, primes_all, trial_limit, failures):
    buckets = {f"{lo}-{hi}": empty_bucket() for (lo, hi) in BUCKETS}
    overall = empty_bucket()
    bucket_of = {}
    for (lo, hi) in BUCKETS:
        for p in range(lo, hi + 1):
            bucket_of[p] = f"{lo}-{hi}"
    omega_lb_zero_ps: list[int] = []
    exact_omega_zero_ps: list[int] = []
    examples_a: list[dict] = []
    examples_b: list[dict] = []

    for rec in adm_by_k_k:
        p, d_p, a_p = rec["p"], rec["d"], rec["a"]
        hitlist = hits_k[p]
        # verify every hit directly
        for (q, _e, _alpha) in hitlist:
            if pow(4, p, q) != k % q:
                failures.append(f"hit verification failed k={k} p={p} q={q}")
        trial_reduced = []
        for (q, e_q, alpha_q) in hitlist:
            if q <= p:
                continue
            if d_p % q == 0:
                failures.append(f"q|d_p with q>p impossible k={k} p={p} q={q}")
            typ = "B" if e_q % p == 0 else "A"
            one_mod = ((q - 1) % p == 0)
            # independent dichotomy verification via ord_q(k)
            fac_qm1 = factor_small(q - 1, primes_all)
            ord_k = order_mod_prime(k % q, q, fac_qm1)
            expected = e_q // p if typ == "B" else e_q
            if ord_k != expected:
                failures.append(
                    f"dichotomy mismatch k={k} p={p} q={q} type={typ} "
                    f"e_q={e_q} ord_q(k)={ord_k}")
            if typ == "B" and not one_mod:
                failures.append(f"type B but q!=1 mod p k={k} p={p} q={q}")
            if typ == "A" and ord_k != e_q:
                failures.append(f"type A but q not admissible-type k={k} p={p} q={q}")
            trial_reduced.append({
                "q": q, "e_q": e_q, "alpha_q": alpha_q, "type": typ,
                "q_1mod_p": one_mod,
            })
        has_a = any(t["type"] == "A" for t in trial_reduced)
        has_b = any(t["type"] == "B" for t in trial_reduced)

        # exact cofactor after removing 2 and all trial hits
        rem = (1 << (2 * p)) - k
        c2 = 0
        while rem % 2 == 0:
            rem //= 2
            c2 += 1
        for (q, _e, _alpha) in hitlist:
            seen = 0
            while rem % q == 0:
                rem //= q
                seen += 1
            if seen == 0:
                failures.append(f"trial hit does not divide rem k={k} p={p} q={q}")
        rem_gt1 = rem > 1
        omega_trial = len(trial_reduced)
        extra = 1 if (rem_gt1 and trial_limit >= p) else 0
        omega_lb = omega_trial + extra
        exact_zero = (not rem_gt1) and omega_trial == 0
        if omega_lb == 0:
            omega_lb_zero_ps.append(p)
        if exact_zero:
            exact_omega_zero_ps.append(p)

        for agg in (overall, buckets[bucket_of[p]]):
            agg["adm_count"] += 1
            agg["p_with_trial_A"] += 1 if has_a else 0
            agg["p_with_trial_B"] += 1 if has_b else 0
            agg["p_with_both_trial"] += 1 if (has_a and has_b) else 0
            agg["p_with_either_trial"] += 1 if (has_a or has_b) else 0
            agg["p_with_neither_trial"] += 1 if not (has_a or has_b) else 0
            agg["p_with_rem_gt1"] += 1 if rem_gt1 else 0
            agg["p_with_rem_eq1"] += 0 if rem_gt1 else 1
            agg["p_with_rem_gt1_and_no_trial_divisor"] += (
                1 if (rem_gt1 and omega_trial == 0) else 0)
            agg["omega_lb_ge1"] += 1 if omega_lb >= 1 else 0
            agg["omega_lb_zero"] += 1 if omega_lb == 0 else 0
            agg["exact_omega_zero_count"] += 1 if exact_zero else 0
            for t in trial_reduced:
                if t["type"] == "A":
                    agg["trial_A_incidences"] += 1
                    agg["trial_A_and_1modp"] += 1 if t["q_1mod_p"] else 0
                    agg["trial_A_not_1modp"] += 0 if t["q_1mod_p"] else 1
                else:
                    agg["trial_B_incidences"] += 1
                    agg["trial_B_and_1modp"] += 1 if t["q_1mod_p"] else 0
                    agg["trial_B_not_1modp"] += 0 if t["q_1mod_p"] else 1

        for t in trial_reduced:
            entry = {"p": p, "d_p": d_p, "a_p": a_p, "q": t["q"],
                     "e_q": t["e_q"], "alpha_q": t["alpha_q"],
                     "q_1mod_p": t["q_1mod_p"]}
            if t["type"] == "A" and len(examples_a) < 15:
                examples_a.append(entry)
            elif t["type"] == "B" and len(examples_b) < 15:
                examples_b.append(entry)

    return {
        "summary": overall,
        "buckets": buckets,
        "omega_lb_zero_ps": omega_lb_zero_ps,
        "exact_omega_zero_ps": exact_omega_zero_ps,
        "examples_type_A": examples_a,
        "examples_type_B": examples_b,
    }


# --------------------------------------------------------------------- main
def main() -> int:
    ap = argparse.ArgumentParser(
        description="Phase 17 S5 Zsigmondy-route trial-divisor type census (base 4).")
    ap.add_argument("--xmax", type=int, default=DEFAULT_XMAX)
    ap.add_argument("--trial-limit", type=int, default=DEFAULT_TRIAL_LIMIT)
    ap.add_argument("--crosscheck-p-max", type=int, default=DEFAULT_CROSSCHECK_P_MAX)
    ap.add_argument("--out", type=Path, default=None)
    args = ap.parse_args()

    t0 = time.time()
    xmax, trial_limit = args.xmax, args.trial_limit
    out_path = args.out or (Path(__file__).resolve().parent / "phase17_zsigmondy.json")

    print(f"Phase17 S5 zsigmondy census: ks={KS} XMAX={xmax} "
          f"TRIAL_LIMIT={trial_limit}", flush=True)
    primes_all = sieve_primes(max(xmax, trial_limit))
    print(f"primes up to {max(xmax, trial_limit)}: {len(primes_all)} "
          f"({time.time() - t0:.1f}s)", flush=True)

    adm_by_k, failures = compute_admissible(xmax, primes_all, KS)
    for k in KS:
        print(f"k={k}: admissible count <= {xmax}: {len(adm_by_k[k])} "
              f"({time.time() - t0:.1f}s)", flush=True)

    print("trial-divisor DLP sieve over odd q <= trial_limit ...", flush=True)
    hits = compute_trial_hits(xmax, trial_limit, adm_by_k, primes_all, KS)
    print(f"trial sieve done ({time.time() - t0:.1f}s)", flush=True)

    cross = crosscheck_trial_hits(adm_by_k, hits, trial_limit, KS,
                                  args.crosscheck_p_max)
    if cross["mismatches"]:
        failures.append(f"trial sieve cross-check mismatches: {len(cross['mismatches'])}")
    print(f"cross-check: {cross['checked_pairs']} pairs, "
          f"{len(cross['mismatches'])} mismatches ({time.time() - t0:.1f}s)", flush=True)

    per_k = {}
    for k in KS:
        result = process_k(k, adm_by_k[k], hits[k], primes_all, trial_limit, failures)
        per_k[str(k)] = result
        s = result["summary"]
        print(f"k={k}: adm={s['adm_count']} withA={s['p_with_trial_A']} "
              f"withB={s['p_with_trial_B']} both={s['p_with_both_trial']} "
              f"neither_trial={s['p_with_neither_trial']} "
              f"omega_lb_zero={s['omega_lb_zero']} "
              f"A_inc={s['trial_A_incidences']} B_inc={s['trial_B_incidences']} "
              f"({time.time() - t0:.1f}s)", flush=True)

    payload = {
        "parameters": {
            "ks": KS,
            "xmax": xmax,
            "trial_limit": trial_limit,
            "direct_e_limit": DIRECT_E_LIMIT,
            "crosscheck_p_max": args.crosscheck_p_max,
            "buckets": [list(b) for b in BUCKETS],
            "definitions": {
                "P_k": "odd primes p not dividing k with ord_p(k) = ord_p(4)",
                "d_p": "ord_p(4)",
                "omega(p)": "#{prime q | 4^p-k : q>p} (q not dividing d_p redundant: d_p<p<q)",
                "type_A": "trial prime divisor q>p of 4^p-k with p not dividing "
                          "e_q=ord_q(4); equivalently gcd(e_q,p)=1, ord_q(k)=e_q, q in P_k",
                "type_B": "trial prime divisor q>p of 4^p-k with p dividing "
                          "e_q=ord_q(4); equivalently ord_q(k)=e_q/p and p|q-1",
                "trial_visible": "prime divisors q <= trial_limit only; prime "
                                 "divisors > trial_limit are invisible except for the "
                                 "rem>1 existence flag below",
                "omega_lb": "omega_trial + 1_{rem>1} when trial_limit>=p, where rem "
                            "is 4^p-k with 2 and all trial hits divided out; rigorous "
                            "lower bound for true omega(p), type of the large "
                            "cofactor prime factor(s) undetermined",
                "exact_omega_zero": "rem==1 and no trial divisor q>p; here the "
                                    "trial count equals the true omega(p)=0",
            },
        },
        "run_info": {
            "runtime_seconds": round(time.time() - t0, 3),
            "crosscheck": {"checked_pairs": cross["checked_pairs"],
                           "mismatch_count": len(cross["mismatches"]),
                           "mismatches_sample": cross["mismatches"][:10]},
            "inconsistencies": len(failures),
            "failure_notes": failures[:50],
        },
        "per_k": per_k,
    }
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(payload, indent=1) + "\n", encoding="utf-8")
    print(f"JSON written to {out_path} ({time.time() - t0:.1f}s total)", flush=True)
    print(f"inconsistencies: {len(failures)}", flush=True)
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
