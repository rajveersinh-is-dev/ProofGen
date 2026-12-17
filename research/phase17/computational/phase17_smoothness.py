#!/usr/bin/env python3
"""Phase 17 (S1) smoothness search: is omega(p) = 0 ever for admissible p?

Base 4, even k in {18, 36, 10, -30, -6, 50, 2}.  For an odd prime p not
dividing k put

  P_k = {p : ord_p(k) = ord_p(4)},   d_p = ord_p(4),
  a_p = log_4(k) mod p, i.e. the a in [0, d_p) with 4^a == k (mod p),
  omega(p) = #{prime q | 4^p - k : q > p, q does not divide d_p}.

Claim used throughout (omega(p) = 0 iff 4^p - k is p-smooth):
  d_p | p-1 (indeed d_p | (p-1)/2, since 4^((p-1)/2) = 2^(p-1) == 1 mod p),
  so d_p <= (p-1)/2 < p < q for every prime q > p, hence q cannot divide
  d_p.  The condition "q does not divide d_p" is therefore redundant for
  q > p, and omega(p) = 0 iff 4^p - k has NO prime factor > p, i.e. iff
  every prime factor of 4^p - k is <= p (4^p - k is p-smooth).

Method (no full factorization of 4^p - k is attempted):
  1. Admissible enumeration (reused/optimized from
     research/phase16/computational/phase16_hd_divergence.py): sieve odd
     primes p <= P_MAX, factor p-1 by trial division, compute d_p =
     ord_p(4) from that factorization, compute ord_p(k), and keep p iff
     p does not divide k, ord_p(k) = d_p, and -- via baby-step giant-step
     discrete log a_p = log_4(k) mod p -- gcd(a_p, d_p) = 1, verified by
     pow(4, a_p, p) == k % p.  (Given a BSGS solution a_p,
     ord_p(k) = d_p / gcd(a_p, d_p), so the order equality and the gcd
     condition are equivalent; both are checked, BSGS only on survivors
     of the cheap order test, exactly as in Phase 16.)
  2. DLP marking over odd primes q <= Q_MAX (Q_MAX >= P_MAX is enforced,
     so every prime <= p is in the marking universe for every p):
     for each such q with q not dividing k, compute D_q = ord_q(4) and
     a_{k,q} = log_4(k) mod q in [0, D_q) if it exists (direct subgroup
     enumeration when D_q <= DIRECT_D_LIMIT, else one shared BSGS baby
     table with per-k giant steps, after the subgroup-membership test
     pow(k, D_q, q) == 1).  Then q | 4^p - k iff p == a_{k,q} (mod D_q),
     so all admissible p hit by q are marked in one arithmetic-
     progression sweep.  Only marked q <= p are retained for stripping;
     the full marking for p <= CROSSCHECK_P_MAX is also retained for
     cross-validation.
  3. Stripping: N = 4^p - k = (1 << (2p)) - k as a Python int (N > 0 for
     every case here).  All factors of 2 are removed at once via the
     lowbit (v2(N) = bit_length(N & -N) - 1, then one shift), and every
     marked odd q <= p is divided out with multiplicity by exact
     divmod.  The remainder R satisfies: R == 1 iff 4^p - k is p-smooth
     iff omega(p) = 0; R > 1 iff omega(p) >= 1 (any prime divisor of R
     exceeds p, since every prime <= p dividing N was stripped, and any
     prime q | k, q odd, cannot divide N = 4^p - k because it would
     divide 4^p).  A marked q that fails to divide the remainder is an
     internal failure.
  4. Cross-validation: for every admissible p <= CROSSCHECK_P_MAX
     (default 5000) and every odd prime q <= Q_MAX, the DLP marking
     (both the full hit list and its q <= p part) is compared against
     the direct test pow(4, p, q) == k % q.

For nonsmooth p the record stores R.bit_length() and, only when
R.bit_length() <= MR_BIT_LIMIT (default 4096), the Miller-Rabin verdict
on R.  Miller-Rabin bases (fixed):
  * n < 2^64: {2, 325, 9375, 28178, 450775, 9780504, 1795265022}
    (deterministic for n < 2^64);
  * n < 3317044064679887385961981: first 13 prime bases 2..41
    (deterministic in this range);
  * larger n (still <= 2^4096 by the bit limit): first 16 prime bases
    2..53, a fixed strong probable-prime test, NOT a proven
    deterministic bound beyond the range above.
The MR verdict never affects the smooth/nonsmooth decision (that is
R == 1 vs R > 1); it is diagnostic only.

Standard library only, deterministic (no randomness).  Exit code is
nonzero iff any internal verification fails (a_p verification, DLP
subgroup/BSGS failures, marked-q strip failures, cross-check
mismatches) or Q_MAX < P_MAX.
"""
from __future__ import annotations

import argparse
import json
import math
import time
from pathlib import Path

KS: list[int] = [18, 36, 10, -30, -6, 50, 2]
DEFAULT_P_MAX = 200_000
DEFAULT_Q_MAX = 200_000
DEFAULT_CROSSCHECK_P_MAX = 5000
DEFAULT_MR_BIT_LIMIT = 4096
DEFAULT_DIRECT_D_LIMIT = 2048

FIRST16_PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
FIRST13_PRIMES = FIRST16_PRIMES[:13]
MR_BASES_LT_2_64 = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
MR_DETERMINISTIC_BOUND = 3_317_044_064_679_887_385_961_981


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


# --------------------------------------------------------------- Miller-Rabin
def is_prime_mr(n: int) -> bool:
    """Fixed-base Miller-Rabin; deterministic base sets as documented."""
    if n < 2:
        return False
    for q in FIRST16_PRIMES:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    if n < 2 ** 64:
        bases = MR_BASES_LT_2_64
    elif n < MR_DETERMINISTIC_BOUND:
        bases = FIRST13_PRIMES
    else:
        bases = FIRST16_PRIMES
    for a in bases:
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


# ------------------------------------------------------------- small factoring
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
def compute_admissible(pmax: int, primes_all: list[int], ks: list[int]):
    """Return (adm_by_k, failures). adm records: {p, d, a}, sorted by p."""
    adm_by_k: dict[int, list[dict]] = {k: [] for k in ks}
    failures: list[str] = []
    primes_le = [p for p in primes_all if 2 < p <= pmax]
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
                failures.append(
                    f"a_p verification failed k={k} p={p} a={a} d={d4}")
                continue
            adm_by_k[k].append({"p": p, "d": d4, "a": a})
    return adm_by_k, failures


# ------------------------------------------------------------- DLP marking
def compute_marking(pmax: int, qmax: int, adm_by_k: dict[int, list[dict]],
                    primes_all: list[int], ks: list[int],
                    direct_d_limit: int, crosscheck_p_max: int,
                    failures: list[str]):
    """Mark, for each admissible p, the odd primes q <= p with q | 4^p - k.

    Returns (hits_smooth, hits_all_small):
      hits_smooth[k][p]     = sorted odd primes q <= qmax with q <= p, q | 4^p-k
      hits_all_small[k][p]  = same without the q <= p restriction, p <= cc_max
    """
    hits_smooth: dict[int, dict[int, list[int]]] = {
        k: {rec["p"]: [] for rec in adm_by_k[k]} for k in ks
    }
    hits_all_small: dict[int, dict[int, list[int]]] = {
        k: {rec["p"]: [] for rec in adm_by_k[k] if rec["p"] <= crosscheck_p_max}
        for k in ks
    }
    adm_sets = {k: set(hits_smooth[k]) for k in ks}
    primes_q = [q for q in primes_all if 3 <= q <= qmax]
    n_q = len(primes_q)
    for qi, q in enumerate(primes_q):
        if qi % 5000 == 0:
            print(f"  DLP marking: q index {qi}/{n_q} (q={q})", flush=True)
        D = order_mod_prime(4, q, factor_small(q - 1, primes_all))
        solutions: dict[int, int] = {}
        if D <= direct_d_limit:
            table: dict[int, int] = {}
            val = 1
            for e in range(D):
                if val not in table:
                    table[val] = e
                val = val * 4 % q
            for k in ks:
                h = k % q
                if h == 0:
                    continue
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
                if found is None:
                    failures.append(
                        f"DLP marking: subgroup member with no BSGS log k={k} q={q}")
                else:
                    solutions[k] = found
        for k, a in solutions.items():
            adm_set = adm_sets[k]
            smooth_dict = hits_smooth[k]
            all_small = hits_all_small[k]
            start = a
            if start < 3:
                start += D * ((3 - start + D - 1) // D)
            for pcand in range(start, pmax + 1, D):
                if pcand in adm_set:
                    if q <= pcand:
                        smooth_dict[pcand].append(q)
                    if pcand <= crosscheck_p_max:
                        all_small[pcand].append(q)
    return hits_smooth, hits_all_small, primes_q


def crosscheck_marking(adm_by_k, hits_smooth, hits_all_small, ks,
                       primes_q, crosscheck_p_max):
    """Direct pow(4,p,q) == k%q test over all odd q, for adm. p <= cc_max."""
    checked = 0
    mismatches: list[dict] = []
    for k in ks:
        for rec in adm_by_k[k]:
            p = rec["p"]
            if p > crosscheck_p_max:
                continue
            checked += 1
            direct = [q for q in primes_q if pow(4, p, q) == k % q]
            direct_le_p = [q for q in direct if q <= p]
            if direct != hits_all_small[k][p] or direct_le_p != hits_smooth[k][p]:
                mismatches.append({
                    "k": k, "p": p,
                    "marking_all": hits_all_small[k][p], "direct_all": direct,
                    "marking_le_p": hits_smooth[k][p],
                    "direct_le_p": direct_le_p,
                })
    return {"checked_pairs": checked, "mismatch_count": len(mismatches),
            "mismatches_sample": mismatches[:10]}


# ------------------------------------------------------------- stripping
def process_pair(k: int, rec: dict, marked_qs: list[int], mr_bit_limit: int,
                 failures: list[str]) -> dict:
    p, d, a = rec["p"], rec["d"], rec["a"]
    N = (1 << (2 * p)) - k  # 4^p - k > 0 in every case here
    rem = N
    stripped: dict[int, int] = {}
    v2 = (rem & -rem).bit_length() - 1
    if v2:
        stripped[2] = v2
        rem >>= v2
    for q in marked_qs:
        e = 0
        while True:
            rem_new, r = divmod(rem, q)
            if r != 0:
                break
            rem = rem_new
            e += 1
        if e == 0:
            failures.append(f"marked q does not divide remainder k={k} p={p} q={q}")
        else:
            stripped[q] = e
    R_bits = rem.bit_length()
    smooth = rem == 1
    mr_applied = (not smooth) and R_bits <= mr_bit_limit
    return {
        "p": p, "d_p": d, "a_p": a,
        "smooth": smooth,
        "omega_zero": smooth,  # omega(p)=0 iff p-smooth; see module docstring
        "R_bits": R_bits,
        "R_mr_applied": mr_applied,
        "R_mr_prime": is_prime_mr(rem) if mr_applied else None,
        "stripped_factors": {str(q): e for q, e in stripped.items()},
        "stripped_distinct_prime_count": len(stripped),
    }


# --------------------------------------------------------------------- main
def main() -> int:
    ap = argparse.ArgumentParser(
        description="Phase 17 smoothness search (omega(p)=0?) base 4.")
    ap.add_argument("--p-max", type=int, default=DEFAULT_P_MAX)
    ap.add_argument("--q-max", type=int, default=DEFAULT_Q_MAX)
    ap.add_argument("--crosscheck-p-max", type=int,
                    default=DEFAULT_CROSSCHECK_P_MAX)
    ap.add_argument("--mr-bit-limit", type=int, default=DEFAULT_MR_BIT_LIMIT)
    ap.add_argument("--direct-d-limit", type=int,
                    default=DEFAULT_DIRECT_D_LIMIT)
    ap.add_argument("--ks", type=str, default=None,
                    help="comma-separated override of the default k list")
    ap.add_argument("--out", type=Path, default=None)
    args = ap.parse_args()

    if args.q_max < args.p_max:
        print("error: --q-max must be >= --p-max (smoothness for p up to "
              "p-max requires marking every prime q <= p)", flush=True)
        return 2

    ks = (KS if args.ks is None
          else [int(x) for x in args.ks.split(",") if x.strip() != ""])
    pmax, qmax = args.p_max, args.q_max
    out_path = args.out or (Path(__file__).resolve().parent
                            / "phase17_smoothness.json")

    t0 = time.time()
    print(f"Phase 17 smoothness search: k in {ks}, p_max={pmax}, "
          f"q_max={qmax}, crosscheck_p_max={args.crosscheck_p_max}", flush=True)
    primes_all = sieve_primes(max(pmax, qmax))
    print(f"primes up to {max(pmax, qmax)}: {len(primes_all)} "
          f"({time.time() - t0:.1f}s)", flush=True)

    adm_by_k, failures = compute_admissible(pmax, primes_all, ks)
    for k in ks:
        print(f"k={k}: admissible count <= {pmax}: {len(adm_by_k[k])} "
              f"({time.time() - t0:.1f}s)", flush=True)

    print("DLP marking over odd q <= q_max ...", flush=True)
    hits_smooth, hits_all_small, primes_q = compute_marking(
        pmax, qmax, adm_by_k, primes_all, ks,
        args.direct_d_limit, args.crosscheck_p_max, failures)
    print(f"DLP marking done ({time.time() - t0:.1f}s)", flush=True)

    print(f"cross-check vs direct pow(4,p,q) for admissible "
          f"p <= {args.crosscheck_p_max}, all odd q <= {qmax} ...", flush=True)
    cross = crosscheck_marking(adm_by_k, hits_smooth, hits_all_small, ks,
                               primes_q, args.crosscheck_p_max)
    if cross["mismatch_count"]:
        failures.append(
            f"marking cross-check mismatches: {cross['mismatch_count']} "
            f"(sample in run_info.crosscheck.mismatches_sample)")
    print(f"cross-check: {cross['checked_pairs']} pairs, "
          f"{cross['mismatch_count']} mismatches ({time.time() - t0:.1f}s)",
          flush=True)

    per_k: dict[str, dict] = {}
    smooth_examples: list[dict] = []
    for k in ks:
        records: list[dict] = []
        for idx, rec in enumerate(adm_by_k[k]):
            if idx % 2000 == 0:
                print(f"k={k}: stripping admissible pair {idx}/"
                      f"{len(adm_by_k[k])} (p={rec['p']}) "
                      f"({time.time() - t0:.1f}s)", flush=True)
            records.append(process_pair(k, rec, hits_smooth[k][rec["p"]],
                                        args.mr_bit_limit, failures))
        smooth_ps = [r["p"] for r in records if r["smooth"]]
        nonsmooth = [r for r in records if not r["smooth"]]
        mr_applied = [r for r in records if r["R_mr_applied"]]
        summary = {
            "k": k,
            "p_bound": pmax,
            "q_marking_bound": qmax,
            "max_admissible_p_checked": records[-1]["p"] if records else None,
            "admissible_count": len(records),
            "smooth_count": len(smooth_ps),
            "smooth_ps": smooth_ps,
            "nonsmooth_count": len(nonsmooth),
            "nonsmooth_R_bits_min": min((r["R_bits"] for r in nonsmooth),
                                         default=None),
            "nonsmooth_R_bits_max": max((r["R_bits"] for r in nonsmooth),
                                         default=None),
            "R_mr_applied_count": len(mr_applied),
            "R_mr_prime_count": sum(1 for r in mr_applied if r["R_mr_prime"]),
            "R_mr_composite_count": sum(1 for r in mr_applied
                                         if not r["R_mr_prime"]),
            "inconsistencies": 0,  # filled globally below
        }
        per_k[str(k)] = {"summary": summary, "records": records}
        smooth_examples.extend({"k": k, "p": p} for p in smooth_ps)
        print(f"k={k}: done. admissible={len(records)} smooth(omega=0)="
              f"{len(smooth_ps)} smooth_ps={smooth_ps} "
              f"({time.time() - t0:.1f}s)", flush=True)

    payload = {
        "parameters": {
            "ks": ks,
            "p_max": pmax,
            "q_max": qmax,
            "crosscheck_p_max": args.crosscheck_p_max,
            "direct_d_limit": args.direct_d_limit,
            "mr_bit_limit": args.mr_bit_limit,
            "miller_rabin_bases": {
                "n_lt_2^64": list(MR_BASES_LT_2_64),
                "n_lt_3317044064679887385961981": FIRST13_PRIMES,
                "larger_n_up_to_2^mr_bit_limit": FIRST16_PRIMES,
                "note": ("deterministic for n < 2^64 (first set) and for "
                         "n < 3317044064679887385961981 (first 13 prime bases); "
                         "for larger n the first 16 prime bases are a fixed "
                         "strong probable-prime test, not a proven "
                         "deterministic bound. MR is applied only when "
                         "R.bit_length() <= mr_bit_limit and never affects "
                         "the smooth/nonsmooth verdict."),
            },
            "definitions": {
                "P_k": "odd primes p not dividing k with ord_p(k) = ord_p(4) "
                       "(equivalently gcd(a_p, d_p) = 1 for a_p = log_4(k) mod p)",
                "d_p": "ord_p(4); divides (p-1)/2, hence d_p < p",
                "omega(p)": "#{prime q | 4^p-k : q>p, q does not divide d_p}; "
                            "for q>p the condition q does not divide d_p is "
                            "automatic since d_p < p < q",
                "smooth": "4^p-k is p-smooth (every prime factor <= p); "
                          "equivalent to omega(p)=0 by the d_p bound above",
                "R": "remainder of 4^p-k after removing all factors of 2 and "
                     "every marked odd prime q <= p dividing it, with "
                     "multiplicity; R==1 iff smooth, R>1 iff omega(p)>=1",
                "R_mr_prime": "Miller-Rabin verdict on R when R_bits <= "
                              "mr_bit_limit (nonsmooth records only), else null",
            },
            "method": ("DLP marking: q | 4^p-k iff p == log_4(k) (mod ord_q(4)) "
                       "for odd prime q <= q_max, q not dividing k; then exact "
                       "stripping of marked q <= p (plus 2) from 4^p-k. "
                       "Cross-validated against direct pow(4,p,q)==k%q for all "
                       "odd q <= q_max at every admissible p <= crosscheck_p_max."),
        },
        "run_info": {
            "runtime_seconds": round(time.time() - t0, 3),
            "crosscheck": cross,
            "inconsistencies": len(failures),
            "failure_notes_sample": failures[:50],
            "total_admissible": sum(len(v["records"]) for v in per_k.values()),
            "total_smooth": len(smooth_examples),
        },
        "per_k": per_k,
        "conclusion": {
            "any_smooth_within_bounds": len(smooth_examples) > 0,
            "smooth_examples": smooth_examples,
            "scope": (f"admissible odd primes p <= {pmax} for k in {ks}, "
                      f"with DLP marking over odd primes q <= {qmax}"),
        },
    }
    for k in ks:
        per_k[str(k)]["summary"]["inconsistencies"] = len(failures)

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(payload, indent=1) + "\n", encoding="utf-8")
    print(f"JSON written to {out_path} ({time.time() - t0:.1f}s total)",
          flush=True)
    print(f"inconsistencies: {len(failures)}", flush=True)
    print(f"conclusion: any omega(p)=0 within bounds: "
          f"{len(smooth_examples) > 0}; examples={smooth_examples}", flush=True)
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
