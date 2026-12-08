#!/usr/bin/env python3
"""
Phase 33 S2 -- adjoinability theory audit computations.

A(k) = {n >= 1 : n | 2^n - k}.  For n in A(k) put n = 2^a * m, m odd
("oddPart n"), and D(n,k) = orderOf(k mod m).  The exact criterion
[k^p == k (mod n)  <=>  D(n,k) | p-1]  is (MultiPrimeExtensions.lean
`pow_modEq_self_mem_A_iff_orderOf`); this script

  (i)   brute-verifies the general prime-power CRT formula for
        k^p == k (mod n) WITHOUT assuming n in A(k), for small k,n,p;
  (ii)  censuses adjoinability at every n in A(k), n <= N_ADJOIN, for a
        list of primary k, by (bounded) factorisation of |2^n - k|:
        adjoinable / support-closed-dead / order-blocked-dead /
        unknown (incomplete factorisation, no qualifying prime found) /
        zero value / |value| = 1;
  (iii) verifies the equivalence in (ii) case-by-case and records the
        nested-vs-exact gap (qualifying primes for which
        orderOf(2 mod oddPart n) does NOT divide orderOf(2 mod p));
  (iv)  tabulates D, orderOf(2 mod oddPart n) and the odd-part
        factorisation for the certified witnesses of task (36,6,-3,27);
  (v)   counts |A(k) cap [1, 10^5]| for the primary k.

Standard library only.  Primality: deterministic Miller-Rabin for
n < 3.3e24 (bases 2..37 as in Phase 12); above that bound the same bases
are used as a strong probable-prime test and flagged in the JSON.
Factorisation completeness is recorded per case; no negative adjoinability
claim is made from an incomplete factorisation.
"""

import json
import math
import os
import statistics
import sys
import time
from collections import Counter

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
JSON_PATH = os.path.join(SCRIPT_DIR, "phase33_adjoin_theory.json")

KS_PRIMARY = [36, 6, -3, 27, -1, -2, 2, 4, 8, -8, 3, 10, 0, 1]
N_ENUM = 100000          # membership census bound
N_ADJOIN = 150           # adjoinability census bound (factorisation of 2^n-k)
TRIAL_BIG = 20000        # trial-division bound for |2^n - k|
RHO_ITERS = 40000        # Pollard-Brent budget per composite cofactor
MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
MR_PROVEN_BOUND = 3317044064679887385961981


# --------------------------------------------------------------------------
# basic helpers
# --------------------------------------------------------------------------
def sieve(limit):
    if limit < 2:
        return []
    bs = bytearray(b"\x01") * (limit + 1)
    bs[0:2] = b"\x00\x00"
    for i in range(2, int(limit ** 0.5) + 1):
        if bs[i]:
            bs[i * i:limit + 1:i] = b"\x00" * (((limit - i * i) // i) + 1)
    return [i for i in range(2, limit + 1) if bs[i]]


PRIMES_200K = sieve(200000)
PRIMES_TRIAL = [p for p in PRIMES_200K if p <= TRIAL_BIG]
PRIME_SET_SMALL = set(PRIMES_200K)


def is_prime(n):
    """MR with fixed bases; proven deterministic below MR_PROVEN_BOUND."""
    if n < 2:
        return False
    for p in MR_BASES:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR_BASES:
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


def trial_factor_small(n):
    """Factorisation (dict) of a small n (>=1) by trial division to sqrt(n).
    Raises ValueError if a composite remainder > last prime squared remains
    (does not occur for the ranges used: n, phi(m) with m <= ~2e8)."""
    fac = {}
    for p in PRIMES_200K:
        if p * p > n:
            break
        while n % p == 0:
            fac[p] = fac.get(p, 0) + 1
            n //= p
    if n > 1:
        if is_prime(n):
            fac[n] = fac.get(n, 0) + 1
        else:
            raise ValueError(f"trial_factor_small: unfactored composite {n}")
    return fac


def euler_phi_from_factor(m, fac):
    result = mdriver = m
    for p in fac:
        result = result // p * (p - 1)
    return result


def euler_phi(m):
    if m <= 1:
        return 1
    return euler_phi_from_factor(m, trial_factor_small(m))


def pollard_brent(n, iters):
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    for c in range(1, 8):
        y, r, q, g = 2, 1, 1, 1
        m = 128
        it = 0
        x = ys = y
        while g == 1 and it < iters:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                for _ in range(min(m, r - k)):
                    y = (y * y + c) % n
                    q = q * abs(x - y) % n
                g = math.gcd(q, n)
                k += m
                it += m
            r *= 2
        if g == 1:
            continue
        if g == n:
            while it < iters:
                ys = (ys * ys + c) % n
                g = math.gcd(abs(x - ys), n)
                it += 1
                if g > 1:
                    break
        if 1 < g < n:
            return g
    return None


def factorize_big(N, rho_iters=RHO_ITERS):
    """Factor |N| (N != 0) by trial division (primes <= TRIAL_BIG) then
    bounded Pollard-Brent.  Returns (factors_dict, complete, residual_list,
    above_mr_bound_flag).  Incomplete iff a composite cofactor resisted."""
    N = abs(N)
    fac = {}
    above_mr = False
    for p in PRIMES_TRIAL:
        if p * p > N:
            break
        while N % p == 0:
            fac[p] = fac.get(p, 0) + 1
            N //= p
        if N == 1:
            break
    residual = []
    stack = [N] if N > 1 else []
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if is_prime(m):
            if m > MR_PROVEN_BOUND:
                above_mr = True
            fac[m] = fac.get(m, 0) + 1
            continue
        d = pollard_brent(m, rho_iters)
        if d is None or d == m:
            residual.append(m)
            continue
        stack.append(d)
        stack.append(m // d)
    return fac, (len(residual) == 0), residual, above_mr


def odd_part(n):
    a = 0
    while n % 2 == 0:
        n //= 2
        a += 1
    return n, a


def order_mod_unit(a, m):
    """Multiplicative order of a modulo m (m>=1), or None if gcd(a,m)!=1.
    m=1 returns 1.  Works for m up to ~1e8 (phi factored by trial division)."""
    if m == 1:
        return 1
    a %= m
    if math.gcd(a, m) != 1:
        return None
    phi = euler_phi(m)
    fac = trial_factor_small(phi)
    order = phi
    for q in fac:
        while order % q == 0 and pow(a, order // q, m) == 1:
            order //= q
    return order


def order_two_mod_prime(p):
    """orderOf(2 mod p) for prime p, factoring p-1 by trial+Brent.
    Returns None if p-1 factorisation incomplete."""
    if p == 2:
        return 1
    fac, complete, _, _ = factorize_big(p - 1, rho_iters=20000)
    if not complete:
        return None
    order = p - 1
    for q in fac:
        while order % q == 0 and pow(2, order // q, p) == 1:
            order //= q
    return order


def v_p_of(k, p):
    """p-adic valuation of nonzero integer k."""
    k = abs(k)
    v = 0
    while k % p == 0:
        k //= p
        v += 1
    return v


# --------------------------------------------------------------------------
# (i) CRT prime-power formula, brute-verified without n in A(k)
# --------------------------------------------------------------------------
def crt_formula_holds(k, n, p):
    """For prime p>=2: [k^p == k (mod n)] iff for every prime power
    l^e || n:  (l not| k  =>  ord_{l^e}(k) | p-1),  (l | k, k!=0 => e <= v_l(k)),
    (k == 0 => always true)."""
    if n == 1:
        return True
    lhs = (pow(k, p, n) == k % n)
    m = n
    rhs = True
    for ell in PRIMES_200K:
        if ell * ell > m:
            break
        if m % ell:
            continue
        e = 0
        while m % ell == 0:
            m //= ell
            e += 1
        mod_le = ell ** e
        if k == 0:
            ok = True
        elif k % ell != 0:
            ok = (order_mod_unit(k, mod_le) is not None
                  and (p - 1) % order_mod_unit(k, mod_le) == 0)
        else:
            ok = (e <= v_p_of(k, ell))
        rhs = rhs and ok
    if m > 1:  # remaining prime factor, e=1
        ell = m
        if k == 0:
            ok = True
        elif k % ell != 0:
            ok = (p - 1) % order_mod_unit(k, ell) == 0
        else:
            ok = (1 <= v_p_of(k, ell))
        rhs = rhs and ok
    return lhs == rhs


def crt_brute():
    mismatches = []
    total = 0
    primes_p = [p for p in PRIMES_200K if 2 <= p <= 97]
    for k in range(-12, 13):
        for n in range(1, 81):
            for p in primes_p:
                total += 1
                if not crt_formula_holds(k, n, p):
                    mismatches.append({"k": k, "n": n, "p": p})
    return {"total_triples": total, "mismatch_count": len(mismatches),
            "mismatches_sample": mismatches[:20]}


# --------------------------------------------------------------------------
# (ii)+(iii) adjoinability census for n <= N_ADJOIN
# --------------------------------------------------------------------------
def classify(k, n):
    m_odd, a2 = odd_part(n)
    D = order_mod_unit(k, m_odd)          # None iff gcd(k, oddPart) != 1
    ord2_odd = order_mod_unit(2, m_odd)
    value = (1 << n) - k
    rec = {
        "k": k, "n": n, "oddPart": m_odd, "v2n": a2,
        "D_orderOf_k_mod_oddPart": D,
        "ord2_mod_oddPart": ord2_odd,
        "value_digits": len(str(abs(value))) if value != 0 else 1,
    }
    if value == 0:
        # every prime divides 0; adjoinable iff some prime p not| n has D | p-1
        # (Dirichlet: infinitely many such p whenever D is defined)
        rec["type"] = "zero_value"
        rec["adjoinable"] = (D is not None)
        return rec
    if abs(value) == 1:
        rec["type"] = "abs_value_one"
        rec["adjoinable"] = False
        return rec
    fac, complete, residual, above_mr = factorize_big(value)
    rec["factorisation_complete"] = complete
    rec["primality_above_proven_mr_bound"] = above_mr
    rec["residual_digits"] = sorted(len(str(r)) for r in residual)
    divisors = sorted(fac.keys())
    rec["prime_divisors_found"] = divisors
    qualifying, nested_qualifying, exact_only = [], [], []
    equiv_mismatches = []
    for p in divisors:
        if n % p == 0:
            continue
        lhs = (pow(k, p, n) == k % n)
        if D is None:
            rhs = None
        else:
            rhs = ((p - 1) % D == 0)
        if rhs is not None and lhs != rhs:
            equiv_mismatches.append(p)
        if lhs:
            qualifying.append(p)
            op2 = order_two_mod_prime(p)
            if op2 is not None and ord2_odd is not None and op2 % ord2_odd == 0:
                nested_qualifying.append(p)
            else:
                exact_only.append({"p": p, "ord_p_2": op2})
    rec["equiv_mismatches"] = equiv_mismatches
    rec["qualifying_primes"] = qualifying
    rec["nested_qualifying_primes"] = nested_qualifying
    rec["exact_only_qualifying"] = exact_only
    new_primes = [p for p in divisors if n % p != 0]
    rec["new_prime_divisors"] = new_primes
    if qualifying:
        rec["type"] = "adjoinable"
        rec["adjoinable"] = True
    elif not complete:
        rec["type"] = "unknown_incomplete_factorisation"
        rec["adjoinable"] = None
    elif all(n % p == 0 for p in divisors):
        rec["type"] = "support_closed_dead"
        rec["adjoinable"] = False
    else:
        rec["type"] = "order_blocked_dead"
        rec["adjoinable"] = False
    return rec


# --------------------------------------------------------------------------
# (iv) certified witnesses: D and ord2 values (membership re-checked)
# --------------------------------------------------------------------------
WITNESSES = [
    (36, 1738), (36, 21338), (6, 6611474), (6, 10669),
    (-3, 5), (-3, 917), (-3, 3223), (-3, 62911), (-3, 326329), (-3, 395819),
    (27, 5), (27, 174934013),
    (2, 3), (2, 5), (2, 7), (2, 11), (2, 13),
    (-1, 3), (-1, 1),
]


def witness_table():
    out = []
    for k, n in WITNESSES:
        m_odd, a2 = odd_part(n)
        member = (pow(2, n, n) == k % n) if n > 1 else True
        fac_odd = trial_factor_small(m_odd) if m_odd > 1 else {}
        out.append({
            "k": k, "n": n, "member_Ak": member,
            "oddPart": m_odd, "v2n": a2,
            "oddPart_factorisation": {str(p): e for p, e in fac_odd.items()},
            "D_orderOf_k_mod_oddPart": order_mod_unit(k, m_odd),
            "ord2_mod_oddPart": order_mod_unit(2, m_odd),
        })
    return out


# --------------------------------------------------------------------------
# main
# --------------------------------------------------------------------------
def special_dead_unexpected(k, rec):
    """Dead cases that a Zsigmondy argument (report S3) predicts cannot occur."""
    n = rec["n"]
    if rec["adjoinable"] is not False:
        return False
    # k = 2^m, m>=2: predicted adjoinable for n >= 2m and n-m not in {1,6}
    if k > 0 and (k & (k - 1)) == 0:
        m = k.bit_length() - 1
        if m >= 2 and n >= 2 * m and (n - m) not in (1, 6):
            return True
        if m == 1:
            return False  # prime self-primitive subcase handled separately
    # k = -2^m (m>=0): predicted adjoinable for n >= 2m+4
    if k < 0 and (-k) & ((-k) - 1) == 0:
        m = (-k).bit_length() - 1
        if n >= 2 * m + 4:
            return True
    return False


def main():
    t0 = time.time()

    # membership census to N_ENUM (pow(2,n,n) computed once per n)
    sols = {k: [] for k in KS_PRIMARY}
    for n in range(1, N_ENUM + 1):
        r = pow(2, n, n) if n > 1 else 0
        for k in KS_PRIMARY:
            if r == k % n:
                sols[k].append(n)
    enum_counts = {str(k): len(v) for k, v in sols.items()}

    # D-n distribution for solutions <= 5000 (primary ks with |k| not 0,1)
    d_stats = {}
    for k in KS_PRIMARY:
        if k in (0, 1):
            continue
        ds = []
        for n in sols[k]:
            if n > 5000:
                break
            m_odd, _ = odd_part(n)
            dval = order_mod_unit(k, m_odd)
            if dval is not None:
                ds.append(dval)
        if ds:
            d_stats[str(k)] = {
                "count_le_5000": len(ds),
                "D_median": statistics.median(ds),
                "D_max": max(ds),
                "frac_D_le_10": round(sum(1 for d in ds if d <= 10) / len(ds), 4),
                "frac_D_le_100": round(sum(1 for d in ds if d <= 100) / len(ds), 4),
            }

    # adjoinability census
    census = {}
    unexpected = []
    equiv_total_mismatches = 0
    nested_gap_examples = []
    for k in KS_PRIMARY:
        recs = []
        for n in sols[k]:
            if n > N_ADJOIN:
                break
            rec = classify(k, n)
            recs.append(rec)
            equiv_total_mismatches += len(rec.get("equiv_mismatches", []))
            if rec["type"] == "adjoinable" and rec["exact_only_qualifying"] \
                    and not rec["nested_qualifying_primes"]:
                nested_gap_examples.append({
                    "k": k, "n": n, "D": rec["D_orderOf_k_mod_oddPart"],
                    "ord2_oddPart": rec["ord2_mod_oddPart"],
                    "exact_only": rec["exact_only_qualifying"],
                })
            if special_dead_unexpected(k, rec):
                unexpected.append({"k": k, "n": n, "type": rec["type"]})
        census[str(k)] = recs

    census_summary = {}
    for k in KS_PRIMARY:
        recs = census[str(k)]
        cnt = Counter(r["type"] for r in recs)
        dead = [r for r in recs if r.get("adjoinable") is False]
        census_summary[str(k)] = {
            "n_Ak_le_NADJOIN": len(recs),
            "counts_by_type": dict(cnt),
            "smallest_dead": ({"n": dead[0]["n"], "type": dead[0]["type"],
                               "D": dead[0]["D_orderOf_k_mod_oddPart"]}
                              if dead else None),
            "dead_ns": [r["n"] for r in dead],
        }

    crt = crt_brute()
    witnesses = witness_table()

    out = {
        "description": "Phase33 S2 adjoinability theory audit computations",
        "parameters": {
            "ks_primary": KS_PRIMARY, "N_ENUM": N_ENUM, "N_ADJOIN": N_ADJOIN,
            "trial_big": TRIAL_BIG, "rho_iters": RHO_ITERS,
            "mr_bases": list(MR_BASES), "mr_proven_bound": MR_PROVEN_BOUND,
        },
        "membership_counts_le_ENUM": enum_counts,
        "D_statistics_solutions_le_5000": d_stats,
        "census_summary": census_summary,
        "census_records": {str(k): census[str(k)] for k in KS_PRIMARY},
        "equiv_mismatch_total_in_census": equiv_total_mismatches,
        "nested_gap_examples_exact_but_not_nested": nested_gap_examples,
        "zsigmondy_unexpected_dead": unexpected,
        "crt_prime_power_brute": crt,
        "certified_witnesses": witnesses,
        "elapsed_seconds": round(time.time() - t0, 2),
    }
    with open(JSON_PATH, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
        f.write("\n")

    print(f"N_ENUM={N_ENUM} counts:", enum_counts)
    print()
    print(f"{'k':>5} {'#A<=150':>8}  types")
    for k in KS_PRIMARY:
        s = census_summary[str(k)]
        print(f"{k:>5} {s['n_Ak_le_NADJOIN']:>8}  {s['counts_by_type']}  "
              f"smallest_dead={s['smallest_dead']}")
    print()
    print("equiv mismatches (exact criterion vs direct pow):",
          equiv_total_mismatches)
    print("nested-gap examples (adjoinable, no nested prime):",
          len(nested_gap_examples))
    for e in nested_gap_examples[:10]:
        print("  ", e)
    print("Zsigmondy-unexpected dead:", unexpected)
    print("CRT brute:", {kk: crt[kk] for kk in
                         ("total_triples", "mismatch_count")})
    print()
    print("witnesses (k,n,member,D,ord2odd):")
    for w in witnesses:
        print(f"  k={w['k']:>3} n={w['n']:>9} member={w['member_Ak']} "
              f"D={w['D_orderOf_k_mod_oddPart']} "
              f"ord2odd={w['ord2_mod_oddPart']} oddPart={w['oddPart']}")
    print(f"elapsed {out['elapsed_seconds']}s -> {JSON_PATH}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
