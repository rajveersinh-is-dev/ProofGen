#!/usr/bin/env python3
"""
Phase 46 (S2, Euler Product Computer) -- Erdős Problem 479.

Dedekind zeta functions of K = Q(i) and K = Q(sqrt(-3)) (Eisenstein integers),
for real s in {3/2, 2, 3} (all > 1), computed in two independent ways:

  * Dirichlet series   zeta_K(s) = sum_{n>=1} a(n) n^{-s},
        a(n) = #{ideals of norm n},  computed by DIRECT lattice enumeration:
          Q(i):        N(a+bi) = a^2 + b^2,          4 units  -> a(n) = r_2(n)/4
          Q(sqrt(-3)): N(x+y*w) = x^2 - x y + y^2,   6 units  -> a(n) = (#elems)/6
                       (w = e^{2*pi*i/3} = (-1+sqrt(-3))/2; ring Z[w], class no. 1)
        Division by the unit count is legitimate for n >= 1: multiplication by
        units partitions the nonzero elements of norm n into orbits of size
        |units| (the unit action is free on nonzero elements), and every
        nonzero ideal is principal (both rings are PIDs), so ideals of norm n
        are exactly the unit-orbits of elements of norm n.

  * Euler product      zeta_K(s) = prod_p prod_{p|p} (1 - Np^{-s})^{-1},
        local factor at a rational prime p compared with
        sum_{e>=0} a(p^e) p^{-e s}.

Cross-checks (no check is used as input to another):
  - a(n) from enumeration vs. a(n) from prime factorisation + splitting law.
  - multiplicativity a(mn) = a(m)a(n) for coprime m,n, on ENUMERATED a(n).
  - local factors: enumerated partial sum (p^e <= X_MAX) and a series extended
    with the (separately verified) prime-power formula, vs. the closed form
    prod_{p|p} (1 - Np^{-s})^{-1} from the splitting of p.
  - partial Euler product prod_{Np<=X} vs. partial Dirichlet sum sum_{n<=X}
    at checkpoints X = 10, 10^2, 10^3, 10^4, 10^5.  Ordering D_X <= P_X <= zeta
    (every n <= X is X-smooth in prime ideals, P_X also contains some n > X).
  - reference zeta_K(s) = zeta(s) L(s, chi_D), chi_4 resp. chi_{-3}, computed
    by the alternating eta series for zeta(s) and the periodic Dirichlet
    series for L(s, chi), each with an explicit tail bound.  This reference
    is used ONLY to measure the gaps zeta - D_X and zeta - P_X, never to
    establish the Euler identity itself.

Sieve / enumeration limit X_MAX = 10^5.  Splitting laws used:
  Q(i):        p = 2 ramified, one prime ideal of norm 2;
               p = 1 (mod 4) split, two prime ideals of norm p;
               p = 3 (mod 4) inert, one prime ideal (p) of norm p^2.
  Q(sqrt(-3)): p = 3 ramified, one prime ideal of norm 3;
               p = 1 (mod 3) split, two prime ideals of norm p;
               p = 2 (mod 3) inert, one prime ideal (p) of norm p^2.
Hence, writing n = prod p^{e_p},
  Q(i):        a(n) = prod_{p=1(4)} (e_p+1) if every p=3(4) has even e_p, else 0
  Q(sqrt(-3)): a(n) = prod_{p=1(3)} (e_p+1) if every p=2(3) has even e_p, else 0
(ramified prime contributes a factor 1 for every exponent), and
  a(p^e) = e+1 (split), 1 if e even else 0 (inert), 1 (ramified).

Output: phase46_euler.json next to this script.  Pure standard library.
"""

import hashlib
import json
import math
import random
import time
from pathlib import Path

X_MAX = 100_000
S_VALUES = [1.5, 2.0, 3.0]
CHECKPOINTS = [10, 100, 1_000, 10_000, 100_000]
LOCAL_PRIME_LIMIT = 199          # local-factor comparison for all p <= 199
EULER_REF_LIMIT = 1_000_000      # extra Euler product Prod_{Np <= 10^6}
RNG_SEED = 20261209              # fixed seed for the random coprime test


# --------------------------------------------------------------------------
# basic number theory helpers
# --------------------------------------------------------------------------

def sieve_spf(limit):
    """Smallest prime factor for every integer in [0, limit] (limit = 10^5)."""
    spf = list(range(limit + 1))
    for i in range(2, int(limit ** 0.5) + 1):
        if spf[i] == i:                     # i prime
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def sieve_primes(limit):
    """All primes <= limit, bytearray sieve (limit = 10^6)."""
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0:2] = b"\x00\x00"
    for i in range(2, int(limit ** 0.5) + 1):
        if is_p[i]:
            start = i * i
            is_p[start:limit + 1:i] = b"\x00" * ((limit - start) // i + 1)
    return [i for i in range(2, limit + 1) if is_p[i]]


def factorise(n, spf):
    """Return [(p, e_p), ...] for n >= 1 via the spf table."""
    out = []
    while n > 1:
        p = spf[n]
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        out.append((p, e))
    return out


def category(field, p):
    """Splitting of rational prime p in the field: ramified/split/inert."""
    if field == "Q(i)":
        if p == 2:
            return "ramified"
        return "split" if p % 4 == 1 else "inert"
    else:  # Q(sqrt(-3))
        if p == 3:
            return "ramified"
        return "split" if p % 3 == 1 else "inert"


def prime_ideal_norms(field, p):
    """Norms of the prime ideals above p (with multiplicity)."""
    cat = category(field, p)
    if cat == "ramified":
        return [p]
    if cat == "split":
        return [p, p]
    return [p * p]


def formula_a(factors, field):
    """a(n) from the factorisation [(p,e),...] and the splitting law."""
    a = 1
    for p, e in factors:
        cat = category(field, p)
        if cat == "split":
            a *= (e + 1)
        elif cat == "inert" and e % 2 == 1:
            return 0
        # ramified: factor 1 for every exponent
    return a


def formula_a_prime_power(e, cat):
    if cat == "split":
        return e + 1
    if cat == "inert":
        return 1 if e % 2 == 0 else 0
    return 1  # ramified


def divisor_count(factors):
    d = 1
    for _, e in factors:
        d *= (e + 1)
    return d


def dirichlet_tail_bound(s, X):
    """Rigorous bound on sum_{n>X} a(n) n^{-s} for BOTH fields.

    a_K(n) <= d(n) for all n (formula: a_K(n) is a product of (e_p+1) over a
    subset of primes, or 0).  Summatory divisor bound:
        sum_{n<=t} d(n) = #{ab<=t} <= sum_{a<=t} t/a <= t (1 + ln t)   (t>=1).
    Partial summation (boundary term t^{-s} A(t) -> 0 since s > 1):
        sum_{n>X} a(n) n^{-s} = s * Int_X^inf A(t) t^{-s-1} dt
                              <= s * Int_X^inf (1+ln t) t^{-s} dt
                              =  s X^{1-s} [ (1+ln X)/(s-1) + 1/(s-1)^2 ].
    """
    return s * X ** (1.0 - s) * ((1.0 + math.log(X)) / (s - 1.0) + 1.0 / (s - 1.0) ** 2)


# --------------------------------------------------------------------------
# enumeration of a(n) by lattice points
# --------------------------------------------------------------------------

def enumerate_gaussian():
    """counts[n] = #{(a,b) in Z^2 : a^2+b^2 = n}, n <= X_MAX."""
    bound = math.isqrt(X_MAX)              # 316: a^2 <= n <= X_MAX
    counts = [0] * (X_MAX + 1)
    for a in range(-bound, bound + 1):
        aa = a * a
        for b in range(-bound, bound + 1):
            n = aa + b * b
            if n <= X_MAX:
                counts[n] += 1
    info = {
        "norm_form": "a^2 + b^2  (elements a + b*i of Z[i])",
        "coordinate_bound": bound,
        "lattice_points_tested": (2 * bound + 1) ** 2,
        "counts_at_0": counts[0],          # only (0,0); excluded from a(n)
    }
    return counts, info


def enumerate_eisenstein():
    """counts[n] = #{(x,y) in Z^2 : x^2 - x y + y^2 = n}, n <= X_MAX."""
    # x^2-xy+y^2 = (x-y/2)^2 + 3y^2/4 >= 3y^2/4, symmetrically in x; hence
    # |x|,|y| <= sqrt(4 X_MAX / 3) = 365.14..., so bound 365 suffices.
    bound = math.isqrt((4 * X_MAX) // 3)   # 365
    counts = [0] * (X_MAX + 1)
    for x in range(-bound, bound + 1):
        xx = x * x
        for y in range(-bound, bound + 1):
            n = xx - x * y + y * y
            if n <= X_MAX:
                counts[n] += 1
    info = {
        "norm_form": "x^2 - x*y + y^2  (elements x + y*w, w = e^{2*pi*i/3})",
        "coordinate_bound": bound,
        "bound_derivation": "|x|,|y| <= sqrt(4*X_MAX/3) since form >= 3y^2/4 (resp. 3x^2/4)",
        "lattice_points_tested": (2 * bound + 1) ** 2,
        "counts_at_0": counts[0],
    }
    return counts, info


def counts_to_a(counts, n_units):
    """a[n] = counts[n]/n_units for n>=1; report any divisibility failures."""
    a = [0] * (X_MAX + 1)
    violations = []
    for n in range(1, X_MAX + 1):
        if counts[n] % n_units != 0:
            violations.append({"n": n, "count": counts[n]})
        a[n] = counts[n] // n_units
    return a, violations


# --------------------------------------------------------------------------
# multiplicativity test on enumerated a(n)
# --------------------------------------------------------------------------

def multiplicativity_test(a_enum):
    # exhaustive small pairs
    exh_tested = exh_fail = 0
    exh_first = []
    small = 200
    for m in range(1, small + 1):
        for n in range(1, small + 1):
            if m * n > X_MAX or math.gcd(m, n) != 1:
                continue
            exh_tested += 1
            if a_enum[m * n] != a_enum[m] * a_enum[n]:
                exh_fail += 1
                if len(exh_first) < 5:
                    exh_first.append([m, n])
    # seeded random pairs with m,n <= 316 (then m*n <= 316^2 <= X_MAX)
    rng = random.Random(RNG_SEED)
    bnd = math.isqrt(X_MAX)
    rnd_tested = rnd_fail = 0
    rnd_first = []
    while rnd_tested < 20_000:
        m = rng.randint(1, bnd)
        n = rng.randint(1, bnd)
        if math.gcd(m, n) != 1:
            continue
        rnd_tested += 1
        if a_enum[m * n] != a_enum[m] * a_enum[n]:
            rnd_fail += 1
            if len(rnd_first) < 5:
                rnd_first.append([m, n])
    return {
        "exhaustive_1_to_200": {"pairs_tested": exh_tested, "failures": exh_fail,
                                 "first_failures": exh_first},
        "random_seeded": {"seed": RNG_SEED, "pairs_tested": rnd_tested,
                          "failures": rnd_fail, "first_failures": rnd_first,
                          "range": f"m,n in [1,{bnd}], gcd(m,n)=1, m*n<={bnd*bnd}"},
    }


# --------------------------------------------------------------------------
# local factors at rational primes
# --------------------------------------------------------------------------

def local_factor_closed_form(cat, p, s):
    if cat == "split":
        return (1.0 - p ** (-s)) ** -2
    if cat == "inert":
        return (1.0 - (p * p) ** (-s)) ** -1
    return (1.0 - p ** (-s)) ** -1          # ramified


def local_factor_series_extended(cat, p, s):
    """sum_{e>=0} a(p^e) p^{-es} with the prime-power formula, to machine exp."""
    terms = []
    e = 0
    while e <= 1000:
        term = formula_a_prime_power(e, cat) * p ** (-e * s)
        terms.append(term)
        # stop only where future terms are geometrically negligible;
        # for inert primes odd terms vanish, so require e even before stopping
        if e >= 20 and term < 1e-19 and (cat != "inert" or e % 2 == 0):
            break
        e += 1
    return math.fsum(terms), e


def local_factors(field, a_enum, primes):
    records = []
    pp_checked = pp_mismatch = 0
    max_diff_ext = max_diff_partial = 0.0
    worst_ext = worst_partial = None
    for p in primes:
        if p > LOCAL_PRIME_LIMIT:
            break
        cat = category(field, p)
        norms = prime_ideal_norms(field, p)
        # enumerated prime powers p^e <= X_MAX: verify a(p^e) against formula
        enum_pow = []
        pe, e = 1, 0
        while pe <= X_MAX:
            enum_pow.append((e, pe, a_enum[pe]))
            if a_enum[pe] != formula_a_prime_power(e, cat):
                pp_mismatch += 1
            pp_checked += 1
            if pe > X_MAX // p:
                break
            pe *= p
            e += 1
        e_max_enum = enum_pow[-1][0]
        for s in S_VALUES:
            rhs = local_factor_closed_form(cat, p, s)
            lhs_enum = math.fsum(av * (pe ** (-s)) for _, pe, av in enum_pow)
            lhs_ext, e_ext = local_factor_series_extended(cat, p, s)
            d_enum = abs(rhs - lhs_enum)
            d_ext = abs(rhs - lhs_ext)
            records.append({
                "p": p, "category": cat, "prime_ideal_norms": norms, "s": s,
                "closed_form_prod_(1-Np^-s)^-1": rhs,
                "enumerated_partial_sum_p^e<=10^5": lhs_enum,
                "series_extended_formula": lhs_ext,
                "abs_diff_enumerated_partial": d_enum,
                "abs_diff_extended": d_ext,
                "e_max_enumerated": e_max_enum,
                "e_max_extended": e_ext,
                "a(p^e)_enumerated_e=0..e_max": [av for _, _, av in enum_pow],
            })
            if d_ext > max_diff_ext:
                max_diff_ext, worst_ext = d_ext, {"p": p, "s": s}
            if d_enum > max_diff_partial:
                max_diff_partial, worst_partial = d_enum, {"p": p, "s": s}
    return {
        "primes_tested": f"all rational primes p <= {LOCAL_PRIME_LIMIT}",
        "record_count": len(records),
        "a(p^e)_formula_checks": pp_checked,
        "a(p^e)_formula_mismatches": pp_mismatch,
        "max_abs_diff_extended_series_vs_closed_form": max_diff_ext,
        "worst_extended": worst_ext,
        "max_abs_diff_enumerated_partial_vs_closed_form": max_diff_partial,
        "worst_enumerated_partial": worst_partial,
        "note": ("enumerated partial differs from the closed form exactly by the "
                 "tail sum_{p^e>10^5} a(p^e)p^{-es} > 0; the extended series "
                 "(same a(p^e) formula, verified against enumeration wherever "
                 "p^e<=10^5) agrees with the closed form to machine precision"),
        "records": records,
    }


# --------------------------------------------------------------------------
# reference values zeta_K(s) = zeta(s) L(s, chi_D) with explicit tail bounds
# --------------------------------------------------------------------------

def riemann_zeta(s):
    """zeta(s) via eta(s) = sum (-1)^{n-1} n^{-s}, zeta = eta/(1-2^{1-s})."""
    n_eta = {1.5: 2_000_000, 2.0: 300_000, 3.0: 50_000}[s]
    if s == 1.5:
        terms = ((1.0 / (n * math.sqrt(n))) if n % 2 == 1
                 else (-1.0 / (n * math.sqrt(n))) for n in range(1, n_eta + 1))
    elif s == 2.0:
        terms = ((1.0 / (n * n)) if n % 2 == 1 else (-1.0 / (n * n))
                 for n in range(1, n_eta + 1))
    else:
        terms = ((1.0 / (n * n * n)) if n % 2 == 1 else (-1.0 / (n * n * n))
                 for n in range(1, n_eta + 1))
    eta = math.fsum(terms)
    denom = 1.0 - 2.0 ** (1.0 - s)
    zeta = eta / denom
    # alternating-series remainder <= first omitted term (terms decrease to 0)
    eta_tail = (n_eta + 1) ** (-s)
    return zeta, {"N_eta": n_eta, "eta": eta,
                  "zeta_tail_bound": eta_tail / denom}


def dirichlet_L(s, chi_period):
    """L(s,chi) from its periodic series; tail <= 2*M*N^{-s} by Abel summation,
    where M = max_t |sum_{n<=t} chi(n)| (periodic, so max over one period)."""
    N = 200_000
    period = len(chi_period)
    # M over one period of the cumulative chi sums (period totals are 0)
    run = best = 0
    for v in chi_period:
        run += v
        best = max(best, abs(run))
    M = best
    terms = []
    for n in range(1, N + 1):
        c = chi_period[(n - 1) % period]
        if c:
            terms.append(c * n ** (-s))
    L = math.fsum(terms)
    tail = 2.0 * M * N ** (-s)
    return L, {"N": N, "M_partial_sums": M, "L_tail_bound": tail,
               "chi_period(n mod %d, n=1..%d)" % (period, period): list(chi_period)}


# --------------------------------------------------------------------------
# partial Euler products and Dirichlet sums
# --------------------------------------------------------------------------

def prime_ideal_norm_list(field, primes, limit):
    norms = []
    for p in primes:
        if p > limit:
            break
        for q in prime_ideal_norms(field, p):
            if q <= limit:
                norms.append(q)
    return sorted(norms)


def euler_product_at(norms_sorted, s, X):
    """Prod_{Np<=X} (1-Np^{-s})^{-1} via exp(fsum(-log(1-Np^{-s}))); also direct."""
    import bisect
    idx = bisect.bisect_right(norms_sorted, X)
    logp = math.fsum(-math.log1p(-(q ** (-s))) for q in norms_sorted[:idx])
    prod_direct = 1.0
    for q in norms_sorted[:idx]:
        prod_direct *= (1.0 - q ** (-s)) ** -1
    return math.exp(logp), prod_direct, idx


def dirichlet_partial(a_enum, s, X):
    return math.fsum(a_enum[n] * n ** (-s) for n in range(1, X + 1) if a_enum[n])


# --------------------------------------------------------------------------
# per-field assembly
# --------------------------------------------------------------------------

def analyse_field(field, counts, enum_info, n_units, residue_C, chi_period,
                  spf, primes_to_1e6):
    a_enum, violations = counts_to_a(counts, n_units)
    divisors = [0] * (X_MAX + 1)
    formula_mismatch = 0
    max_ratio_a_over_d = 0.0
    a_le_d_violations = 0
    for n in range(1, X_MAX + 1):
        fac = factorise(n, spf)
        divisors[n] = divisor_count(fac)
        if formula_a(fac, field) != a_enum[n]:
            formula_mismatch += 1
        if a_enum[n] > divisors[n]:
            a_le_d_violations += 1
        if divisors[n] and a_enum[n] / divisors[n] > max_ratio_a_over_d:
            max_ratio_a_over_d = a_enum[n] / divisors[n]

    A_total = sum(a_enum[1:])
    checksum = hashlib.sha256(
        ",".join(str(v) for v in a_enum[1:]).encode()).hexdigest()

    mult = multiplicativity_test(a_enum)
    primes_small = [p for p in primes_to_1e6 if p <= X_MAX]
    local = local_factors(field, a_enum, primes_to_1e6)

    norms = prime_ideal_norm_list(field, primes_small, X_MAX)
    norms_1e6 = prime_ideal_norm_list(field, primes_to_1e6, EULER_REF_LIMIT)

    # reference zeta_K(s) = zeta(s) L(s,chi)
    references = {}
    for s in S_VALUES:
        zval, zinfo = riemann_zeta(s)
        lval, linfo = dirichlet_L(s, chi_period)
        err = abs(lval) * zinfo["zeta_tail_bound"] + abs(zval) * linfo["L_tail_bound"] \
            + zinfo["zeta_tail_bound"] * linfo["L_tail_bound"]
        references[str(s)] = {
            "zeta(s)_approx": zval, "zeta_tail_bound": zinfo["zeta_tail_bound"],
            "N_eta": zinfo["N_eta"],
            "L(s,chi)_approx": lval, "L_tail_bound": linfo["L_tail_bound"],
            "N_L": linfo["N"],
            "zeta_K_ref": zval * lval,
            "zeta_K_ref_error_bound": err,
            "chi_period": linfo["chi_period(n mod %d, n=1..%d)"
                                  % (len(chi_period), len(chi_period))],
            "M_partial_sums_chi": linfo["M_partial_sums"],
        }

    partials = {}
    ordering_ok = True
    for s in S_VALUES:
        rows = []
        p_direct_max_rel = 0.0
        for X in CHECKPOINTS:
            P_log, P_dir, nfac = euler_product_at(norms, s, X)
            if P_dir:
                p_direct_max_rel = max(p_direct_max_rel,
                                       abs(P_dir - P_log) / P_log)
            D = dirichlet_partial(a_enum, s, X)
            zref = references[str(s)]["zeta_K_ref"]
            zerr = references[str(s)]["zeta_K_ref_error_bound"]
            if not (D <= P_log + 1e-12 and P_log <= zref + zerr + 1e-12):
                ordering_ok = False
            rows.append({
                "X": X,
                "n_prime_ideal_factors": nfac,
                "dirichlet_partial_D_X": D,
                "euler_partial_P_X": P_log,
                "euler_partial_direct_product": P_dir,
                "P_X_minus_D_X": P_log - D,
                "zeta_ref_minus_D_X": zref - D,
                "zeta_ref_minus_P_X": zref - P_log,
            })
        # extra: Euler product to 10^6 as an independent approach-to-zeta check
        P_1e6, _, _ = euler_product_at(norms_1e6, s, EULER_REF_LIMIT)
        tail_bound = dirichlet_tail_bound(s, X_MAX)
        lead_est = residue_C * X_MAX ** (1.0 - s) / (s - 1.0)
        partials[str(s)] = {
            "checkpoints": rows,
            "euler_direct_vs_logsum_max_rel_diff": p_direct_max_rel,
            "euler_product_to_10^6": P_1e6,
            "zeta_ref_minus_euler_10^6": references[str(s)]["zeta_K_ref"] - P_1e6,
            "dirichlet_tail_at_10^5_rigorous_bound": tail_bound,
            "dirichlet_tail_at_10^5_leading_estimate_CX^{1-s}/(s-1)": lead_est,
            "residue_C": residue_C,
            "actual_dirichlet_tail_zeta_ref_minus_D_10^5":
                rows[-1]["zeta_ref_minus_D_X"],
            "ratio_actual_over_leading_estimate":
                rows[-1]["zeta_ref_minus_D_X"] / lead_est if lead_est else None,
        }

    return {
        "ring": ("Z[i] (Gaussian integers)" if field == "Q(i)"
                 else "Z[w], w=e^{2*pi*i/3} (Eisenstein integers)"),
        "norm_form": enum_info["norm_form"],
        "units": n_units,
        "residue_at_s=1": residue_C,
        "enumeration": dict(enum_info, **{
            "nonzero_elements_with_norm<=10^5": sum(counts[1:]),
            "divisibility_violations_count_mod_units": len(violations),
            "divisibility_first_violations": violations[:5],
        }),
        "a(n)_summary": {
            "a(1)": a_enum[1],
            "summatory_A(10^5)=sum_{n<=10^5} a(n)": A_total,
            "A(10^5)/10^5": A_total / X_MAX,
            "sum_of_squares": sum(v * v for v in a_enum[1:]),
            "sha256_of_a(1..10^5)_comma_joined": checksum,
            "a(n)_n=1..50": a_enum[1:51],
            "a(n)_n=1..200": a_enum[1:201],
            "max_a(n)": max(a_enum[1:]),
            "count_n_with_a(n)=0": sum(1 for v in a_enum[1:] if v == 0),
        },
        "formula_vs_enumeration": {
            "mismatches_n<=10^5": formula_mismatch,
            "a(n)<=d(n)_violations": a_le_d_violations,
            "max_a(n)/d(n)": max_ratio_a_over_d,
        },
        "multiplicativity_coprime_enumerated_a": mult,
        "local_factors": local,
        "prime_ideal_norms<=10^5_count": len(norms),
        "reference_zeta_K": references,
        "partials": partials,
        "ordering_D_X<=P_X<=zeta_ref(+err)_all_checkpoints": ordering_ok,
    }, a_enum


def main():
    t0 = time.time()
    spf = sieve_spf(X_MAX)
    primes_to_1e6 = sieve_primes(EULER_REF_LIMIT)

    g_counts, g_info = enumerate_gaussian()
    e_counts, e_info = enumerate_eisenstein()

    # residues at s=1: 2^{r1}(2pi)^{r2} h R / (w sqrt|disc|), h=R=1, r2=1:
    #   Q(i):          disc -4, w=4 -> 2pi/(4*2)     = pi/4
    #   Q(sqrt(-3)):   disc -3, w=6 -> 2pi/(6*sqrt3) = pi/(3 sqrt3)
    chi4 = [1, 0, -1, 0]        # chi_4(n) for n = 1,2,3,0 (mod 4): +1 at 1, -1 at 3
    chi_m3 = [1, -1, 0]         # chi_{-3}(n) for n = 1,2,0 (mod 3): +1 at 1, -1 at 2

    g_res, _ = analyse_field("Q(i)", g_counts, g_info, 4, math.pi / 4,
                             chi4, spf, primes_to_1e6)
    e_res, _ = analyse_field("Q(sqrt(-3))", e_counts, e_info, 6,
                             math.pi / (3 * math.sqrt(3)), chi_m3, spf, primes_to_1e6)

    conditions = {}
    for name, res in (("Q(i)", g_res), ("Q(sqrt(-3))", e_res)):
        lf = res["local_factors"]
        conditions[name] = {
            "enumeration_divisible_by_units": res["enumeration"]["divisibility_violations_count_mod_units"] == 0,
            "formula_matches_enumeration_all_n": res["formula_vs_enumeration"]["mismatches_n<=10^5"] == 0,
            "multiplicativity_no_failures": (
                res["multiplicativity_coprime_enumerated_a"]["exhaustive_1_to_200"]["failures"] == 0
                and res["multiplicativity_coprime_enumerated_a"]["random_seeded"]["failures"] == 0),
            "local_factor_extended_max_abs_diff<1e-10": lf["max_abs_diff_extended_series_vs_closed_form"] < 1e-10,
            "ordering_D<=P<=zeta": res["ordering_D_X<=P_X<=zeta_ref(+err)_all_checkpoints"],
        }
    all_ok = all(all(v.values()) for v in conditions.values())
    verdict = ("local factor identity verified" if all_ok
               else "DISCREPANCIES FOUND -- see conditions")

    out = {
        "task": "Phase 46 S2: Euler products for zeta_K, K=Q(i), Q(sqrt(-3)), s in {1.5,2,3}",
        "X_MAX": X_MAX,
        "s_values": S_VALUES,
        "checkpoints": CHECKPOINTS,
        "verdict": verdict,
        "conditions": conditions,
        "fields": {"Q(i)": g_res, "Q(sqrt(-3))": e_res},
        "runtime_seconds": round(time.time() - t0, 2),
    }
    out_path = Path(__file__).with_name("phase46_euler.json")
    out_path.write_text(json.dumps(out, indent=1), encoding="utf-8")

    print(f"verdict: {verdict}")
    for name, res in (("Q(i)", g_res), ("Q(sqrt(-3))", e_res)):
        lf = res["local_factors"]
        print(f"\n{name}: A(10^5)={res['a(n)_summary']['summatory_A(10^5)=sum_{n<=10^5} a(n)']} "
              f"A/X={res['a(n)_summary']['A(10^5)/10^5']:.6f} (residue {res['residue_at_s=1']:.6f}) "
              f"formula_mismatch={res['formula_vs_enumeration']['mismatches_n<=10^5']} "
              f"local_max|ext-closed|={lf['max_abs_diff_extended_series_vs_closed_form']:.3e}")
        for s in ("1.5", "2.0", "3.0"):
            row = res["partials"][s]["checkpoints"][-1]
            zr = res["reference_zeta_K"][s]["zeta_K_ref"]
            print(f"  s={s}: zeta_ref={zr:.10f} D_1e5={row['dirichlet_partial_D_X']:.10f} "
                  f"P_1e5={row['euler_partial_P_X']:.10f} P-D={row['P_X_minus_D_X']:.3e} "
                  f"zeta-P={row['zeta_ref_minus_P_X']:.3e} zeta-D={row['zeta_ref_minus_D_X']:.3e}")
    print(f"\nwrote {out_path}  ({out['runtime_seconds']} s)")


if __name__ == "__main__":
    main()
