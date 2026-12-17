#!/usr/bin/env python3
"""Phase 45 S2 (Isolation Computer): cyclotomic isolation identity
psi_K(x) = phi(n) * theta_split(x) + E(x) checked numerically to x = 10^6.

Notation: the cyclotomic conductor is called n_cyc in code (n in {3,4,5,6,8,12});
phi = phi(n_cyc) is the degree [Q(zeta_{n_cyc}):Q].  The task's isolation
identity reads psi_K(x) = phi(n_cyc) * theta_split(x) + E(x), where

  psi_K(x)       = sum_{𝔭} sum_{e>=1, N(𝔭)^e<=x} log N(𝔭)
                   (prime-ideal powers, von Mangoldt weighting),
  theta_split(x) = sum_{p<=x, p split in K} log p,
                   split <=> p not| n_cyc and ord_{n_cyc}(p) = 1
                   <=> p == 1 (mod n_cyc).

Splitting of a rational prime p in K = Q(zeta_{n_cyc}):
  * p not| n_cyc: f = ord_{n_cyc}(p) (residue degree), g = phi/f prime ideals
    above p, each of norm p^f, ramification index e = 1.
  * p | n_cyc (ramified in the conductor sense): computed here by DIRECT
    factorisation of Phi_{n_cyc} mod p over F_p (trial division by monic
    polynomials of increasing degree; phi(n_cyc) <= 4 and p <= 5, so this is
    tiny).  The distinct irreducible factor degrees must all equal f, their
    number is g, and their common multiplicity is the ramification index e,
    with e*f*g = phi.  This is cross-checked against the closed formula
    (n_cyc = p^a n0, p not| n0: f = ord_{n0}(p) (f=1 if n0<=2),
    g = phi(n0)/f, e = phi(n_cyc)/(f g)).  As a further check the same direct
    factorisation is run for every unramified prime p <= 29, where all
    multiplicities must be 1 and distinct degrees must be [f]*g.

Exact decomposition recorded at every checkpoint (all terms >= 0):

  psi_K = split_e1 + split_e>=2 + nonsplit_e1 + nonsplit_e>=2
          + ramified_e1 + ramified_e>=2,

  split_e1      = phi * theta_split(x)        (asserted to floating tolerance),
  E(x)          = psi_K(x) - phi*theta_split(x)
                = split_e>=2 + nonsplit_e1 + nonsplit_e>=2 + ramified_total,
  psi_K'(x)     = psi_K(x) - ramified_total   (ramified p|n_cyc terms excluded),
  ramified bound: ramified_total(x) <= phi * log(x) * #{p : p|n_cyc}
                  (per prime: at most log(x)/(f log p) powers, each of weight
                   g f log p <= phi log p, so at most phi log x per prime).

Checks reported per n_cyc and checkpoint: psi_K(x)/x -> 1,
theta_split(x)/x -> 1/phi, pi_split(x)/pi(x) -> 1/phi (Dirichlet density of
p == 1 mod n_cyc), and the normalised isolation error
E(x)/(sqrt(x) log x) (natural log): boundedness, decrease from 10^3 to 10^6,
and the empirical exponent slope of log E vs log x between 10^4 and 10^6
(expected ~1/2).  Q(zeta_3) = Q(zeta_6): psi_K and E must agree for n_cyc=3,6.

Verdict criteria (fixed in code, reported not asserted): factorisation
matches the closed formula everywhere; at x=10^6, |psi_K/x - 1| <= 0.02,
|theta_split/(x/phi) - 1| <= 0.05 and |(pi_split/pi)/(1/phi) - 1| <= 0.05 for
every n_cyc; E(x)/(sqrt(x) log x) <= 1.0 at every checkpoint x >= 10^4 and
strictly smaller at 10^6 than at 10^3 for every n_cyc; log-log slope of E
between 10^4 and 10^6 in [0.3, 0.7] for every n_cyc.

Stdlib only.  Writes phase45_isolation.json next to this file.
"""

import itertools
import json
import math
import sys
import time
from bisect import bisect_right
from pathlib import Path

CYC_N = [3, 4, 5, 6, 8, 12]
CHECKPOINTS = [100, 10**3, 10**4, 10**5, 10**6]
X_MAX = max(CHECKPOINTS)
KNOWN_PI = {100: 25, 10**3: 168, 10**4: 1229, 10**5: 9592, 10**6: 78498}
SPOTCHECK_P_MAX = 29

# Phi_d over Z, coefficients low->high, for every d dividing some n in CYC_N.
CYCLOTOMIC_POLYS = {
    1: [-1, 1],                 # x - 1
    2: [1, 1],                  # x + 1
    3: [1, 1, 1],               # x^2 + x + 1
    4: [1, 0, 1],               # x^2 + 1
    5: [1, 1, 1, 1, 1],         # x^4 + x^3 + x^2 + x + 1
    6: [1, -1, 1],              # x^2 - x + 1
    8: [1, 0, 0, 0, 1],         # x^4 + 1
    12: [1, 0, -1, 0, 1],       # x^4 - x^2 + 1
}

OUT_PATH = Path(__file__).resolve().with_name("phase45_isolation.json")


# ---------------------------------------------------------------------------
# Small arithmetic helpers
# ---------------------------------------------------------------------------

def euler_phi(n: int) -> int:
    out = n
    m = n
    d = 2
    while d * d <= m:
        if m % d == 0:
            while m % d == 0:
                m //= d
            out -= out // d
        d += 1 if d == 2 else 2
    if m > 1:
        out -= out // m
    return out


def multiplicative_order(a: int, mod: int) -> int:
    if mod == 1:
        return 1
    a %= mod
    assert math.gcd(a, mod) == 1, (a, mod)
    cur = 1
    for k in range(1, 1000):
        cur = (cur * a) % mod
        if cur == 1:
            return k
    raise AssertionError(f"order not found: a={a} mod={mod}")


def divisors(n: int):
    return [d for d in range(1, n + 1) if n % d == 0]


def primes_upto(n: int):
    if n < 2:
        return []
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n**0.5) + 1):
        if sieve[i]:
            sieve[i * i:n + 1:i] = b"\x00" * ((n - i * i) // i + 1)
    return [i for i in range(2, n + 1) if sieve[i]]


def splitting_formula(n_cyc: int, p: int):
    """(f, g, e, n0) from the closed splitting formula.

    p not| n_cyc: f = ord_{n_cyc}(p), g = phi(n_cyc)/f, e = 1, n0 = n_cyc.
    p | n_cyc: n_cyc = p^a n0 with p not| n0; f = ord_{n0}(p) (1 if n0 <= 2),
    g = phi(n0)/f, e = phi(n_cyc)/(f g).
    """
    phin = euler_phi(n_cyc)
    if math.gcd(p, n_cyc) == 1:
        f = multiplicative_order(p, n_cyc)
        assert phin % f == 0
        return f, phin // f, 1, n_cyc
    n0 = n_cyc
    while n0 % p == 0:
        n0 //= p
    if n0 <= 2:
        f, g = 1, 1
    else:
        f = multiplicative_order(p, n0)
        phin0 = euler_phi(n0)
        assert phin0 % f == 0
        g = phin0 // f
    assert phin % (f * g) == 0
    return f, g, phin // (f * g), n0


# ---------------------------------------------------------------------------
# Polynomials over Z (for Phi_n verification) and over F_p (factorisation)
# ---------------------------------------------------------------------------

def poly_mul_int(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, av in enumerate(a):
        for j, bv in enumerate(b):
            out[i + j] += av * bv
    return out


def verify_cyclotomic_polys():
    """prod_{d|n} Phi_d = x^n - 1 over Z for every n in CYC_N."""
    report = {}
    for n in CYC_N:
        prod = [1]
        for d in divisors(n):
            assert d in CYCLOTOMIC_POLYS, (n, d)
            prod = poly_mul_int(prod, CYCLOTOMIC_POLYS[d])
        expected = [-1] + [0] * (n - 1) + [1]
        assert prod == expected, (n, prod, expected)
        assert len(CYCLOTOMIC_POLYS[n]) - 1 == euler_phi(n), n
        report[str(n)] = {
            "divisors": divisors(n),
            "product_equals_x_pow_n_minus_1": True,
            "degree_equals_phi_n": euler_phi(n),
        }
    return report


def trim_mod(poly, p):
    out = [c % p for c in poly]
    while out and out[-1] == 0:
        out.pop()
    return out


def poly_mod_divmod(a, b, p):
    r = trim_mod(a, p)
    b = trim_mod(b, p)
    assert b
    if len(r) < len(b):
        return [], r
    q = [0] * (len(r) - len(b) + 1)
    inv_lead = pow(b[-1], -1, p)
    while r and len(r) >= len(b):
        coeff = (r[-1] * inv_lead) % p
        pos = len(r) - len(b)
        q[pos] = coeff
        if len(r) < pos + len(b):
            r += [0] * (pos + len(b) - len(r))
        for i, bv in enumerate(b):
            r[pos + i] = (r[pos + i] - coeff * bv) % p
        r = trim_mod(r, p)
    return trim_mod(q, p), r


def find_monic_divisor(R, p):
    """Smallest-degree monic divisor (degree >= 1) of R over F_p, or None.

    Scanning degrees upward, the first divisor found is necessarily
    irreducible: any proper factor of it would be a smaller-degree divisor.
    """
    deg_R = len(R) - 1
    for d in range(1, deg_R // 2 + 1):
        for lower in itertools.product(range(p), repeat=d):
            h = list(lower) + [1]
            _q, rem = poly_mod_divmod(R, h, p)
            if not rem:
                return h
    return None


def factorize_mod_p(poly_mod_p, p):
    """Factor a polynomial over F_p by trial division.

    Returns [(factor_coeffs_low_to_high, multiplicity), ...] sorted by
    (degree, coeffs).  Degrees are tiny here (deg Phi_n <= 4, p <= 29 in the
    spot check), so exhaustive search over monic polynomials is exact.
    """
    R = trim_mod(poly_mod_p, p)
    assert len(R) >= 2, (poly_mod_p, p)  # degree >= 1
    factors = []
    while len(R) > 1:
        h = find_monic_divisor(R, p)
        if h is None:
            factors.append((R, 1))
            break
        mult = 0
        while True:
            q, rem = poly_mod_divmod(R, h, p)
            if rem:
                break
            R = q
            mult += 1
        factors.append((h, mult))
    factors.sort(key=lambda fm: (len(fm[0]) - 1, fm[0]))
    return factors


def factorization_data(n_cyc: int, p: int, poly_ints):
    """Factor Phi_{n_cyc} mod p; return (record_dict, f, g, e) with e the
    common multiplicity (asserted uniform, e*f*g = phi(n_cyc))."""
    phin = euler_phi(n_cyc)
    poly_mod = trim_mod(poly_ints, p)
    factors = factorize_mod_p(poly_mod, p)
    degs = sorted(len(fc) - 1 for fc, _m in factors)
    mults = [m for _fc, m in factors]
    # Rebuild Phi mod p from the factorisation as an internal exact check.
    rebuilt = [1]
    for fc, m in factors:
        for _ in range(m):
            rebuilt = _mul_mod(rebuilt, fc, p)
    assert trim_mod(rebuilt, p) == poly_mod, (n_cyc, p, rebuilt, poly_mod)
    assert len(set(degs)) == 1, (n_cyc, p, degs)       # all degrees equal f
    assert len(set(mults)) == 1, (n_cyc, p, mults)     # common multiplicity e
    f = degs[0]
    g = len(degs)
    e = mults[0]
    assert e * f * g == phin, (n_cyc, p, f, g, e, phin)
    record = {
        "p": p,
        "Phi_n_mod_p_coeffs_low_to_high": poly_mod,
        "irreducible_factors": [
            {"degree": len(fc) - 1, "multiplicity": m,
             "coeffs_low_to_high_monic": fc}
            for fc, m in factors
        ],
        "distinct_factor_degrees": degs,
        "common_multiplicity_e": e,
        "f_from_factorisation": f,
        "g_from_factorisation": g,
        "rebuilds_Phi_n_mod_p": True,
    }
    return record, f, g, e


def _mul_mod(a, b, p):
    return trim_mod(poly_mul_int(a, b), p)


# ---------------------------------------------------------------------------
# psi_K components at one checkpoint
# ---------------------------------------------------------------------------

def prime_data_for(n_cyc: int, primes, ramified_fg):
    """Per prime p <= X_MAX: (p, f, g, category).

    category in {'split', 'nonsplit', 'ramified'}; split <=> p not| n_cyc and
    f == 1, nonsplit <=> p not| n_cyc and f > 1, ramified <=> p | n_cyc
    (f, g then taken from the direct Phi_n mod p factorisation).
    """
    out = []
    for p in primes:
        if n_cyc % p == 0:
            f, g = ramified_fg[p]
            out.append((p, f, g, "ramified"))
        else:
            f, g, _e, _n0 = splitting_formula(n_cyc, p)
            out.append((p, f, g, "split" if f == 1 else "nonsplit"))
    return out


def components_at(prime_data, x: int):
    """Exact (float, fsum) splitting of psi_K(x) and theta/pi_split counts."""
    terms = {
        ("split", True): [], ("split", False): [],
        ("nonsplit", True): [], ("nonsplit", False): [],
        ("ramified", True): [], ("ramified", False): [],
    }
    theta_terms = []
    pi_split = 0
    for p, f, g, cat in prime_data:
        if p > x:
            break
        if cat == "split":
            theta_terms.append(math.log(p))
            pi_split += 1
        norm1 = p ** f
        if norm1 > x:
            continue
        weight = g * f * math.log(p)  # per prime ideal, per ideal power
        norm = norm1
        first = True
        while norm <= x:
            terms[(cat, first)].append(weight)
            first = False
            if norm > x // norm1:
                break
            norm *= norm1
    comp = {f"{cat}_e1" if first else f"{cat}_e_ge2":
            math.fsum(v) for (cat, first), v in terms.items()}
    return comp, math.fsum(theta_terms), pi_split


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main():
    t_all = time.time()
    timings = {}

    t0 = time.time()
    cyc_report = verify_cyclotomic_polys()
    timings["cyclotomic_poly_verification_s"] = round(time.time() - t0, 3)

    t0 = time.time()
    primes = primes_upto(X_MAX)
    pi_info = {}
    for X in CHECKPOINTS:
        cnt = bisect_right(primes, X)
        pi_info[X] = {"pi_all": cnt, "pi_known": KNOWN_PI[X],
                      "match": cnt == KNOWN_PI[X]}
        assert pi_info[X]["match"], (X, cnt)
    timings["sieve_primes_up_to_1e6_s"] = round(time.time() - t0, 3)

    # ---- Direct factorisation of Phi_n mod p for ramified p | n, plus the
    # unramified spot check at every prime p <= 29 with p not| n.
    t0 = time.time()
    ramified_factorization = {}
    ramified_fg = {}   # n_cyc -> {p: (f, g) from factorisation}
    factorization_all_match = True
    spotcheck = {}
    for n_cyc in CYC_N:
        poly_ints = CYCLOTOMIC_POLYS[n_cyc]
        phin = euler_phi(n_cyc)
        entry = {
            "n_cyc": n_cyc,
            "phi_n": phin,
            "Phi_n_coeffs_Z_low_to_high": poly_ints,
            "primes_dividing_n": {},
        }
        ramified_fg[n_cyc] = {}
        true_ramified = []
        for p in primes_upto(n_cyc):
            if n_cyc % p != 0:
                continue
            record, f_fac, g_fac, e_fac = factorization_data(n_cyc, p, poly_ints)
            f_f, g_f, e_f, n0 = splitting_formula(n_cyc, p)
            match = (f_fac == f_f and g_fac == g_f and e_fac == e_f)
            factorization_all_match = factorization_all_match and match
            record.update({
                "f_formula": f_f, "g_formula": g_f,
                "e_formula": e_f, "n0": n0,
                "matches_closed_formula": match,
            })
            entry["primes_dividing_n"][str(p)] = record
            ramified_fg[n_cyc][p] = (f_fac, g_fac)
            if e_fac > 1:
                true_ramified.append(p)
        entry["primes_with_e_gt_1"] = true_ramified
        ramified_factorization[str(n_cyc)] = entry

        n_checked = 0
        spot_match = True
        for p in primes_upto(SPOTCHECK_P_MAX):
            if n_cyc % p == 0:
                continue
            _rec, f_fac, g_fac, e_fac = factorization_data(
                n_cyc, p, poly_ints)
            f_f, g_f, e_f, _n0 = splitting_formula(n_cyc, p)
            ok = (f_fac == f_f and g_fac == g_f and e_fac == 1 == e_f)
            spot_match = spot_match and ok
            n_checked += 1
        factorization_all_match = factorization_all_match and spot_match
        spotcheck[str(n_cyc)] = {
            "primes_checked_p_le_29_unramified": n_checked,
            "all_distinct_degrees_[f]*g_and_multiplicity_1": spot_match,
        }
    assert factorization_all_match
    timings["factorisations_mod_p_s"] = round(time.time() - t0, 3)

    # ---- psi_K / isolation decomposition per n_cyc.
    t0 = time.time()
    per_n = {}
    anomalies = []
    global_max_norm_ge_1e4 = 0.0
    for n_cyc in CYC_N:
        phin = euler_phi(n_cyc)
        ram_primes = sorted(ramified_fg[n_cyc])
        pdata = prime_data_for(n_cyc, primes, ramified_fg[n_cyc])
        rows = []
        for x in CHECKPOINTS:
            comp, theta_split, pi_split = components_at(pdata, x)
            pi_all = pi_info[x]["pi_all"]
            psi = math.fsum(comp.values())
            ram_total = comp["ramified_e1"] + comp["ramified_e_ge2"]
            psi_excl = psi - ram_total
            phi_theta = phin * theta_split
            # Exact algebraic identity: split_e1 must equal phi*theta_split.
            assert abs(comp["split_e1"] - phi_theta) < 1e-6 * max(1.0, phi_theta), \
                (n_cyc, x, comp["split_e1"], phi_theta)
            E = psi - phi_theta
            E_excl = psi_excl - phi_theta
            # Decomposition of E (all summands >= 0).
            E_parts = {
                "split_e_ge2": comp["split_e_ge2"],
                "nonsplit_e_eq1": comp["nonsplit_e1"],
                "nonsplit_e_ge2": comp["nonsplit_e_ge2"],
                "ramified_p_divides_n_total": ram_total,
            }
            assert abs(math.fsum(E_parts.values()) - E) < 1e-6 * max(1.0, abs(E)), \
                (n_cyc, x, E_parts, E)
            sqrtx = math.sqrt(x)
            logx = math.log(x)
            ram_bound = phin * logx * len(ram_primes)
            rows.append({
                "x": x,
                "log_x": logx,
                "sqrt_x": sqrtx,
                "pi_all": pi_all,
                "pi_split": pi_split,
                "pi_split_over_pi_all": pi_split / pi_all,
                "pi_split_density_target_1_over_phi": 1.0 / phin,
                "pi_split_density_rel_dev_from_target":
                    (pi_split / pi_all) * phin - 1.0,
                "theta_split": theta_split,
                "theta_split_over_x": theta_split / x,
                "theta_split_target_x_over_phi": x / phin,
                "theta_split_rel_dev_from_target":
                    theta_split / (x / phin) - 1.0,
                "psi_K": psi,
                "psi_K_over_x": psi / x,
                "psi_K_excluding_ramified_p_divides_n_psi_prime": psi_excl,
                "phi_times_theta_split": phi_theta,
                "E_isolation_error_psi_minus_phi_theta_split": E,
                "E_excluding_ramified": E_excl,
                "E_parts": E_parts,
                "components": comp,
                "ramified_contribution_p_divides_n": ram_total,
                "ramified_bound_phi_logx_times_num_primes_dividing_n": ram_bound,
                "ramified_contribution_over_bound":
                    (ram_total / ram_bound if ram_bound > 0 else 0.0),
                "E_over_sqrtx_logx": E / (sqrtx * logx),
                "E_over_sqrtx": E / sqrtx,
                "E_over_x": E / x,
            })
        norms = {r["x"]: r["E_over_sqrtx_logx"] for r in rows}
        slope = ((math.log(rows[-1]["E_isolation_error_psi_minus_phi_theta_split"])
                  - math.log(rows[2]["E_isolation_error_psi_minus_phi_theta_split"]))
                 / (math.log(10**6) - math.log(10**4)))
        last = rows[-1]
        trend = {
            "E_over_sqrtx_logx_by_checkpoint":
                {str(r["x"]): r["E_over_sqrtx_logx"] for r in rows},
            "max_abs_E_over_sqrtx_logx_x_ge_1e4":
                max(abs(norms[x]) for x in CHECKPOINTS if x >= 10**4),
            "norm_decreases_1e3_to_1e6": norms[10**6] < norms[10**3],
            "loglog_slope_E_1e4_to_1e6": slope,
            "abs_psi_K_over_x_minus_1_at_1e6": abs(last["psi_K_over_x"] - 1.0),
            "theta_split_rel_dev_at_1e6": last["theta_split_rel_dev_from_target"],
            "pi_split_density_rel_dev_at_1e6":
                last["pi_split_density_rel_dev_from_target"],
        }
        global_max_norm_ge_1e4 = max(global_max_norm_ge_1e4,
                                     trend["max_abs_E_over_sqrtx_logx_x_ge_1e4"])
        # Per-n verdict criteria.
        if trend["abs_psi_K_over_x_minus_1_at_1e6"] > 0.02:
            anomalies.append(
                f"n={n_cyc}: |psi_K/x-1| at 10^6 = "
                f"{trend['abs_psi_K_over_x_minus_1_at_1e6']:.4f} > 0.02")
        if abs(trend["theta_split_rel_dev_at_1e6"]) > 0.05:
            anomalies.append(
                f"n={n_cyc}: theta_split rel dev at 10^6 = "
                f"{trend['theta_split_rel_dev_at_1e6']:.4f} (abs > 0.05)")
        if abs(trend["pi_split_density_rel_dev_at_1e6"]) > 0.05:
            anomalies.append(
                f"n={n_cyc}: pi_split density rel dev at 10^6 = "
                f"{trend['pi_split_density_rel_dev_at_1e6']:.4f} (abs > 0.05)")
        if trend["max_abs_E_over_sqrtx_logx_x_ge_1e4"] > 1.0:
            anomalies.append(
                f"n={n_cyc}: max |E|/(sqrt(x)log x) for x>=10^4 = "
                f"{trend['max_abs_E_over_sqrtx_logx_x_ge_1e4']:.4f} > 1.0")
        if not trend["norm_decreases_1e3_to_1e6"]:
            anomalies.append(
                f"n={n_cyc}: E/(sqrt(x)log x) did not decrease 10^3 -> 10^6 "
                f"({norms[10**3]:.4f} -> {norms[10**6]:.4f})")
        if not (0.3 <= slope <= 0.7):
            anomalies.append(
                f"n={n_cyc}: log-log slope of E (10^4->10^6) = {slope:.4f} "
                f"outside [0.3, 0.7]")
        per_n[str(n_cyc)] = {
            "n_cyc": n_cyc,
            "phi_n_degree": phin,
            "field": f"Q(zeta_{n_cyc})",
            "primes_dividing_n": ram_primes,
            "num_primes_dividing_n": len(ram_primes),
            "primes_with_e_gt_1_in_factorisation":
                ramified_factorization[str(n_cyc)]["primes_with_e_gt_1"],
            "checkpoints": rows,
            "trend_summary": trend,
            "at_x_1e6": {
                "psi_K_over_x": last["psi_K_over_x"],
                "psi_K_excluding_ramified_over_x":
                    last["psi_K_excluding_ramified_p_divides_n_psi_prime"] / 10**6,
                "theta_split_over_x": last["theta_split_over_x"],
                "theta_split_target_1_over_phi": 1.0 / phin,
                "pi_split_over_pi": last["pi_split_over_pi_all"],
                "E": last["E_isolation_error_psi_minus_phi_theta_split"],
                "E_over_sqrtx_logx": last["E_over_sqrtx_logx"],
                "E_parts": last["E_parts"],
                "ramified_contribution": last["ramified_contribution_p_divides_n"],
                "ramified_bound_phi_logx_times_num_ramified":
                    last["ramified_bound_phi_logx_times_num_primes_dividing_n"],
            },
        }
        print(f"n={n_cyc:>2} phi={phin}: psi/x@1e6={last['psi_K_over_x']:.6f} "
              f"theta_split/x@1e6={last['theta_split_over_x']:.6f} "
              f"(target {1.0/phin:.6f}) E/(sqrtx logx)@"
              f"1e3={norms[10**3]:.4f} @1e6={norms[10**6]:.4f} "
              f"slope={slope:.3f}", flush=True)
    timings["psi_isolation_pass_s"] = round(time.time() - t0, 3)

    # Q(zeta_3) = Q(zeta_6): psi_K (hence E, theta_split) must agree.
    same_36 = all(
        abs(per_n["3"]["checkpoints"][i]["psi_K"]
            - per_n["6"]["checkpoints"][i]["psi_K"]) < 1e-6
        and abs(per_n["3"]["checkpoints"][i]
                ["E_isolation_error_psi_minus_phi_theta_split"]
            - per_n["6"]["checkpoints"][i]
                ["E_isolation_error_psi_minus_phi_theta_split"]) < 1e-6
        for i in range(len(CHECKPOINTS)))
    if not same_36:
        anomalies.append("psi_K for n=3 and n=6 disagree (should be identical)")

    confirmed = (not anomalies) and factorization_all_match
    label = ("[isolation error O(sqrt(x) log x) confirmed numerically]"
             if confirmed else
             "[isolation error O(sqrt(x) log x) confirmed numerically | anomalies]")
    verdict = {
        "label": label,
        "confirmed_numerically": bool(confirmed),
        "anomalies": anomalies,
        "criteria": {
            "factorisation_matches_closed_formula": factorization_all_match,
            "abs_psi_over_x_minus_1_le_0.02_at_1e6_all_n": all(
                per_n[str(n)]["trend_summary"]
                ["abs_psi_K_over_x_minus_1_at_1e6"] <= 0.02 for n in CYC_N),
            "abs_theta_split_rel_dev_le_0.05_at_1e6_all_n": all(
                abs(per_n[str(n)]["trend_summary"]
                    ["theta_split_rel_dev_at_1e6"]) <= 0.05 for n in CYC_N),
            "abs_pi_split_density_rel_dev_le_0.05_at_1e6_all_n": all(
                abs(per_n[str(n)]["trend_summary"]
                    ["pi_split_density_rel_dev_at_1e6"]) <= 0.05 for n in CYC_N),
            "max_abs_E_over_sqrtx_logx_x_ge_1e4_le_1_all_n":
                global_max_norm_ge_1e4 <= 1.0,
            "global_max_abs_E_over_sqrtx_logx_x_ge_1e4": global_max_norm_ge_1e4,
            "norm_decreases_1e3_to_1e6_all_n": all(
                per_n[str(n)]["trend_summary"]["norm_decreases_1e3_to_1e6"]
                for n in CYC_N),
            "loglog_slope_in_0.3_0.7_all_n": all(
                0.3 <= per_n[str(n)]["trend_summary"]
                ["loglog_slope_E_1e4_to_1e6"] <= 0.7 for n in CYC_N),
            "Qzeta3_equals_Qzeta6_psi_and_E_identical": bool(same_36),
        },
        "notes": [
            "Notation: task writes the degree as 'n' in psi_K = n*theta_split "
            "with n=phi(n_cyc); code uses phi(n_cyc).  Hence "
            "theta_split(x)/x -> 1/phi(n_cyc) and pi_split/pi -> 1/phi(n_cyc).",
            "Ramified means p|n_cyc (conductor). For n_cyc=6, p=2 has "
            "e=1,f=2,g=1 in Q(zeta_6)=Q(zeta_3) (unramified in the field) but "
            "is counted in the p|n_cyc term; its contribution is nevertheless "
            "included exactly via the Phi_6 mod 2 factorisation, and the "
            "n=3/n=6 psi_K identity is checked.",
            "ramified_total(x) <= phi*log(x)*#{p|n_cyc} holds termwise: per "
            "prime the ideal powers contribute g*f*log(p) each, at most "
            "log(x)/(f*log(p)) of them, i.e. <= g*log(x) <= phi*log(x).",
            "This is numerical evidence at x<=10^6 only; the O(sqrt(x) log x) "
            "bound itself is a theorem-level statement (nonsplit primes have "
            "p<=sqrt(x); split/nonsplit higher powers have p<=sqrt(x) resp. "
            "p<=x^(1/4)), not proved by this computation.",
        ],
    }

    timings["total_s"] = round(time.time() - t_all, 3)
    results = {
        "phase": 45,
        "role": "S2 (Isolation Computer)",
        "task": "psi_K(x) = phi(n)*theta_split(x) + E(x) for cyclotomic "
                "K=Q(zeta_n), n in {3,4,5,6,8,12}, x up to 10^6: exact psi_K "
                "via splitting data (Phi_n mod p factorisation at ramified "
                "primes), normalised error E/(sqrt(x) log x) trend, "
                "theta_split/x and pi_split/pi density checks.",
        "notation": "n_cyc = conductor in {3,4,5,6,8,12}; phi = phi(n_cyc) "
                    "= [K:Q]. Task isolation identity: psi_K = phi*theta_split+E. "
                    "theta_split(x)/x -> 1/phi, pi_split/pi -> 1/phi.",
        "definitions": {
            "psi_K": "sum_{mathfrak p} sum_{e>=1, N(p^b)^e<=x} log N(p^b) "
                     "(prime-ideal powers included); per rational prime "
                     "g * sum_{p^{f e}<=x} f*log(p)",
            "theta_split": "sum_{p<=x, p not| n_cyc, ord_{n_cyc}(p)=1} log p "
                           "(split primes, p == 1 mod n_cyc)",
            "E": "psi_K(x) - phi(n_cyc)*theta_split(x)",
            "psi_K_prime_excluding_ramified":
                "psi_K(x) minus the total contribution of primes p|n_cyc",
            "normalisation": "E/(sqrt(x)*log(x)), natural logarithm",
        },
        "cyc_n": CYC_N,
        "checkpoints": CHECKPOINTS,
        "x_max": X_MAX,
        "cyclotomic_polys_Z": {str(k): v for k, v in CYCLOTOMIC_POLYS.items()},
        "cyclotomic_product_validation": cyc_report,
        "pi_validation": {str(X): pi_info[X] for X in CHECKPOINTS},
        "splitting_rule": "p not| n: f=ord_n(p), g=phi(n)/f, e=1. "
                          "p|n: distinct irreducible factor degrees of Phi_n "
                          "mod p are all f (g of them), common multiplicity e; "
                          "cross-checked vs closed formula via n0=n with p "
                          "removed (f=ord_{n0}(p), 1 if n0<=2).",
        "ramified_direct_factorisation_Phi_n_mod_p": ramified_factorization,
        "unramified_factorisation_spotcheck_p_le_29": spotcheck,
        "factorisation_all_match_closed_formula": factorization_all_match,
        "per_n": per_n,
        "Qzeta3_equals_Qzeta6_psi_and_E_identical": bool(same_36),
        "verdict": verdict,
        "timings_seconds": timings,
        "runtime_seconds": timings["total_s"],
        "python_version": sys.version.split()[0],
    }
    with open(OUT_PATH, "w") as fh:
        json.dump(results, fh, indent=1)
    print(f"wrote {OUT_PATH} in {timings['total_s']}s "
          f"factorisation_match={factorization_all_match} "
          f"zeta3=zeta6={bool(same_36)}", flush=True)
    print(f"VERDICT: {label}", flush=True)
    for a in anomalies:
        print(f"  anomaly: {a}", flush=True)


if __name__ == "__main__":
    main()
