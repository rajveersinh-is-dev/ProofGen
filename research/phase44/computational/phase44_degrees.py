#!/usr/bin/env python3
"""Phase 44 S2 (Degree/Density Computer): degree formula, empirical
comparison, and cyclotomic prime-ideal-theorem sanity check.

Stdlib only.  Reads (if present):
  research/phase43/computational/phase43_split.json        (S2 empiricals)
  research/phase43/computational/phase43_s1_split_theory.json (S1 degrees)
Writes phase44_degrees.json next to this file.

Part 1 (degrees).  For the 18 Phase-43 required levels
  [1,2,3,5,6,7,10,11,13,14,15,17,19,21,22,23,26,29]
(all squarefree) and k in {36,18,10,6,-30}:
  [K_{m,n}:Q] = phi(2l) * l_odd * gcd(m,n)_odd * d2(m,n,k),  l = lcm(m,n),
  c_{m,n} = 1/[K_{m,n}:Q],
with d2 from Table 3.2 of PHASE43_SPLIT_THEORY.md, depending only on
(v2(m), v2(n), 3|l_odd, 5|l_odd).  The table implementation is
cross-checked against an independent implementation of the S1 Kummer
criterion (square / fourth-power-in-cyclotomic-field tests, Sec. 3.4 of
the theory note) on every squarefree pair <=30, and against the S1
degree table in phase43_s1_split_theory.json.

Part 2 (empiricals).  Predicted c compared with the Phase-43 S2 level
counts at X=10^7 (per_k ks = {36,18,10,6}; -30 is absent from that JSON,
see the supplementary own count below).  Primary denominator pi_odd
(664578); the pi_all variant differs by a factor 1+1.5e-6.  Ratios
emp/pred are stored in full in the JSON.  Headline deviation statistics
exclude tiny predicted c (primary cutoff pred_c >= 0.02, the Phase-43
S1 convention; 0.01 and 0.005 sensitivities are also stored).

Part 3 (psi_K sanity).  For K = Q(zeta_n), n in {3,4,5,6,8,12}:
  psi_K(x) = sum_{p} sum_{mathfrak p|p} sum_{e>=1, Np^e<=x} log Np,
  Np = p^f,  f = ord_n(p),  #{{mathfrak p|p}} = phi(n)/f   (p not | n).
For ramified p|n the splitting is computed from n = p^a * n0 (p not| n0):
f = ord_{n0}(p) (f=1 if n0<=2), g = phi(n0)/f, e = phi(n)/(fg); this is
cross-validated by direct factorisation of Phi_n mod p (distinct
irreducible factor degrees must be [f]*g).  Checkpoints x=10^3..10^6.
n=1 (K=Q) is included as an internal sanity check against the classical
psi(x).  Note Q(zeta_3) = Q(zeta_6), so n=3 and n=6 must agree.

The supplementary k=-30 empirical count at X=10^7 is an OWN computation
(this script, literal powmod level conditions, validated against a
brute-force pass at X=10^3); it is labelled supplementary wherever used
because the Phase-43 JSON contains no k=-30 empiricals.
"""

import itertools
import json
import math
import sys
import time
from functools import lru_cache
from pathlib import Path

KS_PREDICTED = [36, 18, 10, 6, -30]
KS_PHASE43_JSON = [36, 18, 10, 6]
FALLBACK_LEVELS = [1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 21, 22, 23, 26, 29]
CYC_N = [3, 4, 5, 6, 8, 12]
PSI_CHECKPOINTS = [10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6]
PSI_XMAX = 10 ** 6
EMP_X = 10 ** 7

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PHASE43_SPLIT_JSON = ROOT / "research" / "phase43" / "computational" / "phase43_split.json"
PHASE43_S1_JSON = ROOT / "research" / "phase43" / "computational" / "phase43_s1_split_theory.json"
OUT_PATH = HERE / "phase44_degrees.json"


# ---------------------------------------------------------------------------
# Small arithmetic helpers
# ---------------------------------------------------------------------------

def factorize_dict(n: int):
    """Prime -> exponent for |n| >= 1 ({} for n=1)."""
    n = abs(n)
    out = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def euler_phi(n: int) -> int:
    if n == 1:
        return 1
    out = n
    for p in factorize_dict(n):
        out -= out // p
    return out


def odd_part(x: int) -> int:
    while x % 2 == 0:
        x //= 2
    return x


def v2_of(x: int) -> int:
    c = 0
    while x % 2 == 0:
        x //= 2
        c += 1
    return c


def is_squarefree(x: int) -> bool:
    return all(e == 1 for e in factorize_dict(x).values())


def squarefree_upto(limit: int):
    return [x for x in range(1, limit + 1) if is_squarefree(x)]


def primes_upto(n: int):
    if n < 2:
        return []
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i:n + 1:i] = b"\x00" * ((n - i * i) // i + 1)
    return [i for i in range(2, n + 1) if sieve[i]]


# ---------------------------------------------------------------------------
# Part 1a: d2 from Table 3.2 (PHASE43_SPLIT_THEORY.md, Sec. 3.4)
#   (vm, vn) = (v2(m), v2(n)); h3 = 1[3|l_odd], h5 = 1[5|l_odd]
# ---------------------------------------------------------------------------

def d2_from_table(k: int, vm: int, vn: int, h3: int, h5: int) -> int:
    if (vm, vn) == (0, 0):
        return 1 if k == 36 else 2
    if (vm, vn) == (0, 1):
        return 2 if k == 36 else 4
    if (vm, vn) == (1, 0):
        if k in (36, 18):
            return 2
        if k == 10:
            return 2 if h5 else 4
        if k == 6:
            return 2 if h3 else 4
        if k == -30:
            return 2 if (h3 and h5) else 4
    if (vm, vn) == (1, 1):
        if k == 36:
            return 2 if h3 else 4
        if k == 18:
            return 4
        if k == 10:
            return 4 if h5 else 8
        if k == 6:
            return 4 if h3 else 8
        if k == -30:
            return 4 if (h3 and h5) else 8
    raise ValueError((k, vm, vn, h3, h5))


def build_d2_table():
    table = {}
    for k in KS_PREDICTED:
        table[str(k)] = {}
        for vm in (0, 1):
            for vn in (0, 1):
                for h3 in (0, 1):
                    for h5 in (0, 1):
                        key = f"{vm},{vn},{h3},{h5}"
                        table[str(k)][key] = d2_from_table(k, vm, vn, h3, h5)
    return table


# ---------------------------------------------------------------------------
# Part 1b: independent d2 via the S1 Kummer criterion (theory Sec. 3.4)
#   a in Q^x is a square in Q(zeta_N) iff |disc(sqf(a))| | N.
#   s2 = v2(N) = 1: d2 = 1 iff k^{e2} is a square in F, else 2.
#   s2 = 2: d2 = 8/|ker((alpha,beta) -> 4^{alpha e1} k^{beta e2} in
#           F^x/(F^x)^4)|, tested by the rational fourth-power criterion.
# ---------------------------------------------------------------------------

def _disc_abs_divides(d_sqf: int, fac_N: dict) -> bool:
    disc = d_sqf if d_sqf % 4 == 1 else 4 * d_sqf
    disc = abs(disc)
    for p, e in factorize_dict(disc).items():
        if fac_N.get(p, 0) < e:
            return False
    return True


def _square_in_cyclotomic(sign: int, parity: dict, fac_N: dict) -> bool:
    d = sign
    for p, par in parity.items():
        if par:
            d *= p
    return _disc_abs_divides(d, fac_N)


def _fourth_power_relation(alpha, beta, e1, e2, k, fac_N) -> bool:
    vk = factorize_dict(k)
    v4 = {2: 2}
    union = sorted(set(vk) | {2})
    exp = {p: alpha * e1 * v4.get(p, 0) + beta * e2 * vk.get(p, 0) for p in union}
    sign_neg = (k < 0) and ((beta * e2) % 2 == 1)
    a_is_q_square = (not sign_neg) and all(v % 2 == 0 for v in exp.values())
    if not a_is_q_square:
        parity = {p: v % 2 for p, v in exp.items()}
        if _square_in_cyclotomic(-1 if sign_neg else 1, parity, fac_N):
            raise AssertionError(
                f"uncovered case: non-Q-square but square in F "
                f"(k={k}, alpha={alpha}, beta={beta}, e1={e1}, e2={e2})")
        return False
    c_parity = {p: (v // 2) % 2 for p, v in exp.items()}
    return (_square_in_cyclotomic(1, c_parity, fac_N)
            or _square_in_cyclotomic(-1, c_parity, fac_N))


def d2_kummer(m: int, n: int, k: int) -> int:
    l = math.lcm(m, n)
    e1, e2 = l // m, l // n
    fac_N = factorize_dict(2 * l)
    s = fac_N.get(2, 0)
    if s == 1:
        vk = factorize_dict(k)
        parity = {p: (e2 * vk.get(p, 0)) % 2 for p in set(vk) | {2}}
        sign = (-1 if k < 0 else 1) if (e2 % 2 == 1) else 1
        return 1 if _square_in_cyclotomic(sign, parity, fac_N) else 2
    if s == 2:
        kernel = sum(1 for alpha in (0, 1) for beta in range(4)
                     if _fourth_power_relation(alpha, beta, e1, e2, k, fac_N))
        assert kernel in (1, 2, 4, 8) and 8 % kernel == 0, kernel
        return 8 // kernel
    raise AssertionError(f"v2(2l)={s} outside squarefree scope (m={m}, n={n})")


def degree_components(m: int, n: int, k: int):
    """([K_{m,n}:Q], d2, phi(2l), l_odd, gcd(m,n)_odd, l) for squarefree m,n."""
    assert is_squarefree(m) and is_squarefree(n), (m, n)
    l = math.lcm(m, n)
    lodd = odd_part(l)
    godd = odd_part(math.gcd(m, n))
    phi2l = euler_phi(2 * l)
    vm, vn = v2_of(m), v2_of(n)
    assert vm <= 1 and vn <= 1, (m, n)  # squarefree
    h3 = 1 if lodd % 3 == 0 else 0
    h5 = 1 if lodd % 5 == 0 else 0
    d2 = d2_from_table(k, vm, vn, h3, h5)
    degree = phi2l * lodd * godd * d2
    return degree, d2, phi2l, lodd, godd, l


# ---------------------------------------------------------------------------
# Summaries for emp-vs-pred matrices
# ---------------------------------------------------------------------------

def summarise_comparison(levels, pred_mat, emp_mat, count_mat, pi_odd):
    """Threshold summaries + worst pairs. Index i=row(m), j=col(n)."""
    thresholds = {}
    for thr in (0.02, 0.01, 0.005):
        entries = []
        for i, m in enumerate(levels):
            for j, n in enumerate(levels):
                pred = pred_mat[i][j]
                if pred < thr:
                    continue
                emp = emp_mat[i][j]
                rel = (emp - pred) / pred
                entry = {
                    "m": m, "n": n, "pred_c": pred, "emp_c": emp,
                    "count": count_mat[i][j],
                    "ratio_emp_over_pred": emp / pred,
                    "rel_dev": rel,
                    "abs_rel_dev": abs(rel),
                }
                if 0.0 < pred < 1.0 and pi_odd:
                    # Binomial-scale sigma for the relative deviation.
                    sigma_rel = math.sqrt((1.0 - pred) / (pi_odd * pred))
                    entry["z_approx"] = rel / sigma_rel if sigma_rel > 0 else None
                entries.append(entry)
        if not entries:
            thresholds[str(thr)] = {"n_pairs": 0}
            continue
        worst = max(entries, key=lambda e: e["abs_rel_dev"])
        z_entries = [e for e in entries if e.get("z_approx") is not None]
        worst_z = max(z_entries, key=lambda e: abs(e["z_approx"])) if z_entries else None
        mean_abs = sum(e["abs_rel_dev"] for e in entries) / len(entries)
        rms = math.sqrt(sum(e["rel_dev"] ** 2 for e in entries) / len(entries))
        thresholds[str(thr)] = {
            "n_pairs": len(entries),
            "max_abs_rel_dev": worst["abs_rel_dev"],
            "worst_pair": {kk: worst[kk] for kk in
                           ("m", "n", "pred_c", "emp_c", "count",
                            "ratio_emp_over_pred", "rel_dev")},
            "mean_abs_rel_dev": mean_abs,
            "rms_rel_dev": rms,
            "min_ratio_emp_over_pred": min(e["ratio_emp_over_pred"] for e in entries),
            "max_ratio_emp_over_pred": max(e["ratio_emp_over_pred"] for e in entries),
            "max_abs_z_approx": (abs(worst_z["z_approx"]) if worst_z else None),
            "worst_z_pair": ({kk: worst_z[kk] for kk in
                              ("m", "n", "pred_c", "emp_c", "count", "z_approx")}
                             if worst_z else None),
            "worst5_by_abs_rel_dev": [
                {kk: e[kk] for kk in ("m", "n", "pred_c", "emp_c", "count",
                                      "ratio_emp_over_pred", "rel_dev", "abs_rel_dev")}
                for e in sorted(entries, key=lambda e: -e["abs_rel_dev"])[:5]
            ],
        }
    return {"thresholds_pred_ge": thresholds,
            "primary_threshold": 0.02,
            "primary_max_abs_rel_dev_pred_ge_0.02":
                thresholds["0.02"].get("max_abs_rel_dev")}


def zero_matrix(size):
    return [[0] * size for _ in range(size)]


# ---------------------------------------------------------------------------
# Supplementary own k=-30 level counts (literal definitions)
# ---------------------------------------------------------------------------

def count_level_minus30(primes, levels, X, brute=False):
    """levelCountFour(-30, X, m, n) for m,n in levels, odd primes p<=X.

    Fast path filter: if (-30)^t != 1 mod p (t=(p-1)/2) no n can work.
    Brute path checks every (m,n) pair directly (validation only)."""
    size = len(levels)
    counts = zero_matrix(size)
    idx = {v: i for i, v in enumerate(levels)}
    for p in primes:
        if p > X or p == 2:
            continue
        t = (p - 1) // 2
        if brute:
            m_act = [idx[m] for m in levels
                     if t % m == 0 and pow(4, t // m, p) == 1]
            n_act = [idx[n] for n in levels
                     if t % n == 0 and pow(-30, t // n, p) == 1]
        else:
            if pow(-30, t, p) != 1:
                continue
            m_act = [idx[m] for m in levels
                     if t % m == 0 and pow(4, t // m, p) == 1]
            if not m_act:
                continue
            # n=1 is already certified by the filter above.
            n_act = [idx[n] for n in levels
                     if n == 1 or (t % n == 0 and pow(-30, t // n, p) == 1)]
        for i in m_act:
            row = counts[i]
            for j in n_act:
                row[j] += 1
    return counts


# ---------------------------------------------------------------------------
# Part 3: cyclotomic splitting and psi_K
# ---------------------------------------------------------------------------

@lru_cache(maxsize=None)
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
    raise AssertionError(f"order not found a={a} mod={mod}")


def cyclotomic_splitting(n: int, p: int):
    """(f, g, e, n0): residue degree, #primes above p, ramification index.

    p not| n: f = ord_n(p), g = phi(n)/f, e = 1.
    p | n: write n = p^a * n0, p not| n0; f = ord_{n0}(p) (f=1 if n0<=2),
    g = phi(n0)/f, e = phi(n)/(f*g).  Always e*f*g = phi(n)."""
    phin = euler_phi(n)
    if math.gcd(p, n) == 1:
        f = multiplicative_order(p, n)
        assert phin % f == 0
        return f, phin // f, 1, n
    n0 = n
    while n0 % p == 0:
        n0 //= p
    if n0 <= 2:
        f, g = 1, 1
    else:
        f = multiplicative_order(p, n0)
        phin0 = euler_phi(n0)
        assert phin0 % f == 0
        g = phin0 // f
    assert f * g > 0 and phin % (f * g) == 0
    e = phin // (f * g)
    assert e * f * g == phin
    return f, g, e, n0


def psi_cyclotomic_at(n_cyc: int, x: int, primes):
    """(psi_K(x), theta_K(x), psi_excl_{p|n}, contrib_{p|n}, contrib_{e>1}).

    psi_K includes prime ideals powers (von Mangoldt weighting);
    theta_K is the e=1 part only.  Contributions grouped per rational
    prime p: sum_e g * f * log p over p^{f e} <= x."""
    cache_key = n_cyc
    psi_terms, theta_terms, excl_terms, ram_terms, true_ram_terms = [], [], [], [], []
    for p in primes:
        if p > x:
            break
        f, g, e, _n0 = cyclotomic_splitting(n_cyc, p)
        norm1 = p ** f
        if norm1 > x:
            continue
        weight = g * f * math.log(p)  # per prime ideal, per power e
        divides_n = (n_cyc % p == 0)
        norm = norm1
        first = True
        while norm <= x:
            psi_terms.append(weight)
            if first:
                theta_terms.append(weight)
            if divides_n:
                ram_terms.append(weight)
            else:
                excl_terms.append(weight)
            if e > 1:
                true_ram_terms.append(weight)
            first = False
            if norm > x // norm1:
                break
            norm *= norm1
    return (math.fsum(psi_terms), math.fsum(theta_terms), math.fsum(excl_terms),
            math.fsum(ram_terms), math.fsum(true_ram_terms))


def psi_classic_at(x: int, primes):
    """Classical psi(x) = sum_{p^e<=x} log p (independent n=1 path)."""
    terms = []
    for p in primes:
        if p > x:
            break
        norm = p
        while norm <= x:
            terms.append(math.log(p))
            if norm > x // p:
                break
            norm *= p
    return math.fsum(terms)


# --- direct factorisation of Phi_n mod p (ramified validation) -------------

def _poly_trim_frac(poly):
    poly = list(poly)
    while poly and poly[-1] == 0:
        poly.pop()
    return poly


def _poly_mul_frac(a, b):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, av in enumerate(a):
        for j, bv in enumerate(b):
            out[i + j] += av * bv
    return _poly_trim_frac(out)


def _poly_divmod_frac(a, b):
    """Exact Fraction polynomial division (low->high), b nonzero."""
    from fractions import Fraction
    r = _poly_trim_frac([Fraction(x) for x in a])
    b = _poly_trim_frac([Fraction(x) for x in b])
    assert b
    if len(r) < len(b):
        return [], r
    q = [Fraction(0)] * (len(r) - len(b) + 1)
    while r and len(r) >= len(b):
        coeff = r[-1] / b[-1]
        pos = len(r) - len(b)
        q[pos] = coeff
        if len(r) < pos + len(b):
            r += [Fraction(0)] * (pos + len(b) - len(r))
        for i, bv in enumerate(b):
            r[pos + i] -= coeff * bv
        r = _poly_trim_frac(r)
    return _poly_trim_frac(q), r


@lru_cache(maxsize=None)
def cyclotomic_poly_ints(n: int):
    """Phi_n over Z, coefficients low->high (tuple)."""
    if n == 1:
        return (-1, 1)
    numerator = [-1] + [0] * (n - 1) + [1]  # x^n - 1
    denom = [1]
    for d in range(1, n):
        if n % d == 0:
            denom = _poly_mul_frac(denom, list(cyclotomic_poly_ints(d)))
    q, r = _poly_divmod_frac(numerator, denom)
    assert not r, (n, r)
    out = []
    for c in q:
        assert c.denominator == 1, (n, q)
        out.append(int(c))
    return tuple(out)


def _trim_mod(poly, p):
    out = [c % p for c in poly]
    while out and out[-1] == 0:
        out.pop()
    return out


def _poly_mod_divmod(a, b, p):
    r = _trim_mod(a, p)
    b = _trim_mod(b, p)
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
        r = _trim_mod(r, p)
    return _trim_mod(q, p), r


def distinct_irred_factor_degrees(poly_mod_p, p):
    """Degrees of the distinct irreducible factors of a polynomial
    over F_p (multiplicities ignored), sorted."""
    R = _trim_mod(poly_mod_p, p)
    factors = []
    while len(R) > 1:  # degree >= 1
        deg_R = len(R) - 1
        found = None
        for d in range(1, deg_R // 2 + 1):
            for lower in itertools.product(range(p), repeat=d):
                h = list(lower) + [1]  # monic degree d
                _q, rem = _poly_mod_divmod(R, h, p)
                if not rem:
                    found = h
                    break
            if found is not None:
                break
        if found is None:
            factors.append(deg_R)
            break
        factors.append(len(found) - 1)
        while True:
            q, rem = _poly_mod_divmod(R, found, p)
            if rem:
                break
            R = q
    return sorted(factors)


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main():
    t_start = time.time()
    timings = {}

    # ---- sources -------------------------------------------------------
    split_data = None
    levels = list(FALLBACK_LEVELS)
    levels_source = "hardcoded fallback (Phase-43 JSON absent)"
    if PHASE43_SPLIT_JSON.exists():
        split_data = json.loads(PHASE43_SPLIT_JSON.read_text())
        levels = list(split_data["m_required_order"])
        levels_source = "phase43_split.json m_required_order"
    assert len(levels) == 18, levels
    assert all(is_squarefree(m) for m in levels), levels

    s1_data = None
    if PHASE43_S1_JSON.exists():
        s1_data = json.loads(PHASE43_S1_JSON.read_text())

    d2_table = build_d2_table()

    # ---- Part 1: predicted degrees ------------------------------------
    t0 = time.time()
    # Cross-checks: table vs Kummer criterion (all squarefree <=30) and
    # degrees vs the S1 JSON table where available.
    sqf30 = squarefree_upto(30)
    d2_mismatches = []
    s1_degree_mismatches = []
    for k in KS_PREDICTED:
        for m in sqf30:
            for n in sqf30:
                deg, d2, phi2l, lodd, godd, l = degree_components(m, n, k)
                d2k = d2_kummer(m, n, k)
                if d2k != d2:
                    d2_mismatches.append({"k": k, "m": m, "n": n,
                                          "d2_table": d2, "d2_kummer": d2k})
                if s1_data is not None:
                    ref = s1_data["degree_table_squarefree_le_30"][str(k)][f"{m},{n}"]
                    if ref["degree"] != deg or ref["d2"] != d2:
                        s1_degree_mismatches.append(
                            {"k": k, "m": m, "n": n, "degree": deg, "ref_degree": ref["degree"],
                             "d2": d2, "ref_d2": ref["d2"]})
    assert not d2_mismatches, d2_mismatches[:5]
    assert not s1_degree_mismatches, s1_degree_mismatches[:5]

    size = len(levels)
    predicted = {}
    pred_c_by_k = {}
    for k in KS_PREDICTED:
        deg_mat, d2_mat, phi_mat, l_mat, c_mat = [], [], [], [], []
        for m in levels:
            deg_row, d2_row, phi_row, l_row, c_row = [], [], [], [], []
            for n in levels:
                deg, d2, phi2l, lodd, godd, l = degree_components(m, n, k)
                deg_row.append(deg)
                d2_row.append(d2)
                phi_row.append(phi2l)
                l_row.append(l)
                c_row.append(1.0 / deg)
            deg_mat.append(deg_row)
            d2_mat.append(d2_row)
            phi_mat.append(phi_row)
            l_mat.append(l_row)
            c_mat.append(c_row)
        pred_c_by_k[k] = c_mat
        predicted[str(k)] = {
            "degree_matrix_rows_m_cols_n_levels_order": deg_mat,
            "d2_matrix_rows_m_cols_n_levels_order": d2_mat,
            "phi_2l_matrix_rows_m_cols_n_levels_order": phi_mat,
            "l_matrix_rows_m_cols_n_levels_order": l_mat,
            "c_matrix_rows_m_cols_n_levels_order": c_mat,
            "examples": {
                f"{m},{n}": {"degree": degree_components(m, n, k)[0],
                             "c": 1.0 / degree_components(m, n, k)[0]}
                for (m, n) in [(1, 1), (2, 1), (1, 2), (2, 2), (6, 6)]
            },
        }
    timings["degrees_and_crosschecks_s"] = round(time.time() - t0, 3)

    # ---- Part 2: comparison with Phase-43 empiricals at 10^7 -----------
    t0 = time.time()
    empirical = {
        "X": EMP_X,
        "source": "research/phase43/computational/phase43_split.json",
        "denominator": "pi_odd",
        "per_k": {},
        "ks_present_in_source": [],
    }
    pi_odd_phase43 = None
    pi_all_phase43 = None
    if split_data is not None:
        pi_odd_phase43 = split_data["pi_validation"][str(EMP_X)]["pi_odd"]
        pi_all_phase43 = split_data["pi_validation"][str(EMP_X)]["pi_all"]
        empirical["pi_odd"] = pi_odd_phase43
        empirical["pi_all"] = pi_all_phase43
        empirical["pi_all_over_pi_odd_minus_1"] = pi_all_phase43 / pi_odd_phase43 - 1.0
        union = list(split_data["m_union_order"])
        uidx = {v: i for i, v in enumerate(union)}
        for k in KS_PHASE43_JSON:
            if str(k) not in split_data.get("per_k", {}):
                continue
            empirical["ks_present_in_source"].append(k)
            cp = split_data["per_k"][str(k)]["checkpoints"][str(EMP_X)]
            assert cp["pi_odd"] == pi_odd_phase43, (k, cp["pi_odd"], pi_odd_phase43)
            union_mat = cp["level_count_union_matrix_rows_m_cols_n_in_union_order"]
            stored_emp = cp["empirical_c_required_odd_denom_matrix_rows_m_cols_n_in_required_order"]
            assert [len(r) for r in stored_emp] == [size] * size
            count_mat = [[union_mat[uidx[m]][uidx[n]] for n in levels] for m in levels]
            emp_mat = [[count_mat[i][j] / pi_odd_phase43 for j in range(size)]
                       for i in range(size)]
            # Verify our emp derivation against the stored matrix exactly.
            max_diff = max(abs(emp_mat[i][j] - stored_emp[i][j])
                           for i in range(size) for j in range(size))
            assert max_diff < 1e-12, (k, max_diff)
            pred_mat = pred_c_by_k[k]
            ratio_mat = [[emp_mat[i][j] / pred_mat[i][j] for j in range(size)]
                         for i in range(size)]
            summary = summarise_comparison(levels, pred_mat, emp_mat, count_mat,
                                           pi_odd_phase43)
            empirical["per_k"][str(k)] = {
                "count_matrix_rows_m_cols_n_levels_order": count_mat,
                "emp_c_matrix_x1e7_pi_odd_denom": emp_mat,
                "pred_c_matrix": pred_mat,
                "ratio_emp_over_pred_matrix": ratio_mat,
                "stored_emp_matrix_max_abs_diff": max_diff,
                "summary": summary,
            }
    empirical["ks_absent_from_phase43_json"] = [k for k in KS_PREDICTED
                                                if k not in empirical["ks_present_in_source"]]
    timings["phase43_empirical_comparison_s"] = round(time.time() - t0, 3)

    # ---- Supplementary own k=-30 empiricals at 10^7 ---------------------
    t0 = time.time()
    primes_1e7 = primes_upto(EMP_X)
    pi_odd_own = len([p for p in primes_1e7 if p != 2])
    if pi_odd_phase43 is not None:
        assert pi_odd_own == pi_odd_phase43, (pi_odd_own, pi_odd_phase43)
    # Brute-force validation of the fast counter at X=10^3.
    fast_1000 = count_level_minus30(primes_1e7, levels, 1000, brute=False)
    brute_1000 = count_level_minus30(primes_1e7, levels, 1000, brute=True)
    brute_validation_1000 = {"fast_equals_brute": fast_1000 == brute_1000,
                             "X": 1000}
    assert fast_1000 == brute_1000
    counts_m30 = count_level_minus30(primes_1e7, levels, EMP_X, brute=False)
    emp_m30 = [[counts_m30[i][j] / pi_odd_own for j in range(size)] for i in range(size)]
    pred_m30 = pred_c_by_k[-30]
    ratio_m30 = [[emp_m30[i][j] / pred_m30[i][j] for j in range(size)] for i in range(size)]
    supplementary_m30 = {
        "status": "SUPPLEMENTARY own computation (k=-30 absent from phase43_split.json per_k)",
        "X": EMP_X,
        "pi_odd": pi_odd_own,
        "denominator": "pi_odd",
        "method": ("literal levelCountFour(-30,X,m,n): odd primes p<=X, "
                   "t=(p-1)/2, m|t and 4^(t/m)==1, n|t and (-30)^(t/n)==1 (powmod); "
                   "fast filter (-30)^t!=1 skips all n; validated vs brute-force "
                   "all-pairs pass at X=1000 (exact integer equality)"),
        "brute_validation_at_1000": brute_validation_1000,
        "count_matrix_rows_m_cols_n_levels_order": counts_m30,
        "emp_c_matrix_x1e7_pi_odd_denom": emp_m30,
        "pred_c_matrix": pred_m30,
        "ratio_emp_over_pred_matrix": ratio_m30,
        "summary": summarise_comparison(levels, pred_m30, emp_m30, counts_m30, pi_odd_own),
    }
    timings["minus30_own_1e7_s"] = round(time.time() - t0, 3)

    # S1's own k=-30 reference at X=10^6 (context only; superseded above).
    s1_m30_ref = None
    if s1_data is not None and "empirical_k_minus30_own_X1e6" in s1_data:
        ref = s1_data["empirical_k_minus30_own_X1e6"]
        s1_m30_ref = {
            "X": ref["X"], "pi_all_denominator": ref["pi_all"],
            "max_abs_rel_dev_pred_ge_0.02": ref["max_abs_rel_dev_pred_ge_0.02"],
            "mean_abs_rel_dev_pred_ge_0.02": ref["mean_abs_rel_dev_pred_ge_0.02"],
            "note": "Phase-43 S1 own counts at 10^6 with pi_all denominator; "
                    "the pi_odd/pi_all relative difference there is ~1.3e-5.",
        }

    # ---- Part 3: cyclotomic psi_K ---------------------------------------
    t0 = time.time()
    primes_1e6 = [p for p in primes_1e7 if p <= PSI_XMAX]
    assert len(primes_1e6) == 78498, len(primes_1e6)

    # Q sanity (n=1): general splitting path vs classical psi.
    q_sanity = {"checkpoints": []}
    q_ok = True
    for x in PSI_CHECKPOINTS:
        psi_gen = psi_cyclotomic_at(1, x, primes_1e6)[0]
        psi_cl = psi_classic_at(x, primes_1e6)
        diff = abs(psi_gen - psi_cl)
        q_ok = q_ok and diff < 1e-6
        q_sanity["checkpoints"].append(
            {"x": x, "psi_via_n1_splitting": psi_gen, "psi_classic": psi_cl,
             "abs_diff": diff, "psi_over_x": psi_cl / x})
    assert q_ok
    q_sanity["all_match_classical_psi"] = q_ok

    # Direct Phi_n mod p factorisation validation for ramified p|n.
    ram_validation = {}
    for n_cyc in CYC_N:
        phi_ints = cyclotomic_poly_ints(n_cyc)
        entry = {"Phi_n_coeffs_Z_low_to_high": list(phi_ints), "phi_n_degree": euler_phi(n_cyc),
                 "primes_dividing_n": {}}
        for p in primes_upto(n_cyc):
            if n_cyc % p != 0:
                continue
            f, g, e, n0 = cyclotomic_splitting(n_cyc, p)
            poly_mod = [c % p for c in phi_ints]
            degs = distinct_irred_factor_degrees(poly_mod, p)
            expected = [f] * g
            entry["primes_dividing_n"][str(p)] = {
                "p": p, "f": f, "g": g, "e_ramification_index": e, "n0": n0,
                "Phi_n_mod_p_coeffs_low_to_high": _trim_mod(poly_mod, p),
                "distinct_irred_factor_degrees_direct": degs,
                "expected_factor_degrees_[f]*g": expected,
                "matches": degs == expected,
            }
            assert degs == expected, (n_cyc, p, degs, expected)
        ram_validation[str(n_cyc)] = entry

    psi_per_n = {}
    trend = {}
    for n_cyc in CYC_N:
        rows = []
        for x in PSI_CHECKPOINTS:
            psi, theta, psi_excl, ram_contrib, true_ram_contrib = \
                psi_cyclotomic_at(n_cyc, x, primes_1e6)
            rows.append({
                "x": x,
                "psi_K": psi,
                "psi_K_over_x": psi / x,
                "psi_K_minus_x": psi - x,
                "theta_K_e1_only": theta,
                "theta_K_over_x": theta / x,
                "psi_K_excluding_primes_p_divides_n": psi_excl,
                "contribution_primes_p_divides_n": ram_contrib,
                "contribution_true_ramified_e_gt_1": true_ram_contrib,
            })
        last = rows[-1]
        psi_per_n[str(n_cyc)] = {
            "n": n_cyc,
            "phi_n_degree": euler_phi(n_cyc),
            "field": f"Q(zeta_{n_cyc})",
            "checkpoints": rows,
            "primes_dividing_n": [p for p in primes_upto(n_cyc) if n_cyc % p == 0],
            "at_x_1e6": {
                "psi_K_over_x": last["psi_K_over_x"],
                "abs_dev_from_1": abs(last["psi_K_over_x"] - 1.0),
                "ramified_p_divides_n_contribution": last["contribution_primes_p_divides_n"],
                "ramified_relative_to_x": last["contribution_primes_p_divides_n"] / PSI_XMAX,
                "psi_excluding_ramified_over_x":
                    last["psi_K_excluding_primes_p_divides_n"] / PSI_XMAX,
            },
        }
        trend[str(n_cyc)] = {
            "ratio_at_1e3": rows[0]["psi_K_over_x"],
            "ratio_at_1e4": rows[1]["psi_K_over_x"],
            "ratio_at_1e5": rows[2]["psi_K_over_x"],
            "ratio_at_1e6": rows[3]["psi_K_over_x"],
            "abs_dev_at_1e3": abs(rows[0]["psi_K_over_x"] - 1.0),
            "abs_dev_at_1e6": abs(rows[3]["psi_K_over_x"] - 1.0),
            "within_2pct_at_1e6": abs(rows[3]["psi_K_over_x"] - 1.0) <= 0.02,
            "within_6pct_at_1e3": abs(rows[0]["psi_K_over_x"] - 1.0) <= 0.06,
        }
    # Q(zeta_3) == Q(zeta_6) must give identical psi (ramified bookkeeping
    # differs: 2|6 with e=1 vs 2 not| 3).
    same_36 = all(abs(psi_per_n["3"]["checkpoints"][i]["psi_K"]
                      - psi_per_n["6"]["checkpoints"][i]["psi_K"]) < 1e-6
                  for i in range(len(PSI_CHECKPOINTS)))
    timings["psi_cyclotomic_s"] = round(time.time() - t0, 3)

    cyclotomic = {
        "definition": ("psi_K(x) = sum_{mathfrak p} sum_{e>=1, Np^e<=x} log Np "
                       "(prime-ideal powers included, von Mangoldt weighting); "
                       "theta_K(x) (e=1 only) also stored. Per rational prime: "
                       "g * sum_{p^{f e}<=x} f*log(p)."),
        "splitting_rule": ("p not| n: f=ord_n(p), g=phi(n)/f, e=1. "
                           "p|n: n=p^a*n0, f=ord_{n0}(p) (1 if n0<=2), "
                           "g=phi(n0)/f, e=phi(n)/(fg); validated by direct "
                           "factorisation of Phi_n mod p (distinct irreducible "
                           "factor degrees = [f]*g)."),
        "checkpoints": PSI_CHECKPOINTS,
        "Xmax": PSI_XMAX,
        "pi_at_Xmax": len(primes_1e6),
        "per_n": psi_per_n,
        "trend_summary": trend,
        "Q_sanity_n1": q_sanity,
        "Qzeta3_equals_Qzeta6_psi_identical": bool(same_36),
        "ramified_direct_factorisation_validation": ram_validation,
        "all_trend_within_2pct_at_1e6": all(v["within_2pct_at_1e6"] for v in trend.values()),
        "all_trend_within_6pct_at_1e3": all(v["within_6pct_at_1e3"] for v in trend.values()),
    }

    # ---- verdict ---------------------------------------------------------
    discrepancies = []
    formula_matches = True
    for k in KS_PHASE43_JSON:
        if str(k) in empirical["per_k"]:
            mx = empirical["per_k"][str(k)]["summary"]["primary_max_abs_rel_dev_pred_ge_0.02"]
            if mx is None or mx > 0.02:
                formula_matches = False
                discrepancies.append(
                    f"k={k}: max abs rel dev (pred>=0.02) at 10^7 is {mx}, exceeding 2%")
    mx30 = supplementary_m30["summary"]["primary_max_abs_rel_dev_pred_ge_0.02"]
    if mx30 is None or mx30 > 0.02:
        formula_matches = False
        discrepancies.append(
            f"k=-30 (supplementary own 10^7): max abs rel dev (pred>=0.02) is {mx30}, exceeding 2%")
    if not cyclotomic["all_trend_within_2pct_at_1e6"]:
        formula_matches = False
        discrepancies.append("some cyclotomic psi_K(x)/x at x=10^6 deviates from 1 by >2%")
    # Non-substantive caveats (not formula failures).
    caveats = [
        "k=-30 has NO empiricals in research/phase43/computational/phase43_split.json "
        "(per_k covers only 36,18,10,6): the Phase-43-JSON comparison is therefore "
        "4-value-of-k only; k=-30 is covered by the supplementary own 10^7 count in "
        "this file and by Phase-43 S1's own 10^6 reference.",
        "Pairs with tiny predicted c (expected count pi_odd*c << 1000) show large "
        "relative deviations/zero counts from Poisson-scale fluctuations; they are "
        "excluded by the pred>=0.02 primary cutoff (sensitivities at 0.01/0.005 stored).",
        "Denominator convention: emp uses pi_odd=664578; using pi_all=664579 would "
        "scale every emp_c and ratio by pi_odd/pi_all = 1-1.5e-6 (negligible).",
        "Q(zeta_3)=Q(zeta_6) as fields, hence identical psi_K; the duplicate n=3,6 "
        "rows are a bookkeeping cross-check, not two independent fields.",
        "Ramified primes p|n are included in psi_K via the n0-splitting rule and "
        "validated by direct Phi_n mod p factorisation; excluding them changes "
        "psi_K(10^6) by their tabulated contribution (~1e-5 relative).",
    ]
    verdict = {
        "formula_matches_empiricals": bool(formula_matches),
        "psi_trend_ok": bool(cyclotomic["all_trend_within_2pct_at_1e6"]),
        "discrepancies": discrepancies,
        "caveats_not_formula_failures": caveats,
        "headline_max_abs_rel_dev_pred_ge_0.02_phase43_ks": {
            str(k): (empirical["per_k"][str(k)]["summary"]["primary_max_abs_rel_dev_pred_ge_0.02"]
                     if str(k) in empirical["per_k"] else None)
            for k in KS_PHASE43_JSON
        },
        "headline_max_abs_rel_dev_pred_ge_0.02_minus30_supplementary": mx30,
        "headline_text": ("[formula matches empiricals] (pred>=0.02, X=10^7; see caveats)"
                          if formula_matches else
                          "[discrepancies list] " + "; ".join(discrepancies)),
    }

    results = {
        "phase": 44,
        "role": "S2 (Degree/Density Computer)",
        "task": ("Degree formula [K_{m,n}:Q]=phi(2l)*l_odd*gcd(m,n)_odd*d2, "
                 "predicted c=1/[K] for the 18 Phase-43 levels x k={36,18,10,6,-30}; "
                 "comparison vs Phase-43 empiricals at 10^7; cyclotomic psi_K sanity."),
        "levels_18": levels,
        "levels_source": levels_source,
        "ks_predicted": KS_PREDICTED,
        "degree_formula": ("[K_{m,n}:Q] = phi(2l) * l_odd * gcd(m,n)_odd * d2(m,n,k), "
                           "l=lcm(m,n), l_odd=odd part of l; c_{m,n}=1/[K_{m,n}:Q]. "
                           "Source: PHASE43_SPLIT_THEORY.md Sec. 3.5 / Table 3.2."),
        "d2_table_theory_3_2_keys_vm_vn_h3_h5": d2_table,
        "d2_kummer_crosscheck_squarefree_le_30": {
            "pairs_checked_per_k": len(sqf30) ** 2,
            "ks": KS_PREDICTED,
            "mismatches": d2_mismatches,
            "n_mismatches": len(d2_mismatches),
        },
        "s1_degree_table_crosscheck_squarefree_le_30": {
            "source_present": s1_data is not None,
            "n_mismatches": len(s1_degree_mismatches),
            "mismatches": s1_degree_mismatches[:10],
        },
        "predicted": {"per_k": predicted},
        "empirical_phase43_at_1e7": empirical,
        "supplementary_minus30_own_at_1e7": supplementary_m30,
        "phase43_s1_minus30_reference_1e6": s1_m30_ref,
        "cyclotomic_psi": cyclotomic,
        "verdict": verdict,
        "timings_seconds": timings,
        "runtime_seconds": round(time.time() - t_start, 3),
        "python_version": sys.version.split()[0],
    }
    OUT_PATH.write_text(json.dumps(results, indent=1))
    print(f"wrote {OUT_PATH} in {results['runtime_seconds']}s  timings={timings}")
    print(f"levels({len(levels)})={levels}")
    for k in KS_PHASE43_JSON:
        if str(k) in empirical["per_k"]:
            s = empirical["per_k"][str(k)]["summary"]["thresholds_pred_ge"]
            print(f"k={k:>3} X=1e7: pred>=0.02 max_rel={s['0.02']['max_abs_rel_dev']:.4%} "
                  f"(n={s['0.02']['n_pairs']}, worst m={s['0.02']['worst_pair']['m']},"
                  f"n={s['0.02']['worst_pair']['n']})  "
                  f"pred>=0.005 max_rel={s['0.005']['max_abs_rel_dev']:.4%} (n={s['0.005']['n_pairs']})")
    s30 = supplementary_m30["summary"]["thresholds_pred_ge"]
    print(f"k=-30 supplementary own 1e7: pred>=0.02 max_rel={s30['0.02']['max_abs_rel_dev']:.4%} "
          f"(n={s30['0.02']['n_pairs']}, worst m={s30['0.02']['worst_pair']['m']},"
          f"n={s30['0.02']['worst_pair']['n']})  pred>=0.005 max_rel={s30['0.005']['max_abs_rel_dev']:.4%} "
          f"(n={s30['0.005']['n_pairs']})")
    print("psi_K(x)/x by n (x=1e3,1e4,1e5,1e6):")
    for n_cyc in CYC_N:
        rows = psi_per_n[str(n_cyc)]["checkpoints"]
        print(f"  n={n_cyc:>2} phi={euler_phi(n_cyc)}: " +
              ", ".join(f"{r['psi_K_over_x']:.6f}" for r in rows) +
              f"   ramified(p|n)@1e6={rows[-1]['contribution_primes_p_divides_n']:.3f}")
    print(f"Q sanity n=1 match={q_sanity['all_match_classical_psi']}; "
          f"zeta3=zeta6 psi identical={bool(same_36)}")
    print(f"VERDICT: {verdict['headline_text']}")


if __name__ == "__main__":
    main()
