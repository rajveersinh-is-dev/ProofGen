#!/usr/bin/env python3
"""Phase 43 S1 (Split-Density Theorist): exact Kummer degrees d(m,n,k),
c_{m,n}=1/d(m,n,k), finite-pass densities delta(y0), and validation
against the S2 empirical level counts in phase43_split.json.

Stdlib only.  Definitions (Phase41UB.lean):
  levelCountFour: odd primes p<=X with m|t, n|t, 4^(t/m)==k^(t/n)==1,
  t=(p-1)/2.  FinPass_{y0}: those with 4^t==k^t==1 and no bad prime
  level ell<=y0 for either base.

Degree formula implemented here (proved in PHASE43_SPLIT_THEORY.md SS3):
  K_{m,n}=Q(zeta_{2l},4^{1/2m},k^{1/2n}), l=lcm(m,n), m,n squarefree,
  N=2l, a1=4^{l/m}, a2=k^{l/n}, F=Q(zeta_N).
  [K:Q] = phi(N) * (prod_{odd q|l} q^{dim_{F_q} span{[a1],[a2]}}) * d2,
  classes in Q^x/(Q^x)^q for odd q (injective into F^x/(F^x)^q),
  d2 = 2-primary Kummer degree:
    v2(N)=1: d2 = 1 if k^{l/n} is a square in F else 2;
    v2(N)=2: d2 = 8/|ker(Z/2 x Z/4 -> F^x/(F^x)^4)|, kernel tested by
             the rational-fourth-power criterion in the theory note.
  For the five k in {36,18,10,6,-30} the odd part simplifies to
  l_odd*gcd(m,n)_odd (asserted against the rank computation below).

delta(y0) = sum_{S4,Sk subseteq primes<=y0} (-1)^(|S4|+|Sk|) c_{rad,rad}
is evaluated (i) directly as an exact Fraction for y0<=13 and
(ii) by a 4-state DP over odd primes (state = (3|l0,5|l0), which is all
the 2-part degree depends on beyond the parities of m,n) for larger y0.
The DP and the direct sum are asserted equal for y0<=13.
For y0>=5 the DP must also equal delta(5)*prod_{7<=q<=y0} L_q,
L_q = 1-(2q-1)/(q^2(q-1)); this is asserted numerically.

Empirical validation reads the S2 output phase43_split.json in this
directory (level counts to X=10^7 for k in {36,18,10,6}); if absent it
is skipped.  Writes phase43_s1_split_theory.json next to this file.
"""

import json
import sys
import time
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

KS = [36, 18, 10, 6, -30]
PHASE40_DELTA2 = {36: 0.34004, 18: 0.14735, 10: 0.18783, 6: 0.19836, -30: 0.18419}
PRIMES_SMALL = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
                53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

HERE = Path(__file__).resolve().parent
S2_JSON = HERE / "phase43_split.json"
OUT_PATH = HERE / "phase43_s1_split_theory.json"


# ---------------------------------------------------------------------------
# Factorisation helpers (small integers; lru_cached)
# ---------------------------------------------------------------------------

@lru_cache(maxsize=None)
def factorize_tuple(n: int):
    """((p,e),...) prime factorisation of |n|; n!=0."""
    n = abs(n)
    out = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            out.append((d, e))
        d += 1 if d == 2 else 2
    if n > 1:
        out.append((n, 1))
    return tuple(out)


def fac_dict(n: int):
    return dict(factorize_tuple(n))


def is_squarefree_fac(fac) -> bool:
    return all(e == 1 for e in fac.values())


def phi_from_fac(fac) -> int:
    out = 1
    for p, e in fac.items():
        out *= (p - 1) * p ** (e - 1)
    return out


def prod_fac(fac) -> int:
    out = 1
    for p, e in fac.items():
        out *= p ** e
    return out


def disc_of_sqf(d: int) -> int:
    """Fundamental discriminant of Q(sqrt(d)), d squarefree !=0."""
    return d if d % 4 == 1 else 4 * d


def disc_divides(d_sqf: int, fac_N) -> bool:
    """|disc(d_sqf)| divides N, given prime factorisation fac_N of N."""
    disc = abs(disc_of_sqf(d_sqf))
    for p, e in factorize_tuple(disc):
        if fac_N.get(p, 0) < e:
            return False
    return True


def square_in_cyclotomic(sign: int, parity: dict, fac_N) -> bool:
    """a (sign, prime->exponent mod 2) is a square in Q(zeta_N).

    Standard quadratic-subfield criterion: Q(sqrt(a_sqf)) subseteq
    Q(zeta_N) iff disc(a_sqf) | N (conductor-discriminant)."""
    d = sign
    for p, par in parity.items():
        if par:
            d *= p
    return disc_divides(d, fac_N)


# ---------------------------------------------------------------------------
# Base data for a=4 and a=k
# ---------------------------------------------------------------------------

class BaseData:
    def __init__(self, k: int):
        self.k = k
        self.sign = 1 if k > 0 else -1
        self.vk = fac_dict(k)          # prime -> exponent in |k|
        self.v4 = {2: 2}
        self.union_primes = sorted(set(self.v4) | set(self.vk))


BASES = {k: BaseData(k) for k in KS}


# ---------------------------------------------------------------------------
# 2-part degree
# ---------------------------------------------------------------------------

def fourth_power_relation(alpha, beta, e1, e2, base: BaseData, fac_N):
    """True iff a = 4^(alpha*e1) * k^(beta*e2) is a 4th power in Q(zeta_N).

    Exact criterion proved in the theory note S3.3:
    - if a is not a square in Q: a 4th power in F would force a square
      in F; for the five k this never happens when disc(sqf(a)) | N
      (asserted here -- the call raises if it ever would);
    - if a = c^2 in Q: a in (F^x)^4 iff c or -c is a square in F.
    """
    exp = {}
    for p in base.union_primes:
        exp[p] = alpha * e1 * base.v4.get(p, 0) + beta * e2 * base.vk.get(p, 0)
    sign_neg = (base.sign < 0) and ((beta * e2) % 2 == 1)
    a_is_q_square = (not sign_neg) and all(v % 2 == 0 for v in exp.values())
    if not a_is_q_square:
        parity = {p: v % 2 for p, v in exp.items()}
        if square_in_cyclotomic(-1 if sign_neg else 1, parity, fac_N):
            raise AssertionError(
                f"uncovered case: a not Q-square but square in F "
                f"(k={base.k}, alpha={alpha}, beta={beta}, e1={e1}, e2={e2})")
        return False
    c_parity = {p: (v // 2) % 2 for p, v in exp.items()}
    return (square_in_cyclotomic(1, c_parity, fac_N)
            or square_in_cyclotomic(-1, c_parity, fac_N))


def part2_degree(mfac, nfac, lfac, e1, e2, base: BaseData):
    fac_N = dict(lfac)
    fac_N[2] = fac_N.get(2, 0) + 1     # N = 2l
    s = fac_N.get(2, 0)
    if s == 1:
        # A1 trivial (4^e1 is a Q-square); d2 = |<[k^e2]>| mod squares.
        parity = {p: (e2 * base.vk.get(p, 0)) % 2 for p in base.union_primes}
        sign = base.sign if (e2 % 2 == 1) else 1
        return 1 if square_in_cyclotomic(sign, parity, fac_N) else 2
    if s == 2:
        kernel = 0
        for alpha in (0, 1):
            for beta in range(4):
                if fourth_power_relation(alpha, beta, e1, e2, base, fac_N):
                    kernel += 1
        assert kernel in (1, 2, 4, 8) and 8 % kernel == 0, kernel
        return 8 // kernel
    raise AssertionError(f"v2(2l)={s} outside squarefree scope")


# ---------------------------------------------------------------------------
# Odd part degree (rank over F_q), and full degree
# ---------------------------------------------------------------------------

def rank_two_vectors_mod_q(v1, v2, q) -> int:
    z1 = all(x == 0 for x in v1)
    z2 = all(x == 0 for x in v2)
    if z1 and z2:
        return 0
    if z1 or z2:
        return 1
    for i in range(len(v1)):
        for j in range(len(v1)):
            if (v1[i] * v2[j] - v1[j] * v2[i]) % q != 0:
                return 2
    return 1


@lru_cache(maxsize=None)
def degree_components(m: int, n: int, k: int):
    """(degree, d2, odd_degree, phi(2l), l) for squarefree m,n>=1."""
    base = BASES[k]
    mfac, nfac = fac_dict(m), fac_dict(n)
    assert is_squarefree_fac(mfac) and is_squarefree_fac(nfac), (m, n)
    lfac = {}
    for p in set(mfac) | set(nfac):
        lfac[p] = max(mfac.get(p, 0), nfac.get(p, 0))
    l = prod_fac(lfac)
    fac_2l = dict(lfac)
    fac_2l[2] = fac_2l.get(2, 0) + 1
    phi_2l = phi_from_fac(fac_2l)
    e1, e2 = l // m, l // n
    support = sorted(set(lfac) | set(base.v4) | set(base.vk))
    odd_degree = 1
    for q in sorted(p for p in lfac if p != 2):
        v1 = tuple((e1 * base.v4.get(p, 0)) % q for p in support)
        v2 = tuple((e2 * base.vk.get(p, 0)) % q for p in support)
        odd_degree *= q ** rank_two_vectors_mod_q(v1, v2, q)
    d2 = part2_degree(mfac, nfac, lfac, e1, e2, base)
    return (phi_2l * odd_degree * d2, d2, odd_degree, phi_2l, l)


def odd_degree_simplified(m: int, n: int) -> int:
    """l_odd * gcd(m,n)_odd for squarefree m,n."""
    import math
    l = math.lcm(m, n)
    g = math.gcd(m, n)
    def odd_part(x):
        while x % 2 == 0:
            x //= 2
        return x
    return odd_part(l) * odd_part(g)


def squarefree_upto(limit: int):
    out = []
    for x in range(1, limit + 1):
        if is_squarefree_fac(fac_dict(x)):
            out.append(x)
    return out


# ---------------------------------------------------------------------------
# d2 table: depends only on (v2(m), v2(n), 3|l0, 5|l0), l0 = odd part of l
# ---------------------------------------------------------------------------

def build_d2_table():
    table = {}
    for k in KS:
        table[str(k)] = {}
        for vm in (0, 1):
            for vn in (0, 1):
                for h3 in (0, 1):
                    for h5 in (0, 1):
                        m = (2 if vm else 1) * (3 if h3 else 1) * (5 if h5 else 1)
                        n = 2 if vn else 1
                        _, d2, _, _, _ = degree_components(m, n, k)
                        table[str(k)][f"{vm},{vn},{h3},{h5}"] = d2
    # Assert odd-odd case independent of (h3,h5), as proved.
    for k in KS:
        vals = {table[str(k)][f"0,0,{h3},{h5}"]
                for h3 in (0, 1) for h5 in (0, 1)}
        assert len(vals) == 1, (k, vals)
    return table


def d2_from_table(table, k, m, n):
    import math
    lodd = math.lcm(m, n)
    while lodd % 2 == 0:
        lodd //= 2
    vm = 1 if m % 2 == 0 else 0
    vn = 1 if n % 2 == 0 else 0
    h3 = 1 if lodd % 3 == 0 else 0
    h5 = 1 if lodd % 5 == 0 else 0
    return table[str(k)][f"{vm},{vn},{h3},{h5}"]


# ---------------------------------------------------------------------------
# delta(y0): direct exact sum and DP evaluation
# ---------------------------------------------------------------------------

def primes_upto(n: int):
    if n < 2:
        return []
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i:n + 1:i] = b"\x00" * ((n - i * i) // i + 1)
    return [i for i in range(2, n + 1) if sieve[i]]


def subsets_rad(primes_le_y0):
    """[(rad, sign)] over subsets; sign=(-1)^|S|."""
    out = []
    for mask in range(1 << len(primes_le_y0)):
        rad, bits = 1, 0
        for i, q in enumerate(primes_le_y0):
            if (mask >> i) & 1:
                rad *= q
                bits += 1
        out.append((rad, -1 if bits % 2 else 1))
    return out


def delta_direct_fraction(k: int, y0: int) -> Fraction:
    pr = [q for q in PRIMES_SMALL if q <= y0]
    subs = subsets_rad(pr)
    total = Fraction(0)
    for r4, s4 in subs:
        for rk, sk in subs:
            deg = degree_components(r4, rk, k)[0]
            total += Fraction(s4 * sk, deg)
    return total


def delta_dp(k: int, y0: int, d2_table, exact: bool):
    """delta(y0) via factorisation over odd primes with 4-state DP.

    c_{m,n} = G * (prod_{odd q|l} 1/((q-1) q^{1+[q|both]})) * 1/d2,
    G = 1 if m,n odd else 1/2 (the 2-part of 1/phi(2l)).
    """
    one = Fraction(1) if exact else 1.0
    zero = Fraction(0) if exact else 0.0
    def W(num, den):
        return Fraction(num, den) if exact else num / den
    total = zero
    eps_patterns = [(0, 0)] if y0 < 2 else [(a, b) for a in (0, 1) for b in (0, 1)]
    odd_primes = [q for q in PRIMES_SMALL if q <= y0 and q != 2]
    for e4, ek in eps_patterns:
        dp = {(0, 0): one}
        for q in odd_primes:
            opts = [(0, 0, one),
                    (1, 0, -W(1, (q - 1) * q)),
                    (0, 1, -W(1, (q - 1) * q)),
                    (1, 1, W(1, (q - 1) * q * q))]
            ndp = {}
            for (h3, h5), val in dp.items():
                for i4, ik, w in opts:
                    st = (h3 or (q == 3 and (i4 or ik)),
                          h5 or (q == 5 and (i4 or ik)))
                    st = (1 if st[0] else 0, 1 if st[1] else 0)
                    ndp[st] = ndp.get(st, zero) + val * w
            dp = ndp
        gfac = W(1, 2) if (e4 or ek) else one
        block = zero
        for (h3, h5), val in dp.items():
            d2 = d2_table[str(k)][f"{e4},{ek},{h3},{h5}"]
            block += val * gfac * (Fraction(1, d2) if exact else 1.0 / d2)
        total += block if (e4 + ek) % 2 == 0 else -block
    return total


def local_L(q: int) -> float:
    return 1.0 - (2 * q - 1) / (q * q * (q - 1))


# ---------------------------------------------------------------------------
# Empirical validation against S2 JSON
# ---------------------------------------------------------------------------

def validate_against_s2(d2_table):
    if not S2_JSON.exists():
        return {"s2_json_present": False}
    s2 = json.loads(S2_JSON.read_text())
    m_union = s2["m_union_order"]
    out = {"s2_json_present": True,
           "identity_full_sum_exact_all_combinations":
               s2["identity_full_sum_exact_all_combinations"],
           "identity_combinations": 4 * 5 * 5,
           "per_k": {}}
    d2_mismatches = 0
    checked_pairs = 0
    for k in [36, 18, 10, 6]:
        cp = s2["per_k"][str(k)]["checkpoints"]["10000000"]
        pi_odd = cp["pi_odd"]
        mat = cp["level_count_union_matrix_rows_m_cols_n_in_union_order"]
        worst = []
        rels_ge_002 = []
        absdiffs_ge_002 = []
        for i, m in enumerate(m_union):
            for j, n in enumerate(m_union):
                deg, d2, _, _, _ = degree_components(m, n, k)
                if d2 != d2_from_table(d2_table, k, m, n):
                    d2_mismatches += 1
                checked_pairs += 1
                pred = 1.0 / deg
                emp = mat[i][j] / pi_odd
                rel = (emp - pred) / pred if pred > 0 else 0.0
                if pred >= 0.02:
                    rels_ge_002.append(abs(rel))
                    absdiffs_ge_002.append(abs(emp - pred))
                if pred >= 0.005:
                    worst.append((abs(rel), m, n, pred, emp))
        worst.sort(reverse=True)
        out["per_k"][str(k)] = {
            "n_pairs_union": len(m_union) ** 2,
            "max_abs_rel_dev_pred_ge_0.02": max(rels_ge_002) if rels_ge_002 else None,
            "mean_abs_rel_dev_pred_ge_0.02":
                (sum(rels_ge_002) / len(rels_ge_002)) if rels_ge_002 else None,
            "mean_abs_dev_pred_ge_0.02":
                (sum(absdiffs_ge_002) / len(absdiffs_ge_002)) if absdiffs_ge_002 else None,
            "worst5_by_abs_rel_dev": [
                {"m": m, "n": n, "pred_c": p, "emp_c_1e7": e, "abs_rel_dev": a}
                for a, m, n, p, e in worst[:5]],
            "finpass_emp_vs_pred_delta": {},
        }
    out["d2_table_mismatches_union_pairs_x_k"] = d2_mismatches
    out["checked_pairs"] = checked_pairs
    return out


def validate_minus30_empirical(X=10 ** 6):
    """Own empirical level counts for k=-30 (absent from the S2 JSON),
    X=10^6, squarefree levels <=30, by literal powmod conditions."""
    sieve = bytearray(b"\x01") * (X + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(X ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i:X + 1:i] = b"\x00" * ((X - i * i) // i + 1)
    primes = [i for i in range(2, X + 1) if sieve[i]]
    pi_all = len(primes)
    sqf = squarefree_upto(30)
    counts = {m: {n: 0 for n in sqf} for m in sqf}
    for p in primes:
        if p < 3:
            continue
        t = (p - 1) // 2
        a_list = [m for m in sqf if t % m == 0 and pow(4, t // m, p) == 1]
        if not a_list:
            continue
        if pow(-30, t, p) != 1:
            continue
        b_list = [n for n in sqf if t % n == 0 and pow(-30, t // n, p) == 1]
        for m in a_list:
            row = counts[m]
            for n in b_list:
                row[n] += 1
    rels, worst = [], []
    for m in sqf:
        for n in sqf:
            pred = 1.0 / degree_components(m, n, -30)[0]
            emp = counts[m][n] / pi_all
            rel = abs(emp - pred) / pred
            if pred >= 0.02:
                rels.append(rel)
            if pred >= 0.005:
                worst.append((rel, m, n, pred, emp))
    worst.sort(reverse=True)
    # Empirical delta(5) by inclusion-exclusion over primes<=5 (all subset
    # radicals are <=30, hence in the table above).
    subs = subsets_rad([2, 3, 5])
    ie5 = 0
    for r4, s4 in subs:
        for rk, sk in subs:
            ie5 += s4 * sk * counts[r4][rk]
    return {
        "X": X, "pi_all": pi_all,
        "max_abs_rel_dev_pred_ge_0.02": max(rels) if rels else None,
        "mean_abs_rel_dev_pred_ge_0.02": (sum(rels) / len(rels)) if rels else None,
        "worst5_by_abs_rel_dev": [
            {"m": m, "n": n, "pred_c": p, "emp_c": e, "abs_rel_dev": r}
            for r, m, n, p, e in worst[:5]],
        "specific_pairs": {
            f"{m},{n}": {"count": counts[m][n],
                         "emp_c": counts[m][n] / pi_all,
                         "pred_c": 1.0 / degree_components(m, n, -30)[0]}
            for (m, n) in [(30, 1), (30, 2), (2, 1), (6, 1), (10, 1)]},
        "delta5_empirical_ie": ie5 / pi_all,
        "delta5_count_ie": ie5,
    }


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main():
    t0 = time.time()
    sqf30 = squarefree_upto(30)
    d2_table = build_d2_table()

    # Degree table for squarefree m,n<=30, all five k; odd-part simplification.
    degree_table = {}
    odd_simpl_matches = 0
    odd_simpl_checked = 0
    for k in KS:
        degree_table[str(k)] = {}
        for m in sqf30:
            for n in sqf30:
                deg, d2, odd_deg, phi2l, l = degree_components(m, n, k)
                odd_simpl_checked += 1
                if odd_deg == odd_degree_simplified(m, n):
                    odd_simpl_matches += 1
                # d2-table consistency on the whole table
                assert d2 == d2_from_table(d2_table, k, m, n), (k, m, n, d2)
                degree_table[str(k)][f"{m},{n}"] = {
                    "degree": deg, "d2": d2, "odd_degree": odd_deg,
                    "phi_2l": phi2l, "l": l, "c": 1.0 / deg,
                }
    assert odd_simpl_matches == odd_simpl_checked

    # Direct exact delta(y0) for y0<=13 and DP cross-check (exact).
    delta_exact = {}
    for k in KS:
        delta_exact[str(k)] = {}
        for y0 in [0, 2, 3, 5, 7, 11, 13]:
            direct = delta_direct_fraction(k, y0)
            dp = delta_dp(k, y0, d2_table, exact=True)
            assert direct == dp, (k, y0, direct, dp)
            delta_exact[str(k)][str(y0)] = {
                "fraction": f"{direct.numerator}/{direct.denominator}",
                "value": float(direct),
            }

    # DP delta(y0) (float) for a longer list of thresholds.
    y0_list = [0, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
               53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
    delta_dp_vals = {}
    for k in KS:
        delta_dp_vals[str(k)] = {}
        prev = None
        for y0 in y0_list:
            v = float(delta_dp(k, y0, d2_table, exact=False))
            delta_dp_vals[str(k)][str(y0)] = v
            if prev is not None:
                assert v <= prev + 1e-12, (k, y0, v, prev)  # decreasing
            prev = v

    # Limit delta_inf = delta(5) * prod_{q>=7} L_q, with interval.
    Y_TAIL = 10 ** 6
    primes_big = primes_upto(Y_TAIL)
    prod_tail = 1.0
    for q in primes_big:
        if q >= 7:
            prod_tail *= local_L(q)
    tail_factor_lo = 1.0 - 3.0 / Y_TAIL   # prod_{q>Y} L_q in [lo, 1]
    delta_inf = {}
    for k in KS:
        d5 = float(Fraction(delta_exact[str(k)]["5"]["fraction"]))
        est = d5 * prod_tail
        delta_inf[str(k)] = {
            "delta5_exact_fraction": delta_exact[str(k)]["5"]["fraction"],
            "delta5": d5,
            "prod_{7<=q<=1e6} L_q": prod_tail,
            "delta_inf_estimate": est,
            "delta_inf_interval": [est * tail_factor_lo, est],
            "phase40_delta_k2": PHASE40_DELTA2[k],
            "estimate_minus_phase40": est - PHASE40_DELTA2[k],
        }
        # Factorisation check: delta(y0) = delta(5)*prod_{7<=q<=y0} L_q.
        for y0 in [7, 11, 13, 29, 97]:
            prod_y0 = 1.0
            for q in primes_big:
                if 7 <= q <= y0:
                    prod_y0 *= local_L(q)
            pred = d5 * prod_y0
            assert abs(pred - delta_dp_vals[str(k)][str(y0)]) < 1e-12, \
                (k, y0, pred, delta_dp_vals[str(k)][str(y0)])

    # Thresholds: first y0 (in y0_list) with delta(y0) >= 0.9*delta_inf
    # (trivially y0=0; reported to make the point) and first with
    # delta(y0)/delta_inf <= 1.10, 1.05, 1.01 (meaningful closeness).
    thresholds = {}
    for k in KS:
        ref = delta_inf[str(k)]["delta_inf_estimate"]
        entry = {}
        entry["first_y0_delta_ge_0.9_delta_inf"] = next(
            y0 for y0 in y0_list if delta_dp_vals[str(k)][str(y0)] >= 0.9 * ref)
        for ratio in (1.10, 1.05, 1.01):
            entry[f"first_y0_delta_le_{ratio}_delta_inf"] = next(
                (y0 for y0 in y0_list
                 if delta_dp_vals[str(k)][str(y0)] <= ratio * ref), None)
        entry["delta_ge_phase40_all_listed_y0"] = all(
            delta_dp_vals[str(k)][str(y0)] >= PHASE40_DELTA2[k] - 2e-5
            for y0 in y0_list)
        thresholds[str(k)] = entry

    # Empirical validation against S2 (X=10^7 level counts).
    emp = validate_against_s2(d2_table)
    if emp.get("s2_json_present"):
        s2 = json.loads(S2_JSON.read_text())
        for k in [36, 18, 10, 6]:
            comp = {}
            for y0s, empv in s2["per_k"][str(k)]["delta_emp_at_1e7"].items():
                y0 = int(y0s)
                pred = delta_dp_vals[str(k)][str(y0)]
                comp[y0s] = {"emp_1e7": empv, "pred_delta": pred,
                             "emp_minus_pred": empv - pred}
            emp["per_k"][str(k)]["finpass_emp_vs_pred_delta"] = comp

    emp_minus30 = validate_minus30_empirical()

    results = {
        "phase": 43, "role": "S1 Split-Density Theorist",
        "empirical_k_minus30_own_X1e6": emp_minus30,
        "ks": KS, "phase40_delta_k2": PHASE40_DELTA2,
        "squarefree_le_30": sqf30,
        "degree_table_squarefree_le_30": degree_table,
        "odd_part_simplification_checked_pairs": odd_simpl_checked,
        "odd_part_simplification_matches": odd_simpl_matches,
        "d2_table_keys": "v2(m),v2(n),3|l_odd,5|l_odd",
        "d2_table": d2_table,
        "delta_exact_direct_le_13": delta_exact,
        "delta_dp_float": delta_dp_vals,
        "delta_inf": delta_inf,
        "thresholds": thresholds,
        "empirical_validation_vs_s2": emp,
        "runtime_seconds": round(time.time() - t0, 3),
        "python_version": sys.version.split()[0],
    }
    OUT_PATH.write_text(json.dumps(results, indent=1))
    print(f"wrote {OUT_PATH} in {results['runtime_seconds']}s")
    for k in KS:
        di = delta_inf[str(k)]
        print(f"k={k}: delta(5)={di['delta5']:.6f} "
              f"delta_inf={di['delta_inf_estimate']:.6f} "
              f"phase40={PHASE40_DELTA2[k]} diff={di['estimate_minus_phase40']:+.2e} "
              f"thresholds={thresholds[str(k)]}")
    if emp.get("s2_json_present"):
        for k in [36, 18, 10, 6]:
            e = emp["per_k"][str(k)]
            print(f"k={k} emp-vs-pred c (pred>=0.02): "
                  f"max_rel={e['max_abs_rel_dev_pred_ge_0.02']:.4f} "
                  f"mean_abs_rel={e['mean_abs_rel_dev_pred_ge_0.02']:.4f} "
                  f"mean_abs={e['mean_abs_dev_pred_ge_0.02']:.2e}")
        print("d2 table mismatches (union pairs):",
              emp["d2_table_mismatches_union_pairs_x_k"])


if __name__ == "__main__":
    main()
