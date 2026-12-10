#!/usr/bin/env python3
"""
Phase 70 -- 2-adic sanity check of the Phase 43 section 3.4 transcription.

WHAT THIS IS
------------
A bounded computational sanity check (EVIDENCE, not proof) of the
2-part degree d_2 predictor transcribed from
research/phase43/PHASE43_SPLIT_THEORY.md section 3.4 (lines 351-430).

Transcribed tests (section 3.4, verbatim logic):
  * Quadratic criterion (named input in 3.4): for squarefree d != 0 and
    F = Q(zeta_N),  Q(sqrt(d)) subset F  iff  |disc Q(sqrt(d))| | N,
    disc(d) = d if d = 1 (mod 4) else 4d.  Hence a in Q^x is a square
    in F iff |disc(sqf(a))| | N, sqf = squarefree kernel.
  * Case s2 = 1 (m,n both odd): e1=l/m, e2=l/n odd, a1=4^e1 is a
    rational square, and d_2 = 1 iff k^e2 is a square in F
    (sqf(k^e2)=sqf(k) since e2 odd), else d_2 = 2.
  * Case s2 = 2 (l=2*l0, l0 odd, N=4*l0): A1=[a1] has order | 2 and
    A2=[a2] has order | 4 in F^x/(F^x)^4; phi: Z/2 x Z/4 -> <A1,A2>,
    d_2 = 8/|ker phi|; (alpha,beta) in ker phi iff
    a = 4^(alpha e1) k^(beta e2) is a 4th power in F.
    Fourth-power criterion of 3.4:
      (i)  a not a square in F  =>  a not a 4th power in F.
      (ii) a = c^2, c in Q^x    =>  a in (F^x)^4 iff c or -c is a
           square in F (tested by the quadratic criterion).
    D-rule (3.4, = (ii) specialised): with D=|sqf(c)|, the relation
    holds iff D=1, or (D odd > 1 and D | l0); it is false if D even.
    This script implements (ii) directly AND the D-rule, and counts
    disagreements (transcription cross-check).

CRITICAL GAP IN SECTION 3.4 AS WRITTEN (not patched over):
  (i)+(ii) decide a relation (alpha,beta) only if a is NOT a square
  in F (then false, by (i)) or a IS a rational square (then (ii)).
  If a is not a rational square but IS a square in F, section 3.4
  gives no decision.  For the five table values k in {36,18,10,6,-30}
  this never happens (3.4 line 392: "case (i) is always decisive";
  sqf(k) has discr. 2-adic valuation >= 3, or k=36 is a square).
  For general k it DOES happen: when beta*e2 is odd, sqf(a)=sqf(k)
  for ANY k (the 4^(alpha e1) factor contributes only even
  exponents), a is then not a rational square unless sqf(k)=1, and
  a is a square in F iff |disc(sqf(k))| | 4*l0.  Whenever sqf(k) is
  odd, != 1, and |sqf(k)| | l0, such relations are UNDECIDED by
  section 3.4 as written.  This script reports them as such (three-
  valued statuses; d_2 as the set of values over all subgroups
  ker phi of Z/2 x Z/4 consistent with the decided relations)
  instead of silently treating (i) as an "iff".

BOUNDS (explicit):
  * Full census (fast predictor): squarefree 1<=m,n<=200,
    all k with 1<=|k|<=50, k != 0 (100 values).
  * Direct-vs-fast validation + necessary-condition pass:
    squarefree m,n <= 60, all 100 k values (direct enumeration).
  * Table 3.2 validation (direct): five k, squarefree m,n <= 200.
  The fast predictor is the algebraic simplification of the direct
  one obtained from the parity structure spelled out in 3.4
  (beta*e2 even => a is a rational square; beta*e2 odd => sqf(a)=sqf(k));
  agreement is verified on the validation range and for the five
  table k up to 200.  s = v2(2l) in {1,2} throughout (m,n squarefree).

NECESSARY CONDITIONS checked (section "NC" in the output):
  NC1 (norm, squares): if a in Q^x is a square in F=Q(zeta_N), then
      Norm(a)=a^phi(N) is a square in Q (exact exponent/sign check).
  NC2 (norm, 4th powers): if a is a 4th power in F, then a^phi(N)
      is a 4th power in Q (exact check).  Norm(a)=a^phi(N) since a
      is rational.
  NC3 (2-adic local, mod 8): if odd integer a is a square in F then
      it is a square in the completion F_lambda = Q2(zeta_N), whose
      degree d_lambda = phi(2^s) * ord_{l_odd}(2) (unramified odd
      part x totally ramified 2-part).  Norm = a^d_lambda is a
      square in Q2, so if d_lambda is odd then a = 1 (mod 8).
  NC4 (2-adic local, mod 16 + valuation): if a is a 4th power in F,
      a^d_lambda is a 4th power in Q2; hence 4 | d_lambda*v2(a)
      and, for odd a, a^d_lambda = 1 (mod 16).
  These are NECESSARY only.  NC1/NC2 are vacuous when 4 | phi(N)
  resp. phi(N) even enough; the script counts how often each test
  is active.  Membership in cyclotomic fields is NOT decided by
  this script beyond the transcribed section 3.4 criteria.

LABELS: counts/cross-checks below are VERIFIED FACT about the
transcribed predictor and the stated necessary conditions within
the stated bounds (recomputed).  The overall sanity verdict is
[HEURISTIC / necessary-condition sanity]: undecided cases are
genuinely open for Phase 70 (G7-G8), not resolved here.

Run:  python research/phase70/computational/two_adic_check.py
Writes two_adic_results.txt next to this script; prints a summary.
"""
import math
import collections
from pathlib import Path

NMAX = 200          # squarefree m,n <= NMAX in full census
VALID_MAX = 60      # direct-vs-fast + NC validation subrange
KABS = 50           # 1 <= |k| <= KABS, k != 0
TABLE_KS = [36, 18, 10, 6, -30]
ELEMS = [(a, b) for a in (0, 1) for b in range(4)]  # idx = 4*a+beta


# ---------------------------------------------------------------- basics
def factorize(n):
    """n >= 1 -> dict prime->exp by trial division (n small here)."""
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def v2_int(n):
    n = abs(n)
    c = 0
    while n % 2 == 0:
        n //= 2
        c += 1
    return c


def phi_int(n):
    r = factorize(n)
    out = n
    for p in r:
        out = out // p * (p - 1)
    return out


def ord_mod(a, m):
    """Multiplicative order of a modulo m (m odd, gcd(a,m)=1 assumed)."""
    if m == 1:
        return 1
    x = 1 % m
    for i in range(1, 10 ** 6):
        x = (x * a) % m
        if x == 1:
            return i
    raise ValueError("order not found")


def disc_of_sqf(d):
    """disc Q(sqrt(d)) = d if d==1 (mod 4) else 4d (d squarefree != 0)."""
    return d if d % 4 == 1 else 4 * d


def disc_divides(d_sqf, N):
    return N % abs(disc_of_sqf(d_sqf)) == 0


def sqf_from_exps(sign, exps):
    """sign in {+1,-1}; exps iterable of (p, e). Product p^(e mod 2)."""
    out = sign
    for p, e in exps:
        if e & 1:
            out *= p
    return out


def is_squarefree(n):
    return all(v == 1 for v in factorize(n).values())


# ------------------------------------------------------------- subgroups
def _add_elem(i, j):
    a1, b1 = ELEMS[i]
    a2, b2 = ELEMS[j]
    return 4 * (a1 ^ a2) + ((b1 + b2) % 4)


SUBGROUP_MASKS = []
for _mask in range(256):
    if not (_mask & 1):            # identity (0,0) has idx 0
        continue
    _ok = True
    for _i in range(8):
        if not (_mask >> _i) & 1:
            continue
        for _j in range(8):
            if (_mask >> _j) & 1 and not (_mask >> _add_elem(_i, _j)) & 1:
                _ok = False
                break
        if not _ok:
            break
    if _ok:
        SUBGROUP_MASKS.append(_mask)

_POSS_CACHE = {}


def possible_d2(true_mask, false_mask):
    """All 8/|H| over subgroups H containing true_mask, avoiding false."""
    key = (true_mask, false_mask)
    hit = _POSS_CACHE.get(key)
    if hit is None:
        vals = set()
        for h in SUBGROUP_MASKS:
            if (h & true_mask) == true_mask and (h & false_mask) == 0:
                vals.add(8 // bin(h).count("1"))
        hit = tuple(sorted(vals))
        _POSS_CACHE[key] = hit
    return hit


# ------------------------------------------------------------------ data
class KData:
    __slots__ = ("k", "sign", "v2k", "absodd", "primes", "sqf", "disc_sqf",
                 "abs_disc_sqf", "cache_even", "cache_odd_sqf1", "category")

    def __init__(self, k):
        self.k = k
        self.sign = 1 if k > 0 else -1
        f = factorize(abs(k))
        self.v2k = f.get(2, 0)
        self.absodd = abs(k) >> self.v2k
        self.primes = sorted(f.items())          # (p, v_p(|k|))
        self.sqf = sqf_from_exps(self.sign, self.primes)
        self.disc_sqf = disc_of_sqf(self.sqf)
        self.abs_disc_sqf = abs(self.disc_sqf)
        if self.sqf == 1:
            self.category = "SQF1"
        elif self.sqf % 2 == 0:
            self.category = "SQF_EVEN"
        else:
            self.category = "SQF_ODD_NE1"
        # cache_even[(alpha*e1par, tpar)] = D=|sqf(c)| for beta even:
        # c exponents: 2: alpha*e1 + t*v2(k); odd p: t*v_p(k), t=beta*e2/2.
        self.cache_even = {}
        for addpar in (0, 1):
            for tpar in (0, 1):
                d = 1
                # prime 2 separately: self.primes omits it when k is odd,
                # but the c-exponent at 2 is alpha*e1 + t*v2(k) regardless.
                if (addpar + tpar * self.v2k) & 1:
                    d *= 2
                for p, vp in self.primes:
                    if p != 2 and (tpar * vp) & 1:
                        d *= p
                self.cache_even[(addpar, tpar)] = d
        # beta odd and sqf(k)=1 (k a positive rational square):
        # c exponents //2-parity: odd p: (v_p/2)%2; 2: alpha*e1par + (v2/2)%2.
        self.cache_odd_sqf1 = {}
        if self.sqf == 1:
            for addpar in (0, 1):
                d = 1
                if (addpar + self.v2k // 2) & 1:   # prime 2 (absent if k odd)
                    d *= 2
                for p, vp in self.primes:
                    if p == 2:
                        continue
                    assert vp % 2 == 0
                    if (vp // 2) & 1:
                        d *= p
                self.cache_odd_sqf1[addpar] = d


class PairData:
    __slots__ = ("m", "n", "l", "lodd", "l0", "s", "vm", "vn", "e1", "e2",
                 "v2e1", "v2e2", "N", "phiN", "dlambda")

    def __init__(self, m, n):
        self.m, self.n = m, n
        self.l = math.lcm(m, n)
        self.s = v2_int(2 * self.l)              # 1 if l odd, 2 if l even
        self.vm, self.vn = v2_int(m), v2_int(n)  # 0/1 (squarefree)
        self.e1, self.e2 = self.l // m, self.l // n
        self.v2e1, self.v2e2 = v2_int(self.e1), v2_int(self.e2)
        self.N = 2 * self.l
        self.lodd = self.l >> v2_int(self.l)
        self.l0 = self.l // 2 if self.s == 2 else None
        self.phiN = phi_int(self.N)
        # local degree [Q2(zeta_N):Q2] = phi(2^s) * ord_{l_odd}(2)
        self.dlambda = (1 if self.s == 1 else 2) * ord_mod(2, self.lodd)
        # structural assertions from 3.4 (squarefree m,n)
        if self.s == 1:
            assert self.vm == 0 and self.vn == 0
            assert self.e1 % 2 == 1 and self.e2 % 2 == 1
        else:
            assert self.l0 % 2 == 1 and self.vm + self.vn >= 1
            assert (self.e2 % 2 == 1) == (self.vn == 1)
            assert (self.e1 % 2 == 1) == (self.vm == 1)


def d_rule_true(D, l0):
    """3.4 D-rule: relation holds iff D=1, or D odd>1 and D|l0; false if D even."""
    if D == 1:
        return True
    if D % 2 == 0:
        return False
    return l0 % D == 0


# ------------------------------------------------------- direct predictor
def relation_exps(alpha, beta, kd, e1, e2):
    """Exponents/sign of a = 4^(alpha e1) k^(beta e2) (integer, != 0)."""
    be = beta * e2
    sign = kd.sign if (be & 1) else 1
    exps = [(2, 2 * alpha * e1 + be * kd.v2k)]
    exps += [(p, be * vp) for p, vp in kd.primes if p != 2]
    return sign, exps


def direct_relation(alpha, beta, kd, pd):
    """Returns (status, is_sqF, is_Qsq, sign, exps, drule_mismatch).
    status: True/False, or None = UNDECIDED by 3.4 as written."""
    sign, exps = relation_exps(alpha, beta, kd, pd.e1, pd.e2)
    is_qsq = (sign > 0) and all(e % 2 == 0 for _, e in exps)
    sqf_a = sqf_from_exps(sign, exps)
    is_sqf = disc_divides(sqf_a, pd.N)
    drule_mismatch = False
    if not is_sqf:
        # (i): a 4th power in F would be a square in F.  Decided FALSE.
        return False, is_sqf, is_qsq, sign, exps, drule_mismatch
    if is_qsq:
        # (ii): a=c^2, c>0 in Q; a in (F^x)^4 iff c or -c square in F.
        c_exps = [(p, e // 2) for p, e in exps]
        sqf_c = sqf_from_exps(1, c_exps)
        status = disc_divides(sqf_c, pd.N) or disc_divides(-sqf_c, pd.N)
        drule_mismatch = (status != d_rule_true(abs(sqf_c), pd.l0))
        return status, is_sqf, is_qsq, sign, exps, drule_mismatch
    # not a rational square but a square in F: 3.4 gives no decision.
    return None, is_sqf, is_qsq, sign, exps, drule_mismatch


def direct_predict(pd, kd, nc=None):
    """Returns (possible_d2_tuple, step1, undecided_mask, true_mask)."""
    if pd.s == 1:
        if nc is not None:
            nc_square(kd, pd, nc)
        # k^e2 square in F?  (e2 odd, so sqf(k^e2)=sqf(k); computed directly)
        sign = kd.sign if (pd.e2 & 1) else 1
        exps = [(p, pd.e2 * vp) for p, vp in kd.primes]
        is_sq = disc_divides(sqf_from_exps(sign, exps), pd.N)
        d2 = 1 if is_sq else 2
        return (d2,), 1, 0, (1 if d2 == 1 else 0)
    true_mask = false_mask = undec_mask = 0
    for alpha in (0, 1):
        for beta in range(4):
            idx = 4 * alpha + beta
            status, is_sqf, _iq, sign, exps, dm = direct_relation(
                alpha, beta, kd, pd)
            if nc is not None:
                nc['drule_mismatch'] += 1 if dm else 0
                if dm and len(nc['_examples']) < 10:
                    nc['_examples'].append(
                        f"D-rule mismatch m={pd.m} n={pd.n} k={kd.k} "
                        f"alpha={alpha} beta={beta}")
                if is_sqf:
                    nc_square_exps(sign, exps, pd, nc)
                if status is True:
                    nc_fourth_exps(sign, exps, pd, nc)
            if status is True:
                true_mask |= 1 << idx
            elif status is False:
                false_mask |= 1 << idx
            else:
                undec_mask |= 1 << idx
    poss = possible_d2(true_mask, false_mask)
    step1 = 1 if (true_mask >> 4) & 1 else 2     # relation (1,0): idx 4
    return poss, step1, undec_mask, true_mask


# ---------------------------------------------------------- fast predictor
def fast_predict(pd, kd):
    """Algebraic simplification of direct_predict (see module docstring).
    Returns (possible_d2_tuple, step1, undecided_mask, true_mask)."""
    if pd.s == 1:
        d2 = 1 if pd.N % kd.abs_disc_sqf == 0 else 2
        return (d2,), 1, 0, (1 if d2 == 1 else 0)
    true_mask = false_mask = undec_mask = 0
    e1par = pd.e1 & 1
    # Branch on beta*e2 parity (NOT beta parity): beta odd with e2 even
    # still gives a rational square, with t = beta*e2/2.
    tpar_of_beta = [(((beta * pd.e2) // 2) & 1) if (beta * pd.e2) % 2 == 0
                    else None for beta in range(4)]
    disc_bool = None        # |disc(sqf(k))| | N, computed lazily
    for alpha in (0, 1):
        addpar = (alpha * e1par) & 1
        for beta in range(4):
            idx = 4 * alpha + beta
            if (beta * pd.e2) % 2 == 0:
                status = d_rule_true(
                    kd.cache_even[(addpar, tpar_of_beta[beta])], pd.l0)
            elif kd.sqf == 1:
                status = d_rule_true(kd.cache_odd_sqf1[addpar], pd.l0)
            else:
                if disc_bool is None:
                    disc_bool = (pd.N % kd.abs_disc_sqf == 0)
                status = False if not disc_bool else None
            if status is True:
                true_mask |= 1 << idx
            elif status is False:
                false_mask |= 1 << idx
            else:
                undec_mask |= 1 << idx
    poss = possible_d2(true_mask, false_mask)
    step1 = 1 if (true_mask >> 4) & 1 else 2
    return poss, step1, undec_mask, true_mask


# ------------------------------------------------------------- Table 3.2
def table_d2(vm, vn, k, lodd):
    h3 = 1 if lodd % 3 == 0 else 0
    h5 = 1 if lodd % 5 == 0 else 0
    if (vm, vn) == (0, 0):
        return 1 if k == 36 else 2
    if (vm, vn) == (0, 1):
        return 2 if k == 36 else 4
    if (vm, vn) == (1, 0):
        if k == 36 or k == 18:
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
    raise ValueError((vm, vn, k))


# ------------------------------------------- necessary-condition checks
def nc_square_exps(sign, exps, pd, nc):
    """NC1 + NC3 for an element a (given by sign/exponents) claimed
    to be a square in F."""
    nc['nc1_checked'] += 1
    if pd.phiN % 2 == 1:
        nc['nc1_phi_odd'] += 1
    bad = False
    if sign < 0 and pd.phiN % 2 == 1:
        bad = True                      # a^phi < 0 cannot be a Q-square
    if any((pd.phiN * e) % 2 for _, e in exps):
        bad = True                      # a^phi not a Q-square (exponents)
    if bad:
        nc['nc1_fail'] += 1
    e2exp = dict(exps).get(2, 0)
    if e2exp == 0:                      # a odd integer
        nc['nc3_eligible'] += 1
        if pd.dlambda % 2 == 1:         # active a priori
            nc['nc3_active'] += 1
            amod8 = sign
            for p, e in exps:
                amod8 = (amod8 * pow(p, e, 8)) % 8
            if amod8 % 8 != 1:
                nc['nc3_fail'] += 1
                if len(nc['_examples']) < 10:
                    nc['_examples'].append(
                        f"NC3 fail m={pd.m} n={pd.n} a_mod8={amod8 % 8}")


def nc_fourth_exps(sign, exps, pd, nc):
    """NC2 + NC4 for a claimed 4th power in F."""
    nc['nc2_checked'] += 1
    bad = False
    if sign < 0 and pd.phiN % 2 == 1:
        bad = True
    if any((pd.phiN * e) % 4 for _, e in exps):
        bad = True
    if bad:
        nc['nc2_fail'] += 1
    e2exp = dict(exps).get(2, 0)
    nc['nc4_checked'] += 1
    if (pd.dlambda * e2exp) % 4 != 0:
        nc['nc4_fail'] += 1
    if e2exp == 0:
        nc['nc4_odd_active'] += 1
        amod16 = sign
        for p, e in exps:
            amod16 = (amod16 * pow(p, e, 16)) % 16
        if pow(amod16 % 16, pd.dlambda, 16) != 1:
            nc['nc4_fail'] += 1
            if len(nc['_examples']) < 10:
                nc['_examples'].append(
                    f"NC4 fail m={pd.m} n={pd.n} amod16={amod16 % 16}")


def nc_square(kd, pd, nc):
    """NC1+NC3 applied to a = k^e2, only when it is a square in F
    (s=1 case); the caller (direct_predict) checks the criterion first
    in table/validation passes via d2==1 -- here simply always called
    and filtered inside by re-testing the criterion."""
    sign = kd.sign if (pd.e2 & 1) else 1
    exps = [(p, pd.e2 * vp) for p, vp in kd.primes]
    if disc_divides(sqf_from_exps(sign, exps), pd.N):
        nc_square_exps(sign, exps, pd, nc)


def new_nc():
    return collections.Counter(_examples=[])


# ------------------------------------------------------------------ main
def main():
    lines = []
    out = lines.append

    sqf_all = [n for n in range(1, NMAX + 1) if is_squarefree(n)]
    pairs_all = [PairData(m, n) for m in sqf_all for n in sqf_all]
    pairs_valid = [pd for pd in pairs_all if pd.m <= VALID_MAX and pd.n <= VALID_MAX]
    kds = [KData(k) for k in range(-KABS, KABS + 1) if k != 0]
    kd_by_k = {kd.k: kd for kd in kds}
    total_combos = len(pairs_all) * len(kds)

    out("Phase 70 -- 2-adic check of Phase 43 section 3.4 transcription")
    out("[HEURISTIC / necessary-condition sanity] overall; individual")
    out("items are labelled VERIFIED FACT (recomputed, within bounds)")
    out("or UNDECIDED BY SECTION 3.4 AS WRITTEN, as marked.  This script")
    out("does NOT prove any degree formula and does NOT decide")
    out("membership in Q(zeta_{2l}) beyond the transcribed 3.4 criteria")
    out("(quadratic-subfield criterion + fourth-power tests (i)/(ii)),")
    out("which are taken as named inputs from section 3.4, not proved here.")
    out("")
    out("BOUNDS")
    out(f"  full census (fast): squarefree 1<=m,n<={NMAX}: {len(sqf_all)} values, "
        f"{len(pairs_all)} pairs; k in [-{KABS},{KABS}]\\{{0}}: {len(kds)} values; "
        f"{total_combos} (m,n,k) combos")
    out(f"  direct validation + NC pass: m,n<={VALID_MAX} squarefree "
        f"({len(pairs_valid)} pairs) x {len(kds)} k = {len(pairs_valid)*len(kds)} combos")
    out(f"  Table 3.2 direct validation: k in {TABLE_KS}, m,n<={NMAX} squarefree")
    out(f"  NOTE: Table 3.2 in section 3.4 is stated only for k in "
        f"{TABLE_KS}; for other k the predictor below is the general")
    out("  (i)/(ii)/D-rule transcription, NOT a table extrapolation.")
    out("")

    # ---- pass 1: direct vs fast (+NC) on validation range ----
    nc_valid = new_nc()
    fv_mismatch = 0
    fv_examples = []
    step_anom = 0
    for pd in pairs_valid:
        for kd in kds:
            poss_d, step1_d, und_d, _t = direct_predict(pd, kd, nc_valid)
            poss_f, step1_f, und_f, _t2 = fast_predict(pd, kd)
            if poss_d != poss_f or step1_d != step1_f or und_d != und_f:
                fv_mismatch += 1
                if len(fv_examples) < 5:
                    fv_examples.append(
                        f"m={pd.m} n={pd.n} k={kd.k} direct={poss_d} fast={poss_f}")
            for vd in poss_d:
                if vd % 1 or (vd & (vd - 1)) != 0 or (2 ** (2 * pd.s)) % vd:
                    step_anom += 1
                if vd % step1_d or (2 ** pd.s) % (vd // step1_d):
                    step_anom += 1
    out("TRANSCRIPTION CROSS-CHECKS [VERIFIED FACT within bounds]")
    out(f"  direct(3.4 (i)/(ii) enumeration) vs fast(parity simplification), "
        f"m,n<={VALID_MAX}, all {len(kds)} k: "
        f"{len(pairs_valid)*len(kds)} combos, mismatches = {fv_mismatch}")
    for e in fv_examples:
        out(f"    MISMATCH {e}")
    out(f"  D-rule vs direct (ii) disagreements (validation pass): "
        f"{nc_valid['drule_mismatch']}")
    out(f"  D1-step/bound anomalies in validation pass: {step_anom}")
    out("")

    # ---- pass 2: Table 3.2 direct validation (+NC), five k to 200 ----
    nc_table = new_nc()
    tab_mismatch = 0
    tab_examples = []
    tab_rows = collections.Counter()
    for pd in pairs_all:
        for kk in TABLE_KS:
            kd = kd_by_k[kk]
            poss_d, _s1, und_d, _t = direct_predict(pd, kd, nc_table)
            poss_f, _s2, _u2, _t2 = fast_predict(pd, kd)
            want = table_d2(pd.vm, pd.vn, kk, pd.lodd)
            tab_rows[(pd.vm, pd.vn, kk)] += 1
            if poss_d != (want,) or poss_f != (want,) or und_d != 0:
                tab_mismatch += 1
                if len(tab_examples) < 10:
                    tab_examples.append(
                        f"m={pd.m} n={pd.n} k={kk} vm={pd.vm} vn={pd.vn} "
                        f"direct={poss_d} fast={poss_f} undecided_mask={und_d} "
                        f"table={want}")
    out(f"  direct AND fast vs Table 3.2, k in {TABLE_KS}, squarefree "
        f"m,n<={NMAX} ({len(pairs_all)*len(TABLE_KS)} combos): "
        f"mismatches = {tab_mismatch}")
    for e in tab_examples:
        out(f"    TABLE MISMATCH {e}")
    out(f"  D-rule vs direct (ii) disagreements (table pass): "
        f"{nc_table['drule_mismatch']}")
    out("")

    # ---- pass 3: full census (fast) ----
    dist_poss = collections.Counter()
    dist_by_vmvn = collections.Counter()
    dist_by_s = collections.Counter()
    pattern_pairs = collections.Counter()
    for pd in pairs_all:
        pattern_pairs[(pd.s, pd.vm, pd.vn, pd.v2e1, pd.v2e2)] += 1
    undecided_combos = 0
    undecided_singleton_poss = 0
    char_mismatch = 0
    char_examples = []
    census_anom = 0
    anom_examples = []
    per_k_undec = collections.Counter()
    per_k_poss = {kd.k: set() for kd in kds}
    undec_examples = []
    step1_dist = collections.Counter()
    for pd in pairs_all:
        for kd in kds:
            poss, step1, und_mask, _t = fast_predict(pd, kd)
            dist_poss[poss] += 1
            dist_by_s[(pd.s, poss)] += 1
            dist_by_vmvn[((pd.vm, pd.vn), poss)] += 1
            per_k_poss[kd.k].add(poss)
            step1_dist[(pd.s, step1)] += 1
            if und_mask:
                undecided_combos += 1
                per_k_undec[kd.k] += 1
                if len(poss) == 1:
                    undecided_singleton_poss += 1
                if len(undec_examples) < 8:
                    undec_examples.append(
                        f"m={pd.m} n={pd.n} k={kd.k} l={pd.l} l0={pd.l0} "
                        f"sqf(k)={kd.sqf} possible_d2={poss}")
            # derived characterisation of 'some relation undecided':
            char = (pd.s == 2 and pd.vn == 1 and kd.sqf % 2 == 1
                    and kd.sqf != 1 and pd.l0 % abs(kd.sqf) == 0)
            if char != (und_mask != 0):
                char_mismatch += 1
                if len(char_examples) < 5:
                    char_examples.append(
                        f"m={pd.m} n={pd.n} k={kd.k} char={char} "
                        f"undecided_mask={und_mask}")
            for vd in poss:
                bad = ((vd & (vd - 1)) != 0 or (2 ** (2 * pd.s)) % vd != 0
                       or vd % step1 != 0 or (2 ** pd.s) % (vd // step1) != 0)
                if bad:
                    census_anom += 1
                    if len(anom_examples) < 10:
                        anom_examples.append(
                            f"m={pd.m} n={pd.n} k={kd.k} s={pd.s} "
                            f"d2={vd} step1={step1}")
    out("FULL CENSUS (fast predictor; equals direct on validation range)")
    out(f"  combos = {total_combos}")
    out(f"  d2 possible-set distribution (whole census):")
    for poss in sorted(dist_poss, key=lambda t: (len(t), t)):
        tag = "UNDECIDED (set-valued)" if len(poss) > 1 else ""
        out(f"    {str(poss):22s} {dist_poss[poss]:>9d}  {tag}")
    out(f"  combos with >=1 undecided relation: {undecided_combos} "
        f"({undecided_combos/total_combos:.2%} of census); of these, "
        f"possible-set still singleton: {undecided_singleton_poss}")
    out(f"  characterisation check [undecided iff s=2, vn=1, sqf(k) odd !=1,")
    out(f"  |sqf(k)| | l0]: mismatches = {char_mismatch}")
    for e in char_examples:
        out(f"    CHAR MISMATCH {e}")
    out(f"  D1-step/bound anomalies (d2 | 2^(2s), step1 | 2^s, "
        f"step2=d2/step1 | 2^s, for every possible d2): {census_anom}")
    for e in anom_examples:
        out(f"    ANOMALY {e}")
    out(f"  step1 distribution by (s, step1): {dict(sorted(step1_dist.items()))}")
    out("")
    out("  d2 distribution by (vm,vn) [singleton outcomes only; "
        "set-valued rows shown as tuples]:")
    for key in sorted(dist_by_vmvn):
        out(f"    (vm,vn)={key[0]}  possible={key[1]}  n={dist_by_vmvn[key]}")
    out("")
    out("  first undecided examples (deterministic loop order):")
    for e in undec_examples:
        out(f"    {e}")
    out("")

    # ---- test-input tabulation ----
    out("TEST-INPUT TABULATION (section 3.4 inputs)")
    out("  v2(l) = s-1 for squarefree m,n (l squarefree); s = v2(2l).")
    out("  pair counts by (s, vm, vn, v2(l/m), v2(l/n)) "
        f"({len(pairs_all)} pairs; multiply by {len(kds)} for combos):")
    for key in sorted(pattern_pairs):
        out(f"    s={key[0]} vm={key[1]} vn={key[2]} v2e1={key[3]} "
            f"v2e2={key[4]}  pairs={pattern_pairs[key]}")
    out("")
    out("  k inventory: k | v2(k) | |oddpart| mod4 | mod8 | sqf(k) | "
        "disc(sqf(k)) | category | undecided combos in census")
    for kd in kds:
        out(f"    k={kd.k:>3d} v2k={kd.v2k} oddmod4={kd.absodd % 4} "
            f"oddmod8={kd.absodd % 8} sqf={kd.sqf:>3d} "
            f"disc={kd.disc_sqf:>4d} {kd.category:12s} "
            f"undec={per_k_undec.get(kd.k, 0)}")
    out("")

    # ---- necessary conditions summary ----
    def fmt_nc(nc, label):
        out(f"  {label}:")
        out(f"    NC1 (norm square) checked={nc['nc1_checked']} "
            f"fail={nc['nc1_fail']} (phi(N) odd cases: {nc['nc1_phi_odd']}; "
            f"NC1 is vacuous on exponents whenever phi(N) even)")
        out(f"    NC2 (norm 4th power) checked={nc['nc2_checked']} "
            f"fail={nc['nc2_fail']}")
        out(f"    NC3 (local mod8) eligible(odd a)={nc['nc3_eligible']} "
            f"active(d_lambda odd)={nc['nc3_active']} fail={nc['nc3_fail']}")
        out(f"    NC4 (local mod16/val) checked={nc['nc4_checked']} "
            f"odd-active={nc['nc4_odd_active']} fail={nc['nc4_fail']}")
    out("NECESSARY CONDITIONS [VERIFIED FACT that no violation occurs in")
    out("the stated ranges; the conditions themselves are necessary,")
    out("not sufficient -- membership in F is not decided by them]")
    fmt_nc(nc_valid, f"validation pass (direct, m,n<={VALID_MAX}, all k)")
    fmt_nc(nc_table, f"table pass (direct, five k, m,n<={NMAX})")
    nc_examples = nc_valid['_examples'] + nc_table['_examples']
    out(f"  NC/D-rule failure examples recorded: {len(nc_examples)}")
    for e in nc_examples[:10]:
        out(f"    {e}")
    out("")

    out("ANOMALIES")
    n_anom = (fv_mismatch + tab_mismatch + char_mismatch + census_anom
              + step_anom + nc_valid['drule_mismatch']
              + nc_table['drule_mismatch'] + nc_valid['nc1_fail']
              + nc_table['nc1_fail'] + nc_valid['nc2_fail']
              + nc_table['nc2_fail'] + nc_valid['nc3_fail']
              + nc_table['nc3_fail'] + nc_valid['nc4_fail']
              + nc_table['nc4_fail'])
    out(f"  total anomaly count (all categories above): {n_anom}")
    if n_anom == 0:
        out("  NONE.  In particular: predicted d2 always divides 2^(2s),")
        out("  step1 always divides 2^s, step2 = d2/step1 always divides")
        out("  2^s (for every element of every possible-set), and the")
        out("  transcription reproduces Table 3.2 exactly for its five k.")
    out("  SEPARATE FROM ANOMALIES: 'undecided' combos above are not")
    out("  transcription errors; they are cases section 3.4 as written")
    out("  does not decide (see header).  Phase 70 G7-G8 must supply")
    out("  the missing quartic test for sqf(k) odd != 1 with |sqf(k)| | l0")
    out("  (and vn=1, s=2) before a single-valued d2 exists there.")
    out("")
    out("WHAT THIS DOES / DOES NOT SHOW")
    out("  DOES: validates the transcription (direct (i)/(ii) enumeration")
    out("  == parity simplification on m,n<=60 all k; == Table 3.2 for the")
    out("  five k to m,n<=200; D-rule == (ii) everywhere tested); tabulates")
    out("  section 3.4 test inputs and predicted d2 over the full census;")
    out("  confirms Phase 69 bound structure (2^(2s), steps | 2^s) for")
    out("  every prediction (including every member of undecided")
    out("  possible-sets); confirms Q-side necessary conditions NC1-NC4")
    out("  in the stated ranges (mostly vacuous parts counted honestly).")
    out("  DOES NOT: prove d2 values (section 3.4 criteria are inputs,")
    out("  not proved here); decide the undecided cases; say anything")
    out("  about k outside |k|<=50, non-squarefree m,n, or True degrees")
    out("  where the possible-set has >1 element.")
    out("")
    out("REPRODUCE: python research/phase70/computational/two_adic_check.py")

    text = "\n".join(lines) + "\n"
    results = Path(__file__).resolve().parent / "two_adic_results.txt"
    results.write_text(text, encoding="utf-8")
    print(f"combos={total_combos} pairs={len(pairs_all)} ks={len(kds)}")
    print(f"table_mismatch={tab_mismatch} fast_vs_direct_mismatch={fv_mismatch} "
          f"char_mismatch={char_mismatch} anomalies={n_anom}")
    print(f"undecided_combos={undecided_combos} "
          f"possible_sets={ {str(p): dist_poss[p] for p in sorted(dist_poss)} }")
    print(f"wrote {results} ({len(text)} bytes)")


if __name__ == "__main__":
    main()
