#!/usr/bin/env python3
r"""
Phase 75 computational check: the delta-positivity clause of
SectorSplitHypFour, with c(m,n) = 1 / finrank_Q(KMN m n k) given by the
Phase 73 arithmetic formula.

This is computational evidence only.  It does not prove any theorem.

======================================================================
TRANSCRIPTIONS (read directly from the Lean sources; line refs given)
======================================================================

Delta clause -- ProofGen/Erdos479/Phase43Split.lean, lines 368-376:

    def SectorSplitHypFour (k : Int) : Prop :=
      exists c : Nat -> Nat -> Real, (forall m n, 1 <= m -> 1 <= n -> 0 <= c m n) /\
      (uniform level-count densities ...) /\
      (exists delta : Real, 0 < delta /\ exists y0s : Nat, 1 <= y0s /\ forall y1 >= y0s, delta <=
        sum_{S4 in powerset(primes in [2,y1])} sum_{Sk in powerset(primes in [2,y1])}
          (-1)^(|S4|+|Sk|) * c (prod_{l in S4} l) (prod_{l in Sk} l))

So, with P(y1) = {primes <= y1},

  S_k(y1) := sum_{A,B subseteq P(y1)} (-1)^(|A|+|B|) c(prod A, prod B),

and the clause needs S_k(y1) >= delta > 0 for all large y1.
All subset products are squarefree, >= 1, so c is only evaluated at
squarefree pairs here.  Note prod of primes <= 60 is ~1e25; the code
never forms huge powers such as k^(l/n) (see parity remark below).

quadDisc -- Phase71SquareTests.lean line 72:
    quadDisc(d) = d if d % 4 = 1 else 4*d        (integer %; remainder in 0..3)

sqfNat -- Phase71SquareTests.lean lines 990-991:
    sqfNat(n) = prod_{p in primeFactors(n), factorization n p odd} p
sqfInt -- Phase71SquareTests.lean lines 1143-1144:
    sqfInt(d) = sqfNat(d.natAbs) if 0 <= d else -(sqfNat(d.natAbs))
i.e. the signed squarefree kernel: d = sqfInt(d) * t^2 for some t.

D(a) test (used everywhere below): |quadDisc(sqfInt a)| divides 2*l,
where l = lcm(m,n).  KEY PARITY FACT: sqfInt(a) depends only on the
sign of a and on which prime exponents in a are odd.  Hence for
a = k^E * 2^F (E, F possibly ~1e25) only E mod 2 and F mod 2 matter:
the code represents such an a by (sign, frozenset of primes with odd
exponent) and never computes the huge power.  This is an exact
reduction, not an approximation.

quarticArith -- Phase73ArithComplete.lean lines 65-71 (this is
Phase72Quartic.lean dep1Arith, lines 710-716, at l = lcm m n):
    quarticArith(l,K) : exists t, K = sqfInt(K) * t^2 /\
      ((sqfInt K = 1 /\ (D(t) \/ D(-t))) \/
       (sqfInt K = -1 /\ D(2*|t|)))
where D(.) is the test above against 2*l.  If sqfInt K is neither 1
nor -1 the predicate is false for every t.  If sqfInt K = 1 then
K = t^2 so t = +/-sqrt(K) and the disjunction over t, -t is taken;
if sqfInt K = -1 then |t| = sqrt(-K).  The code uses the nonnegative
root, which is exact because the tests are symmetric as written.

d2SecondArith -- Phase73ArithComplete.lean lines 883-909, with
em = l/m, en = l/n:
  * Even em /\ Odd en        [(v2 m, v2 n) = (0,1) at s=2]:
        1 if quarticArith(l,k)
        else 2 if D(k) or D(-k) else 4
  * Odd em /\ Even en        [(1,0) at s=2]:
        with E2 = en/2 (Nat division; en even here),
        1 if D(k^E2) or D(-k^E2) or D(k^E2 * 2^em) or D(-(k^E2 * 2^em))
        else 2
  * Odd em /\ Odd en         [(1,1) at s=2]:
        1 if quarticArith(l,k) or quarticArith(l,4k)
        else 2 if D(k) or D(-k) or D(k^en * 2^em) or D(-(k^en * 2^em))
        else 4
  * else 1

d2arith -- Phase73ArithComplete.lean lines 914-919:
    if (2*l).factorization 2 = 1
      then (1 if |quadDisc(sqfInt k)| | 2*l else 2)          [s = 1]
      else (1 if Even(l/m) or 8 | 2*l else 2) * d2SecondArith(m,n,k)

Headline formula -- Phase73ArithComplete.lean lines 930-940
(finrank_KMN_eq_arithComplete), for squarefree m,n != 0, k != 0,
UNDER hypothesis hr (below):
    finrank = phi(2*l) * oddPart(l) * oddPart(g) * d2arith(m,n,k),
    l = lcm(m,n), g = gcd(m,n),
    oddPart(x) = x / 2^(v2 x).

Hypothesis hr -- Phase73 theorem statement, lines 934-935:
    forall q prime, q != 2, q | l ->
      exists r0 prime, r0 != 2 /\ not ((q:Int) | padicValRat r0 (k:Q)).
padicValRat r (k:Q) for a nonzero integer k is the multiplicity of r
in k (Mathlib PadicVal/Basic.lean lines 126-127 and 154-157), i.e.
v_r(k) >= 0, and v_r(k) = 0 when r does not divide k (then q | 0, so
r is never a witness).  Hence hr(m,n,k) holds iff for every odd prime
q | l there is an odd prime r | k with q not dividing v_r(k); iff no
odd q | l divides G_k := gcd{ v_r(k) : r odd prime, r | k } (with the
convention that if k has no odd prime factor then every q | l fails,
i.e. hr holds iff l has no odd prime factor).  The code checks hr by
the witness definition and asserts agreement with this gcd criterion
on the whole census.

======================================================================
BOUNDS AND METHOD
======================================================================
k in {6,-6,10,18,30,2,-2,36};  y1 in {10,20,30,60} (requested), plus
{2,3,5,7} for the trend table.  Validation census: all squarefree
1 <= m,n <= 60, all k above.

delta sum, factorized (exact Fractions):  Let R_k be the set of odd
primes dividing any discriminant |quadDisc(sqfInt a)| that occurs in
any D/quartic test for this k (collected exhaustively in code over
all exponent-parity variants and both quartic radicands k, 4k).
Claim used: d2arith(m,n,k) for squarefree m,n depends on (m,n) only
through (i) the 2-state (2 in m?, 2 in n?), (ii) which primes of R_k
lie in U = supp(lcm), via D-tests -- an odd prime outside R_k never
divides any disc in the tests, and the 2-part of a disc test depends
only on v2(l).  The full finrank base
phi(2l)*oddPart(l)*oddPart(g) is multiplicative over odd primes with
local weights (state 00: 1; 10/01: 1/[p(p-1)]; 11: 1/[p^2(p-1)]) times
a 2-factor (1 if 2 not in U else 1/2).  Therefore the sum over odd
primes outside R_k factors out as prod_p L_p with
L_p = 1 - 2/(p(p-1)) + 1/(p^2(p-1)) = 1 - (2p-1)/(p^2(p-1)) in (0,1),
and the remaining primes (2 and R_k, at most 3 primes for our k) are
enumerated exactly (4^(1+|R_k|) states), with d2arith evaluated by
direct transcription on a representative pair realising that state.

VALIDATION of the factorization (all asserted in code):
  * y1 = 10: brute-force pair enumeration in exact Fractions equals
    the factorized value, for every k.
  * y1 = 20: brute-force pair enumeration in floats (math.fsum over
    all 65536 subset pairs per k, c from direct finrank per pair)
    agrees with the factorized value to < 1e-9 absolute.
  * y1 = 30: grouped enumeration over (U, I, 2-state) keys (each c
    from a representative pair, multiplicity 2^|U\\I odd|), agreeing
    with the factorized value to < 1e-9; plus deterministic-sample
    invariance checks: for sampled keys the alternate representative
    (U\\I odd primes assigned to the second set instead) gives the
    identical finrank.
  * census asserts: finrank > 0, phi recomputed two ways agree,
    sqfInt/quadDisc known values, quarticArith on hand cases
    (K = 36: iff 24 | 2l; K = -1 and K = 4: iff 8 | 2l; K = -4:
    always true), d2 pattern by s=(2l).factorization 2:
    s=1 -> d2 in {1,2}; s=2: (0,1) -> d2 in {1,2,4},
    (1,0) -> d2 in {2,4}, (1,1) -> d2 in {2,4,8}
    (second factor {1,2} resp. {1,2,4}, as in Phase 70/73).

y1 = 60 CANNOT be brute-forced (2^17 subset pairs squared ~ 1.7e10);
it uses the validated factorization.  A tail estimate
S_inf ~ S(60) * prod_{61 <= p <= 100000} L_p is also printed,
labelled HEURISTIC (the extension S(y) = S(y0) * prod L_p for
y beyond max(R_k,2) rests on the same factorization claim validated
above; primes past 100000 are excluded, with the analytic tail bound
sum_{p>10^5} (1-L_p) <= sum_{n>10^5} 4/n^2 < 4e-5 in the log-factor,
i.e. a relative factor > 0.99996).

For k = +/-2 (k = +/-2^a): hr FAILS whenever l has an odd prime
factor, so the Phase 73 formula is NOT certified there and the
computed sums are labelled NAIVE-FORMULA (hr-invalid), not values of
the true delta sum.  A diagnostic sub-sum over the hr-valid pairs
only (A,B subseteq {2}) is also printed; it is NOT the delta sum.

Labels: [VERIFIED FACT within bounds] = exact/float computed values
under the asserted validations above.  [HEURISTIC] = trend/limit
claims.  Nothing here proves SectorSplitHypFour or anything about
the true finrank beyond the cited Phase 73 theorem with hr.

Run:  python research/phase75/computational/delta_check.py
(Writes delta_results.txt next to this script and prints it.)
"""

import math
import sys
from fractions import Fraction
from functools import lru_cache
from itertools import product as iproduct
from math import gcd, isqrt
from pathlib import Path

KS = [6, -6, 10, 18, 30, 2, -2, 36]
YS_REQUESTED = [10, 20, 30, 60]
YS_TREND = [2, 3, 5, 7, 10, 20, 30, 60]


# ----------------------------------------------------------------------
# basic number theory helpers (small integers only, by trial division)
# ----------------------------------------------------------------------

def primes_upto(n):
    if n < 2:
        return []
    sieve = bytearray([1]) * (n + 1)
    sieve[0] = sieve[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            step = i
            start = i * i
            sieve[start:n + 1:step] = bytearray(len(range(start, n + 1, step)))
    return [i for i in range(2, n + 1) if sieve[i]]


@lru_cache(maxsize=None)
def factorize_tuple(n):
    """Factorization of n >= 1 as a tuple of (p, e); () for n == 1."""
    assert n >= 1
    out = []
    d = 2
    m = n
    while d * d <= m:
        if m % d == 0:
            e = 0
            while m % d == 0:
                m //= d
                e += 1
            out.append((d, e))
        d += 1 if d == 2 else 2
    if m > 1:
        out.append((m, 1))
    return tuple(out)


def factorize(n):
    return dict(factorize_tuple(n))


def is_squarefree(n):
    assert n >= 1
    return all(e <= 1 for _, e in factorize_tuple(n))


def v2_int(n):
    assert n > 0
    return (n & -n).bit_length() - 1


def odd_part(n):
    assert n > 0
    return n >> v2_int(n)


# ----------------------------------------------------------------------
# sqfNat / sqfInt / quadDisc  (Phase 71, lines 72, 990-991, 1143-1144)
# ----------------------------------------------------------------------

def sqfNat(n):
    # Lean: product over primeFactors of p if factorization odd else 1.
    # n = 0: primeFactors is empty in Lean, product = 1 (special-cased).
    if n == 0:
        return 1
    r = 1
    for p, e in factorize_tuple(n):
        if e % 2 == 1:
            r *= p
    return r


def sqfInt(d):
    if d >= 0:
        return sqfNat(d)
    return -sqfNat(-d)


def quadDisc(d):
    return d if d % 4 == 1 else 4 * d


@lru_cache(maxsize=None)
def odd_exponent_primes(a):
    """Primes with odd exponent in |a| (a != 0), as a frozenset."""
    assert a != 0
    return frozenset(p for p, e in factorize_tuple(abs(a)) if e % 2 == 1)


def sqf_from_parity(sign, odd_primes):
    r = 1
    for p in odd_primes:
        r *= p
    return sign * r


@lru_cache(maxsize=None)
def disc_abs_from_parity(sign, odd_primes):
    return abs(quadDisc(sqf_from_parity(sign, odd_primes)))


@lru_cache(maxsize=None)
def D_parity(sign, odd_primes, l):
    """|quadDisc(sqfInt a)| | 2*l, for a with the given parity pattern."""
    return (2 * l) % disc_abs_from_parity(sign, odd_primes) == 0


@lru_cache(maxsize=None)
def D_concrete(a, l):
    assert a != 0
    sign = 1 if a > 0 else -1
    return D_parity(sign, odd_exponent_primes(a), l)


def parity_pow(base, E):
    """(sign, odd-exponent primes) of base^E, E >= 0 (only E mod 2 used)."""
    assert base != 0 and E >= 0
    if E % 2 == 0:
        return (1, frozenset())
    return (1 if base > 0 else -1, odd_exponent_primes(base))


def parity_mul(pa, pb):
    return (pa[0] * pb[0], pa[1] ^ pb[1])


def parity_neg(pa):
    return (-pa[0], pa[1])


# ----------------------------------------------------------------------
# quarticArith (Phase 73, lines 65-71) and d2arith (lines 883-919)
# ----------------------------------------------------------------------

@lru_cache(maxsize=None)
def quarticArith(l, K):
    assert K != 0 and l >= 1
    s = sqfInt(K)
    if s == 1:
        t = isqrt(K)
        assert t * t == K
        return D_concrete(t, l) or D_concrete(-t, l)
    if s == -1:
        t = isqrt(-K)
        assert t * t == -K
        return D_concrete(2 * t, l)
    return False


def d2SecondArith(m, n, k, l, em, en):
    even_em = (em % 2 == 0)
    even_en = (en % 2 == 0)
    if even_em and not even_en:
        if quarticArith(l, k):
            return 1
        if D_concrete(k, l) or D_concrete(-k, l):
            return 2
        return 4
    if not even_em and even_en:
        E2 = en // 2
        par = parity_pow(k, E2)
        parJ = parity_mul(par, parity_pow(2, em))
        if (D_parity(par[0], par[1], l) or D_parity(-par[0], par[1], l)
                or D_parity(parJ[0], parJ[1], l) or D_parity(-parJ[0], parJ[1], l)):
            return 1
        return 2
    if not even_em and not even_en:
        if quarticArith(l, k) or quarticArith(l, 4 * k):
            return 1
        par = parity_pow(k, en)
        parJ = parity_mul(par, parity_pow(2, em))
        if (D_concrete(k, l) or D_concrete(-k, l)
                or D_parity(parJ[0], parJ[1], l) or D_parity(-parJ[0], parJ[1], l)):
            return 2
        return 4
    return 1


@lru_cache(maxsize=None)
def d2arith(m, n, k):
    assert m >= 1 and n >= 1 and k != 0
    l = math.lcm(m, n)
    if v2_int(2 * l) == 1:  # (2*l).factorization 2 == 1  <=>  l odd
        return 1 if D_concrete(k, l) else 2
    em = l // m
    en = l // n
    first = 1 if (em % 2 == 0 or (2 * l) % 8 == 0) else 2
    return first * d2SecondArith(m, n, k, l, em, en)


# ----------------------------------------------------------------------
# finrank via Phase 73 headline formula (lines 930-940), under hr
# ----------------------------------------------------------------------

def phi_from_prime_divisors(n_val, prime_divisors):
    r = n_val
    for p in sorted(set(prime_divisors)):
        r = r // p * (p - 1)
    return r


def phi_generic(n_val):
    assert n_val >= 1
    return phi_from_prime_divisors(n_val, [p for p, _ in factorize_tuple(n_val)])


def finrank_sqfree(m, n, k, factors_l=None):
    """phi(2l)*oddPart(l)*oddPart(g)*d2arith for squarefree m,n >= 1.

    factors_l: iterable of the prime divisors of l (used when l is a
    huge subset product whose factorization-by-trial is infeasible);
    falls back to trial factorization for small l (census)."""
    assert m >= 1 and n >= 1 and k != 0
    l = math.lcm(m, n)
    g = gcd(m, n)
    if factors_l is None:
        assert l <= 10 ** 7, "pass factors_l for large l"
        factors_l = [p for p, _ in factorize_tuple(l)]
    phi = phi_from_prime_divisors(2 * l, list(factors_l) + [2])
    return phi * odd_part(l) * odd_part(g) * d2arith(m, n, k)


# ----------------------------------------------------------------------
# hr (Phase 73, lines 934-935) -- witness form and gcd criterion
# ----------------------------------------------------------------------

def odd_prime_divisors_of_l(m, n):
    l = math.lcm(m, n)
    return [p for p, _ in factorize_tuple(l) if p != 2]


def hr_witness(m, n, k):
    """Direct witness form.  r0 ranges over odd primes dividing k plus
    some that do not (v=0 there, never witnesses); theory says only
    divisors of k can witness."""
    qs = odd_prime_divisors_of_l(m, n)
    f = factorize(abs(k))
    cand = sorted(set([p for p in primes_upto(50) if p != 2] +
                        [p for p in f if p != 2]))
    for q in qs:
        if not any(f.get(r, 0) % q != 0 for r in cand):
            return False
    return True


def hr_gcd_criterion(m, n, k):
    qs = odd_prime_divisors_of_l(m, n)
    exps = [e for p, e in factorize(abs(k)).items() if p != 2]
    if not exps:
        return len(qs) == 0
    G = 0
    for e in exps:
        G = gcd(G, e)
    return all(G % q != 0 for q in qs)


def Gk_of(k):
    exps = [e for p, e in factorize(abs(k)).items() if p != 2]
    if not exps:
        return 0
    G = 0
    for e in exps:
        G = gcd(G, e)
    return G


# ----------------------------------------------------------------------
# relevant primes R_k for the factorization
# ----------------------------------------------------------------------

def relevant_primes(k):
    """Odd primes dividing any disc occurring in any D/quartic test
    for this k, over all exponent-parity variants (E,F parities in
    {0,1}) and both quartic radicands k, 4k.  This is a superset of
    the primes that can influence d2arith for squarefree m,n."""
    discs = set()

    def add(par):
        discs.add(disc_abs_from_parity(par[0], par[1]))

    for epar in (0, 1):
        for fpar in (0, 1):
            par = parity_pow(k, epar)
            parJ = parity_mul(par, parity_pow(2, fpar))
            for p in (par, parity_neg(par), parJ, parity_neg(parJ)):
                add(p)
    for K in (k, 4 * k):
        s = sqfInt(K)
        cand = []
        if s == 1:
            t = isqrt(K)
            cand = [t, -t]
        elif s == -1:
            t = isqrt(-K)
            cand = [2 * t]
        for a in cand:
            sign = 1 if a > 0 else -1
            add((sign, odd_exponent_primes(a)))
    R = set()
    for d in discs:
        for p, _ in factorize_tuple(d):
            if p != 2:
                R.add(p)
    return sorted(R), discs


# ----------------------------------------------------------------------
# validation census
# ----------------------------------------------------------------------

def validate_basics(lines):
    checks = 0
    # hand values for quadDisc
    assert quadDisc(1) == 1 and quadDisc(-1) == -4 and quadDisc(5) == 5
    assert quadDisc(-3) == -3 and quadDisc(2) == 8 and quadDisc(-2) == -8
    assert quadDisc(6) == 24 and quadDisc(-6) == -24
    checks += 1
    # sqfInt properties on a range
    for a in range(-200, 201):
        if a == 0:
            continue
        s = sqfInt(a)
        assert s != 0 and sqfInt(s) == s and is_squarefree(abs(s))
        t = isqrt(abs(a) // abs(s))
        assert t * t == abs(a) // abs(s) and s * t * t == a
        checks += 1
    # hand cases for quarticArith
    for l in range(1, 60):
        assert quarticArith(l, 36) == ((2 * l) % 24 == 0)   # t=6, sqf(+-6) discs +-24
        assert quarticArith(l, -1) == ((2 * l) % 8 == 0)    # sqfInt(2)=2, disc 8
        assert quarticArith(l, 4) == ((2 * l) % 8 == 0)     # t=2, discs +-8
        assert quarticArith(l, -4) is True                  # sqfInt(4)=1, disc 1
        checks += 4
    lines.append(f"[VERIFIED FACT within bounds] basic asserts passed "
                 f"(sqfInt/quadDisc/quartic hand cases, {checks} checks)")


def validate_census(lines):
    sqfree = [n for n in range(1, 61) if is_squarefree(n)]
    lines.append(f"census: {len(sqfree)} squarefree integers in [1,60]")
    for k in KS:
        d2_by_case = {}
        second_by_case = {}
        hr_ok = 0
        total = 0
        for m in sqfree:
            for n in sqfree:
                total += 1
                l = math.lcm(m, n)
                g = gcd(m, n)
                fin = finrank_sqfree(m, n, k)
                assert isinstance(fin, int) and fin > 0
                # independent phi recomputation, and full formula
                fin2 = phi_generic(2 * l) * odd_part(l) * odd_part(g) * d2arith(m, n, k)
                assert fin == fin2
                s = v2_int(2 * l)
                case = (v2_int(m), v2_int(n))
                d = d2arith(m, n, k)
                d2_by_case.setdefault((s, case), set()).add(d)
                if s == 1:
                    assert case == (0, 0) and d in (1, 2)
                else:
                    assert s == 2 and case in ((0, 1), (1, 0), (1, 1))
                    em, en = l // m, l // n
                    first = 1 if (em % 2 == 0 or (2 * l) % 8 == 0) else 2
                    sec = d2SecondArith(m, n, k, l, em, en)
                    assert first * sec == d
                    second_by_case.setdefault(case, set()).add(sec)
                    if case == (0, 1):
                        assert d in (1, 2, 4) and sec in (1, 2, 4) and first == 1
                    elif case == (1, 0):
                        assert d in (2, 4) and sec in (1, 2) and first == 2
                    else:
                        assert d in (2, 4, 8) and sec in (1, 2, 4) and first == 2
                hw, hg = hr_witness(m, n, k), hr_gcd_criterion(m, n, k)
                assert hw == hg
                hr_ok += 1 if hw else 0
        lines.append(
            f"  k={k}: census pairs={total}, hr-valid={hr_ok}, "
            f"d2 observed by (s,(v2m,v2n)): " +
            ", ".join(f"{key}:{sorted(v)}" for key, v in sorted(d2_by_case.items())) +
            "; second factor by case: " +
            ", ".join(f"{key}:{sorted(v)}" for key, v in sorted(second_by_case.items())))
    lines.append("[VERIFIED FACT within bounds] census asserts passed "
                 "(finrank>0, phi two ways, d2 patterns, hr witness=gcd criterion)")


# ----------------------------------------------------------------------
# subset helpers
# ----------------------------------------------------------------------

def subset_data(P):
    """For prime list P: prod[mask], sign[mask]=(-1)^popcount,
    factors[mask]=tuple of primes in mask."""
    np_ = len(P)
    prods = [1] * (1 << np_)
    signs = [1] * (1 << np_)
    factors = [()] * (1 << np_)
    for mask in range(1 << np_):
        pr = 1
        fs = []
        for i, p in enumerate(P):
            if mask >> i & 1:
                pr *= p
                fs.append(p)
        prods[mask] = pr
        factors[mask] = tuple(fs)
        signs[mask] = 1 if (bin(mask).count("1") % 2 == 0) else -1
    return prods, signs, factors


# ----------------------------------------------------------------------
# delta sum: brute force (small y1)
# ----------------------------------------------------------------------

def delta_brute(k, y, exact=False):
    P = primes_upto(y)
    prods, signs, factors = subset_data(P)
    np_ = len(P)
    full = 1 << np_
    terms = []
    hr_valid = 0
    for am in range(full):
        for bm in range(full):
            U = am | bm
            fin = finrank_sqfree(prods[am], prods[bm], k, factors_l=factors[U])
            sgn = signs[am] * signs[bm]
            if exact:
                terms.append(Fraction(sgn, fin))
            else:
                terms.append(sgn / float(fin))
            # hr from U alone (odd primes dividing l are those in U)
            exps = [e for p, e in factorize(abs(k)).items() if p != 2]
            ok = True
            for q in factors[U]:
                if q != 2 and not any(e % q != 0 for e in exps):
                    ok = False
                    break
            hr_valid += 1 if ok else 0
    if exact:
        return sum(terms, Fraction(0)), hr_valid, full * full
    return math.fsum(terms), hr_valid, full * full


# ----------------------------------------------------------------------
# delta sum: grouped by (U, I, 2-state) -- used at y1 = 30
# ----------------------------------------------------------------------

def delta_grouped(k, y):
    P = primes_upto(y)
    prods, signs, factors = subset_data(P)
    np_ = len(P)
    assert P[0] == 2
    bit2 = 1
    terms = []
    nkeys = 0
    inv_checked = 0
    inv_failures = 0
    for U in range(1 << np_):
        # iterate I = submask of U
        I = U
        while True:
            diff_odd = (U ^ I) & ~bit2
            cnt = 1 << bin(diff_odd).count("1")
            sgn = 1 if ((bin(U).count("1") + bin(I).count("1")) % 2 == 0) else -1
            if I & bit2:
                cases = [(1, 1)]
            elif U & bit2:
                cases = [(1, 0), (0, 1)]
            else:
                cases = [(0, 0)]
            for (a2, b2) in cases:
                arep = I | diff_odd | (bit2 if a2 else 0)
                brep = I | (bit2 if b2 else 0)
                fin = finrank_sqfree(prods[arep], prods[brep], k, factors_l=factors[U])
                terms.append(cnt * sgn / float(fin))
                nkeys += 1
                if nkeys % 53 == 0:
                    arep2 = I | (bit2 if a2 else 0)
                    brep2 = I | diff_odd | (bit2 if b2 else 0)
                    fin2 = finrank_sqfree(prods[arep2], prods[brep2], k,
                                          factors_l=factors[U])
                    inv_checked += 1
                    if fin2 != fin:
                        inv_failures += 1
            if I == 0:
                break
            I = (I - 1) & U
    assert inv_failures == 0, f"invariance failures: {inv_failures}"
    return math.fsum(terms), nkeys, inv_checked


# ----------------------------------------------------------------------
# delta sum: factorized (exact Fractions) -- used at every y1
# ----------------------------------------------------------------------

def L_factor(p):
    """Local sum over states of an irrelevant odd prime p."""
    return Fraction(1) - Fraction(2 * p - 1, p * p * (p - 1))


def delta_factorized(k, y, R):
    P = primes_upto(y)
    R_y = [p for p in R if p <= y]
    others = [p for p in P if p != 2 and p not in R_y]
    prod_other = Fraction(1)
    for p in others:
        prod_other *= L_factor(p)
    # states of a relevant odd prime: (inA, inB, sign, weight)
    def states(p):
        return [(0, 0, 1, Fraction(1)),
                (1, 0, -1, Fraction(1, p * (p - 1))),
                (0, 1, -1, Fraction(1, p * (p - 1))),
                (1, 1, 1, Fraction(1, p * p * (p - 1)))]

    total = Fraction(0)
    for a2, b2 in iproduct((0, 1), repeat=2):
        sign2 = -1 if (a2 + b2) % 2 else 1
        w2 = Fraction(1, 2) if (a2 or b2) else Fraction(1)
        state_lists = [states(p) for p in R_y]
        for tup in (iproduct(*state_lists) if state_lists else [()]):
            Aset = [2] if a2 else []
            Bset = [2] if b2 else []
            w = Fraction(1)
            for p, (ia, ib, sgn, wt) in zip(R_y, tup):
                if ia:
                    Aset.append(p)
                if ib:
                    Bset.append(p)
                w *= sgn * wt
            mrep = 1
            for p in Aset:
                mrep *= p
            nrep = 1
            for p in Bset:
                nrep *= p
            d2 = d2arith(mrep, nrep, k)
            total += sign2 * w2 * w * prod_other / d2
    return total, R_y, prod_other


def hr_valid_subsum(k):
    """Diagnostic only (k = +/-2): sum over A,B subseteq {2}, the only
    hr-valid pairs.  NOT the delta sum."""
    tot = Fraction(0)
    for am in (1, 2):
        for bm in (1, 2):
            fin = finrank_sqfree(am, bm, k, factors_l=[2] if (am == 2 or bm == 2) else [])
            sgn = 1
            if am == 2:
                sgn = -sgn
            if bm == 2:
                sgn = -sgn
            tot += Fraction(sgn, fin)
    return tot


def tail_product_float():
    """prod_{61 <= p <= 100000} L_p as a float; each factor in (0,1)."""
    prod = 1.0
    for p in primes_upto(100000):
        if p > 60 and p != 2:
            f = 1.0 - (2 * p - 1) / float(p * p * (p - 1))
            assert 0.0 < f < 1.0
            prod *= f
    return prod


# ----------------------------------------------------------------------
# main
# ----------------------------------------------------------------------

def main():
    lines = []
    lines.append("Phase 75 -- delta-positivity numeric sanity check")
    lines.append("=" * 70)
    lines.append("Clause checked: SectorSplitHypFour delta clause "
                 "(Phase43Split.lean 368-376),")
    lines.append("  S_k(y1) = sum_{A,B subseteq primes<=y1} (-1)^(|A|+|B|) "
                 "c(prod A, prod B),")
    lines.append("  c(m,n) = 1/finrank from Phase 73 formula (under hr).")
    lines.append("Bounds: k in {6,-6,10,18,30,2,-2,36}; y1 in {10,20,30,60} "
                 "requested (+{2,3,5,7} trend);")
    lines.append("        census squarefree 1<=m,n<=60; tail product p<=100000.")
    lines.append("")

    validate_basics(lines)
    validate_census(lines)
    lines.append("")

    tail_prod = tail_product_float()
    lines.append(f"[VERIFIED FACT within bounds] tail factor "
                 f"prod_{{61<=p<=100000}} L_p = {tail_prod:.15g} "
                 f"(p>100000 excluded; analytic bound < 4e-5 in log-factor)")
    lines.append("")

    summary = {}
    for k in KS:
        R, discs = relevant_primes(k)
        G = Gk_of(k)
        hr_always = G in (1, 2)
        lines.append(f"--- k = {k} ---")
        lines.append(f"  relevant odd primes R_k = {R} "
                     f"(discs seen: {sorted(discs)}); G_k = {G}; "
                     f"hr_for_all_pairs = {hr_always}" +
                     ("" if hr_always else
                      "  [hr fails iff lcm has an odd prime factor]"))
        fac = {}
        for y in YS_TREND:
            val, Ry, po = delta_factorized(k, y, R)
            fac[y] = val
        for y in YS_REQUESTED:
            val = fac[y]
            tag = ("[NAIVE-FORMULA, hr-invalid: NOT certified c]"
                   if k in (2, -2) else "[VERIFIED FACT within bounds]")
            lines.append(f"  S({y:>2}) = {float(val): .15g}   {tag}")
            if y in (10, 20, 30):
                lines.append(f"      exact fraction = {val}")
        # validations
        exact10, hv10, tot10 = delta_brute(k, 10, exact=True)
        assert exact10 == fac[10], f"y=10 exact mismatch k={k}"
        lines.append(f"  [VERIFIED FACT within bounds] y=10 brute exact == "
                     f"factorized (pairs={tot10}, hr-valid pairs={hv10})")
        bf20, hv20, tot20 = delta_brute(k, 20, exact=False)
        diff20 = abs(bf20 - float(fac[20]))
        assert diff20 < 1e-9, f"y=20 mismatch k={k}: {diff20}"
        lines.append(f"  [VERIFIED FACT within bounds] y=20 brute float "
                     f"{bf20:.15g}, |diff|={diff20:.3g} (pairs={tot20}, "
                     f"hr-valid={hv20})")
        g30, nkeys, ninv = delta_grouped(k, 30)
        diff30 = abs(g30 - float(fac[30]))
        assert diff30 < 1e-9, f"y=30 mismatch k={k}: {diff30}"
        lines.append(f"  [VERIFIED FACT within bounds] y=30 grouped float "
                     f"{g30:.15g}, |diff|={diff30:.3g} (keys={nkeys}, "
                     f"invariance samples={ninv}, all equal)")
        req = {y: float(fac[y]) for y in YS_REQUESTED}
        mn_y = min(req, key=lambda yy: req[yy])
        signs = "".join("+" if fac[y] > 0 else ("-" if fac[y] < 0 else "0")
                        for y in YS_TREND)
        tail_est = float(fac[60]) * tail_prod
        # beyond max(R,2) the factorization claim gives S(y) = S(y*) *
        # prod of L_p over added primes, each in (0,1): sign is then
        # constant and magnitude decreases to the limit (if positive).
        ystar = max([2] + R + [5])
        if k in (2, -2):
            lines.append(f"  [HEURISTIC trend, naive formula] signs at "
                         f"y={YS_TREND}: {signs}; min over requested y at "
                         f"y={mn_y}: {req[mn_y]:.15g}; S_inf estimate "
                         f"(factorization claim): {tail_est:.15g}")
            lines.append(f"  [diagnostic] hr-valid-only sub-sum over "
                         f"A,B subseteq {{2}} = {float(hr_valid_subsum(k)):.15g} "
                         f"(NOT the delta sum; pairs with odd primes in the "
                         f"lcm have no certified c here)")
        else:
            lines.append(f"  [HEURISTIC trend] signs at y={YS_TREND}: {signs}; "
                         f"min over requested y at y={mn_y}: {req[mn_y]:.15g}; "
                         f"S_inf estimate = S(60)*tail = {tail_est:.15g}")
            lines.append(f"  [HEURISTIC trend] beyond y*={ystar} (past all "
                         f"relevant primes and 2) each added prime multiplies "
                         f"S by L_p in (0,1) under the validated factorization, "
                         f"so the sign at y=60 persists to the limit and, if "
                         f"positive, S decreases to S_inf > 0")
        summary[k] = (fac, tail_est)
        lines.append("")

    lines.append("=" * 70)
    lines.append("[HEURISTIC overall] If S_k(y1) > 0 at y1=60 (hr-valid k), "
                 "the validated")
    lines.append("factorization (sign preserved, factors L_p -> positive "
                 "limit product) is")
    lines.append("consistent with a uniform delta > 0 for large y1; "
                 "negativity at y1=60 for an")
    lines.append("hr-valid k would REFUTE the naive delta clause for that k "
                 "within the")
    lines.append("Phase 73 formula.  For k=+/-2 no conclusion about the true "
                 "delta sum is")
    lines.append("drawn: hr fails on every pair whose lcm has an odd prime "
                 "factor.")
    lines.append("Nothing here proves SectorSplitHypFour; the density "
                 "hypotheses (uniform")
    lines.append("level-count limits) are not tested by this computation.")
    text = "\n".join(lines) + "\n"
    out_path = Path(__file__).resolve().parent / "delta_results.txt"
    out_path.write_text(text, encoding="utf-8")
    sys.stdout.write(text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
