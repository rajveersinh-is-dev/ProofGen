#!/usr/bin/env python3
"""Phase 18 (S2) HD' (base 2) divergence computation, to X = 10^6.

Base-2 adaptation of research/phase17/computational/phase17_hd_divergence2.py
(which itself extended Phase 16): same DLP trial sieve, same bounded
Pollard-Brent/MR protocol for cofactors, same rigorous lower-bound logic,
same valuation/size trick for large p -- with base 4 replaced by base 2
and k in {-3, 5, 9, 27, -7} (all odd).

Definitions (base-2 analogues of Phase 17; cf. Lean `admissibleTwoPrimes`,
`ordTwo`, `omegaTwo`/`bigPrimeDivsTwo`, `mainTwo` in Phase16HDBridgeTwo.lean):
  P_k^(2) = {odd primes p not dividing k : ord_p(k) = ord_p(2)},
  d_p    = ord_p(2),
  a_p    = unique a in [0, d_p) with 2^a == k (mod p),
  omega2(p) = #{prime q | 2^p - k : q > p},
  S(X)   = sum_{p in P_k^(2), p <= X} 1/phi(d_p),
  Main(X) = sum_{p in P_k^(2), p <= X} omega2(p)/phi(d_p)   (true, unknown).
(The Lean `omegaTwo` also imposes q not dividing d_p; for q > p this is
automatic because d_p | p-1 < q, so the two definitions coincide.  The
code keeps the explicit `d % q != 0` filter from Phase 17, which is
therefore vacuous on every counted q > p but harmless.)

Reported rigorous lower bound: Main_lb(X) = sum omega_lb(p)/phi(d_p) with
  omega_lb(p) = omega_trial(p) + 1_{rem > 1}   (incomplete p),
  omega_lb(p) = omega_true(p)                  (complete p),
where omega_trial counts prime divisors q <= 10^6 of 2^p-k with q > p and
q not dividing d_p, and rem is 2^p-k after dividing out every trial prime
divisor q <= 10^6 (and 2) with its exact exponent.  Termwise
omega_lb <= omega_true, hence Main_lb(X) <= Main(X): a rigorous lower
bound for the true main term.  The +1 is justified because rem > 1 has a
prime factor q > 10^6 >= p (for p <= 10^6) which therefore satisfies
q > p and q does not divide d_p (a divisor of d_p is at most d_p <= p-1
< q), so q is counted by omega_true but invisible to trial division.

Adaptation from Phase 17 (base 4, even k) to base 2, odd k:
  * admissible-set computation (orders mod p, BSGS for a_p base 2, verified),
  * the DLP trial sieve: for each odd prime q <= 10^6, D = ord_q(2) and,
    for each k, the solution a of 2^a == k (mod q) in <2> (direct
    enumeration for D <= 4096, shared baby-step/giant-step otherwise);
    then q | 2^p - k iff p == a (mod D), swept as an arithmetic
    progression over admissible p.  Every hit is re-verified by
    pow(2, p, q) == k % q, and the sieve is cross-checked against direct
    powmod trial division for admissible p <= --crosscheck-p-max
    (default 500; this stated sample is recorded in the JSON).
  * exact trial division + bounded Pollard-Brent rho + fixed-base
    Miller-Rabin for the surviving cofactor whenever
    rem.bit_length() <= RHO_BIT_LIMIT = 4096, with the same Brent budgets
    (40000/20000/8000 steps by size), the same MR base sets, and the same
    rng seed random.Random(20261208).  RNG is consumed only by the exact
    path (and rare large-path fallbacks), in segment order (checkpoint
    segments ascending, k in KS order within a segment, p ascending).
  * The DLP solutions for all q <= 10^6 are precomputed once and stored,
    then swept over the full admissible set (as in Phase 17).
  * Pairs with p <= EXACT_P_MAX = 10000 use the exact path (form 2^p-k,
    divide out trial primes, bounded Pollard/MR).
  * Pairs with p > EXACT_P_MAX use the large-p path that decides rem > 1
    exactly without forming the p-bit integer 2^p-k: the trial part
    T = prod_q q^{v_q(2^p-k)} over odd sieve hits q is built from exact
    q-adic valuations (v_q by successive pow(2, p, q^{e+1}) tests).
    KEY base-2/odd-k difference: 2^p-k is ODD (2^p even, k odd), so
    v_2(2^p-k) = 0 exactly and there is no factor 2 in T (unlike Phase 17,
    where v_2(2^p-k) = v_2(k) for even k).  T divides 2^p-k by
    construction.  If bit_length(T) < bit_length(2^p-k) then T < 2^p-k,
    so rem = (2^p-k)/T > 1: rigorous.  bit_length(2^p-k) is computed
    exactly without forming it: p if k > 0 (2^{p-1} < 2^p-k < 2^p) and
    p+1 if k < 0 (2^p < 2^p+|k| < 2^{p+1}), valid for p > 10000, |k| <= 27.
    If bit lengths are not separated, or a valuation reaches the cap,
    the pair falls back to the exact path.  The large path never claims
    completeness and never counts a prime factor > 10^6; it also records
    a rigorous lower bound rem_bits >= bit_length(2^p-k) - bit_length(T).
    A deterministic sample (every 997th large pair per k) is additionally
    verified against full exact division (T*rem == 2^p-k).
  * Checkpoint-segment processing with a wall-clock budget: segments end
    at 10^3, 10^4, 5*10^4, 10^5, 2*10^5, 5*10^5, 10^6.  Before EACH segment
    (exact segments to 10^4 included) the script checks elapsed time and
    projects the segment duration (measured per-pair rate, safety factor
    2); if projected finish plus reserve would exceed the budget it stops
    gracefully at the previous checkpoint.  Default budget is 600 s of
    compute with a 30 s reserve (hard internal cap ~720 s total).  The
    JSON always carries achieved_xmax.

Standard library only.  Exit code is nonzero iff any internal
verification fails (hit verification, cross-check, a_p verification,
complete-factorization accounting, sample exact-division checks).
"""
from __future__ import annotations

import argparse
import bisect
import json
import math
import random
import time
from pathlib import Path

KS: list[int] = [-3, 5, 9, 27, -7]
DEFAULT_XMAX = 1_000_000
DEFAULT_TRIAL_LIMIT = 10 ** 6
RHO_BIT_LIMIT = 4096
DIRECT_D_LIMIT = 4096          # ord_q(2) below this: enumerate <2> directly
DEFAULT_CROSSCHECK_P_MAX = 500
EXACT_P_MAX = 10000            # p <= this: exact path
VALUATION_CAP = 64             # v_q above this: fall back to exact path
SAMPLE_STRIDE = 997            # deterministic exact-division sample stride
CHECKPOINTS: list[int] = [1000, 10000, 50000, 100000, 200000, 500000, 1000000]
DEFAULT_TIME_BUDGET = 600.0    # seconds of compute before graceful stop
DEFAULT_RESERVE = 30.0         # seconds reserved for JSON serialization
MR_BASES_LT_2_64 = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
MR_DETERMINISTIC_BOUND = 3_317_044_064_679_887_385_961_981
RNG_SEED = 20261208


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


FIRST16_PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
FIRST13_PRIMES = FIRST16_PRIMES[:13]


# --------------------------------------------------------------- Miller-Rabin
def is_prime_mr(n: int) -> bool:
    """Fixed-base Miller-Rabin; deterministic base sets as in Phase 16."""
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


# ------------------------------------------------------------- Pollard-Brent
def brent_budget(bits: int) -> int:
    if bits <= 1024:
        return 40_000
    if bits <= 2048:
        return 20_000
    return 8_000  # bits <= RHO_BIT_LIMIT on every call site


def pollard_brent(n: int, max_steps: int, rng: random.Random) -> int | None:
    """Return a nontrivial factor of composite n, or None on budget exhaustion.

    Brent's variant with batched gcd (batch 128); budget counts y-advances.
    (Identical to Phase 16.)
    """
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    steps = 0
    while steps < max_steps:
        y = rng.randrange(1, n)
        c = rng.randrange(1, n)
        m = 128
        g = 1
        r = 1
        q = 1
        x = y
        ys = y
        while g == 1:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
                steps += 1
                if steps > max_steps:
                    return None
            k = 0
            while k < r and g == 1:
                ys = y
                for _ in range(min(m, r - k)):
                    y = (y * y + c) % n
                    steps += 1
                    if steps > max_steps:
                        return None
                    q = q * abs(x - y) % n
                g = math.gcd(q, n)
                k += m
            r *= 2
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                steps += 1
                if steps > max_steps:
                    return None
                g = math.gcd(abs(x - ys), n)
            if g == n:
                continue
        if 1 < g < n:
            return g
    return None


def _factor_recursive(n: int, factors: dict[int, int], unsplit: list[int],
                      rng: random.Random) -> None:
    if n == 1:
        return
    if is_prime_mr(n):
        factors[n] = factors.get(n, 0) + 1
        return
    d = pollard_brent(n, brent_budget(n.bit_length()), rng)
    if d is None:
        unsplit.append(n)
        return
    _factor_recursive(d, factors, unsplit, rng)
    _factor_recursive(n // d, factors, unsplit, rng)


# --------------------------------------------------------- small factoring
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
def compute_admissible(xmax: int, primes_all: list[int], ks: list[int]):
    """Return (adm_by_k, failures, failure_notes); base-2 analogue of Phase 17."""
    adm_by_k: dict[int, list[dict]] = {k: [] for k in ks}
    failures = 0
    notes: list[str] = []
    primes_le = [p for p in primes_all if p <= xmax]
    fac_pm1 = {p: factor_small(p - 1, primes_all) for p in primes_le if p > 2}
    ord2_by_p: dict[int, int] = {}
    for p in primes_le:
        if p <= 2:
            continue
        ord2_by_p[p] = order_mod_prime(2, p, fac_pm1[p])
    for k in ks:
        for p in primes_le:
            if p <= 2 or k % p == 0:
                continue
            d2 = ord2_by_p[p]
            dk = order_mod_prime(k % p, p, fac_pm1[p])
            if dk != d2:
                continue
            a = bsgs(2, k % p, p, d2)
            if a is None or pow(2, a, p) != k % p or math.gcd(a, d2) != 1:
                failures += 1
                notes.append(f"a_p verification failed k={k} p={p} a={a} d={d2}")
                continue
            adm_by_k[k].append({"p": p, "d": d2, "a": a, "phi": totient(d2, primes_all)})
    return adm_by_k, failures, notes


# ------------------------------------------------- DLP solutions (precompute)
def compute_dlp_solutions(trial_limit: int, primes_all: list[int], ks: list[int]):
    """For each odd prime q <= trial_limit: (q, ord_q(2), {k: a}) with
    2^a == k (mod q), 0 <= a < ord_q(2).  Same DLP method as Phase 17,
    with base 2; solutions are stored once instead of being swept inline."""
    out: list[tuple[int, int, dict[int, int]]] = []
    primes_trial = [q for q in primes_all if 3 <= q <= trial_limit]
    n_q = len(primes_trial)
    for qi, q in enumerate(primes_trial):
        if qi % 10000 == 0:
            print(f"  DLP precompute: q index {qi}/{n_q} (q={q})", flush=True)
        D = order_mod_prime(2, q, factor_small(q - 1, primes_all))
        solutions: dict[int, int] = {}
        if D <= DIRECT_D_LIMIT:
            table: dict[int, int] = {}
            val = 1
            for e in range(D):
                if val not in table:
                    table[val] = e
                val = val * 2 % q
            for k in ks:
                a = table.get(k % q)
                if a is not None:
                    solutions[k] = a
        else:
            m = math.isqrt(D) + 1
            baby: dict[int, int] = {}
            val = 1
            for j in range(m):
                if val not in baby:
                    baby[val] = j
                val = val * 2 % q
            inv_factor = pow(pow(2, m, q), q - 2, q)
            for k in ks:
                h = k % q
                if h == 0 or pow(h, D, q) != 1:
                    continue  # k not in subgroup <2> mod q: no solution
                cur = h
                found = None
                for i in range(m + 1):
                    j = baby.get(cur)
                    if j is not None:
                        cand = i * m + j
                        if cand < D and pow(2, cand, q) == h:
                            found = cand
                            break
                    cur = cur * inv_factor % q
                if found is not None:
                    solutions[k] = found
        if solutions:
            out.append((q, D, solutions))
    return out


def compute_trial_hits(xmax: int, solutions_all, adm_by_k, ks):
    """hits[k][p] = sorted list of odd primes q <= trial_limit with q | 2^p-k.

    Arithmetic-progression sweep of the stored DLP solutions, as Phase 17.
    """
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


def crosscheck_trial_hits(adm_by_k, hits, xmax, trial_limit, ks, crosscheck_p_max):
    """Direct powmod trial division for admissible p <= crosscheck_p_max."""
    if crosscheck_p_max <= 0:
        return {"checked_pairs": 0, "mismatches": []}
    odd_primes = [q for q in sieve_primes(trial_limit) if q >= 3]
    checked = 0
    mismatches: list[dict] = []
    for k in ks:
        for rec in adm_by_k[k]:
            p = rec["p"]
            if p > crosscheck_p_max or p > xmax:
                continue
            checked += 1
            direct = [q for q in odd_primes if pow(2, p, q) == k % q]
            if direct != hits[k][p]:
                mismatches.append({"k": k, "p": p, "sieve": hits[k][p], "direct": direct})
    return {"checked_pairs": checked, "mismatches": mismatches}


# ------------------------------------------------------------ exact pair path
def process_pair_exact(k: int, rec: dict, hit_qs: list[int], rng: random.Random,
                       rho_bit_limit: int, trial_limit: int, failures: list[str]) -> dict:
    """Exact path: form 2^p-k, divide out 2 and every trial hit exactly,
    then bounded Pollard/MR on the cofactor.  For odd k, 2^p-k is odd so
    the 2-division loop runs zero times (kept for symmetry/safety)."""
    p, d, a, phi = rec["p"], rec["d"], rec["a"], rec["phi"]
    for q in hit_qs:
        if pow(2, p, q) != k % q:
            failures.append(f"hit verification failed k={k} p={p} q={q}")
    trial_reduced = [q for q in hit_qs if q > p and d % q != 0]
    nu_trial_hits = [q for q in trial_reduced if q % d == a]
    omega_trial = len(trial_reduced)
    nu_trial = len(nu_trial_hits)

    N = (1 << p) - k
    rem = N
    trial_factors: dict[int, int] = {}
    c2 = 0
    while rem % 2 == 0:
        rem //= 2
        c2 += 1
    if c2:
        trial_factors[2] = c2
    for q in hit_qs:
        e = 0
        while rem % q == 0:
            rem //= q
            e += 1
        if e == 0:
            failures.append(f"trial hit does not divide remainder k={k} p={p} q={q}")
        else:
            trial_factors[q] = e
    rem_bits = rem.bit_length()

    complete = False
    incomplete_reason = None
    combined: dict[int, int] | None = None
    if rem == 1:
        complete = True
        combined = dict(trial_factors)
    elif rem_bits <= rho_bit_limit:
        rem_factors: dict[int, int] = {}
        unsplit: list[int] = []
        _factor_recursive(rem, rem_factors, unsplit, rng)
        if not unsplit:
            complete = True
            combined = dict(trial_factors)
            for r, e in rem_factors.items():
                combined[r] = combined.get(r, 0) + e
        else:
            incomplete_reason = "unsplit_cofactor_after_bounded_pollard"
    else:
        incomplete_reason = "cofactor_bits_exceed_rho_bit_limit"

    omega_true = None
    nu_true = None
    factors_complete = None
    if complete and combined is not None:
        prod = 1
        for r, e in combined.items():
            prod *= r ** e
        if prod != N:
            failures.append(f"factorization accounting failed k={k} p={p}")
        big_qs = [q for q in combined if q > p and d % q != 0]
        omega_true = len(big_qs)
        nu_true = sum(1 for q in big_qs if q % d == a)
        factors_complete = {str(q): e for q, e in sorted(combined.items())}

    if complete:
        omega_lb = omega_true
    else:
        extra = 1 if (rem > 1 and trial_limit >= p and trial_limit >= d) else 0
        omega_lb = omega_trial + extra

    return {
        "p": p, "d": d, "a": a, "phi_d": phi,
        "omega_trial": omega_trial, "nu_trial": nu_trial,
        "trial_hits_reduced_gt_p": trial_reduced,
        "nu_trial_hits": nu_trial_hits,
        "trial_factors": {str(q): e for q, e in sorted(trial_factors.items())},
        "rem_bits_after_trial": rem_bits,
        "rem_bits_lower_bound": rem_bits,
        "rem_gt_1": rem > 1,
        "complete": complete,
        "incomplete_reason": incomplete_reason,
        "omega": omega_true,
        "nu": nu_true,
        "omega_lb": omega_lb,
        "factors_complete": factors_complete,
        "method": "exact_division_pollard",
    }


# ------------------------------------------------------------- large pair path
def np_bit_length(p: int, k: int) -> int:
    """Exact bit_length of 2^p - k, without forming it (valid for the
    large path, p > 10000, |k| <= 27 << 2^(p-1))."""
    if k > 0:
        assert k < (1 << (p - 1))
        return p                # 2^(p-1) < 2^p-k < 2^p
    if k < 0:
        assert -k < (1 << p)
        return p + 1            # 2^p < 2^p+|k| < 2^(p+1)
    return p + 1                # k = 0: 2^p itself (unused for our ks)


def q_valuation(p: int, k: int, q: int, cap: int) -> tuple[int, bool]:
    """Exact v_q(2^p-k) by successive powmod tests.  Returns (e, capped):
    capped=True iff every test up to q^cap passed (caller falls back to
    exact division).  The first test (e=0) is the hit verification."""
    e = 0
    while e < cap:
        mod = q ** (e + 1)
        if pow(2, p, mod) == k % mod:
            e += 1
        else:
            break
    capped = (e >= cap)
    return e, capped


def exact_sample_check(k: int, p: int, hit_qs: list[int], T: int):
    """Independent exact-division check for a sampled large pair:
    divide 2^p-k by 2 and by each hit q repeatedly; verify
    T * rem == 2^p-k.  Returns (ok, rem_gt_1, rem_bits)."""
    N = (1 << p) - k
    rem = N
    while rem % 2 == 0:
        rem //= 2
    for q in hit_qs:
        while rem % q == 0:
            rem //= q
    return (T * rem == N), (rem > 1), rem.bit_length()


def process_pair_large(k: int, rec: dict, hit_qs: list[int], rng: random.Random,
                       rho_bit_limit: int, trial_limit: int, failures: list[str],
                       sample_verify: bool, stats: dict) -> dict:
    """Large-p path (p > EXACT_P_MAX).  Decides rem > 1 rigorously from
    exact valuations + a bit-length comparison (see module docstring);
    falls back to process_pair_exact when bit lengths are not separated
    or a valuation is capped.  Never claims completeness by itself."""
    p, d, a, phi = rec["p"], rec["d"], rec["a"], rec["phi"]

    # All ks here are odd: 2^p-k is odd, so v_2(2^p-k) = 0 exactly and T
    # has no factor 2.  (Phase 17's v_2(4^p-k)=v_2(k) does NOT apply.)
    if k % 2 == 0:
        failures.append(f"large path requires odd k k={k} p={p}")
    T = 1
    trial_factors: dict[int, int] = {}
    fallback = False
    for q in hit_qs:
        e, capped = q_valuation(p, k, q, VALUATION_CAP)
        if e == 0:
            failures.append(f"hit verification failed k={k} p={p} q={q}")
            continue
        if capped:
            fallback = True
            break
        T *= q ** e
        trial_factors[q] = e

    n_bits = np_bit_length(p, k)
    if fallback or T.bit_length() >= n_bits:
        stats["fallback_count"] += 1
        out = process_pair_exact(k, rec, hit_qs, rng, rho_bit_limit,
                                 trial_limit, failures)
        out["method"] = "exact_fallback_large"
        return out

    # T | 2^p-k exactly and T < 2^p-k, hence rem = (2^p-k)/T > 1.
    rem_gt_1 = True
    rem_bits_lower = n_bits - T.bit_length()
    trial_reduced = [q for q in hit_qs if q > p and d % q != 0]
    nu_trial_hits = [q for q in trial_reduced if q % d == a]
    omega_trial = len(trial_reduced)
    nu_trial = len(nu_trial_hits)
    extra = 1 if (rem_gt_1 and trial_limit >= p and trial_limit >= d) else 0
    omega_lb = omega_trial + extra

    if sample_verify:
        stats["sample_checks"] += 1
        ok, rem_gt1_exact, _rem_bits = exact_sample_check(k, p, hit_qs, T)
        if not ok or rem_gt1_exact != rem_gt_1:
            stats["sample_failures"] += 1
            failures.append(
                f"large sample exact-division verification failed k={k} p={p} "
                f"ok={ok} rem_gt1_exact={rem_gt1_exact}")

    return {
        "p": p, "d": d, "a": a, "phi_d": phi,
        "omega_trial": omega_trial, "nu_trial": nu_trial,
        "trial_hits_reduced_gt_p": trial_reduced,
        "nu_trial_hits": nu_trial_hits,
        "trial_factors": {str(q): e for q, e in sorted(trial_factors.items())},
        "trial_part_bits": T.bit_length(),
        "rem_bits_after_trial": None,
        "rem_bits_lower_bound": rem_bits_lower,
        "rem_gt_1": rem_gt_1,
        "complete": False,
        "incomplete_reason": "large_p_valuation_size_bound",
        "omega": None,
        "nu": None,
        "omega_lb": omega_lb,
        "factors_complete": None,
        "method": "valuation_size_bound",
        "sample_exact_checked": sample_verify,
    }


# ---------------------------------------------------------------- checkpoints
def snapshot(X: int, cum: dict) -> dict:
    def frac(num, den):
        return (num / den) if den else 0.0
    return {
        "X": X,
        "adm_count": cum["adm"],
        "complete_count": cum["complete"],
        "incomplete_count": cum["adm"] - cum["complete"],
        "incomplete_fraction": frac(cum["adm"] - cum["complete"], cum["adm"]),
        "S": cum["S"],
        "main_complete": cum["main_complete"],
        "main_trial_lower": cum["main_trial_lower"],
        "main_known_lower": cum["main_known_lower"],
        "main_lower_bound": cum["main_lower_bound"],
        "omega_lb_zero_count": cum["omega_lb_zero"],
        "omega_lb_zero_fraction": frac(cum["omega_lb_zero"], cum["adm"]),
        "omega_zero_complete_count": cum["omega0_complete"],
        "omega_zero_complete_fraction": frac(cum["omega0_complete"], cum["complete"]),
        "omega_trial_zero_count": cum["omega0_trial"],
        "omega_trial_zero_fraction": frac(cum["omega0_trial"], cum["adm"]),
        "nu_hit_complete_count": cum["nu_hit_complete"],
        "nu_hit_complete_fraction": frac(cum["nu_hit_complete"], cum["complete"]),
        "nu_sum_complete": cum["nu_sum_complete"],
        "nu_trial_hit_count": cum["nu_hit_trial"],
        "nu_trial_hit_fraction": frac(cum["nu_hit_trial"], cum["adm"]),
        "nu_sum_trial": cum["nu_sum_trial"],
    }


def checkpoints_for_records(records: list[dict], checkpoints: list[int]) -> list[dict]:
    cum = {"adm": 0, "complete": 0, "S": 0.0, "main_complete": 0.0,
           "main_trial_lower": 0.0, "main_known_lower": 0.0,
           "main_lower_bound": 0.0, "omega_lb_zero": 0,
           "omega0_complete": 0, "omega0_trial": 0, "nu_hit_complete": 0,
           "nu_sum_complete": 0, "nu_hit_trial": 0, "nu_sum_trial": 0}
    out: list[dict] = []
    idx = 0
    for rec in records:
        while idx < len(checkpoints) and checkpoints[idx] < rec["p"]:
            out.append(snapshot(checkpoints[idx], cum))
            idx += 1
        phi = rec["phi_d"]
        cum["adm"] += 1
        cum["S"] += 1.0 / phi
        cum["main_trial_lower"] += rec["omega_trial"] / phi
        cum["main_lower_bound"] += rec["omega_lb"] / phi
        if rec["omega_lb"] == 0:
            cum["omega_lb_zero"] += 1
        if rec["omega_trial"] == 0:
            cum["omega0_trial"] += 1
        if rec["nu_trial"] > 0:
            cum["nu_hit_trial"] += 1
        cum["nu_sum_trial"] += rec["nu_trial"]
        if rec["complete"]:
            cum["complete"] += 1
            cum["main_complete"] += rec["omega"] / phi
            cum["main_known_lower"] += rec["omega"] / phi
            if rec["omega"] == 0:
                cum["omega0_complete"] += 1
            if rec["nu"] > 0:
                cum["nu_hit_complete"] += 1
            cum["nu_sum_complete"] += rec["nu"]
        else:
            cum["main_known_lower"] += rec["omega_trial"] / phi
    while idx < len(checkpoints):
        out.append(snapshot(checkpoints[idx], cum))
        idx += 1
    return out


def linfit(xs: list[float], ys: list[float]) -> dict:
    n = len(xs)
    if n < 2:
        return {"slope": None, "intercept": None, "r2": None, "n_points": n}
    mx = sum(xs) / n
    my = sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    syy = sum((y - my) ** 2 for y in ys)
    if sxx == 0 or syy == 0:
        return {"slope": None, "intercept": None, "r2": None, "n_points": n}
    slope = sxy / sxx
    return {"slope": slope, "intercept": my - slope * mx,
            "r2": (sxy * sxy) / (sxx * syy), "n_points": n}


def growth_fits(checkpoints: list[dict], min_x: int) -> dict:
    fits = {}
    pts = [c for c in checkpoints if c["X"] >= min_x]
    for series in ["S", "main_complete", "main_trial_lower", "main_known_lower",
                   "main_lower_bound"]:
        fits[series] = {
            "vs_loglogX": linfit([math.log(math.log(c["X"])) for c in pts],
                                 [c[series] for c in pts]),
            "vs_logX": linfit([math.log(c["X"]) for c in pts],
                              [c[series] for c in pts]),
            "points_X_ge_%d" % min_x: [c["X"] for c in pts],
        }
    return fits


def last_segment_growth(snaps: list[dict]) -> dict:
    """Whether S and Main_lb still grow in the final checkpoint segment,
    with per-unit-loglogX slopes on that segment."""
    if len(snaps) < 2:
        return {"from_X": None, "to_X": snaps[-1]["X"] if snaps else None,
                "delta_S": None, "delta_main_lower_bound": None,
                "slope_S_vs_loglogX_last_segment": None,
                "slope_main_lower_bound_vs_loglogX_last_segment": None,
                "strictly_increasing_S_all_checkpoints": None,
                "strictly_increasing_main_lower_bound_all_checkpoints": None,
                "growth_persists_last_segment": False}
    prev, final = snaps[-2], snaps[-1]
    dll = None
    if prev["X"] > 1 and final["X"] > prev["X"]:
        dll = math.log(math.log(final["X"])) - math.log(math.log(prev["X"]))
    ds = final["S"] - prev["S"]
    dm = final["main_lower_bound"] - prev["main_lower_bound"]
    inc_s = all(snaps[i]["S"] > snaps[i - 1]["S"] for i in range(1, len(snaps)))
    inc_m = all(snaps[i]["main_lower_bound"] > snaps[i - 1]["main_lower_bound"]
                for i in range(1, len(snaps)))
    return {
        "from_X": prev["X"], "to_X": final["X"],
        "delta_S": ds, "delta_main_lower_bound": dm,
        "slope_S_vs_loglogX_last_segment": (ds / dll if dll else None),
        "slope_main_lower_bound_vs_loglogX_last_segment": (dm / dll if dll else None),
        "strictly_increasing_S_all_checkpoints": inc_s,
        "strictly_increasing_main_lower_bound_all_checkpoints": inc_m,
        "growth_persists_last_segment": bool(ds > 0 and dm > 0),
    }


# --------------------------------------------------------------------- main
def main() -> int:
    ap = argparse.ArgumentParser(description="Phase 18 HD' divergence (base 2).")
    ap.add_argument("--xmax", type=int, default=DEFAULT_XMAX)
    ap.add_argument("--trial-limit", type=int, default=DEFAULT_TRIAL_LIMIT)
    ap.add_argument("--rho-bit-limit", type=int, default=RHO_BIT_LIMIT)
    ap.add_argument("--crosscheck-p-max", type=int, default=DEFAULT_CROSSCHECK_P_MAX,
                    help="direct powmod cross-check for admissible p <= this (0 disables)")
    ap.add_argument("--exact-p-max", type=int, default=EXACT_P_MAX,
                    help="p <= this use the exact path")
    ap.add_argument("--time-budget-seconds", type=float, default=DEFAULT_TIME_BUDGET,
                    help="compute budget; stop at a checkpoint boundary before exceeding it")
    ap.add_argument("--reserve-seconds", type=float, default=DEFAULT_RESERVE,
                    help="seconds reserved after the last segment for JSON writing")
    ap.add_argument("--out", type=Path, default=None)
    args = ap.parse_args()

    t0 = time.time()
    xmax = args.xmax
    trial_limit = args.trial_limit
    budget = float(args.time_budget_seconds)
    reserve = float(args.reserve_seconds)
    checkpoints = [c for c in CHECKPOINTS if c <= xmax]
    if not checkpoints or checkpoints[-1] != xmax:
        checkpoints.append(xmax)
    out_path = args.out or (Path(__file__).resolve().parent / "phase18_hd_divergence_two.json")

    print(f"Phase 18 HD' divergence (base 2): k in {KS}, X_MAX={xmax}, "
          f"trial_limit={trial_limit}, rho_bit_limit={args.rho_bit_limit}, "
          f"exact_p_max={args.exact_p_max}, time_budget={budget:.0f}s "
          f"reserve={reserve:.0f}s", flush=True)
    primes_all = sieve_primes(max(xmax, trial_limit))
    print(f"primes up to {max(xmax, trial_limit)}: {len(primes_all)} "
          f"({time.time() - t0:.1f}s)", flush=True)

    adm_by_k, adm_failures, adm_notes = compute_admissible(xmax, primes_all, KS)
    failures: list[str] = list(adm_notes)
    p_lists = {k: [r["p"] for r in adm_by_k[k]] for k in KS}
    for k in KS:
        print(f"k={k}: admissible count <= {xmax}: {len(adm_by_k[k])} "
              f"({time.time() - t0:.1f}s)", flush=True)

    print("DLP precompute over q <= trial_limit ...", flush=True)
    solutions_all = compute_dlp_solutions(trial_limit, primes_all, KS)
    print(f"DLP precompute done: {len(solutions_all)} primes q with a solution "
          f"({time.time() - t0:.1f}s)", flush=True)

    print("trial-divisor sweep ...", flush=True)
    hits = compute_trial_hits(xmax, solutions_all, adm_by_k, KS)
    print(f"trial sweep done ({time.time() - t0:.1f}s)", flush=True)

    print(f"cross-check vs direct powmod trial division for p <= {args.crosscheck_p_max} ...",
          flush=True)
    cross = crosscheck_trial_hits(adm_by_k, hits, xmax, trial_limit, KS, args.crosscheck_p_max)
    if cross["mismatches"]:
        failures.append(f"trial sieve cross-check mismatches: {len(cross['mismatches'])}")
    print(f"cross-check: {cross['checked_pairs']} pairs, "
          f"{len(cross['mismatches'])} mismatches ({time.time() - t0:.1f}s)", flush=True)

    rng = random.Random(RNG_SEED)
    stats: dict = {"sample_checks": 0, "sample_failures": 0, "fallback_count": 0}
    records_by_k: dict[int, list[dict]] = {k: [] for k in KS}
    segment_timings: list[dict] = []

    # --- exact-path segments: p <= exact_p_max, split at checkpoints so the
    # wall-clock budget is checked at every checkpoint boundary (exact
    # segments included).  Order: segment ascending, k in KS order, p asc.
    exact_limit = min(args.exact_p_max, xmax)
    exact_boundaries = [c for c in checkpoints if c <= exact_limit]
    if exact_limit and (not exact_boundaries or exact_boundaries[-1] != exact_limit):
        exact_boundaries.append(exact_limit)
    stopped_early = False
    stop_reason = None
    reached = 0
    checkpoints_reached: list[int] = []
    snapshots_by_k: dict[int, list[dict]] = {k: [] for k in KS}
    last_exact_per_pair = None
    prev_exact_boundary = 0
    for cp_exact in exact_boundaries:
        seg_counts_exact = {}
        seg_total_exact = 0
        for k in KS:
            lo_e = bisect.bisect_right(p_lists[k], prev_exact_boundary)
            hi_e = bisect.bisect_right(p_lists[k], cp_exact)
            seg_counts_exact[k] = (lo_e, hi_e)
            seg_total_exact += hi_e - lo_e
        elapsed_e = time.time() - t0
        if last_exact_per_pair is not None:
            est_e = seg_total_exact * last_exact_per_pair * 2.0
        else:
            est_e = seg_total_exact * 0.05 * 2.0
        if elapsed_e + est_e + reserve > budget:
            stopped_early = True
            stop_reason = (f"time-budget projection before exact segment ending "
                           f"X={cp_exact}: elapsed {elapsed_e:.1f}s + estimated "
                           f"{est_e:.1f}s + reserve {reserve:.1f}s > budget {budget:.1f}s")
            print(f"STOPPING at checkpoint X={checkpoints_reached[-1] if checkpoints_reached else 0}: "
                  f"{stop_reason}", flush=True)
            break
        seg_t0 = time.time()
        for k in KS:
            lo_e, hi_e = seg_counts_exact[k]
            for idx in range(lo_e, hi_e):
                rec = adm_by_k[k][idx]
                if (idx - lo_e) % 1000 == 0:
                    print(f"exact segment X<={cp_exact} k={k}: pair {idx-lo_e}/{hi_e-lo_e} "
                          f"(p={rec['p']}) ({time.time() - t0:.1f}s)", flush=True)
                records_by_k[k].append(process_pair_exact(
                    k, rec, hits[k][rec["p"]], rng, args.rho_bit_limit,
                    trial_limit, failures))
        seg_seconds_e = time.time() - seg_t0
        if seg_total_exact:
            last_exact_per_pair = seg_seconds_e / seg_total_exact
        segment_timings.append({"segment_end_X": cp_exact, "pairs": seg_total_exact,
                                "seconds": round(seg_seconds_e, 3),
                                "method": "exact_division_pollard"})
        prev_exact_boundary = cp_exact
        reached = cp_exact
        if cp_exact in checkpoints:
            checkpoints_reached.append(cp_exact)
        snapshots_by_k = {
            k: checkpoints_for_records(records_by_k[k], checkpoints_reached) for k in KS
        }
        print(f"exact segment done through X={reached} "
              f"(checkpoints reached: {checkpoints_reached}) ({time.time() - t0:.1f}s)",
              flush=True)
    achieved_xmax = checkpoints_reached[-1] if checkpoints_reached else 0

    # --- large segments, one per remaining checkpoint, time-boxed
    # (skipped entirely if an exact segment already stopped the run)
    large_index_by_k = {k: 0 for k in KS}
    last_large_per_pair = None
    prev_boundary = reached
    for cp in ([c for c in checkpoints if c > reached] if not stopped_early else []):
        seg_counts = {}
        seg_total = 0
        for k in KS:
            lo = bisect.bisect_right(p_lists[k], prev_boundary)
            hi = bisect.bisect_right(p_lists[k], cp)
            seg_counts[k] = (lo, hi)
            seg_total += hi - lo
        elapsed = time.time() - t0
        if last_large_per_pair is not None:
            est = seg_total * last_large_per_pair * 2.0
        else:
            est = seg_total * 0.002
        if elapsed + est + reserve > budget:
            stopped_early = True
            stop_reason = (f"time-budget projection before segment ending X={cp}: "
                           f"elapsed {elapsed:.1f}s + estimated {est:.1f}s + "
                           f"reserve {reserve:.1f}s > budget {budget:.1f}s")
            print(f"STOPPING at checkpoint X={achieved_xmax}: {stop_reason}", flush=True)
            break
        seg_t0 = time.time()
        for k in KS:
            lo, hi = seg_counts[k]
            for idx in range(lo, hi):
                rec = adm_by_k[k][idx]
                sample = (large_index_by_k[k] % SAMPLE_STRIDE == 0)
                records_by_k[k].append(process_pair_large(
                    k, rec, hits[k][rec["p"]], rng, args.rho_bit_limit,
                    trial_limit, failures, sample, stats))
                large_index_by_k[k] += 1
            print(f"large segment X<={cp}: k={k} done "
                  f"({hi - lo} pairs in segment, {time.time() - t0:.1f}s)", flush=True)
        seg_seconds = time.time() - seg_t0
        if seg_total:
            last_large_per_pair = seg_seconds / seg_total
        segment_timings.append({"segment_end_X": cp, "pairs": seg_total,
                                "seconds": round(seg_seconds, 3),
                                "method": "valuation_size_bound"})
        prev_boundary = cp
        reached = cp
        achieved_xmax = cp
        checkpoints_reached.append(cp)
        for k in KS:
            snapshots_by_k[k] = checkpoints_for_records(records_by_k[k], checkpoints_reached)
        print(f"checkpoint X={cp} complete ({time.time() - t0:.1f}s; "
              f"segment {seg_seconds:.2f}s for {seg_total} pairs)", flush=True)

    # Truncate records to the achieved checkpoint (no-op in the default
    # configuration, where exact_limit is itself a checkpoint).
    for k in KS:
        records_by_k[k] = [r for r in records_by_k[k] if r["p"] <= achieved_xmax]
        snapshots_by_k[k] = checkpoints_for_records(records_by_k[k], checkpoints_reached)

    per_k: dict[str, dict] = {}
    large_rem_lower_min = None
    large_rem_lower_le_rho = 0
    large_valuation_total = 0
    for k in KS:
        records = records_by_k[k]
        snaps = snapshots_by_k[k]
        final = snaps[-1] if snaps else snapshot(achieved_xmax, {
            "adm": 0, "complete": 0, "S": 0.0, "main_complete": 0.0,
            "main_trial_lower": 0.0, "main_known_lower": 0.0,
            "main_lower_bound": 0.0, "omega_lb_zero": 0, "omega0_complete": 0,
            "omega0_trial": 0, "nu_hit_complete": 0, "nu_sum_complete": 0,
            "nu_hit_trial": 0, "nu_sum_trial": 0})
        complete_ps = [r["p"] for r in records if r["complete"]]
        method_counts: dict[str, int] = {}
        for r in records:
            method_counts[r["method"]] = method_counts.get(r["method"], 0) + 1
            if r["method"] == "valuation_size_bound":
                large_valuation_total += 1
                lb = r["rem_bits_lower_bound"]
                if large_rem_lower_min is None or lb < large_rem_lower_min:
                    large_rem_lower_min = lb
                if lb <= args.rho_bit_limit:
                    large_rem_lower_le_rho += 1
        per_k[str(k)] = {
            "summary_at_xmax": {
                "k": k, "X": achieved_xmax,
                "adm_count": final["adm_count"],
                "S": final["S"],
                "main_complete": final["main_complete"],
                "main_trial_lower": final["main_trial_lower"],
                "main_known_lower": final["main_known_lower"],
                "main_lower_bound": final["main_lower_bound"],
                "omega_lb_zero_count": final["omega_lb_zero_count"],
                "omega_lb_zero_fraction": final["omega_lb_zero_fraction"],
                "complete_count": final["complete_count"],
                "omega_zero_complete_count": final["omega_zero_complete_count"],
                "incomplete_count": final["incomplete_count"],
                "incomplete_fraction": final["incomplete_fraction"],
                "last_complete_p": complete_ps[-1] if complete_ps else None,
                "omega_zero_complete_fraction": final["omega_zero_complete_fraction"],
                "omega_trial_zero_fraction": final["omega_trial_zero_fraction"],
                "nu_hit_complete_fraction": final["nu_hit_complete_fraction"],
                "nu_trial_hit_fraction": final["nu_trial_hit_fraction"],
                "nu_sum_complete": final["nu_sum_complete"],
                "nu_sum_trial": final["nu_sum_trial"],
                "method_counts": method_counts,
                "inconsistencies": 0,  # filled globally below
            },
            "checkpoints": snaps,
            "growth_fits_X_ge_1000": growth_fits(snaps, 1000),
            "growth_fits_X_ge_10000": growth_fits(snaps, 10000),
            "last_segment_growth": last_segment_growth(snaps),
            "records": records,
        }
        print(f"k={k}: done @X={achieved_xmax}. adm={final['adm_count']} "
              f"complete={final['complete_count']} S={final['S']:.6f} "
              f"Main_lb={final['main_lower_bound']:.6f} "
              f"({time.time() - t0:.1f}s)", flush=True)

    payload = {
        "parameters": {
            "ks": KS,
            "xmax_requested": xmax,
            "xmax_achieved": achieved_xmax,
            "trial_limit": trial_limit,
            "rho_bit_limit": args.rho_bit_limit,
            "brent_budget_steps_per_call": {"bits<=1024": 40000, "bits<=2048": 20000,
                                            "bits<=4096": 8000},
            "direct_enumeration_D_limit": DIRECT_D_LIMIT,
            "crosscheck_p_max": args.crosscheck_p_max,
            "checkpoints_requested": checkpoints,
            "exact_p_max": args.exact_p_max,
            "valuation_cap": VALUATION_CAP,
            "sample_exact_stride": SAMPLE_STRIDE,
            "time_budget_seconds": budget,
            "reserve_seconds": reserve,
            "rng_seed": RNG_SEED,
            "processing_order": ("admissible (all k) -> DLP precompute -> trial sweep "
                                  "-> cross-check -> checkpoint segments ascending "
                                  "(within a segment: k in KS order, p ascending; "
                                  "exact path for p<=exact_p_max, valuation/size "
                                  "path above; Pollard RNG consumed only in the "
                                  "exact path and rare large-path fallbacks)"),
            "miller_rabin_bases": {
                "n_lt_2^64": list(MR_BASES_LT_2_64),
                "n_lt_3317044064679887385961981": FIRST13_PRIMES,
                "larger_n": FIRST16_PRIMES,
                "note": ("deterministic for n < 2^64 (first set) and for "
                         "n < 3317044064679887385961981 (first 13 primes); for larger n "
                         "the first 16 prime bases are a fixed strong probable-prime "
                         "test (Phase-15/16 convention), not a proven deterministic bound"),
            },
            "definitions": {
                "P_k": "odd primes p not dividing k with ord_p(k) = ord_p(2) (admissibleTwoPrimes)",
                "d_p": "ord_p(2) (ordTwo)",
                "a_p": "unique a in [0,d_p) with 2^a = k (mod p)",
                "omega(p)": "#{prime q | 2^p-k : q>p} (Lean omegaTwo additionally filters q∤d_p, automatic for q>p since d_p|p-1<q)",
                "nu(p)": "#{such q : q = a_p (mod d_p)}",
                "S(X)": "sum over all admissible p<=X of 1/phi(d_p)",
                "main_lower_bound(X)": "sum over admissible p<=X of omega_lb(p)/phi(d_p) "
                                        "with omega_lb = omega if complete else "
                                        "omega_trial + 1_{rem>1}; rigorous lower bound "
                                        "for true Main(X) (see module docstring)",
                "main_trial_lower(X)": "sum over all admissible p<=X of omega_trial(p)/phi(d_p)",
                "main_known_lower(X)": "sum over admissible p<=X of "
                                        "(omega if complete else omega_trial)/phi(d_p)",
                "main_complete(X)": "sum over COMPLETE admissible p<=X of omega(p)/phi(d_p) "
                                     "(incomplete excluded)",
                "large_p_method": ("p > exact_p_max: exact q-adic valuations of 2^p-k "
                                   "for every sieve hit q (successive powmod tests, "
                                   "capped; k odd so 2^p-k is odd and v_2=0 exactly, "
                                   "T has no factor 2) give the trial part "
                                   "T | 2^p-k.  bit_length(T) < bit_length(2^p-k) "
                                   "(=p if k>0, p+1 if k<0) proves rem=(2^p-k)/T > 1 "
                                   "without forming 2^p-k; otherwise (or if capped) "
                                   "the exact division path is used.  Deterministic "
                                   "sample of large pairs re-verified by full exact division."),
                "omega_lb_zero_fraction": "#{p<=X admissible : omega_lb(p)=0} / #{admissible}; "
                                           "an UPPER bound on the true omega=0 frequency",
                "incomplete": "rem>1 after trial division and not completely factored "
                               "within the bounded Pollard/MR attempt (exact path), "
                               "or rem>1 certified by the valuation/size bound "
                               "(large path; congruent with the "
                               "cofactor_bits_exceed_rho_bit_limit outcome whenever "
                               "rem_bits_lower_bound > rho_bit_limit)",
            },
        },
        "run_info": {
            "runtime_seconds": round(time.time() - t0, 3),
            "xmax_requested": xmax,
            "xmax_achieved": achieved_xmax,
            "stopped_early": stopped_early,
            "stop_reason": stop_reason,
            "segment_timings": segment_timings,
            "crosscheck": {"checked_pairs": cross["checked_pairs"],
                           "mismatch_count": len(cross["mismatches"]),
                           "mismatches_sample": cross["mismatches"][:10]},
            "large_sample_exact_checks": stats["sample_checks"],
            "large_sample_exact_failures": stats["sample_failures"],
            "large_fallback_count": stats["fallback_count"],
            "large_valuation_total": large_valuation_total,
            "large_rem_bits_lower_bound_min": large_rem_lower_min,
            "large_rem_bits_lower_bound_le_rho_count": large_rem_lower_le_rho,
            "inconsistencies": len(failures),
            "failure_notes": failures[:50],
        },
        "per_k": per_k,
    }
    for k in KS:
        per_k[str(k)]["summary_at_xmax"]["inconsistencies"] = payload["run_info"]["inconsistencies"]

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(payload, separators=(",", ":")) + "\n", encoding="utf-8")
    print(f"JSON written to {out_path} ({time.time() - t0:.1f}s total)", flush=True)
    print(f"achieved Xmax = {achieved_xmax} (requested {xmax}); "
          f"stopped_early={stopped_early}", flush=True)
    print(f"inconsistencies: {len(failures)}", flush=True)
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
