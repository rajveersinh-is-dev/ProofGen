#!/usr/bin/env python3
"""Phase 16 (S2) HD' divergence computation, base 4, even k.

For each k in {18, 36, 10, -30, -6} and odd primes p <= X_MAX with p not
dividing k, put

  P_k  = {p prime, p > 2, p does not divide k, ord_p(k) = ord_p(4)},
  d_p  = ord_p(4),
  a_p  = log_4(k) mod p, the unique a in [0, d_p) with 4^a == k (mod p).

For N_p = 4^p - k define (matching ProofGen.Erdos479 Phase15HDBridge)

  omega(p) = #{prime q | N_p : q > p, q does not divide d_p}   (reduced),
  nu(p)    = #{such q : q == a_p (mod d_p)}.

The HD' main term is Main(X) = sum_{p in P_k, p <= X} omega(p)/phi(d_p).
This script computes, per k:

  * S(X) = sum_{p in P_k, p <= X} 1/phi(d_p)            (all admissible p),
  * Main_complete(X): the same main sum restricted to p whose FULL
    factorization of N_p was completed (incomplete p excluded, exactly as
    instructed),
  * omega_trial(p) / nu_trial(p): counts using only trial prime divisors
    q <= TRIAL_LIMIT = 10^6 (q > p, q not dividing d_p).  For incomplete p
    these are lower bounds: omega_true >= omega_trial, nu_true >= nu_trial,
    because undiscovered prime divisors > 10^6 can only add to the counts.
  * Main_trial_lower(X) = sum over ALL admissible p of omega_trial/phi(d_p)
    and Main_known_lower(X) = sum over admissible p of
    (omega_true if complete else omega_trial)/phi(d_p).  Both are rigorous
    lower bounds for the true (unknown) Main(X); Main_trial_lower is the
    part visible to trial division to 10^6 at every admissible p.
  * Main_lower_bound(X) (supplementary, stronger): for incomplete p use
    omega_lb(p) = omega_trial(p) + 1_{rem>1}, where rem is the cofactor
    after trial division.  This +1 is rigorous in the default run: rem>1
    has a prime factor q > TRIAL_LIMIT = 10^6 >= p > d_p, hence q > p and
    q does not divide d_p, so q is counted by omega_true but invisible to
    trial division.  For complete p omega_lb = omega_true.  Termwise
    omega_lb <= omega_true, so Main_lower_bound <= true Main(X).  (The +1
    is only added when TRIAL_LIMIT >= p and TRIAL_LIMIT >= d_p.)
  * omega-zero and nu-hit frequencies, both for the complete subset
    (true omega/nu) and over all admissible p using trial counts.

Factorization protocol (as instructed, bounded):
  1. Trial division by every prime q <= 10^6.  Implementation: for each
     such q we solve 4^a == k (mod q) once per (q, k) by baby-step
     giant-step in the subgroup <4> of F_q^* (direct enumeration when
     ord_q(4) is small).  Then q | 4^p - k  iff  p == a (mod ord_q(4)),
     so all admissible p hit by q are marked in one arithmetic-progression
     sweep.  This is exactly the set of trial divisors <= 10^6 of every
     N_p, obtained without forming/dividing 400k-bit integers 78k times
     per p.  Every reported hit is re-verified by pow(4, p, q) == k % q,
     and the sieve is cross-checked against direct powmod trial division
     for admissble p <= CROSSCHECK_P_MAX (see --crosscheck-p-max).
  2. The found trial primes (and 2) are divided out of N_p exactly,
     leaving a cofactor rem with all prime factors > 10^6 (or rem = 1).
  3. Bounded Pollard-Brent rho + Miller-Rabin is attempted on rem only
     when rem.bit_length() <= RHO_BIT_LIMIT = 4096.  Brent step budgets
     per splitting call are size-adaptive (see brent_budget): at most
     40000 steps (bits <= 1024), 20000 (bits <= 2048), 8000 (bits <= 4096).
     If rem is prime (Miller-Rabin), 1, or splits completely into
     certified primes, p is COMPLETE and omega/nu are exact.  Otherwise
     (unsplit cofactor within budget, or rem above the bit limit) p is
     marked INCOMPLETE, excluded from omega/nu/Main_complete, but still
     counted in S(X) and in the trial/lower-bound sums.  No prime factor
     > 10^6 is ever counted from an incomplete factorization.

Miller-Rabin bases (fixed, deterministic as stated):
  * n < 2^64: bases {2, 325, 9375, 28178, 450775, 9780504, 1795265022}
    (deterministic for n < 2^64);
  * n < 3317044064679887385961981: first 13 prime bases 2..41
    (deterministic in this range);
  * larger n: first 16 prime bases 2..53 (fixed set; beyond the proven
    bound above this is a strong probable-prime test with fixed bases,
    the same convention as the Phase-15 census scripts).
  Because RHO_BIT_LIMIT = 4096, Miller-Rabin is only ever applied to
  n < 2^4096; for such n beyond the proven deterministic bound the
  "complete" verdict for a prime cofactor rests on the fixed first-16
  bases.  This caveat is recorded in the JSON and the markdown report.

Standard library only.  The Pollard rng is seeded once
(random.Random(20261208)) and consumed in a fixed order (k in the listed
order, p ascending), so runs are reproducible.  Exit code is nonzero iff
any internal verification fails (hit verification, cross-check, a_p
verification, complete-factorization accounting).
"""
from __future__ import annotations

import argparse
import json
import math
import random
import time
from pathlib import Path

KS: list[int] = [18, 36, 10, -30, -6]
DEFAULT_XMAX = 200_000
DEFAULT_TRIAL_LIMIT = 10 ** 6
RHO_BIT_LIMIT = 4096
DIRECT_D_LIMIT = 4096          # ord_q(4) below this: enumerate <4> directly
DEFAULT_CROSSCHECK_P_MAX = 500
CHECKPOINTS: list[int] = [100, 500, 1000, 2000, 5000, 10000, 20000, 50000, 100000, 200000]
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
    """Return (adm_by_k, failures, failure_notes).

    adm_by_k[k] is a list of dicts with p, d, a, phi, sorted by p.
    """
    adm_by_k: dict[int, list[dict]] = {k: [] for k in ks}
    failures = 0
    notes: list[str] = []
    primes_le = [p for p in primes_all if p <= xmax]
    # factor p-1 once per prime
    fac_pm1 = {p: factor_small(p - 1, primes_all) for p in primes_le if p > 2}
    ord4_by_p: dict[int, int] = {}
    for p in primes_le:
        if p <= 2:
            continue
        ord4_by_p[p] = order_mod_prime(4, p, fac_pm1[p])
    for k in ks:
        for p in primes_le:
            if p <= 2 or k % p == 0:
                continue
            d4 = ord4_by_p[p]
            dk = order_mod_prime(k % p, p, fac_pm1[p])
            if dk != d4:
                continue
            a = bsgs(4, k % p, p, d4)
            if a is None or pow(4, a, p) != k % p or math.gcd(a, d4) != 1:
                failures += 1
                notes.append(f"a_p verification failed k={k} p={p} a={a} d={d4}")
                continue
            adm_by_k[k].append({"p": p, "d": d4, "a": a, "phi": totient(d4, primes_all)})
    return adm_by_k, failures, notes


# ------------------------------------------------- trial-divisor sieve (DLP)
def compute_trial_hits(xmax: int, trial_limit: int, adm_by_k: dict[int, list[dict]],
                       primes_all: list[int], ks: list[int]) -> dict[int, dict[int, list[int]]]:
    """hits[k][p] = sorted list of odd primes q <= trial_limit with q | 4^p-k."""
    hits: dict[int, dict[int, list[int]]] = {
        k: {rec["p"]: [] for rec in adm_by_k[k]} for k in ks
    }
    adm_sets = {k: set(hits[k]) for k in ks}
    primes_trial = [q for q in sieve_primes(trial_limit) if q >= 3]
    n_q = len(primes_trial)
    for qi, q in enumerate(primes_trial):
        if qi % 10000 == 0:
            print(f"  trial sieve: q index {qi}/{n_q} (q={q})", flush=True)
        D = order_mod_prime(4, q, factor_small(q - 1, primes_all))
        solutions: dict[int, int] = {}
        if D <= DIRECT_D_LIMIT:
            table: dict[int, int] = {}
            val = 1
            for e in range(D):
                if val not in table:
                    table[val] = e
                val = val * 4 % q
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
                if found is not None:
                    solutions[k] = found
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
            direct = [q for q in odd_primes if pow(4, p, q) == k % q]
            if direct != hits[k][p]:
                mismatches.append({"k": k, "p": p, "sieve": hits[k][p], "direct": direct})
    return {"checked_pairs": checked, "mismatches": mismatches}


# ------------------------------------------------------------ per-pair factor
def process_pair(k: int, rec: dict, hit_qs: list[int], rng: random.Random,
                 rho_bit_limit: int, trial_limit: int, failures: list[str]) -> dict:
    p, d, a, phi = rec["p"], rec["d"], rec["a"], rec["phi"]
    # Every sieve hit must verify directly.
    for q in hit_qs:
        if pow(4, p, q) != k % q:
            failures.append(f"hit verification failed k={k} p={p} q={q}")
    trial_reduced = [q for q in hit_qs if q > p and d % q != 0]
    nu_trial_hits = [q for q in trial_reduced if q % d == a]
    omega_trial = len(trial_reduced)
    nu_trial = len(nu_trial_hits)

    # Exact division of trial primes (and 2) out of N_p = 4^p - k = 2^(2p) - k.
    N = (1 << (2 * p)) - k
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
        # Accounting: product of prime powers must rebuild N_p exactly.
        prod = 1
        for r, e in combined.items():
            prod *= r ** e
        if prod != N:
            failures.append(f"factorization accounting failed k={k} p={p}")
        big_qs = [q for q in combined if q > p and d % q != 0]
        omega_true = len(big_qs)
        nu_true = sum(1 for q in big_qs if q % d == a)
        factors_complete = {str(q): e for q, e in sorted(combined.items())}

    # Rigorous lower bound for omega_true (see module docstring).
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
        "complete": complete,
        "incomplete_reason": incomplete_reason,
        "omega": omega_true,
        "nu": nu_true,
        "omega_lb": omega_lb,
        "factors_complete": factors_complete,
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


def growth_fits(checkpoints: list[dict]) -> dict:
    fits = {}
    pts = [c for c in checkpoints if c["X"] >= 1000]
    for series in ["S", "main_complete", "main_trial_lower", "main_known_lower",
                   "main_lower_bound"]:
        fits[series] = {
            "vs_loglogX": linfit([math.log(math.log(c["X"])) for c in pts],
                                 [c[series] for c in pts]),
            "vs_logX": linfit([math.log(c["X"]) for c in pts],
                              [c[series] for c in pts]),
            "points_X_ge_1000": [c["X"] for c in pts],
        }
    return fits


# --------------------------------------------------------------------- main
def main() -> int:
    ap = argparse.ArgumentParser(description="Phase 16 HD' divergence computation (base 4).")
    ap.add_argument("--xmax", type=int, default=DEFAULT_XMAX)
    ap.add_argument("--trial-limit", type=int, default=DEFAULT_TRIAL_LIMIT)
    ap.add_argument("--rho-bit-limit", type=int, default=RHO_BIT_LIMIT)
    ap.add_argument("--crosscheck-p-max", type=int, default=DEFAULT_CROSSCHECK_P_MAX,
                    help="direct powmod cross-check for admissible p <= this (0 disables)")
    ap.add_argument("--out", type=Path, default=None)
    args = ap.parse_args()

    t0 = time.time()
    xmax = args.xmax
    trial_limit = args.trial_limit
    checkpoints = [c for c in CHECKPOINTS if c <= xmax]
    if not checkpoints or checkpoints[-1] != xmax:
        checkpoints.append(xmax)
    out_path = args.out or (Path(__file__).resolve().parent / "phase16_hd_divergence.json")

    print(f"Phase 16 HD' divergence: k in {KS}, X_MAX={xmax}, trial_limit={trial_limit}, "
          f"rho_bit_limit={args.rho_bit_limit}", flush=True)
    primes_all = sieve_primes(max(xmax, trial_limit))
    print(f"primes up to {max(xmax, trial_limit)}: {len(primes_all)} "
          f"({time.time() - t0:.1f}s)", flush=True)

    adm_by_k, adm_failures, adm_notes = compute_admissible(xmax, primes_all, KS)
    failures: list[str] = list(adm_notes)
    for k in KS:
        print(f"k={k}: admissible count <= {xmax}: {len(adm_by_k[k])} "
              f"({time.time() - t0:.1f}s)", flush=True)

    print("trial-divisor sieve over q <= trial_limit ...", flush=True)
    hits = compute_trial_hits(xmax, trial_limit, adm_by_k, primes_all, KS)
    print(f"trial sieve done ({time.time() - t0:.1f}s)", flush=True)

    print(f"cross-check vs direct powmod trial division for p <= {args.crosscheck_p_max} ...",
          flush=True)
    cross = crosscheck_trial_hits(adm_by_k, hits, xmax, trial_limit, KS, args.crosscheck_p_max)
    if cross["mismatches"]:
        failures.append(f"trial sieve cross-check mismatches: {len(cross['mismatches'])}")
    print(f"cross-check: {cross['checked_pairs']} pairs, "
          f"{len(cross['mismatches'])} mismatches ({time.time() - t0:.1f}s)", flush=True)

    rng = random.Random(RNG_SEED)
    per_k: dict[str, dict] = {}
    for k in KS:
        records: list[dict] = []
        for idx, rec in enumerate(adm_by_k[k]):
            if idx % 1000 == 0:
                print(f"k={k}: factorizing admissible pair {idx}/{len(adm_by_k[k])} "
                      f"(p={rec['p']}) ({time.time() - t0:.1f}s)", flush=True)
            records.append(process_pair(k, rec, hits[k][rec["p"]], rng,
                                        args.rho_bit_limit, trial_limit, failures))
        cps = checkpoints_for_records(records, checkpoints)
        complete_ps = [r["p"] for r in records if r["complete"]]
        final = cps[-1]
        per_k[str(k)] = {
            "summary_at_xmax": {
                "k": k, "X": xmax,
                "adm_count": final["adm_count"],
                "S": final["S"],
                "main_complete": final["main_complete"],
                "main_trial_lower": final["main_trial_lower"],
                "main_known_lower": final["main_known_lower"],
                "main_lower_bound": final["main_lower_bound"],
                "omega_lb_zero_count": final["omega_lb_zero_count"],
                "omega_lb_zero_fraction": final["omega_lb_zero_fraction"],
                "complete_count": final["complete_count"],
                "incomplete_count": final["incomplete_count"],
                "incomplete_fraction": final["incomplete_fraction"],
                "last_complete_p": complete_ps[-1] if complete_ps else None,
                "omega_zero_complete_fraction": final["omega_zero_complete_fraction"],
                "omega_trial_zero_fraction": final["omega_trial_zero_fraction"],
                "nu_hit_complete_fraction": final["nu_hit_complete_fraction"],
                "nu_trial_hit_fraction": final["nu_trial_hit_fraction"],
                "nu_sum_complete": final["nu_sum_complete"],
                "nu_sum_trial": final["nu_sum_trial"],
                "inconsistencies": 0,  # filled globally below
            },
            "checkpoints": cps,
            "growth_fits_X_ge_1000": growth_fits(cps),
            "records": records,
        }
        print(f"k={k}: done. adm={final['adm_count']} complete={final['complete_count']} "
              f"S={final['S']:.6f} Main_complete={final['main_complete']:.6f} "
              f"Main_trial_lower={final['main_trial_lower']:.6f} "
              f"Main_known_lower={final['main_known_lower']:.6f} "
              f"Main_lower_bound={final['main_lower_bound']:.6f} ({time.time() - t0:.1f}s)",
              flush=True)

    payload = {
        "parameters": {
            "ks": KS,
            "xmax": xmax,
            "trial_limit": trial_limit,
            "rho_bit_limit": args.rho_bit_limit,
            "brent_budget_steps_per_call": {"bits<=1024": 40000, "bits<=2048": 20000,
                                            "bits<=4096": 8000},
            "direct_enumeration_D_limit": DIRECT_D_LIMIT,
            "crosscheck_p_max": args.crosscheck_p_max,
            "checkpoints": checkpoints,
            "rng_seed": RNG_SEED,
            "miller_rabin_bases": {
                "n_lt_2^64": list(MR_BASES_LT_2_64),
                "n_lt_3317044064679887385961981": FIRST13_PRIMES,
                "larger_n": FIRST16_PRIMES,
                "note": ("deterministic for n < 2^64 (first set) and for "
                         "n < 3317044064679887385961981 (first 13 primes); for larger n "
                         "the first 16 prime bases are a fixed strong probable-prime "
                         "test (Phase-15 convention), not a proven deterministic bound"),
            },
            "definitions": {
                "P_k": "odd primes p not dividing k with ord_p(k) = ord_p(4)",
                "d_p": "ord_p(4)",
                "a_p": "unique a in [0,d_p) with 4^a = k (mod p)",
                "omega(p)": "#{prime q | 4^p-k : q>p, q does not divide d_p}",
                "nu(p)": "#{such q : q = a_p (mod d_p)}",
                "main_complete(X)": "sum over COMPLETE admissible p<=X of omega(p)/phi(d_p) "
                                    "(incomplete excluded, as instructed)",
                "S(X)": "sum over all admissible p<=X of 1/phi(d_p)",
                "main_trial_lower(X)": "sum over all admissible p<=X of omega_trial(p)/phi(d_p); "
                                       "rigorous lower bound for true Main(X)",
                "main_known_lower(X)": "sum over admissible p<=X of "
                                       "(omega if complete else omega_trial)/phi(d_p); "
                                       "rigorous lower bound for true Main(X)",
                "main_lower_bound(X)": "sum over admissible p<=X of omega_lb(p)/phi(d_p) "
                                       "with omega_lb = omega if complete else "
                                       "omega_trial + 1_{rem>1} (the +1 is a prime factor "
                                       "> trial_limit of rem, counted by omega_true but "
                                       "invisible to trial division); rigorous lower bound "
                                       "for true Main(X)",
                "omega_lb_zero_fraction": "#{p<=X admissible : omega_lb(p)=0} / #{admissible}; "
                                          "an UPPER bound on the true omega=0 frequency "
                                          "since omega_lb <= omega_true",
                "incomplete": "rem>1 after trial division and not completely factored "
                              "within the bounded Pollard/MR attempt (see incomplete_reason)",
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
    # per-k summary carries the global inconsistency count
    for k in KS:
        per_k[str(k)]["summary_at_xmax"]["inconsistencies"] = payload["run_info"]["inconsistencies"]

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(payload, indent=1) + "\n", encoding="utf-8")
    print(f"JSON written to {out_path} ({time.time() - t0:.1f}s total)", flush=True)
    print(f"inconsistencies: {len(failures)}", flush=True)
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
