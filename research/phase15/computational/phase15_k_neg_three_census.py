#!/usr/bin/env python3
"""Phase 15 exact census extension for k = -3, primes p <= 250.

Extension of the Phase 13 census (research/phase13/computational/
phase13_k_neg_three_exact.py), which covered odd primes p <= 130
(primes p = 2 and p = 3 excluded, exactly as in Phase 13; the largest
prime <= 250 is 241).

For each prime 5 <= p <= 241:
  1. fully factor N = 2^p + 3 by trial division (primes <= 10^6),
     then Pollard-Brent rho, with fixed-base (deterministic) Miller-Rabin
     primality tests.  A Brent budget of BRENT_MAX_STEPS y-steps is imposed
     per splitting call; any cofactor that cannot be split within the
     budget is recorded in ``unsplit`` and the prime is marked incomplete
     (``complete`` is false) -- its divisor enumeration is then skipped.
  2. d = ord_p(2), a = log_2(-3) mod p (baby-step giant-step, canonical
     representative in [0, d)); p is admissible iff a exists and
     gcd(a, d) = 1.
  3. For admissible p with a complete factorization, enumerate every
     divisor M of N with M = a (mod d).
  4. For each such M test exact membership p*M in A(-3):
         pow(2, p*M, p*M) == (-3) % (p*M).
  5. Test sharpness ord_{r^e}(2) | p*(M-1) for every prime power
     r^e || M.  The result is recorded as unknown (null) -- the test is
     skipped -- if p divides M, or if no checkable prime power fails and
     some prime factor r of M exceeds ORDER_CAP = 10^6 or shares a
     factor with 2.  (A definite failure on a checkable prime power is
     recorded False; this matches the Phase 13 outcomes on p <= 127.)

The script exits nonzero if any recorded flag is inconsistent with an
exact check (factorization accounting, or sharp=True without exact
membership).  Unsplit (incompletely factored) primes are recorded, not
treated as inconsistencies.  Standard library only; the rho seed is
fixed, so runs are reproducible.

Miller-Rabin base selection (fixed bases, no randomness):
  * n < 2^64: bases {2, 325, 9375, 28178, 450775, 9780504, 1795265022}
    (deterministic for n < 2^64);
  * n < 3317044064679887385961981: the first 13 prime bases 2..41
    (deterministic in this range, Sorensen-Webster);
  * larger n: the first 16 prime bases 2..53 (fixed set; beyond the
    proven bound above this is a strong probable-prime test with fixed
    bases).  See PHASE15_K_NEG_THREE_CENSUS_EXTENSION.md.
"""
from __future__ import annotations

import json
import math
import random
from pathlib import Path

P_MAX = 250
K = -3
TRIAL_LIMIT = 10 ** 6
BRENT_MAX_STEPS = 20_000_000
ORDER_CAP = 10 ** 6
OUT_JSON = Path("research/phase15/computational/phase15_k_neg_three_census.json")
random.seed(20261208)


# --------------------------------------------------------------------- sieve
def sieve(n: int) -> list[int]:
    s = bytearray(b"\x01") * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(n) + 1):
        if s[i]:
            s[i * i:n + 1:i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if s[i]]


SMALL_PRIMES = sieve(TRIAL_LIMIT)          # all primes <= 10^6
FIRST16_PRIMES = SMALL_PRIMES[:16]         # 2 .. 53
FIRST13_PRIMES = SMALL_PRIMES[:13]         # 2 .. 41


# --------------------------------------------------------------- Miller-Rabin
def is_prime(n: int) -> bool:
    """Fixed-base Miller-Rabin; deterministic base sets as documented above."""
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
        bases = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
    elif n < 3_317_044_064_679_887_385_961_981:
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
def pollard_brent(n: int, max_steps: int = BRENT_MAX_STEPS) -> int | None:
    """Return a nontrivial factor of composite n, or None if the step
    budget (counted in sequence advances, across all attempts) is exhausted."""
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    steps = 0
    while steps < max_steps:
        y = random.randrange(1, n)
        c = random.randrange(1, n)
        m = 128
        g = 1
        r = 1
        q = 1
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
            # Batch product collapsed to n itself: backtrack step by step.
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                steps += 1
                if steps > max_steps:
                    return None
                g = math.gcd(abs(x - ys), n)
            if g == n:
                continue  # exhausted this polynomial; try another polynomial
        return g
    return None


# --------------------------------------------------------------- factorization
def _factor_recursive(n: int, factors: dict[int, int], unsplit: list[int]) -> None:
    """Factor n, whose prime factors are all > TRIAL_LIMIT (or n itself),
    by Miller-Rabin + Pollard-Brent; record unsplittable cofactors."""
    if n == 1:
        return
    if is_prime(n):
        factors[n] = factors.get(n, 0) + 1
        return
    d = pollard_brent(n)
    if d is None:
        unsplit.append(n)
        return
    _factor_recursive(d, factors, unsplit)
    _factor_recursive(n // d, factors, unsplit)


def factorize(n_orig: int) -> tuple[dict[int, int], list[int]]:
    """Trial division by all primes <= TRIAL_LIMIT, then Brent recursion."""
    factors: dict[int, int] = {}
    unsplit: list[int] = []
    n = n_orig
    for q in SMALL_PRIMES:
        if n == 1 or q * q > n:
            break
        while n % q == 0:
            factors[q] = factors.get(q, 0) + 1
            n //= q
    if n > 1:
        _factor_recursive(n, factors, unsplit)
    return factors, unsplit


def factor_small(n: int) -> dict[int, int]:
    """Prime factorization of a small integer (<= 10^6 here) by trial division."""
    out: dict[int, int] = {}
    x = n
    for q in SMALL_PRIMES:
        if q * q > x:
            break
        while x % q == 0:
            out[q] = out.get(q, 0) + 1
            x //= q
    if x > 1:
        out[x] = out.get(x, 0) + 1
    return out


# --------------------------------------------------------------- order / dlog
def order_mod_prime(a: int, p: int) -> int:
    """Multiplicative order of a modulo the prime p (p - 1 factored directly)."""
    d = p - 1
    for q, e in factor_small(d).items():
        for _ in range(e):
            if pow(a, d // q, p) == 1:
                d //= q
    return d


def bsgs(base: int, target: int, p: int, d: int) -> int | None:
    """Smallest x in [0, d) with base^x = target (mod p), or None."""
    if d == 1:
        return 0 if target % p == 1 else None
    m = math.isqrt(d) + 1
    table: dict[int, int] = {}
    e = 1
    for j in range(m):
        table.setdefault(e, j)
        e = e * base % p
    inv = pow(pow(base, m, p), p - 2, p)
    g = target % p
    for i in range(m + 1):
        if g in table:
            x = i * m + table[g]
            if x < d and pow(base, x, p) == target % p:
                return x
        g = g * inv % p
    # Fallback scan (only reached if the first hit was >= d, which the
    # table construction above excludes, but kept exact regardless).
    val = 1
    for x in range(d):
        if val == target % p:
            return x
        val = val * base % p
    return None


def order_prime_power_two(r: int, e: int) -> int:
    """ord_{r^e}(2) for an odd prime r, via phi(r^e) = r^(e-1) * (r-1)."""
    re = r ** e
    d = (r - 1) * r ** (e - 1)
    phi_factors = factor_small(r - 1)
    if e > 1:
        phi_factors[r] = phi_factors.get(r, 0) + (e - 1)
    for q, eq in phi_factors.items():
        for _ in range(eq):
            if d % q == 0 and pow(2, d // q, re) == 1:
                d //= q
    return d


# ------------------------------------------------------------------ divisors
def divisors_with_factors(factors: dict[int, int]) -> list[tuple[int, dict[int, int]]]:
    out: list[tuple[int, dict[int, int]]] = [(1, {})]
    for r in sorted(factors):
        e = factors[r]
        nxt: list[tuple[int, dict[int, int]]] = []
        for M, mf in out:
            rp = 1
            for j in range(e + 1):
                mf2 = dict(mf)
                if j:
                    mf2[r] = j
                nxt.append((M * rp, mf2))
                rp *= r
        out = nxt
    return sorted(out, key=lambda t: t[0])


def sharp_status(p: int, M: int, mf: dict[int, int]) -> bool | None:
    """True/False for ord_{r^e}(2) | p*(M-1) for all r^e || M;
    None (skipped/unknown) if p | M, or if no checkable prime power
    fails but some prime factor r of M exceeds ORDER_CAP (or shares a
    factor with 2).  A definite failure on a checkable prime power is
    recorded False (Phase 13 behaviour on the overlap range)."""
    if M % p == 0:
        return None
    unknown = False
    for r in sorted(mf):
        if r > ORDER_CAP or math.gcd(2, r) != 1:
            unknown = True
            continue
        d = order_prime_power_two(r, mf[r])
        if (p * (M - 1)) % d != 0:
            return False
    return None if unknown else True


# --------------------------------------------------------------------- census
def main() -> int:
    stats: list[dict] = []
    records: list[dict] = []
    failures = 0
    primes = [p for p in sieve(P_MAX) if p >= 5]
    for p in primes:
        N = 2 ** p + 3
        fac, unsplit = factorize(N)
        # Factorization accounting must hold exactly, unsplit cases included.
        accounted = 1
        for r, e in fac.items():
            accounted *= r ** e
        for u in unsplit:
            accounted *= u
        accounting_ok = accounted == N
        if not accounting_ok:
            failures += 1
        complete = not unsplit and accounting_ok

        d = order_mod_prime(2, p)
        a = bsgs(2, K % p, p, d)
        if a is not None and pow(2, a, p) != K % p:
            failures += 1
        admissible = a is not None and math.gcd(a, d) == 1

        rec: dict = {
            "p": p,
            "N": str(N),
            "N_bits": N.bit_length(),
            "d": d,
            "a": a,
            "admissible": admissible,
            "complete": complete,
            "incomplete_reason": None if complete else "unsplit_cofactor",
            "factors": {str(r): e for r, e in sorted(fac.items())},
            "unsplit": [str(u) for u in unsplit],
            "factorization_accounting_ok": accounting_ok,
        }
        if admissible and complete:
            divs = divisors_with_factors(fac)
            reps = [(M, mf) for M, mf in divs if M % d == a % d]
            validated: list[str] = []
            sharp_true = sharp_false = sharp_unknown = 0
            for M, mf in reps:
                n_val = p * M
                exact = pow(2, n_val, n_val) == K % n_val
                sharp = sharp_status(p, M, mf)
                if sharp is True:
                    sharp_true += 1
                    if not exact:
                        failures += 1
                elif sharp is False:
                    sharp_false += 1
                else:
                    sharp_unknown += 1
                records.append({
                    "p": p,
                    "M": str(M),
                    "M_bits": M.bit_length(),
                    "n": str(n_val),
                    "sharp": sharp,
                    "exact_membership": exact,
                })
                if exact:
                    validated.append(str(M))
            rec.update({
                "num_divisors": len(divs),
                "representations": len(reps),
                "sharp_true": sharp_true,
                "sharp_false": sharp_false,
                "sharp_unknown": sharp_unknown,
                "validated": validated,
            })
        elif admissible:
            rec["enumeration"] = "skipped_incomplete_factorization"
        stats.append(rec)
        print(f"p={p} d={d} a={a} admissible={admissible} complete={complete} "
              f"unsplit={len(unsplit)}", flush=True)

    def _validated_ns() -> list[int]:
        return [int(r["n"]) for r in records if r["exact_membership"]]

    vns = _validated_ns()
    summary = {
        "p_max": P_MAX,
        "k": K,
        "prime_range": "primes p with 5 <= p <= 250 (p = 2, 3 excluded, as in Phase 13)",
        "primes_done": len(stats),
        "trial_limit": TRIAL_LIMIT,
        "brent_max_steps_per_call": BRENT_MAX_STEPS,
        "order_cap": ORDER_CAP,
        "admissible": sum(1 for s in stats if s.get("admissible")),
        "complete_factorizations": sum(1 for s in stats if s.get("complete")),
        "unsplit_cases": sum(1 for s in stats if s.get("unsplit")),
        "incomplete_primes": [s["p"] for s in stats if not s.get("complete")],
        "admissible_and_complete": sum(
            1 for s in stats if s.get("admissible") and s.get("complete")),
        "admissible_incomplete_primes": [
            s["p"] for s in stats if s.get("admissible") and not s.get("complete")],
        "total_representations": sum(s.get("representations", 0) for s in stats),
        "total_sharp_true": sum(s.get("sharp_true", 0) for s in stats),
        "total_sharp_false": sum(s.get("sharp_false", 0) for s in stats),
        "total_sharp_unknown": sum(s.get("sharp_unknown", 0) for s in stats),
        "total_validated": len(vns),
        "max_validated_n": str(max(vns)) if vns else None,
        "max_validated_n_bits": max(vns).bit_length() if vns else 0,
        "exact_without_sharp_true": sum(
            1 for r in records if r["exact_membership"] and r["sharp"] is not True),
        "inconsistencies": failures,
    }
    payload = {"k": K, "p_max": P_MAX, "order_cap": ORDER_CAP,
               "trial_limit": TRIAL_LIMIT,
               "brent_max_steps_per_call": BRENT_MAX_STEPS,
               "summary": summary, "stats": stats, "records": records}
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    print(f"k = {K}, p <= {P_MAX}, trial limit {TRIAL_LIMIT}, "
          f"Brent step budget {BRENT_MAX_STEPS}, sharp order cap {ORDER_CAP}")
    print(f"{'p':>3} {'d':>5} {'a':>5} {'divs':>5} {'reps':>5} {'sharp+':>6} "
          f"{'sharp-':>7} {'unk':>4} {'valid':>5}")
    for s in stats:
        if s.get("admissible") and s.get("complete"):
            print(f"{s['p']:>3} {s['d']:>5} {s['a']:>5} {s['num_divisors']:>5} "
                  f"{s['representations']:>5} {s['sharp_true']:>6} "
                  f"{s['sharp_false']:>7} {s['sharp_unknown']:>4} "
                  f"{len(s['validated']):>5}")
        elif s.get("admissible"):
            print(f"{s['p']:>3} {s['d']:>5} {s['a']:>5}  INCOMPLETE (unsplit "
                  f"cofactor; enumeration skipped)")
    print("summary:", json.dumps(summary))
    print(f"JSON written to {OUT_JSON}")
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
