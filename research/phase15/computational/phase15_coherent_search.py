#!/usr/bin/env python3
"""Phase 15 coherent-pool search (extends the Phase 14 E <= 120 search).

For each k in KS and each E <= E_MAX (default 500) this probe:

  * forms D = |2^E - k|;
  * factors D completely if possible, using only the standard library:
      - trial division by every prime <= TRIAL_LIMIT (10^7), implemented
        as batch gcds against products of chunks of primes (plus direct
        division to strip multiplicities in a chunk that hits), then
      - deterministic fixed-base strong Miller-Rabin primality tests
        (the first 12 prime bases, which are exact for
        n < 318,665,857,834,031,151,167,461 > 2^64; the first 25 prime
        bases for larger n -- deterministic, but for n above that bound
        fixed-base testing is a strong probable-prime test, not a proof
        of primality; every reported hit is in any case validated
        exactly, see below), and
      - deterministic Pollard-Brent splitting of composite cofactors
        with a fixed parameter schedule (no randomness) and a fixed
        step budget per cofactor (BRENT_STEP_BUDGET);
  * if a cofactor cannot be split within budget it is recorded verbatim
    in ``unsplit_records`` and that E is flagged incomplete
    (``complete_E = False``); no factorisation of it is guessed.  Subsets
    are still enumerated from the prime factors that *were* found and
    any hit is validated exactly, but such hits are flagged
    ``complete_E = False`` and excluded from the headline (complete-E)
    statistics;
  * takes the pool to be the distinct odd prime divisors found, capped
    at POOL_CAP primes: if the pool has more than POOL_CAP primes the E
    is recorded in ``pool_overflow_E`` and flagged incomplete without
    enumeration;
  * enumerates every non-empty subset S of the pool and tests the
    coherent condition  prod(S) = E (mod L)  with L = lcm_{p in S}(p-1);
  * validates every hit *exactly* by checking pow(2, n, n) == k % n for
    n = prod(S), raising SystemExit if validation ever fails (that
    would indicate a bug or a Miller-Rabin false prime, never a pass).

The factorisation of every D is self-checked: the product of p^e over
the factorisation times the product of the unsplit cofactors must
reproduce D exactly, or the run aborts.

Output (JSON) records, per k: counts of complete/incomplete E, every
unsplit cofactor, every coherent record (E, S, n, size, complete_E),
the maximum subset size and the distinct/max validated n -- separately
for complete E only and overall.

Standard library only; fully deterministic (no RNG anywhere).

Usage:
    python research/phase15/computational/phase15_coherent_search.py
    python research/phase15/computational/phase15_coherent_search.py --emax 120
"""
from __future__ import annotations

import argparse
import json
import math
import sys
import time
from pathlib import Path

KS = [-3, 18, 36, 5]
E_MAX_DEFAULT = 500
TRIAL_LIMIT = 10_000_000          # trial-divide by all primes <= this
SMALL_BATCH_LIMIT = 100_000       # batch-gcd stage 1 (then an MR shortcut)
CHUNK_BITS = 4096                 # target bit length of a chunk product
BRENT_STEP_BUDGET = 200_000       # f-evaluations per composite cofactor
BRENT_BATCH = 128                 # Brent gcd batch size m
POOL_CAP = 16                     # max pool size enumerated (see docstring)
FIRST_PRIMES_25 = [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
    67, 71, 73, 79, 83, 89, 97,
]
MR_EXACT_BOUND = 318_665_857_834_031_151_167_461  # first-12-bases bound

DEFAULT_OUT = Path("research/phase15/computational/phase15_coherent_search.json")


# --------------------------------------------------------------------------
# Primes, Miller-Rabin, Pollard-Brent
# --------------------------------------------------------------------------

def sieve(n: int) -> list[int]:
    """All primes <= n (simple bytearray sieve)."""
    s = bytearray(b"\x01") * (n + 1)
    s[0] = 0
    if n >= 1:
        s[1] = 0
    for i in range(2, math.isqrt(n) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if s[i]]


def is_prime(n: int) -> bool:
    """Deterministic fixed-base strong Miller-Rabin test.

    Exact for n < MR_EXACT_BOUND (which exceeds 2^64).  For larger n the
    first 25 prime bases are used: the test is deterministic as a
    procedure, but is a strong probable-prime test rather than a proof
    at those sizes.
    """
    if n < 2:
        return False
    for p in FIRST_PRIMES_25:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    bases = FIRST_PRIMES_25[:12] if n < MR_EXACT_BOUND else FIRST_PRIMES_25
    for a in bases:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def pollard_brent(n: int, step_budget: int = BRENT_STEP_BUDGET) -> int | None:
    """Return a non-trivial factor of composite n, or None within budget.

    Brent's cycle-finding variant of Pollard's rho with batched gcds.
    The parameter schedule is fixed: attempt t uses y0 = t + 2 and
    c = t + 1, so the whole procedure is deterministic.  ``step_budget``
    counts f-evaluations across all attempts for this n.
    """
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    total = 0
    attempt = 0
    while total < step_budget and attempt < 1000:
        attempt += 1
        y = attempt + 1
        c = attempt
        if y >= n:
            continue
        g = 1
        q = 1
        r = 1
        x = y
        ys = y
        while g == 1 and total < step_budget:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
                total += 1
                if total >= step_budget:
                    break
            if total >= step_budget:
                break
            k = 0
            while k < r and g == 1 and total < step_budget:
                ys = y
                lim = BRENT_BATCH if r - k > BRENT_BATCH else r - k
                for _ in range(lim):
                    y = (y * y + c) % n
                    q = (q * abs(x - y)) % n
                    total += 1
                    if total >= step_budget:
                        break
                g = math.gcd(q, n)
                k += lim
            r *= 2
        if 1 < g < n:
            return g
        if g == n:
            # Batch gcd collapsed to n: back-track from ys one step at a time.
            g = 1
            while g == 1 and total < step_budget:
                ys = (ys * ys + c) % n
                total += 1
                g = math.gcd(abs(x - ys), n)
            if 1 < g < n:
                return g
        # else: this (y, c) failed (g == 1 with budget left should not
        # happen, g == n unbacktrackable, or budget exhausted) -> retry
        # with the next deterministic parameters, if budget remains.
    return None


# --------------------------------------------------------------------------
# Factorisation: batch trial division + recursion over Pollard-Brent
# --------------------------------------------------------------------------

def make_chunks(primes: list[int]) -> list[tuple[int, list[int]]]:
    """Group primes into chunks whose product has ~CHUNK_BITS bits."""
    chunks: list[tuple[int, list[int]]] = []
    prod = 1
    chunk: list[int] = []
    bits = 0
    for p in primes:
        prod *= p
        chunk.append(p)
        bits += p.bit_length()
        if bits >= CHUNK_BITS:
            chunks.append((prod, chunk))
            prod = 1
            chunk = []
            bits = 0
    if chunk:
        chunks.append((prod, chunk))
    return chunks


class Factorizer:
    def __init__(self) -> None:
        primes = sieve(TRIAL_LIMIT)
        self.small_chunks = make_chunks(
            [p for p in primes if p <= SMALL_BATCH_LIMIT]
        )
        self.large_chunks = make_chunks(
            [p for p in primes if SMALL_BATCH_LIMIT < p <= TRIAL_LIMIT]
        )
        self.trial_prime_count = len(primes)

    @staticmethod
    def _strip(rem: int, fac: dict[int, int],
               chunks: list[tuple[int, list[int]]]) -> int:
        """Divide rem by every prime in chunks that divides it."""
        for prod, chunk_primes in chunks:
            if rem == 1:
                break
            if math.gcd(rem, prod) > 1:
                for p in chunk_primes:
                    while rem % p == 0:
                        fac[p] = fac.get(p, 0) + 1
                        rem //= p
        return rem

    def _split(self, rem: int, fac: dict[int, int],
               unsplit: list[int]) -> None:
        if rem == 1:
            return
        if is_prime(rem):
            fac[rem] = fac.get(rem, 0) + 1
            return
        d = pollard_brent(rem)
        if d is None or d <= 1 or d >= rem or rem % d != 0:
            unsplit.append(rem)
            return
        self._split(d, fac, unsplit)
        self._split(rem // d, fac, unsplit)

    def factor(self, n: int) -> tuple[dict[int, int], list[int]]:
        """Return (prime->exponent for the split part, unsplit cofactors)."""
        fac: dict[int, int] = {}
        unsplit: list[int] = []
        rem = self._strip(n, fac, self.small_chunks)
        if rem > 1 and not is_prime(rem):
            # Only pay for the large-prime batch gcds when the small-stage
            # remainder is not already prime.
            rem = self._strip(rem, fac, self.large_chunks)
        if rem > 1:
            self._split(rem, fac, unsplit)
        # Self-check: split part times unsplit cofactors must equal n.
        rebuilt = 1
        for p, e in fac.items():
            rebuilt *= p ** e
        for u in unsplit:
            rebuilt *= u
        if rebuilt != n:
            raise SystemExit(f"factorisation self-check failed for {n}")
        return fac, unsplit


# --------------------------------------------------------------------------
# Coherent subset enumeration
# --------------------------------------------------------------------------

def lcm(a: int, b: int) -> int:
    return a // math.gcd(a, b) * b


def coherent_records(pool: list[int], E: int, k: int,
                     complete_E: bool) -> list[dict]:
    """All non-empty S subseteq pool with prod(S) = E (mod lcm(p-1)).

    Depth-first enumeration maintaining the running product and the
    running lcm of (p-1).  Every hit is validated exactly.
    """
    hits: list[dict] = []

    def rec(idx: int, prod: int, L: int, chosen: list[int]) -> None:
        if idx == len(pool):
            if chosen and prod % L == E % L:
                n = prod
                if pow(2, n, n) != k % n:
                    raise SystemExit(
                        f"validation failure k={k} E={E} S={chosen}")
                hits.append({
                    "E": E,
                    "S": list(chosen),
                    "n": n,
                    "size": len(chosen),
                    "complete_E": complete_E,
                })
            return
        # Exclude pool[idx].
        rec(idx + 1, prod, L, chosen)
        # Include pool[idx].
        p = pool[idx]
        chosen.append(p)
        rec(idx + 1, prod * p, lcm(L, p - 1), chosen)
        chosen.pop()

    rec(0, 1, 1, [])
    return hits


# --------------------------------------------------------------------------
# Main driver
# --------------------------------------------------------------------------

def summarise(records: list[dict]) -> dict:
    distinct = sorted({r["n"] for r in records})
    if records:
        max_n_rec = max(records, key=lambda r: (r["n"], r["size"]))
        max_size_rec = max(records, key=lambda r: (r["size"], r["n"]))
    else:
        max_n_rec = None
        max_size_rec = None
    return {
        "record_count": len(records),
        "distinct_validated_n_count": len(distinct),
        "distinct_validated_n": distinct,
        "max_coherent_size": max_size_rec["size"] if max_size_rec else 0,
        "max_size_record": max_size_rec,
        "max_n": max_n_rec["n"] if max_n_rec else 0,
        "max_n_bits": max_n_rec["n"].bit_length() if max_n_rec else 0,
        "max_n_record": max_n_rec,
        "any_size_ge_4": any(r["size"] >= 4 for r in records),
    }


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--emax", type=int, default=E_MAX_DEFAULT,
                    help="upper bound for E (default 500)")
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT,
                    help="output JSON path")
    args = ap.parse_args()
    e_max = args.emax

    t0 = time.time()
    factorizer = Factorizer()
    print(f"trial division primes <= {TRIAL_LIMIT}: "
          f"{factorizer.trial_prime_count} primes "
          f"({len(factorizer.small_chunks) + len(factorizer.large_chunks)} "
          f"chunk products), setup {time.time() - t0:.1f}s", flush=True)

    per_k = []
    for k in KS:
        records_all: list[dict] = []
        records_complete: list[dict] = []
        unsplit_records: list[dict] = []
        pool_overflow_E: list[int] = []
        complete_E_count = 0
        largest_pool = 0
        tk = time.time()
        for E in range(1, e_max + 1):
            D = abs(2 ** E - k)
            if D == 0:
                continue
            fac, unsplit = factorizer.factor(D)
            complete_E = not unsplit
            for u in unsplit:
                unsplit_records.append({
                    "E": E,
                    "cofactor": str(u),
                    "cofactor_bits": u.bit_length(),
                })
            pool = sorted(p for p in fac if p > 2)
            # Every pool entry must pass the (re-run) primality test; the
            # factoriser only ever inserts MR-passed numbers, this cheap
            # re-check guards the recording path.
            for p in pool:
                if not is_prime(p):
                    raise SystemExit(f"composite in pool k={k} E={E} p={p}")
            largest_pool = max(largest_pool, len(pool))
            if len(pool) > POOL_CAP:
                pool_overflow_E.append(E)
                complete_E = False
                continue
            if complete_E:
                complete_E_count += 1
            hits = coherent_records(pool, E, k, complete_E)
            records_all.extend(hits)
            if complete_E:
                records_complete.extend(hits)
            if E % 100 == 0:
                print(f"  k={k} E={E} elapsed {time.time() - tk:.1f}s "
                      f"unsplit={len(unsplit_records)}", flush=True)
        row = {
            "k": k,
            "E_max": e_max,
            "complete_E_count": complete_E_count,
            "incomplete_E_count": e_max - complete_E_count,
            "unsplit_cofactors": len(unsplit_records),
            "unsplit_records": unsplit_records,
            "pool_overflow_E": pool_overflow_E,
            "largest_pool_size": largest_pool,
            "complete_E_only": summarise(records_complete),
            "overall_including_incomplete_E": summarise(records_all),
            "records_complete_E": records_complete,
            "records_all": records_all,
            "elapsed_seconds": round(time.time() - tk, 2),
        }
        per_k.append(row)
        s = row["complete_E_only"]
        o = row["overall_including_incomplete_E"]
        print(f"k={k}: complete-E max_size={s['max_coherent_size']} "
              f"distinct_n={s['distinct_validated_n_count']} "
              f"max_n={s['max_n']} | overall max_size={o['max_coherent_size']} "
              f"distinct_n={o['distinct_validated_n_count']} "
              f"max_n={o['max_n']} | unsplit={len(unsplit_records)} "
              f"| {row['elapsed_seconds']}s", flush=True)

    payload = {
        "probe": "phase15_coherent_search",
        "description": (
            "Exact coherent-pool search extending Phase 14 (E <= 120) to "
            "E <= 500: for each E, pool = distinct odd prime divisors of "
            "|2^E-k|; S coherent iff prod(S) = E (mod lcm_{p in S}(p-1)); "
            "every hit validated exactly by pow(2,n,n)==k%n."),
        "E_max": e_max,
        "E_max_target": E_MAX_DEFAULT,
        "ks": KS,
        "pool_cap": POOL_CAP,
        "pool_cap_note": (
            "If a pool has more than POOL_CAP distinct odd prime "
            "divisors, that E is recorded in pool_overflow_E, flagged "
            "incomplete, and not enumerated."),
        "trial_division_limit": TRIAL_LIMIT,
        "trial_prime_count": factorizer.trial_prime_count,
        "brent_step_budget_per_cofactor": BRENT_STEP_BUDGET,
        "miller_rabin": (
            "deterministic fixed-base strong Miller-Rabin; first 12 "
            "prime bases exact for n < 318665857834031151167461, first "
            "25 prime bases above that (deterministic procedure; strong "
            "probable-prime test at larger sizes, hit validation exact)"),
        "per_k": per_k,
        "any_size_ge_4_overall": any(
            r["overall_including_incomplete_E"]["any_size_ge_4"]
            for r in per_k),
        "any_size_ge_4_complete_E": any(
            r["complete_E_only"]["any_size_ge_4"] for r in per_k),
        "total_unsplit_cofactors": sum(
            r["unsplit_cofactors"] for r in per_k),
        "total_elapsed_seconds": round(time.time() - t0, 2),
        "scope": ("finite search only; proves nothing about infinitude "
                  "or about E above the bound; records from incomplete E "
                  "are validated members of A(k) but their E is flagged "
                  "incomplete"),
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"JSON written to {args.out} "
          f"(total {payload['total_elapsed_seconds']}s)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
