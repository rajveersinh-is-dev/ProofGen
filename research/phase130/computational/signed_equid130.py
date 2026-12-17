#!/usr/bin/env python3
"""Phase 130: verdict-quality numerics for SignedEquidHypFour at k=6,10,(18).

QUESTION (evidence only, NEVER proof)
  SignedEquidHypFour k (Phase22SignedEquid.lean:36-37):
      exists X0, forall X >= X0, (1/2) * mainFour k X <= nuSumFour k X
  Definitions mirrored EXACTLY from Phase125 (which mirrored
  Phase15HDBridge.lean:39-95, Phase9PrimePairConstruction.lean:40-41):
      admFourBool k p : p prime, 2<p, p not | k, ord_p(k) = ord_p(4)
      ordFour p       : d_p = ord_p(4)
      discLogFour k p : a_p in [0,d_p), 4^a_p = k (mod p)  (gcd(a_p,d_p)=1)
      omegaFour       : #{prime q | 4^p-k : q>p and q not| d_p}   (= omega_p)
      nuFour          : #{q in that set : q = a_p (mod d_p)}        (= nu_p)
      mainTermFour    : omega_p / phi(d_p)                          (= main_p)
  Admissible/order/BSGS/totient code is IDENTICAL to
  research/phase125/computational/signed_equid_evidence.py (copied), itself
  from research/phase22/computational/phase22_nusum.py.

METHOD / BOUNDS (explicit)
  * Adm primes enumerated to XMAX_P (default 5000) for k=6,10,18.
  * Cross-check vs Phase125 JSON (../phase125/.../signed_equid_evidence.json,
    located relative to this file if present): adm sets <=800, and for every
    p<=800 Phase125 INCLUDED prime (both k): d,a,phi, distinct factored set,
    big-prime set, hit-prime set, omega, nu, main_p must reproduce EXACTLY.
    Mismatch => recorded failure, exit 1. Phase125 included factorizations
    are adopted as starting data (then independently re-verified here);
    Phase125 excluded residuals are adopted as starting cofactors (quick
    factors with multiplicity + residual, product-checked against 4^p-k)
    and subjected to FURTHER trial division to TRIAL_LIMIT (default 10^6).
  * Quick pass per (k,p) (parallel pool workers): trial division to
    TRIAL_LIMIT; Miller-Rabin residual (first-12-prime bases <2^64,
    first-20-prime strong probable prime above; gmpy2 mpz powmod if
    importable, else CPython pow); Pollard p-1 with prime-power
    exponentiation pow(a,pe,m) for pe <= PM1_B (default 200000); short
    Pollard-Brent slice (default 0.3s). Residual prime => complete.
  * Hard composite cofactors: sympy Lenstra ECM stages 1+2
    (sympy.ntheory.ecm._ecm_one_factor, Montgomery curves, Suyama
    parametrization) in SPAWNED pool subprocesses, one factor per chunk
    (partial progress is never lost), escalating levels
      L1 (B1=11000,  B2=110000)
      L2 (B1=50000,  B2=1000000)
      L3 (B1=250000, B2=5000000)
      L4 (B1=1000000,B2=10000000)
    with per-chunk curve counts adapted to cofactor bit-length (see
    curves_for). Deterministic seeds derived from (k,p,attempt). Breadth-
    first by p ascending: every pending cofactor gets its current level
    before any gets the next (smallest p first; a 100%-factored prefix is
    prioritised over sparse large p).
  * TOTAL wall budget default TOTAL_BUDGET=1200s (~20 min < 25 min cap).
    Phase deadlines (fractions of budget): quick ~15%; ECM-A k=6,10 p<=1000
    to 55%; ECM-B k=6,10 p<=3000 to 80%; ECM-C k=18 p<=3000 plus k=6,10
    p<=5000 to 93%; remainder reserved for parent verification + writing.
  * EXCLUSION RULE: if 4^p-k is not COMPLETELY factored, p is excluded from
    BOTH nuSum and main (restricted sums), counted and listed. No guessing.
  * Every INCLUDED factorization is parent-verified BEFORE inclusion:
    product of factors with multiplicity == 4^p-k exactly; each factor
    divides 4^p-k and is prime-certified (sieve/trial for small factors;
    for large factors: strong Miller-Rabin to first 20 prime bases AND
    sympy.isprime (Baillie-PSW) when sympy is available). Verification
    failure => record excluded, failure logged, exit 1.
  * Checkpoints X = 50,100,200,500,800,1000,1500,2000,2500,3000,4000,5000
    (clipped to xmax). Complete prefix = adm primes from the smallest
    upward with 100% factored; its (nuSum, main, ratio) reported exactly
    (Fractions) per k.
  * GATE G130 (operationalised BEFORE the run, in code, see gate_verdict):
      SUPPORTIVE: complete-prefix main >= 5 AND complete-prefix ratio >= 1/2
        AND restricted ratio >= 1/2 at every checkpoint X>=1000 (main>0).
      HOSTILE: >=2 checkpoints with completeness >=90% and restricted
        main >= 10, all such ratios <= 0.1 and non-increasing, last <= 0.1.
      INCONCLUSIVE: otherwise (reasons + exact completeness/main stated).
  * Self-tests at startup: seeded semiprime factoring via the quick core
    and via one ECM chunk; Jacobian test NOT rerun (no Jacobian code here).
    Exit 2 on self-test failure, 1 on any verification/cross-check failure.

OUTPUTS: signed_equid130.json, .txt in this directory. Large factor digits
are stored once (factored list with multiplicity); big-prime sets are
recomputable from (factored, p, d). Excluded residuals are stored as
bit-length + sha256(decimal) (full digits reproducible by rerunning;
Megabyte cap respected).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import multiprocessing
import random
import time
from fractions import Fraction
from pathlib import Path

try:  # optional acceleration for powmod only; CPython pow is the fallback
    import gmpy2 as _gmpy2
    GMPY2_VERSION = _gmpy2.version()
    _mpz = _gmpy2.mpz
except Exception:  # pragma: no cover
    _gmpy2 = None
    GMPY2_VERSION = None
    _mpz = int

KS_DEFAULT = [6, 10, 18]
XMAX_P_DEFAULT = 5000
TRIAL_LIMIT_DEFAULT = 1_000_000
PM1_B_DEFAULT = 200_000
TOTAL_BUDGET_DEFAULT = 1200.0
QUICK_BRENT_SLICE_DEFAULT = 0.3
CHECKPOINTS_ALL = [50, 100, 200, 500, 800, 1000, 1500, 2000, 2500, 3000,
                   4000, 5000]
ECM_LEVELS = [(11000, 110000), (50000, 1000000), (250000, 5000000),
              (1000000, 10000000)]  # (B1,B2) stages 1+2, sympy _ecm_one_factor


def curves_for(bits: int, level: int) -> int:
    if bits <= 800:
        base = [40, 25, 12, 4]
    elif bits <= 2000:
        base = [25, 15, 8, 3]
    elif bits <= 3500:
        base = [12, 8, 5, 2]
    else:
        base = [6, 4, 3, 1]
    return base[level]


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
    a %= p
    d = p - 1
    for q, e in fac_pminus1.items():
        for _ in range(e):
            if pow(a, d // q, p) == 1:
                d //= q
    return d


def bsgs(base: int, target: int, mod: int, d: int) -> int | None:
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
    """IDENTICAL to Phase125 compute_admissible (definitions unchanged)."""
    adm_by_k: dict[int, list[dict]] = {k: [] for k in ks}
    failures = 0
    notes: list[str] = []
    primes_le = [p for p in primes_all if p <= xmax]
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
            if order_mod_prime(k % p, p, fac_pm1[p]) != d4:
                continue
            a = bsgs(4, k % p, p, d4)
            if a is None or pow(4, a, p) != k % p or math.gcd(a, d4) != 1:
                failures += 1
                notes.append(f"a_p verification failed k={k} p={p} a={a} d={d4}")
                continue
            adm_by_k[k].append({"p": p, "d": d4, "a": a,
                                "phi": totient(d4, primes_all)})
    return adm_by_k, failures, notes


# ---------------------------------------------------------------- primality
_SMALL_PRIMES = sieve_primes(100)
_MR_BASES_64 = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
_MR_BASES_BIG = sieve_primes(71)  # first 20 primes


def _powmod(a: int, e: int, n: int) -> int:
    if _gmpy2 is not None:
        return int(pow(_mpz(a), int(e), _mpz(n)))
    return pow(a, e, n)


def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in _SMALL_PRIMES:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    bases = _MR_BASES_64 if n < (1 << 64) else _MR_BASES_BIG
    for a in bases:
        a %= n
        if a == 0:
            continue
        x = _powmod(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


_SYMPY_ISPRIME = None
_SYMPY_TRIED = False


def prime_certified_mr(n: int, small_prime_set: set[int]) -> bool:
    """Parent certification: sieve membership for small n; otherwise
    strong MR (first 20 prime bases) AND sympy.isprime (Baillie-PSW)
    when sympy importable. n==1 is not prime."""
    global _SYMPY_ISPRIME, _SYMPY_TRIED
    if n < 2:
        return False
    if n in small_prime_set:
        return True
    if not is_probable_prime(n):
        return False
    if not _SYMPY_TRIED:
        _SYMPY_TRIED = True
        try:
            from sympy.ntheory.generate import isprime as _ip
            _SYMPY_ISPRIME = _ip
        except Exception:
            _SYMPY_ISPRIME = None
    if _SYMPY_ISPRIME is not None:
        try:
            return bool(_SYMPY_ISPRIME(int(n)))
        except Exception:
            return False
    return True


# ------------------------------------------------------------- Pollard-rho
def pollard_brent(n: int, deadline: float, rng: random.Random) -> int | None:
    if n % 2 == 0:
        return 2
    while time.time() < deadline:
        y = rng.randrange(1, n)
        c = rng.randrange(1, n)
        m = 128
        g, r, q, x, ys = 1, 1, 1, 0, y
        while g == 1 and time.time() < deadline:
            x = y
            for i in range(r):
                y = (y * y + c) % n
                if i % 4096 == 4095 and time.time() > deadline:
                    break
            if time.time() > deadline:
                break
            k = 0
            while k < r and g == 1:
                ys = y
                for _ in range(min(m, r - k)):
                    y = (y * y + c) % n
                    q = q * abs(x - y) % n
                g = math.gcd(q, n)
                k += m
                if time.time() > deadline:
                    break
            r *= 2
            if r > (1 << 26):
                break
        if g == n:
            g = 1
            steps = 0
            while g == 1 and time.time() < deadline and steps <= (1 << 26):
                ys = (ys * ys + c) % n
                g = math.gcd(abs(x - ys), n)
                steps += 1
        if 1 < g < n:
            return g
    return None


def prime_powers_upto(B: int, primes: list[int]) -> list[int]:
    out = []
    for q in primes:
        if q > B:
            break
        pe = q
        while pe * q <= B:
            pe *= q
        out.append(pe)
    return out


def pollard_pm1_v2(n: int, prime_powers: list[int], deadline: float) -> int | None:
    """p-1 method: a <- a^pe (built-in powmod, C speed) over prime powers
    pe<=B, gcd(a-1,n) checked each step; up to 2 bases."""
    if n % 2 == 0:
        return 2
    for base in (2, 3):
        a = base % n
        dead = False
        for pe in prime_powers:
            a = _powmod(a, pe, n)
            g = math.gcd(a - 1, n)
            if 1 < g < n:
                return g
            if g == n:
                dead = True
                break
            if time.time() > deadline:
                return None
        if not dead:
            g = math.gcd(a - 1, n)
            if 1 < g < n:
                return g
    return None


def _prod(xs) -> int:
    out = 1
    for x in xs:
        out *= x
    return out


# ------------------------------------------------------- quick core (worker)
_W_TRIAL: list[int] = []
_W_PMPOWERS: list[int] = []
_W_BRENT_SLICE = QUICK_BRENT_SLICE_DEFAULT


def _init_worker(trial_primes: list[int], pm1_prime_powers: list[int],
                 brent_slice: float) -> None:
    global _W_TRIAL, _W_PMPOWERS, _W_BRENT_SLICE
    _W_TRIAL = trial_primes
    _W_PMPOWERS = pm1_prime_powers
    _W_BRENT_SLICE = brent_slice


def quick_core(N: int, init_factors: list[int], init_residual: int,
               trial_start_idx: int, rng: random.Random,
               trial_primes: list[int], pm1_prime_powers: list[int],
               brent_slice: float):
    """Returns (status, factors_with_multiplicity, residual):
    'complete' -> factors full prime factorization of N (init product-checked
                  by parent), residual 1.
    'hard'     -> factors found so far (with multiplicity), residual>1 composite.
    """
    factors: list[int] = list(init_factors)
    n = init_residual
    for qi in range(trial_start_idx, len(trial_primes)):
        if n == 1:
            break
        q = trial_primes[qi]
        if q * q > n:
            break
        while n % q == 0:
            factors.append(q)
            n //= q
    if n == 1:
        return "complete", sorted(factors), 1
    if is_probable_prime(n):
        factors.append(n)
        return "complete", sorted(factors), 1
    stack = [n]
    slice_s = brent_slice if n.bit_length() <= 2500 else brent_slice * 0.4
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if is_probable_prime(m):
            factors.append(m)
            continue
        deadline = time.time() + max(2.0, slice_s * 4.0)
        g = pollard_pm1_v2(m, pm1_prime_powers, deadline)
        if g is None:
            g = pollard_brent(m, time.time() + slice_s, rng)
        if g is None or not (1 < g < m) or m % g != 0:
            return "hard", factors, m * _prod(stack)
        stack.append(g)
        stack.append(m // g)
    return "complete", sorted(factors), 1


def _quick_task(task):
    (k, p, init_factors, init_residual, trial_start_idx) = task
    N = 4 ** p - k
    rng = random.Random(1300003 * k + 1000003 + p)
    status, factors, residual = quick_core(
        N, init_factors, init_residual, trial_start_idx, rng,
        _W_TRIAL, _W_PMPOWERS, _W_BRENT_SLICE)
    return (k, p, status, factors, residual)


# --------------------------------------------------------- ECM chunk (worker)
_W_ECM_ONE = None


def ecm_chunk_core(m: int, B1: int, B2: int, max_curve: int, seed: int):
    """One sympy ECM chunk: returns (status, factor|None, err).
    status 'ok' -> factor is a proper divisor of m (may be composite).
    'none'      -> no factor at these bounds/curves.
    'error'     -> exception string (never propagates into pool)."""
    global _W_ECM_ONE
    try:
        if _W_ECM_ONE is None:
            from sympy.ntheory.ecm import _ecm_one_factor as _f
            _W_ECM_ONE = _f
        g = _W_ECM_ONE(int(m), B1=int(B1), B2=int(B2),
                       max_curve=int(max_curve), seed=int(seed))
        if g is None:
            return ("none", None, None)
        g = int(g)
        if 1 < g < int(m) and int(m) % g == 0:
            return ("ok", g, None)
        return ("none", None, f"bad factor returned: {g!r}")
    except Exception as e:  # sympy missing, arithmetic surprises, etc.
        return ("error", None, repr(e))


def _ecm_task(task):
    (idx, k, p, m, level, max_curve, seed) = task
    B1, B2 = ECM_LEVELS[level]
    t0 = time.time()
    status, g, err = ecm_chunk_core(m, B1, B2, max_curve, seed)
    return (idx, k, p, m, level, status, g, round(time.time() - t0, 3), err)


# ---------------------------------------------------------------- self-test
def self_test(primes_all: list[int], trial_primes: list[int]) -> list[str]:
    notes: list[str] = []
    # seeded semiprimes with known prime factors
    def next_prime_after(x):
        x += 1
        if x % 2 == 0:
            x += 1
        while not is_probable_prime(x):
            x += 2
        return x

    p1 = next_prime_after(10 ** 12 + 12345)
    p2 = next_prime_after(10 ** 11 + 6789)
    p3 = next_prime_after(10 ** 9 + 3)
    pm1pp = prime_powers_upto(50000, primes_all)
    for facs in ([p1, p2], [p1, p2, p3]):
        N = _prod(facs)
        status, got, residual = quick_core(
            N, [], N, 0, random.Random(99), trial_primes, pm1pp, 1.0)
        if status != "complete":
            st, g, err = ecm_chunk_core(residual, 11000, 110000, 25, 4242)
            if st != "ok":
                raise RuntimeError(f"self-test ECM chunk failed: {st} {err}")
            # split residual recursively with quick_core on the cofactor pair
            got_all = sorted(got + [g, residual // g]) if is_probable_prime(g) \
                and is_probable_prime(residual // g) else None
            if got_all is None:
                raise RuntimeError("self-test ECM split not prime pair (unexpected size)")
            got = got_all
        if sorted(got) != sorted(facs):
            raise RuntimeError(f"self-test quick_core FAILED for {facs}: got {got}")
    notes.append("quick_core_seeded_semprime_selftest: PASS (2 seeded composites)")
    # ECM chunk alone on a product whose smaller factor is ~10^12
    N = p1 * p3
    st, g, err = ecm_chunk_core(N, 11000, 110000, 40, 777)
    if st != "ok":
        raise RuntimeError(f"self-test ECM chunk failed on semiprime: {st} {err}")
    if N % g != 0 or not (1 < g < N):
        raise RuntimeError("self-test ECM chunk returned non-divisor")
    notes.append("ecm_chunk_seeded_semprime_selftest: PASS (proper divisor found)")
    return notes


# ------------------------------------------------------------------- helpers
def find_phase125_json(script_dir: Path) -> Path | None:
    cands = [
        script_dir.parent.parent / "phase125" / "computational"
        / "signed_equid_evidence.json",
        Path("research/phase125/computational/signed_equid_evidence.json"),
    ]
    for c in cands:
        if c.exists():
            return c
    return None


def derive_omega_nu(factors_mult: list[int], p: int, d: int, a: int):
    distinct = sorted(set(factors_mult))
    big = [q for q in distinct if q > p and d % q != 0]
    hits = [q for q in big if q % d == a]
    return big, hits


def gate_verdict(checkpoints: list[dict], prefix: dict) -> dict:
    """G130 gate, exactly as operationalised in the module docstring."""
    reasons: list[str] = []
    large = [c for c in checkpoints if c["X"] >= 1000 and c["main_R"] > 0]
    supportive = bool(prefix["main"] >= 5 and prefix["ratio"] is not None
                      and prefix["ratio"] >= 0.5
                      and large
                      and all(c["ratio"] is not None and c["ratio"] >= 0.5
                              for c in large))
    if prefix["main"] < 5:
        reasons.append(f"complete-prefix main={float(prefix['main']):.4f} < 5 "
                       f"(toy-range threshold not passed)")
    if prefix["ratio"] is None or prefix["ratio"] < 0.5:
        reasons.append(f"complete-prefix ratio="
                       f"{prefix['ratio'] if prefix['ratio'] is None else round(float(prefix['ratio']),4)} < 1/2")
    bad_large = [c["X"] for c in large if not (c["ratio"] is not None and c["ratio"] >= 0.5)]
    if bad_large:
        reasons.append(f"restricted ratio <1/2 at large checkpoints X={bad_large}")
    hostile_cps = [c for c in checkpoints
                   if c["completeness"] >= 0.90 and c["main_R"] >= 10.0]
    hostile = bool(len(hostile_cps) >= 2
                   and all(c["ratio"] is not None and c["ratio"] <= 0.1
                           for c in hostile_cps)
                   and all(hostile_cps[i]["ratio"] >= hostile_cps[i+1]["ratio"]
                           for i in range(len(hostile_cps)-1)))
    if not hostile:
        reasons.append("HOSTILE needs >=2 checkpoints with completeness>=90%, "
                       "main>=10, ratios<=0.1 non-increasing; "
                       f"found {len(hostile_cps)} such checkpoints"
                       + (f" (main values {[round(c['main_R'],3) for c in hostile_cps]}, "
                          f"ratios {[round(c['ratio'],4) if c['ratio'] is not None else None for c in hostile_cps]})"
                          if hostile_cps else ""))
    verdict = "SUPPORTIVE" if supportive else ("HOSTILE" if hostile else "INCONCLUSIVE")
    return {"verdict": verdict, "supportive_conditions_met": supportive,
            "hostile_conditions_met": hostile, "reasons_if_not": reasons,
            "hostile_checkpoint_Xs": [c["X"] for c in hostile_cps],
            "large_checkpoint_Xs": [c["X"] for c in large]}


# --------------------------------------------------------------------- main
def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--ks", type=int, nargs="+", default=KS_DEFAULT)
    ap.add_argument("--xmax-p", type=int, default=XMAX_P_DEFAULT)
    ap.add_argument("--trial-limit", type=int, default=TRIAL_LIMIT_DEFAULT)
    ap.add_argument("--pm1-b", type=int, default=PM1_B_DEFAULT)
    ap.add_argument("--total-budget", type=float, default=TOTAL_BUDGET_DEFAULT)
    ap.add_argument("--quick-brent-slice", type=float,
                    default=QUICK_BRENT_SLICE_DEFAULT)
    ap.add_argument("--workers", type=int, default=0,
                    help="0 = max(1, cpu_count-1)")
    ap.add_argument("--out-dir", type=Path,
                    default=Path(__file__).resolve().parent)
    ap.add_argument("--no-phase125-reuse", action="store_true")
    args = ap.parse_args()

    t_start = time.time()
    budget = args.total_budget
    workers = args.workers if args.workers > 0 else max(1, (multiprocessing.cpu_count() or 2) - 1)
    print(f"Phase130 signed-equid: ks={args.ks} xmax_p={args.xmax_p} "
          f"trial_limit={args.trial_limit} pm1_B={args.pm1_b} "
          f"total_budget={budget}s workers={workers} "
          f"gmpy2={'yes '+GMPY2_VERSION if _gmpy2 else 'no'}", flush=True)

    primes_all = sieve_primes(max(args.xmax_p, args.trial_limit, args.pm1_b, 250000))
    trial_primes = [q for q in primes_all if q <= args.trial_limit]
    pm1_prime_powers = prime_powers_upto(args.pm1_b, primes_all)
    small_prime_set = set(sieve_primes(100000))
    try:
        st_notes = self_test(primes_all, trial_primes)
    except RuntimeError as e:
        print(f"SELF-TEST FAILURE: {e}", flush=True)
        return 2
    for note in st_notes:
        print(f"self-test: {note}", flush=True)

    adm_by_k, adm_failures, adm_notes = compute_admissible(
        args.xmax_p, primes_all, args.ks)
    failures: list[str] = list(adm_notes)
    for k in args.ks:
        print(f"k={k}: admissible p<={args.xmax_p}: {len(adm_by_k[k])} "
              f"({time.time()-t_start:.1f}s)", flush=True)

    # ---------- Phase125 load / cross-check data / adoption ----------
    p125_path = None if args.no_phase125_reuse else find_phase125_json(
        Path(__file__).resolve().parent)
    p125 = None
    p125_included: dict[tuple[int, int], dict] = {}
    p125_excluded: dict[tuple[int, int], dict] = {}
    p125_adm: dict[int, list[int]] = {}
    crosscheck = {"phase125_json": str(p125_path) if p125_path else None,
                  "checked_included": 0, "mismatches": [],
                  "adm_sets_le800_match": None}
    if p125_path is not None:
        p125 = json.loads(p125_path.read_text(encoding="utf-8"))
        for kk, per in p125["per_k"].items():
            k125 = int(kk)
            p125_adm[k125] = [r["p"] for r in per["adm_rec_by_p"]
                              if r["p"] <= 800]
            for r in per["adm_rec_by_p"]:
                if r["status"] == "included":
                    p125_included[(k125, r["p"])] = r
                else:
                    p125_excluded[(k125, r["p"])] = r
        # adm set comparison (k in both, p<=800)
        adm_match = True
        cap = min(800, args.xmax_p)
        for kk, plist in p125_adm.items():
            if kk in adm_by_k:
                mine = [r["p"] for r in adm_by_k[kk] if r["p"] <= cap]
                theirs = [p for p in plist if p <= cap]
                if mine != theirs:
                    adm_match = False
                    crosscheck["mismatches"].append(
                        f"adm set <={cap} mismatch k={kk}: mine={mine} p125={theirs}")
        crosscheck["adm_sets_le800_match"] = adm_match

    # ---------- records ----------
    # record fields (internal): k,p,d,a,phi,N_bits,status,
    #   factors (mult, if complete), known_factors (mult found so far),
    #   open: list of node dicts {m:int, level:int, attempts:int, exhausted:bool}
    #   method, seconds, ecm_stats
    trial_idx_after_100k = sum(1 for q in trial_primes if q <= 100000)
    records: dict[tuple[int, int], dict] = {}
    quick_tasks = []
    for k in args.ks:
        for rec in adm_by_k[k]:
            p, d, a, phi = rec["p"], rec["d"], rec["a"], rec["phi"]
            N = 4 ** p - k
            base = {"k": k, "p": p, "d": d, "a": a, "phi_d": phi,
                    "N_bits": N.bit_length(), "method": None,
                    "seconds": 0.0, "ecm_attempts": 0, "ecm_seconds": 0.0,
                    "known_factors": [], "open": [], "factors": None}
            key = (k, p)
            adopted_included = None
            if key in p125_included:
                r125 = p125_included[key]
                facs = sorted(int(x) for x in r125["factored"])
                # factored in Phase125 JSON is DISTINCT set; rebuild mult by
                # dividing N out in parent (verified again at the end).
                rem = N
                mult: list[int] = []
                ok = True
                for f in facs:
                    if f <= 1 or rem % f != 0:
                        ok = False
                        break
                    while rem % f == 0:
                        mult.append(f)
                        rem //= f
                if ok and rem == 1 and d == r125["d"] and a == r125["a"] \
                        and phi == r125["phi_d"]:
                    adopted_included = mult
                else:
                    crosscheck["mismatches"].append(
                        f"Phase125 adoption product-check failed k={k} p={p}")
            if adopted_included is not None:
                base["status"] = "included"
                base["factors"] = adopted_included
                base["known_factors"] = list(adopted_included)
                base["method"] = "phase125_adopted_reverified130"
            elif key in p125_excluded and not args.no_phase125_reuse:
                r125 = p125_excluded[key]
                qfacs = [int(x) for x in r125.get("quick_factors", [])]
                residual = int(r125["residual"])
                if _prod(qfacs) * residual == N and residual > 1 \
                        and d == r125["d"] and a == r125["a"]:
                    base["status"] = "quick_pending"
                    base["known_factors"] = qfacs
                    base["_init_residual"] = residual
                    base["_trial_start_idx"] = trial_idx_after_100k
                    quick_tasks.append((k, p, qfacs, residual,
                                        trial_idx_after_100k))
                else:
                    failures.append(f"Phase125 excluded adoption check failed k={k} p={p}")
                    base["status"] = "quick_pending"
                    base["_init_residual"] = N
                    base["_trial_start_idx"] = 0
                    quick_tasks.append((k, p, [], N, 0))
            else:
                base["status"] = "quick_pending"
                base["_init_residual"] = N
                base["_trial_start_idx"] = 0
                quick_tasks.append((k, p, [], N, 0))
            records[key] = base

    ctx = multiprocessing.get_context("spawn")
    phase_times: dict[str, float] = {}

    def run_pool_quick():
        t0 = time.time()
        with ctx.Pool(processes=workers, initializer=_init_worker,
                      initargs=(trial_primes, pm1_prime_powers,
                                args.quick_brent_slice)) as pool:
            for (k, p, status, factors, residual) in pool.imap_unordered(
                    _quick_task, quick_tasks, chunksize=1):
                rec = records[(k, p)]
                if status == "complete":
                    rec["status"] = "included"
                    rec["factors"] = sorted(factors)
                    rec["known_factors"] = sorted(factors)
                    rec["method"] = "quick130"
                    rec["open"] = []
                else:
                    rec["status"] = "hard"
                    rec["known_factors"] = sorted(factors)
                    rec["open"] = [{"m": int(residual), "level": 0,
                                    "attempts": 0, "exhausted": False}]
                rec["seconds"] = round(time.time() - t0, 3)
        phase_times["quick130"] = round(time.time() - t0, 3)
        print(f"quick130 done ({phase_times['quick130']}s): "
              f"included={sum(1 for r in records.values() if r['status']=='included')} "
              f"hard={sum(1 for r in records.values() if r['status']=='hard')}", flush=True)

    if quick_tasks:
        run_pool_quick()
    else:
        phase_times["quick130"] = 0.0

    # ---------- ECM scheduler (spawned pool, chunked batches) ----------
    def ecm_phase(label: str, filt, deadline_abs: float):
        t0 = time.time()
        with ctx.Pool(processes=workers, initializer=_init_worker,
                      initargs=(trial_primes, pm1_prime_powers,
                                args.quick_brent_slice)) as pool:
            while True:
                # snapshot of pending nodes in priority order (p, k, level, bits)
                nodes = []
                for rec in records.values():
                    if rec["status"] != "hard":
                        continue
                    if not filt(rec):
                        continue
                    for node in rec["open"]:
                        if node["exhausted"] or node["level"] >= len(ECM_LEVELS):
                            continue
                        nodes.append((rec["p"], rec["k"], node["level"],
                                      node["m"].bit_length(), rec, node))
                if not nodes:
                    break
                if time.time() >= deadline_abs:
                    print(f"ecm_phase {label}: deadline reached with "
                          f"{len(nodes)} node(s) pending in scope", flush=True)
                    break
                nodes.sort(key=lambda t: (t[0], t[1], t[2], t[3]))
                print(f"ecm_phase {label}: pass over {len(nodes)} open "
                      f"cofactor(s); levels="
                      f"{ {lv: sum(1 for t in nodes if t[2]==lv) for lv in sorted({t[2] for t in nodes})} } "
                      f"({time.time()-t_start:.1f}s)", flush=True)
                batch_size = max(1, workers)
                stop = False
                for bstart in range(0, len(nodes), batch_size):
                    if time.time() >= deadline_abs:
                        print(f"ecm_phase {label}: deadline mid-pass; "
                              f"{len(nodes)-bstart} node(s) deferred", flush=True)
                        stop = True
                        break
                    batch = nodes[bstart:bstart + batch_size]
                    tasks = []
                    for idx, (p_, k_, level_, bits_, rec_, node_) in enumerate(batch):
                        mc = curves_for(bits_, level_)
                        seed = (1300003 * k_ + 1009 * p_
                                + 7919 * node_["attempts"] + 104729 * level_
                                + 97 * idx) % (2 ** 31 - 1)
                        node_["attempts"] += 1
                        tasks.append((idx, k_, p_, node_["m"], level_, mc, seed))
                    asyncs = [pool.apply_async(_ecm_task, (t,)) for t in tasks]
                    results = []
                    for ar in asyncs:
                        results.append(ar.get())
                    for (idx, k_, p_, m_, level_, status_, g_, dt_, err_) in results:
                        rec_ = batch[idx][4]
                        node_ = batch[idx][5]
                        rec_["ecm_attempts"] += 1
                        rec_["ecm_seconds"] = round(rec_["ecm_seconds"] + dt_, 3)
                        if status_ == "ok" and g_ is not None and 1 < g_ < m_ \
                                and m_ % g_ == 0:
                            # remove node, split into prime parts / children
                            if node_ in rec_["open"]:
                                rec_["open"].remove(node_)
                            stack = [g_, m_ // g_]
                            while stack:
                                c = stack.pop()
                                if c == 1:
                                    continue
                                if is_probable_prime(c):
                                    rec_["known_factors"].append(c)
                                else:
                                    rec_["open"].append(
                                        {"m": int(c), "level": 0, "attempts": 0,
                                         "exhausted": False})
                            if not rec_["open"]:
                                rec_["status"] = "included"
                                rec_["factors"] = sorted(rec_["known_factors"])
                                rec_["method"] = f"ecm130_levels<=L{level_+1}"
                        else:
                            node_["level"] = level_ + 1
                            if node_["level"] >= len(ECM_LEVELS):
                                node_["exhausted"] = True
                if stop:
                    break
        phase_times[label] = round(time.time() - t0, 3)
        hard_now = sum(1 for r in records.values() if r["status"] == "hard")
        print(f"ecm_phase {label} done ({phase_times[label]}s); hard total={hard_now} "
              f"({time.time()-t_start:.1f}s)", flush=True)

    def in_ks(rec, ks):
        return rec["k"] in ks

    # Phase A: k=6,10 prefix p<=1000 (55% of budget)
    ecm_phase("ecmA_k610_p<=1000",
              lambda r: in_ks(r, (6, 10)) and r["p"] <= 1000,
              t_start + 0.55 * budget)
    # Phase B: k=6,10 p<=3000, deadline 80%
    ecm_phase("ecmB_k610_p<=3000",
              lambda r: in_ks(r, (6, 10)) and r["p"] <= 3000,
              t_start + 0.80 * budget)
    # Phase C: k=18 p<=3000 and k=6,10 p<=5000, deadline 96%
    ecm_phase("ecmC_k18_p<=3000+k610_p<=5000",
              lambda r: (r["k"] == 18 and r["p"] <= 3000)
              or (in_ks(r, (6, 10)) and r["p"] <= args.xmax_p),
              t_start + 0.93 * budget)

    # ---------- final status + parent verification ----------
    for rec in records.values():
        if rec["status"] == "hard":
            rec["status"] = "excluded_incomplete"
        elif rec["status"] == "quick_pending":
            rec["status"] = "excluded_incomplete"

    verified = 0
    for (k, p), rec in sorted(records.items()):
        if rec["status"] != "included":
            continue
        N = 4 ** p - k
        facs = sorted(rec["factors"] or [])
        ok = True
        reasons = []
        if _prod(facs) != N:
            ok = False
            reasons.append("product != 4^p-k")
        for f in facs:
            if N % f != 0:
                ok = False
                reasons.append(f"factor {f} does not divide N")
                break
            if not prime_certified_mr(f, small_prime_set):
                ok = False
                reasons.append(f"factor {f} not prime-certified (MR/BPSW)")
                break
        if not ok:
            failures.append(f"parent verification FAILED k={k} p={p}: {reasons}")
            rec["status"] = "excluded_verification_failed"
            rec["factors"] = None
            continue
        verified += 1
        big, hits = derive_omega_nu(facs, p, rec["d"], rec["a"])
        rec["_big"] = big
        rec["_hits"] = hits
        rec["omega"] = len(big)
        rec["nu"] = len(hits)
        rec["main_p_frac"] = Fraction(len(big), rec["phi_d"])

    # ---------- Phase125 cross-check (included p<=800) ----------
    if p125 is not None:
        for (k, p), r125 in sorted(p125_included.items()):
            if k not in args.ks or p > args.xmax_p:
                continue
            crosscheck["checked_included"] += 1
            rec = records.get((k, p))
            mism = []
            if rec is None or rec["status"] != "included":
                mism.append("not included in Phase130 run")
            else:
                if sorted(set(rec["factors"])) != sorted(int(x) for x in r125["factored"]):
                    mism.append("factored distinct set differs")
                if rec["_big"] != [int(x) for x in r125["big_primes"]]:
                    mism.append("big_primes differ")
                if rec["_hits"] != [int(x) for x in r125["hit_primes"]]:
                    mism.append("hit_primes differ")
                if rec["omega"] != r125["omega"] or rec["nu"] != r125["nu"]:
                    mism.append("omega/nu differ")
                if rec["main_p_frac"] != Fraction(r125["main_p"]).limit_denominator(10 ** 9) \
                        and abs(float(rec["main_p_frac"]) - r125["main_p"]) > 1e-12:
                    mism.append("main_p differs")
                if rec["d"] != r125["d"] or rec["a"] != r125["a"] \
                        or rec["phi_d"] != r125["phi_d"]:
                    mism.append("d/a/phi differ")
            if mism:
                crosscheck["mismatches"].append(f"k={k} p={p}: {mism}")
        if crosscheck["mismatches"]:
            failures.extend([f"Phase125 crosscheck mismatch: {m}"
                             for m in crosscheck["mismatches"][:50]])

    # ---------- checkpoints, prefixes, gate ----------
    checkpoints_X = sorted({c for c in CHECKPOINTS_ALL if c <= args.xmax_p}
                           | {args.xmax_p})
    per_k: dict[str, dict] = {}
    for k in args.ks:
        recs = [records[(k, r["p"])] for r in adm_by_k[k]]
        # complete prefix
        pref = []
        for rec in recs:
            if rec["status"] == "included":
                pref.append(rec)
            else:
                break
        pref_nu = sum(r["nu"] for r in pref)
        pref_main = sum((r["main_p_frac"] for r in pref), Fraction(0))
        pref_ratio = (Fraction(pref_nu, 1) / pref_main) if pref_main > 0 else None
        prefix = {
            "complete_prefix_count": len(pref),
            "complete_prefix_max_p": pref[-1]["p"] if pref else None,
            "next_excluded_p": (recs[len(pref)]["p"] if len(pref) < len(recs) else None),
            "nuSum": pref_nu,
            "main": pref_main,
            "ratio": pref_ratio,
        }
        cps = []
        for X in checkpoints_X:
            adm_le = [r for r in recs if r["p"] <= X]
            inc = [r for r in adm_le if r["status"] == "included"]
            exc = [r for r in adm_le if r["status"] != "included"]
            nusum = sum(r["nu"] for r in inc)
            main_frac = sum((r["main_p_frac"] for r in inc), Fraction(0))
            ratio_frac = (Fraction(nusum, 1) / main_frac) if main_frac > 0 else None
            cps.append({
                "X": X,
                "adm_total_le_X": len(adm_le),
                "included_count": len(inc),
                "excluded_count": len(exc),
                "completeness": (len(inc) / len(adm_le)) if adm_le else None,
                "excluded_ps": [r["p"] for r in exc],
                "nuSum_restricted": nusum,
                "main_R": float(main_frac),
                "main_R_fraction": str(main_frac),
                "ratio": float(ratio_frac) if ratio_frac is not None else None,
                "ratio_fraction": str(ratio_frac) if ratio_frac is not None else None,
                "signed_holds_restricted": (ratio_frac >= Fraction(1, 2))
                    if ratio_frac is not None else None,
            })
        gate = gate_verdict(cps, prefix)
        included_recs = [r for r in recs if r["status"] == "included"]
        excluded_recs = [r for r in recs if r["status"] != "included"]
        per_k[str(k)] = {
            "adm_rec_by_p": [_record_json(r) for r in recs],
            "checkpoints": cps,
            "complete_prefix": {
                "count": prefix["complete_prefix_count"],
                "max_p": prefix["complete_prefix_max_p"],
                "next_excluded_p": prefix["next_excluded_p"],
                "nuSum": prefix["nuSum"],
                "main": float(prefix["main"]),
                "main_fraction": str(prefix["main"]),
                "ratio": float(prefix["ratio"]) if prefix["ratio"] is not None else None,
                "ratio_fraction": str(prefix["ratio"]) if prefix["ratio"] is not None else None,
            },
            "gate_G130": gate,
            "summary": {
                "k": k,
                "adm_total_le_xmax": len(recs),
                "included_count": len(included_recs),
                "excluded_count": len(excluded_recs),
                "excluded_ps": [r["p"] for r in excluded_recs],
                "max_adm_p_included": max((r["p"] for r in included_recs), default=None),
                "nuSum_restricted_at_xmax": cps[-1]["nuSum_restricted"],
                "main_restricted_at_xmax": cps[-1]["main_R"],
                "ratio_at_xmax": cps[-1]["ratio"],
                "hit_primes_total": sum(r["nu"] for r in included_recs),
                "methods": {m: sum(1 for r in included_recs if r.get("method") == m)
                            for m in sorted({r.get("method") for r in included_recs})},
            },
        }
        s = per_k[str(k)]["summary"]
        print(f"k={k}: included {s['included_count']}/{s['adm_total_le_xmax']} "
              f"prefix_count={prefix['complete_prefix_count']} "
              f"prefix_main={float(prefix['main']):.4f} "
              f"prefix_ratio={float(prefix['ratio']) if prefix['ratio'] is not None else None} "
              f"verdict={gate['verdict']}", flush=True)

    sympy_ver = None
    try:
        import sympy as _sp
        sympy_ver = _sp.__version__
    except Exception:
        sympy_ver = None

    payload = {
        "parameters": {
            "ks": args.ks, "xmax_p": args.xmax_p,
            "trial_limit": args.trial_limit, "pm1_B": args.pm1_b,
            "total_budget_s": budget, "workers": workers,
            "quick_brent_slice_s": args.quick_brent_slice,
            "ecm_levels_B1_B2": ECM_LEVELS,
            "ecm_curves_by_bits": {"<=800": [40, 25, 12, 4],
                                   "<=2000": [25, 15, 8, 3],
                                   "<=3500": [12, 8, 5, 2], ">3500": [6, 4, 3, 1]},
            "checkpoints": checkpoints_X,
            "definitions_mirrored": {
                "admFourBool": "p.Prime and 2<p and not p|k and ord_p(k)=ord_p(4)",
                "d_p": "ordFour p = orderOf (4 : ZMod p)",
                "a_p": "discLogFour: unique a<d_p with 4^a=k (mod p); gcd(a,d)=1 checked",
                "omega_p": "prime q|4^p-k, q>p, q not| d_p (recomputed from factored)",
                "nu_p": "q in big set, q=a_p (mod d_p)",
                "main_p": "omega_p/phi(d_p) (exact Fraction)",
                "SignedEquidHypFour": "exists X0 forall X>=X0 (1/2)*mainFour<=nuSumFour",
            },
            "factoring": "trial division to trial_limit; MR residual "
                         "(gmpy2 powmod if available); Pollard p-1 prime-power "
                         "B=pm1_B; short Pollard-Brent; sympy ECM stages1+2 "
                         "_ecm_one_factor chunks in spawned subprocess pool; "
                         "Phase125 included/excluded adopted (product-checked) "
                         "when present",
            "parent_verification": "product with multiplicity == 4^p-k; each "
                                   "factor divides N and prime-certified "
                                   "(MR first-20-prime bases + sympy.isprime BPSW "
                                   "for large factors)",
            "exclusion_rule": "incomplete factorization => p excluded from "
                              "BOTH nuSum and main (restricted sums); no guessing",
            "gate_G130_operationalisation": "SUPPORTIVE iff complete-prefix "
                              "main>=5 and ratio>=1/2 and restricted ratio>=1/2 "
                              "at every checkpoint X>=1000 with main>0. HOSTILE "
                              "iff >=2 checkpoints with completeness>=90% and "
                              "main>=10, all ratios<=0.1 non-increasing. Else "
                              "INCONCLUSIVE (reasons recorded).",
            "label": "EVIDENCE at bounded X only; NOT proof of SignedEquidHypFour",
        },
        "run_info": {
            "runtime_seconds": round(time.time() - t_start, 3),
            "phase_times_seconds": phase_times,
            "self_test_notes": st_notes,
            "adm_failures": adm_failures,
            "inconsistencies": len(failures),
            "failure_notes": failures[:50],
            "parent_verified_included_count": verified,
            "gmpy2_version": GMPY2_VERSION,
            "sympy_version": sympy_ver,
            "crosscheck_phase125": crosscheck,
            "calibration_note": "Pre-run calibration on Phase125 hard residual "
                                "k=6 p=211 (408 bits): sympy ecm B1=250000 "
                                "15 curves 28.7s no factor; B1=1000000 5 curves "
                                "47.7s no factor (hence breadth-first levels "
                                "and strict budgets; deep levels only for "
                                "smallest p).",
        },
        "per_k": per_k,
    }
    args.out_dir.mkdir(parents=True, exist_ok=True)
    (args.out_dir / "signed_equid130.json").write_text(
        json.dumps(payload) + "\n", encoding="utf-8")

    lines = []
    lines.append("Phase130 signed-equid evidence (RESTRICTED sums: excluded "
                 "primes omitted from BOTH sums). Evidence, not proof.")
    lines.append(f"runtime={payload['run_info']['runtime_seconds']}s "
                 f"inconsistencies={len(failures)} phase_times={phase_times}")
    for k in args.ks:
        s = per_k[str(k)]["summary"]
        cp_head = per_k[str(k)]["complete_prefix"]
        g = per_k[str(k)]["gate_G130"]
        lines.append("")
        lines.append(f"k={k}: adm<={args.xmax_p}: {s['adm_total_le_xmax']} "
                     f"included={s['included_count']} excluded={s['excluded_count']}")
        lines.append(f"  max included p={s['max_adm_p_included']} methods={s['methods']} "
                     f"hits_total={s['hit_primes_total']}")
        lines.append(f"  COMPLETE PREFIX: count={cp_head['count']} max_p={cp_head['max_p']} "
                     f"next_excluded={cp_head['next_excluded_p']} "
                     f"nuSum={cp_head['nuSum']} main={cp_head['main']:.6f} "
                     f"ratio={cp_head['ratio']}")
        lines.append(f"  GATE G130: {g['verdict']} reasons_if_not={g['reasons_if_not']}")
        lines.append(f"  {'X':>6} {'adm':>4} {'incl':>5} {'compl':>7} {'nuSum_R':>9} "
                     f"{'main_R':>12} {'ratio':>9} {'>=1/2?':>7}")
        for cp in per_k[str(k)]["checkpoints"]:
            ratio_s = f"{cp['ratio']:.4f}" if cp["ratio"] is not None else "-"
            compl_s = f"{cp['completeness']:.3f}" if cp["completeness"] is not None else "-"
            lines.append(
                f"  {cp['X']:>6} {cp['adm_total_le_X']:>4} {cp['included_count']:>5} "
                f"{compl_s:>7} {cp['nuSum_restricted']:>9} {cp['main_R']:>12.4f} "
                f"{ratio_s:>9} {str(cp['signed_holds_restricted']):>7}")
    txt = "\n".join(lines) + "\n"
    (args.out_dir / "signed_equid130.txt").write_text(txt, encoding="utf-8")
    print(txt, flush=True)
    print(f"written: {args.out_dir}/signed_equid130.json + .txt", flush=True)
    return 1 if failures else 0


def _record_json(rec: dict) -> dict:
    out = {"p": rec["p"], "d": rec["d"], "a": rec["a"], "phi_d": rec["phi_d"],
           "N_bits": rec["N_bits"], "status": rec["status"],
           "method": rec.get("method"), "seconds": rec.get("seconds", 0.0),
           "ecm_attempts": rec.get("ecm_attempts", 0),
           "ecm_seconds": rec.get("ecm_seconds", 0.0)}
    if rec["status"] == "included":
        out["factored"] = [str(f) for f in sorted(rec["factors"] or [])]
        out["hit_primes"] = [str(q) for q in rec.get("_hits", [])]
        out["omega"] = rec["omega"]
        out["nu"] = rec["nu"]
        out["main_p"] = float(rec["main_p_frac"])
        out["main_p_fraction"] = str(rec["main_p_frac"])
    else:
        out["known_factors"] = [str(f) for f in sorted(rec.get("known_factors") or [])]
        opens = rec.get("open") or []
        out["open_cofactors"] = [
            {"bits": nd["m"].bit_length(),
             "sha256_dec": hashlib.sha256(str(nd["m"]).encode()).hexdigest()[:16],
             "level_reached": nd["level"], "attempts": nd["attempts"],
             "exhausted": nd["exhausted"]} for nd in opens]
        if "_init_residual" in rec and not opens:
            out["residual_bits"] = int(rec["_init_residual"]).bit_length()
    return out


if __name__ == "__main__":
    raise SystemExit(main())
