#!/usr/bin/env python3
"""Phase 125: numerical evidence for/against SignedEquidHypFour at k=6,10.

QUESTION (evidence only, NEVER proof)
  SignedEquidHypFour k (Phase22SignedEquid.lean:36-37):
      exists X0, forall X >= X0, (1/2) * mainFour k X <= nuSumFour k X
  with the Lean definitions mirrored EXACTLY (Phase15HDBridge.lean:39-95,
  Phase9PrimePairConstruction.lean:40-41):
      admFourBool k p : p prime, 2<p, p not | k, ord_p(k) = ord_p(4)
      admLeFour k X   : adm primes p <= X
      ordFour p       : d_p = ord_p(4)
      discLogFour k p : a_p in [0,d_p), 4^a_p = k (mod p)  (gcd(a_p,d_p)=1)
      bigPrimeDivsFour: prime divisors q of 4^p-k with q>p and q not | d_p
      omegaFour       : |big set|              (= omega_p)
      nuFour          : #{q in big set : q = a_p (mod d_p)}   (= nu_p)
      mainTermFour    : omega_p / phi(d_p)     (= main_p)
      mainFour k X    : sum_{adm p<=X} main_p
      nuSumFour k X   : sum_{adm p<=X} nu_p
  Machinery cross-check: admissible-set/order/BSGS/totient code follows
  research/phase22/computational/phase22_nusum.py (itself from Phase 17);
  adm counts reproduced interactively (k=6: 61 primes <=2000, k=10: 72,
  0 failures).  Phases 21/22 computed TRUNCATED counts (q<=Q); this script
  factors 4^p-k EXACTLY where feasible.

METHOD / BOUNDS (explicit; a first version with stage-1-only ECM and
Brent-heavy slices factored only 11/61 (k=6) and 6/72 (k=10) primes
<=2000 and was discarded as uninformative; this version uses sympy ECM
with stage 2 in subprocesses under strict wall-clock slices):
  * XMAX_P default 800.
  * Quick pass per (k,p): trial division by primes <= TRIAL_LIMIT
    (default 100000), Miller-Rabin primality of the residual
    (deterministic first-12-prime bases for n<2^64; strong probable
    prime to first 20 prime bases above), Pollard p-1 (B<=10000),
    Pollard-Brent rho with a short slice (default 1s).
  * Hard residuals (composite, no factor found): sympy
    ``sympy.ntheory.ecm.ecm`` (Lenstra ECM, stages 1+2, Montgomery
    curves) in a spawned subprocess, escalating
    (B1,B2,max_curve) = (11000,110000,25), (50000,1000000,25),
    (250000,5000000,15), killed at the slice deadline (round 1 default
    12s, round 2 default 30s).  If sympy is unavailable the worker
    reports an error and the parent falls back to the in-process
    Jacobian ECM stage-1 implementation below (self-tested).
  * Per-k wall budget default 235s (total script target < ~10 min).
    Deterministic seeds where applicable.
  * PARTIAL-DEGREE HANDLING (per task): if 4^p-k cannot be completely
    factored within budget, p is EXCLUDED from BOTH nuSum and main sums
    (counted and listed by checkpoint).  No guessed factors.  Checkpoint
    sums are RESTRICTED sums over the included subset and differ from
    the true Lean sums exactly by the excluded primes' contributions.
  * Every included factorization is verified in the parent: product of
    factors (with multiplicity, from the quick pass) or of the ECM
    factor list equals the residual/N, each factor passes the parent
    Miller-Rabin test and divides N.
  * Self-tests at startup: Jacobian scalar multiplication vs affine
    arithmetic over GF(p) (seeded); end-to-end factoring of seeded
    semiprimes.  Exit 2 on self-test failure, 1 on any internal
    verification failure, else 0.

OUTPUTS: signed_equid_evidence.json, .txt in this directory.
"""
from __future__ import annotations

import argparse
import json
import math
import multiprocessing
import random
import time
from pathlib import Path

KS_DEFAULT = [6, 10]
XMAX_P_DEFAULT = 800
TRIAL_LIMIT_DEFAULT = 100_000
PER_K_BUDGET_DEFAULT = 235.0
QUICK_BRENT_SLICE_DEFAULT = 1.0
ECM_R1_SLICE_DEFAULT = 12.0
ECM_R2_SLICE_DEFAULT = 30.0
CHECKPOINTS = [50, 100, 200, 300, 400, 500, 600, 700, 800]
ECM_BOUNDS = [(11000, 110000, 25), (50000, 1000000, 25), (250000, 5000000, 15)]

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
    """(adm_by_k, failures, notes); mirrors Phase22 compute_admissible."""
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


def pollard_pm1(n: int, B: int, deadline: float) -> int | None:
    a = 2 % n
    for i in range(2, B + 1):
        a = pow(a, i, n)
        if i % 512 == 0:
            g = math.gcd(a - 1, n)
            if 1 < g < n:
                return g
            if g == n:
                return None
            if time.time() > deadline:
                return None
    g = math.gcd(a - 1, n)
    return g if 1 < g < n else None


# ------------------------------------------------- Jacobian ECM (fallback)
# Doubling dbl-2007-bl (y^2=x^3+a x+b) and addition add-2007-bl.
# Validated vs affine arithmetic over GF(p) in self_test().
def jac_dbl(Pp, a: int, n: int):
    X1, Y1, Z1 = Pp
    if Z1 % n == 0 or Y1 % n == 0:
        return (1, 1, 0)
    A = X1 * X1 % n
    B = Y1 * Y1 % n
    C = B * B % n
    D = 2 * ((X1 + B) ** 2 - A - C) % n
    E = (3 * A + a * pow(Z1, 4, n)) % n
    F = E * E % n
    X3 = (F - 2 * D) % n
    Y3 = (E * (D - X3) - 8 * C) % n
    Z3 = 2 * Y1 * Z1 % n
    return (X3, Y3, Z3)


def jac_add(Pp, Qp, a: int, n: int):
    X1, Y1, Z1 = Pp
    X2, Y2, Z2 = Qp
    if Z1 % n == 0:
        return Qp
    if Z2 % n == 0:
        return Pp
    Z1Z1 = Z1 * Z1 % n
    Z2Z2 = Z2 * Z2 % n
    U1 = X1 * Z2Z2 % n
    U2 = X2 * Z1Z1 % n
    S1 = Y1 * Z2 % n * Z2Z2 % n
    S2 = Y2 * Z1 % n * Z1Z1 % n
    H = (U2 - U1) % n
    if H == 0:
        if (S2 - S1) % n == 0:
            return jac_dbl(Pp, a, n)
        return (1, 1, 0)
    I = pow(2 * H, 2, n)
    J = H * I % n
    r = 2 * (S2 - S1) % n
    V = U1 * I % n
    X3 = (r * r - J - 2 * V) % n
    Y3 = (r * (V - X3) - 2 * S1 % n * J) % n
    Z3 = ((Z1 + Z2) ** 2 - Z1Z1 - Z2Z2) % n * H % n
    return (X3, Y3, Z3)


def jac_mul(Pp, k: int, a: int, n: int):
    R = (1, 1, 0)
    Q = Pp
    while k:
        if k & 1:
            R = Q if R[2] % n == 0 else jac_add(R, Q, a, n)
        k >>= 1
        if k:
            Q = jac_dbl(Q, a, n)
    return R


_PRIME_POWERS_CACHE: dict[int, list[int]] = {}


def prime_powers_upto(B1: int, primes_all: list[int]) -> list[int]:
    if B1 in _PRIME_POWERS_CACHE:
        return _PRIME_POWERS_CACHE[B1]
    out = []
    for q in primes_all:
        if q > B1:
            break
        pe = q
        while pe * q <= B1:
            pe *= q
        out.append(pe)
    _PRIME_POWERS_CACHE[B1] = out
    return out


def ecm_stage1_fallback(n: int, B1: int, rng: random.Random,
                        deadline: float, primes_all: list[int]) -> int | None:
    a = rng.randrange(2, n - 1)
    x0 = rng.randrange(2, n - 1)
    y0 = rng.randrange(2, n - 1)
    P = (x0, y0, 1)
    for pe in prime_powers_upto(B1, primes_all):
        P = jac_mul(P, pe, a, n)
        g = math.gcd(P[2], n)
        if 1 < g < n:
            return g
        if g == n:
            return None
        if time.time() > deadline:
            return None
    g = math.gcd(P[2], n)
    return g if 1 < g < n else None


# ------------------------------------------- quick pass + fallback splitting
def quick_factor(N: int, deadline: float, trial_primes: list[int],
                 rng: random.Random, brent_slice: float):
    """Returns (status, factors, residual):
    status 'complete'  -> factors is the full prime factorization (sorted).
    status 'hard'      -> factors are trial/pm1/brent factors found so far
                          (with multiplicity), residual is the remaining
                          composite cofactor > 1.
    status 'incomplete'-> deadline hit during quick methods.
    """
    factors: list[int] = []
    n = N
    for q in trial_primes:
        if n == 1:
            break
        while n % q == 0:
            factors.append(q)
            n //= q
    if n == 1:
        return "complete", sorted(factors), 1
    if is_probable_prime(n):
        factors.append(n)
        return "complete", sorted(factors), 1
    # split residual by pm1 / brent within the quick slice
    stack = [n]
    remaining_deadline = deadline
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if is_probable_prime(m):
            factors.append(m)
            continue
        if time.time() > remaining_deadline:
            return "hard", factors, m * _prod(stack)
        g = pollard_pm1(m, 10000, remaining_deadline)
        if g is None:
            b_end = min(remaining_deadline, time.time() + brent_slice)
            g = pollard_brent(m, b_end, rng)
        if g is None or not (1 < g < m) or m % g != 0:
            return "hard", factors, m * _prod(stack)
        stack.append(g)
        stack.append(m // g)
    return "complete", sorted(factors), 1


def _prod(xs) -> int:
    out = 1
    for x in xs:
        out *= x
    return out


def fallback_factor_residual(m: int, deadline: float, rng: random.Random,
                             primes_all: list[int]) -> list[int] | None:
    """In-process stage-1 ECM fallback for completely factoring m."""
    stack = [m]
    out: list[int] = []
    while stack:
        if time.time() > deadline:
            return None
        cur = stack.pop()
        if cur == 1:
            continue
        if is_probable_prime(cur):
            out.append(cur)
            continue
        g = pollard_pm1(cur, 50000, deadline)
        if g is None:
            for B1 in (2000, 11000, 50000, 250000):
                for _ in range(3):
                    if time.time() > deadline:
                        return None
                    g = ecm_stage1_fallback(cur, B1, rng, deadline, primes_all)
                    if g is not None:
                        break
                if g is not None:
                    break
        if g is None or not (1 < g < cur) or cur % g != 0:
            b_end = min(deadline, time.time() + 2.0)
            g = pollard_brent(cur, b_end, rng)
        if g is None or not (1 < g < cur) or cur % g != 0:
            return None
        stack.append(g)
        stack.append(cur // g)
    return sorted(out)


# ------------------------------------------------------- ECM subprocesses
def _ecm_worker(m: int, conn, start_level: int = 0) -> None:
    """Top-level (spawn-pickleable). Tries escalating sympy ECM bounds,
    starting at bounds level `start_level` (round 2 skips round-1 work)."""
    try:
        from sympy.ntheory.ecm import ecm as sym_ecm
        for (B1, B2, mc) in ECM_BOUNDS[start_level:]:
            try:
                facs = sym_ecm(m, B1=B1, B2=B2, max_curve=mc, seed=12345)
            except ValueError:
                continue
            if facs:
                conn.send(("ok", sorted(int(f) for f in facs)))
                return
        conn.send(("unfactored", None))
    except Exception as e:  # e.g. sympy missing
        try:
            conn.send(("error", repr(e)))
        except Exception:
            pass
    finally:
        try:
            conn.close()
        except Exception:
            pass


def ecm_via_subprocess(m: int, slice_s: float, ctx,
                       primes_all: list[int], rng: random.Random,
                       start_level: int = 0):
    """Returns (status, factors_or_None, seconds).
    status: 'ok' | 'timeout' | 'unfactored' | 'fallback_ok' | 'fallback_fail'
    """
    t0 = time.time()
    parent_conn, child_conn = ctx.Pipe(duplex=False)
    proc = ctx.Process(target=_ecm_worker, args=(m, child_conn, start_level))
    proc.start()
    child_conn.close()
    proc.join(slice_s)
    if proc.is_alive():
        proc.terminate()
        proc.join(5)
        if proc.is_alive():
            proc.kill()
            proc.join(5)
        # fall through to in-process fallback with a short slice
        fb_deadline = time.time() + min(5.0, slice_s)
        facs = fallback_factor_residual(m, fb_deadline, rng, primes_all)
        dt = time.time() - t0
        return ("fallback_ok" if facs is not None else "timeout"), facs, dt
    msg = None
    if parent_conn.poll():
        try:
            msg = parent_conn.recv()
        except EOFError:
            msg = None
    if msg is None:
        status, facs = "unfactored", None
    elif msg[0] == "ok":
        status, facs = "ok", msg[1]
    elif msg[0] == "error":
        fb_deadline = time.time() + max(2.0, slice_s * 0.5)
        facs = fallback_factor_residual(m, fb_deadline, rng, primes_all)
        status = "fallback_ok" if facs is not None else "unfactored"
        dt = time.time() - t0
        return status, facs, dt
    else:
        status, facs = "unfactored", None
    return status, facs, time.time() - t0


# ---------------------------------------------------------------- self-test
def _aff_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def _aff_mul(P, k, a, p):
    R = None
    Q = P
    while k:
        if k & 1:
            R = _aff_add(R, Q, a, p)
        k >>= 1
        if k:
            Q = _aff_add(Q, Q, a, p)
    return R


def _find_point(a, b, p):
    for x in range(p):
        rhs = (x ** 3 + a * x + b) % p
        for y in range(1, p):
            if (y * y - rhs) % p == 0:
                return (x, y)
    return None


def self_test(primes_all: list[int]) -> list[str]:
    notes: list[str] = []
    rng = random.Random(20251211)
    ok = tot = 0
    for _ in range(40):
        p = rng.choice([10007, 20011, 50021, 99991])
        a = rng.randrange(p)
        b = rng.randrange(p)
        P = _find_point(a, b, p)
        if P is None:
            continue
        k = rng.randrange(1, 3000)
        res = _aff_mul(P, k, a, p)
        if res is None:
            continue
        X3, Y3, Z3 = jac_mul((P[0], P[1], 1), k, a, p)
        if Z3 % p == 0:
            continue
        gx = X3 * pow(Z3, -2, p) % p
        gy = Y3 * pow(Z3, -3, p) % p
        tot += 1
        if (gx, gy) == res:
            ok += 1
    notes.append(f"jacobian_mul_vs_affine: {ok}/{tot} seeded cases match")
    if tot < 10 or ok != tot:
        raise RuntimeError(f"Jacobian self-test FAILED ({ok}/{tot})")

    def next_prime_after(x):
        x += 1
        if x % 2 == 0:
            x += 1
        while not is_probable_prime(x):
            x += 2
        return x

    p1 = next_prime_after(10 ** 12 + 12345)
    p2 = next_prime_after(10 ** 11 + 6789)
    p3 = next_prime_after(10 ** 6 + 3)
    trial = sieve_primes(100000)
    for facs in ([p1, p2], [p1, p2, p3]):
        N = _prod(facs)
        status, got, residual = quick_factor(
            N, time.time() + 20, trial, random.Random(99), 1.0)
        if status != "complete":
            got2 = fallback_factor_residual(
                residual, time.time() + 20, random.Random(7), primes_all)
            if got2 is None:
                raise RuntimeError("factor pipeline self-test FAILED (fallback)")
            got = sorted(got + got2)
        if got != sorted(facs):
            raise RuntimeError(f"factor pipeline self-test FAILED for {facs}")
    notes.append("factor_pipeline_semprime_selftest: PASS (2 seeded composites)")
    return notes


# --------------------------------------------------------------------- main
def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--ks", type=int, nargs="+", default=KS_DEFAULT)
    ap.add_argument("--xmax-p", type=int, default=XMAX_P_DEFAULT)
    ap.add_argument("--trial-limit", type=int, default=TRIAL_LIMIT_DEFAULT)
    ap.add_argument("--per-k-budget", type=float, default=PER_K_BUDGET_DEFAULT)
    ap.add_argument("--quick-brent-slice", type=float,
                    default=QUICK_BRENT_SLICE_DEFAULT)
    ap.add_argument("--ecm-r1-slice", type=float, default=ECM_R1_SLICE_DEFAULT)
    ap.add_argument("--ecm-r2-slice", type=float, default=ECM_R2_SLICE_DEFAULT)
    ap.add_argument("--out-dir", type=Path,
                    default=Path(__file__).resolve().parent)
    args = ap.parse_args()

    t_start = time.time()
    print(f"Phase125 signed-equid evidence v2: ks={args.ks} "
          f"xmax_p={args.xmax_p} trial_limit={args.trial_limit} "
          f"per_k_budget={args.per_k_budget}s quick_brent={args.quick_brent_slice}s "
          f"ecm_r1={args.ecm_r1_slice}s ecm_r2={args.ecm_r2_slice}s", flush=True)

    primes_all = sieve_primes(max(args.xmax_p, 250000, args.trial_limit))
    trial_primes = [q for q in primes_all if q <= args.trial_limit]
    try:
        st_notes = self_test(primes_all)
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

    checkpoints = sorted({c for c in CHECKPOINTS if c <= args.xmax_p}
                         | {args.xmax_p})
    ctx = multiprocessing.get_context("spawn")
    per_k: dict[str, dict] = {}
    for k in args.ks:
        k_start = time.time()
        k_deadline = k_start + args.per_k_budget
        records: dict[int, dict] = {}
        # ---------- quick pass
        hard: list[int] = []
        for rec in adm_by_k[k]:
            p, d, a, phi = rec["p"], rec["d"], rec["a"], rec["phi"]
            N = 4 ** p - k
            rng = random.Random(1000003 * k + p)
            # quick pass gets at most ~3s (trial+pm1+brent slice)
            q_deadline = min(k_deadline, time.time() + args.quick_brent_slice + 2.0)
            t0 = time.time()
            status, facs, residual = quick_factor(
                N, q_deadline, trial_primes, rng, args.quick_brent_slice)
            dt = time.time() - t0
            base = {"p": p, "d": d, "a": a, "phi_d": phi,
                    "N_bits": N.bit_length(), "seconds": round(dt, 3)}
            if status == "complete":
                big = sorted({q for q in facs if q > p and d % q != 0})
                hits = [q for q in big if q % d == a]
                records[p] = {**base, "status": "included", "method": "quick",
                              "factored": [str(f) for f in sorted(set(facs))],
                              "big_primes": [str(q) for q in big],
                              "hit_primes": [str(q) for q in hits],
                              "omega": len(big), "nu": len(hits),
                              "main_p": len(big) / phi if phi else 0.0}
            else:
                records[p] = {**base, "status": "hard_pending",
                              "quick_factors": [str(f) for f in sorted(facs)],
                              "residual": str(residual),
                              "residual_bits": residual.bit_length()}
                hard.append(p)
            print(f"  k={k} p={p} quick: {records[p]['status']} "
                  f"({time.time()-t_start:.1f}s)", flush=True)
        # ---------- ECM rounds over hard residuals
        for rnd, slice_s in ((1, args.ecm_r1_slice), (2, args.ecm_r2_slice)):
            still: list[int] = []
            for p in hard:
                rec0 = records[p]
                if rec0["status"] == "included":
                    continue
                remaining = k_deadline - time.time()
                if remaining < 2.0:
                    still.append(p)
                    continue
                sl = min(slice_s, remaining)
                residual = int(rec0["residual"])
                rng = random.Random(7700003 * k + 131 * p + rnd)
                status, facs, dt = ecm_via_subprocess(
                    residual, sl, ctx, primes_all, rng,
                    start_level=(rnd - 1))
                rec0["seconds"] = round(rec0.get("seconds", 0.0) + dt, 3)
                rec0[f"ecm_round{rnd}_status"] = status
                rec0[f"ecm_round{rnd}_seconds"] = round(dt, 3)
                if facs is not None and status in ("ok", "fallback_ok"):
                    all_facs = sorted(
                        [int(s) for s in rec0["quick_factors"]] + list(facs))
                    d, a, phi = rec0["d"], rec0["a"], rec0["phi_d"]
                    big = sorted({q for q in all_facs if q > p and d % q != 0})
                    hits = [q for q in big if q % d == a]
                    records[p] = {**rec0, "status": "included",
                                  "method": f"ecm_round{rnd}_{status}",
                                  "factored": [str(f) for f in sorted(set(all_facs))],
                                  "big_primes": [str(q) for q in big],
                                  "hit_primes": [str(q) for q in hits],
                                  "omega": len(big), "nu": len(hits),
                                  "main_p": len(big) / phi if phi else 0.0}
                    print(f"  k={k} p={p} ecm r{rnd}: included "
                          f"({time.time()-t_start:.1f}s)", flush=True)
                else:
                    still.append(p)
            hard = still
            print(f"  k={k} after ecm round {rnd}: hard remaining {hard} "
                  f"({time.time()-t_start:.1f}s)", flush=True)
            if not hard:
                break
        for p in hard:
            if records[p]["status"] == "hard_pending":
                records[p]["status"] = "excluded_incomplete_final"

        included = [records[r["p"]] for r in adm_by_k[k]
                    if records[r["p"]]["status"] == "included"]
        excluded = [records[r["p"]] for r in adm_by_k[k]
                    if records[r["p"]]["status"] != "included"]
        # ---------- verification of included records (parent side)
        for r in included:
            N = 4 ** r["p"] - k
            okrec = True
            # distinct prime factors divide N and pass MR
            for fs in r["factored"]:
                f = int(fs)
                if not is_probable_prime(f) or N % f != 0:
                    okrec = False
            big_ints = [int(s) for s in r["big_primes"]]
            hit_ints = [int(s) for s in r["hit_primes"]]
            if r["nu"] != len(hit_ints) or r["omega"] != len(big_ints):
                okrec = False
            for q in hit_ints:
                if q not in big_ints or q % r["d"] != r["a"]:
                    okrec = False
            # full product check: rebuild multiplicities from stored data
            # quick path stored distinct only; verify via residual logic:
            # N / prod(factored^mult) must be 1. We stored multiplicities
            # implicitly: recompute by dividing out each distinct prime.
            rem = N
            for fs in r["factored"]:
                f = int(fs)
                while rem % f == 0:
                    rem //= f
            if rem != 1:
                okrec = False
            if not okrec:
                failures.append(f"record verification failed k={k} p={r['p']}")
        # ---------- checkpoint table (RESTRICTED sums)
        cps = []
        for X in checkpoints:
            inc = [r for r in included if r["p"] <= X]
            exc = [r for r in excluded if r["p"] <= X]
            nusum = sum(r["nu"] for r in inc)
            mainsum = sum(r["main_p"] for r in inc)
            absdevs = [abs(r["nu"] - r["main_p"]) for r in inc]
            cps.append({
                "X": X,
                "adm_total_le_X": sum(1 for r in adm_by_k[k] if r["p"] <= X),
                "included_count": len(inc),
                "excluded_count": len(exc),
                "excluded_ps": [r["p"] for r in exc],
                "nuSum_restricted": nusum,
                "main_restricted": mainsum,
                "ratio_nuSum_over_main_restricted":
                    (nusum / mainsum) if mainsum > 0 else None,
                "signed_holds_restricted":
                    (nusum >= 0.5 * mainsum) if mainsum > 0 else None,
                "nuSum_minus_main": nusum - mainsum,
                "abs_nuSum_minus_main_over_main":
                    (abs(nusum - mainsum) / mainsum) if mainsum > 0 else None,
                "sum_abs_dev_p": sum(absdevs),
                "max_abs_dev_p": max(absdevs) if absdevs else None,
                "mean_abs_dev_p":
                    (sum(absdevs) / len(absdevs)) if absdevs else None,
                "S_restricted_sum_inv_phi":
                    sum(1.0 / r["phi_d"] for r in inc),
            })
        devs = [abs(r["nu"] - r["main_p"]) for r in included]
        per_k[str(k)] = {
            "adm_rec_by_p": [records[r["p"]] for r in adm_by_k[k]],
            "checkpoints": cps,
            "summary": {
                "k": k,
                "adm_total_le_xmax": len(adm_by_k[k]),
                "included_count": len(included),
                "excluded_count": len(excluded),
                "excluded_ps": [r["p"] for r in excluded],
                "max_adm_p_included":
                    max((r["p"] for r in included), default=None),
                "nuSum_restricted_at_xmax": cps[-1]["nuSum_restricted"],
                "main_restricted_at_xmax": cps[-1]["main_restricted"],
                "ratio_at_xmax": cps[-1]["ratio_nuSum_over_main_restricted"],
                "max_abs_dev_p": max(devs) if devs else None,
                "mean_abs_dev_p": (sum(devs) / len(devs)) if devs else None,
                "sum_abs_dev_p": sum(devs),
                "hit_primes_total":
                    sum(len(r["hit_primes"]) for r in included),
                "methods": {m: sum(1 for r in included
                                     if r.get("method") == m)
                            for m in sorted({r.get("method") for r in included})},
            },
        }
        s = per_k[str(k)]["summary"]
        print(f"k={k}: included {s['included_count']}/{s['adm_total_le_xmax']} "
              f"excluded {s['excluded_count']} ratio@xmax={s['ratio_at_xmax']} "
              f"({time.time()-t_start:.1f}s)", flush=True)

    payload = {
        "parameters": {
            "ks": args.ks,
            "xmax_p": args.xmax_p,
            "trial_limit": args.trial_limit,
            "per_k_budget_s": args.per_k_budget,
            "quick_brent_slice_s": args.quick_brent_slice,
            "ecm_round1_slice_s": args.ecm_r1_slice,
            "ecm_round2_slice_s": args.ecm_r2_slice,
            "ecm_bounds_B1_B2_maxcurve": ECM_BOUNDS,
            "checkpoints": checkpoints,
            "definitions_mirrored": {
                "admFourBool": "p.Prime and 2<p and not p|k and ord_p(k)=ord_p(4)",
                "d_p": "ordFour p = orderOf (4 : ZMod p)",
                "a_p": "discLogFour: unique a<d_p with 4^a=k (mod p); gcd(a,d)=1 checked",
                "omega_p": "bigPrimeDivsFour card: prime q|4^p-k, q>p, q not| d_p",
                "nu_p": "hitPrimeDivsFour card: q in big set, q=a_p (mod d_p)",
                "main_p": "omega_p/phi(d_p)",
                "SignedEquidHypFour": "exists X0 forall X>=X0 (1/2)*mainFour<=nuSumFour",
            },
            "factoring": "trial division to trial_limit; MR; pollard_pm1; "
                         "short pollard_brent; sympy ECM stages1+2 in "
                         "subprocesses with wall-clock slices (fallback: "
                         "in-process Jacobian ECM stage1); every included "
                         "factorization re-verified in parent (product, "
                         "divisibility, MR primality)",
            "exclusion_rule": "incomplete factorization => p excluded from "
                              "BOTH nuSum and main (restricted sums); "
                              "no guessing",
            "label": "EVIDENCE at bounded X only; NOT proof of SignedEquidHypFour",
        },
        "run_info": {
            "runtime_seconds": round(time.time() - t_start, 3),
            "self_test_notes": st_notes,
            "adm_failures": adm_failures,
            "inconsistencies": len(failures),
            "failure_notes": failures[:50],
            "note_v1_discarded": "A first run (stage-1-only ECM, Brent-heavy "
                                 "slices, X<=2000, 200s/k) factored only "
                                 "11/61 (k=6) and 6/72 (k=10); discarded as "
                                 "uninformative and replaced by this v2.",
        },
        "per_k": per_k,
    }
    args.out_dir.mkdir(parents=True, exist_ok=True)
    (args.out_dir / "signed_equid_evidence.json").write_text(
        json.dumps(payload) + "\n", encoding="utf-8")

    lines = []
    lines.append("Phase125 signed-equid evidence v2 (RESTRICTED sums: "
                 "excluded primes omitted from BOTH sums). Evidence, not proof.")
    lines.append(f"runtime={payload['run_info']['runtime_seconds']}s "
                 f"inconsistencies={len(failures)}")
    for k in args.ks:
        s = per_k[str(k)]["summary"]
        lines.append("")
        lines.append(f"k={k}: adm<={args.xmax_p}: {s['adm_total_le_xmax']} "
                     f"included={s['included_count']} excluded={s['excluded_count']} "
                     f"{s['excluded_ps']}")
        lines.append(f"  max included p={s['max_adm_p_included']} "
                     f"methods={s['methods']} "
                     f"max|nu-main_p|={s['max_abs_dev_p']} "
                     f"mean={s['mean_abs_dev_p']}")
        lines.append(f"  {'X':>6} {'adm':>4} {'incl':>5} {'excl':>5} "
                     f"{'nuSum_R':>9} {'main_R':>12} {'ratio':>9} {'>=1/2?':>7} "
                     f"{'nu-main':>11} {'|nu-main|/main':>15}")
        for cp in per_k[str(k)]["checkpoints"]:
            ratio = cp["ratio_nuSum_over_main_restricted"]
            ratio_s = f"{ratio:.4f}" if ratio is not None else "-"
            rel = cp["abs_nuSum_minus_main_over_main"]
            rel_s = f"{rel:.4f}" if rel is not None else "-"
            lines.append(
                f"  {cp['X']:>6} {cp['adm_total_le_X']:>4} "
                f"{cp['included_count']:>5} {cp['excluded_count']:>5} "
                f"{cp['nuSum_restricted']:>9} {cp['main_restricted']:>12.4f} "
                f"{ratio_s:>9} {str(cp['signed_holds_restricted']):>7} "
                f"{cp['nuSum_minus_main']:>11.4f} {rel_s:>15}")
    txt = "\n".join(lines) + "\n"
    (args.out_dir / "signed_equid_evidence.txt").write_text(txt, encoding="utf-8")
    print(txt, flush=True)
    print(f"written: {args.out_dir}/signed_equid_evidence.json + .txt", flush=True)
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
