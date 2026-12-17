#!/usr/bin/env python3
"""Phase 27 (S1) seed hunt for k = 6, base 4.

A(6) = {n >= 1 : n | 2^n - 6} = {n : 2^n == 6 (mod n)}.

Admissible primes (base-4 track): odd primes p not dividing 6 with
ord_p(6) = ord_p(4).  Put d_p = ord_p(4) and a_p in [0, d_p) with
4^{a_p} == 6 (mod p) (then gcd(a_p, d_p) = 1).

A *hit* at admissible p is a prime q with p < q <= Q, q not dividing
d_p, q | 4^p - 6, and q == a_p (mod d_p).  Because d_p <= p-1 < q the
condition q not dividing d_p is automatic.  The congruence gives
4^q == 4^{a_p} == 6 (mod p), i.e. p | 4^q - 6, so (p, q) is a
reciprocal pair in base 4, and n = 2*p*q in A(6) by the even-k
construction (cf. Phase 9 `reciprocalTwo_mem_A` and Phase 11
`selfLog_two_mul_mem_A` patterns).  For every candidate hit this script
verifies by direct powmod that

    pow(4, p, q) == 6 % q,  pow(4, q, p) == 6 % p,
    pow(2, 2*p*q, 2*p*q) == 6 % (2*p*q),

and certifies n = 2*p*q in A(6) only when all checks pass.

Method (adapted from research/phase24/computational/phase24_seed36.py,
base 4 / k = 36, to k = 6): sieve, orders from factorisations of p-1,
BSGS discrete logs for a_p.  Hits are found by stepping q through the
arithmetic progression q == a_p (mod d_p) above p instead of testing
every prime q; every prime in that progression is then tested with the
first powmod above.  Only odd terms are stepped through when d_p is
odd (even terms > 2 are not prime), which does not change the prime
set reached.

Also hunted, reported separately and never counted as pq-seeds:
  * self-log primes: admissible p (and, in a separate scan, every odd
    prime p <= p_max with p not dividing 6) with p | 4^p - 6 (direct
    test); for such p the degenerate candidate n = 2*p is tested
    directly.  (By Fermat's little theorem 4^p == 4 (mod p), so
    p | 4^p - 6 iff p | 2: the scan is expected to be empty, and for
    k = 6 this is a complete proof for all odd primes, not only those
    in the box.  The direct scan confirms it empirically in the box.)
  * prime elements of A(6): odd primes p <= p_max with 2^p == 6
    (mod p), tested directly.  (By Fermat, 2^p == 2 (mod p), so this
    would require p | 4: also expected empty for odd p.  In
    particular the known witness 10669 in A(6) is composite,
    10669 = 47*227; see prior-knowledge section.)
  * large-orientation self-log pairs: admissible P > a_P with a_P prime
    and a_P | 4^P - 6.  These are the Phase 11 `selfLog_two_mul_mem_A`
    shape; when they occur they correspond to one of the reciprocal
    pq-seeds already found (with the smaller prime as the hit's p).

Cross-validation (there is no Phase 20 k = 6 track to compare with;
research/phase20/computational/phase20_reciprocal_attack.json tracks are
a=4,k=18/36/10/-30/-6 and a=2,k=-3/5/9/27/-7 only):
  * an independent direct-order recount of all admissible p <= 10^5:
    ord_p(4) and ord_p(6) recomputed by brute-force iterated
    multiplication (no factorisation of p-1, no sieve orders), and the
    resulting set compared with the main (factorisation-based)
    admissible set in that range;
  * a brute-force subrange (all admissible p <= brute_p_max, all
    primes q with p < q <= brute_q_max, direct pow(4,p,q) test, no AP
    filter) is compared with the AP hits in that box;
  * a deterministic sample of certified seeds is recomputed
    independently: trial-division primality (not the sieve),
    direct powmods, exact-integer divisibility (4^p - 6) % q for the
    sampled p, and a recomputed discrete log at the larger prime.

Prior knowledge (checked by direct powmod in this script and recorded
in the JSON): the repo already formalizes k = 6 witnesses
6611474 = 2*211*15667 in A(6) (Phase 9 `even_six_anchored_witness`,
ProofGen/Erdos479/Phase9DirectSeed.lean) and 10669 = 47*227 in A(6)
(odd, not of the form 2*p*q; SubclassClassification.lean, inside
`even_ne_zero_exists_two_gt_one_mem_A`).  Phase 11
(`Phase11DivisorSpectrum.lean`) has no k = 6 selfLog witness (only
k = -30, 36, -7, 7), but its generic `selfLog_two_mul_mem_A` theorem
applies to any k = 6 self-log-large pair found here.  Overlap between
this hunt's certified seeds and the pre-existing formalized witnesses
is flagged per seed in the JSON/MD; re-finding 6611474 here is a
cross-check of completeness, not a new witness.

Standard library only, deterministic (no randomness).  Exit code is
nonzero iff any internal verification fails.
"""
from __future__ import annotations

import argparse
import json
import math
import time
from pathlib import Path

BASE = 4
K = 6
DEFAULT_P_MAX = 1_000_000
DEFAULT_Q_MAX = 10_000_000
DEFAULT_BRUTE_P_MAX = 5000
DEFAULT_BRUTE_Q_MAX = 1_000_000
DEFAULT_DIRECT_RECOUNT_MAX = 100_000
DEFAULT_SAMPLE_MAX = 25
P_CHECKPOINTS = [1000, 10_000, 50_000, 100_000, 200_000, 500_000, 1_000_000]
Q_CHECKPOINTS = [100_000, 1_000_000, 10_000_000]

# Pre-existing formalized k=6 witnesses in the repo (see docstring).
# Keys are sorted (p, q) reciprocal pairs of the form n = 2*p*q.
KNOWN_FORMALIZED_2PQ = {
    (211, 15667): (
        "ProofGen/Erdos479/Phase9DirectSeed.lean:270-328 "
        "even_six_anchored_witness (6611474 = 2*211*15667 in A 6 via "
        "reciprocalTwo_mem_A); also research/phase9/computational/"
        "reciprocal_pair_deep_30k.json (k=6 even-anchored pair, "
        "ord4_p=105, a_p=22, e_q=211)"
    ),
}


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


def sieve_is_prime(n: int) -> bytearray:
    if n < 2:
        return bytearray(max(n + 1, 0))
    s = bytearray(b"\x01") * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(n) + 1):
        if s[i]:
            start = i * i
            s[start:n + 1:i] = b"\x00" * (((n - start) // i) + 1)
    return s


def trial_prime(n: int) -> bool:
    """Independent primality test by trial division (cross-checks only)."""
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    r = math.isqrt(n)
    f = 3
    while f <= r:
        if n % f == 0:
            return False
        f += 2
    return True


# ------------------------------------------------------------- small factoring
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


def totient_from_factorisation(d: int, fac: dict[int, int]) -> int:
    r = d
    for q in fac:
        r = r // q * (q - 1)
    return r


def order_mod_prime(a: int, p: int, fac_pminus1: dict[int, int]) -> int:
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
    if d <= 2048:
        val = 1
        for x in range(d):
            if val == target:
                return x
            val = val * base % mod
        return None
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


def discrete_log_base4(prime: int, primes_all: list[int]) -> tuple[int, int | None]:
    """Return (ord_prime(4), a) with 4^a == 6 (mod prime), a in [0, d)."""
    fac = factor_small(prime - 1, primes_all)
    d = order_mod_prime(BASE, prime, fac)
    return d, bsgs(BASE, K % prime, prime, d)


# ------------------------------------------------------------- admissible set
def compute_admissible(pmax: int, primes_all: list[int], failures: list[str]) -> list[dict]:
    adm: list[dict] = []
    primes_le = [p for p in primes_all if 2 < p <= pmax]
    for idx, p in enumerate(primes_le):
        if idx % 10000 == 0:
            print(f"  admissible: prime index {idx}/{len(primes_le)} "
                  f"(p={p}), found so far {len(adm)}", flush=True)
        if K % p == 0:
            continue
        fac = factor_small(p - 1, primes_all)
        d4 = order_mod_prime(BASE, p, fac)
        if order_mod_prime(K % p, p, fac) != d4:
            continue
        a = bsgs(BASE, K % p, p, d4)
        if a is None or pow(BASE, a, p) != K % p or math.gcd(a, d4) != 1:
            failures.append(
                f"a_p verification failed k={K} p={p} a={a} d={d4}")
            continue
        adm.append({"p": p, "d": d4, "a": a})
    return adm


def direct_order(a: int, p: int) -> int | None:
    """Multiplicative order of a mod p by iterated multiplication only.

    Fully independent of the factorisation-based order_mod_prime:
    multiply by a repeatedly until 1 is reached.  Assumes gcd(a, p) = 1.
    """
    a %= p
    if a == 1:
        return 1
    v = a
    d = 1
    while v != 1:
        v = v * a % p
        d += 1
        if d > p:  # cannot happen for a unit mod prime p; safety stop
            return None
    return d


def direct_recount(primes_all: list[int], bound: int,
                   main_adm: list[dict]) -> dict:
    """Independent recount of admissible p <= bound by direct orders."""
    t0 = time.time()
    direct_set: set[int] = set()
    checked = 0
    for p in primes_all:
        if p > bound:
            break
        if p <= 2:
            continue
        checked += 1
        if K % p == 0:  # p = 3 divides 6
            continue
        if direct_order(BASE, p) == direct_order(K % p, p):
            direct_set.add(p)
    main_set = {r["p"] for r in main_adm if r["p"] <= bound}
    mismatches = sorted(direct_set ^ main_set)
    return {
        "method": (
            "independent recount: for every odd prime p <= bound with "
            "p not dividing 6, ord_p(4) and ord_p(6) recomputed by "
            "brute-force iterated multiplication until 1 (no "
            "factorisation of p-1); p admissible iff the two direct "
            "orders are equal. Compared as sets with the main "
            "factorisation-based admissible enumeration in the same range"),
        "bound": bound,
        "odd_primes_checked": checked,
        "direct_admissible_count": len(direct_set),
        "main_admissible_count_in_range": len(main_set),
        "counts_match": len(direct_set) == len(main_set),
        "set_mismatch_count": len(mismatches),
        "mismatches_sample": mismatches[:20],
        "direct_admissible_ps_in_range": sorted(direct_set),
        "runtime_seconds": round(time.time() - t0, 3),
    }


# ------------------------------------------------------------- formalization sizes
def formalization_assessment(p: int, q: int, n: int,
                             selflog_large: dict | None) -> dict:
    """Size estimates only; no Lean kernel test is performed here.

    Direct-decide tiers for a hypothetical `decide` on (n : Int) | 2^n - 6,
    based on repo precedent (Phase 23/25 direct witnesses in A(-3) up to
    n = 395819 with set-options) and solely on n / digits of 2^n (the lead
    runs the actual kernel test):
      n <= 4*10^5: plausible (within precedent);
      4*10^5 < n <= 10^6: borderline, beyond precedent (soft wall ~10^6);
      n > 10^6: unlikely direct, use the pair route.
    The pair/self-log routes only need congruences modulo p and q,
    where binary powering costs O(log exponent) multiplications of
    numbers below max(p, q) <= 10^7 in the searched box.
    """
    digits = int(n * math.log10(2)) + 1  # approx. decimal digits of 2^n
    if n <= 400_000:
        direct_tier = "direct_decide_plausible_within_precedent"
        direct_note = (
            "n <= 4*10^5 and 2^n has only approx. "
            f"{digits} decimal digits at most; within the repo's "
            "direct-witness precedent (A(-3) witnesses up to 395819, "
            "Phase 23/25) a kernel `decide` on (n:Int) | 2^n-6 is "
            "plausible, but was not tested here (lead to test).")
    elif n <= 1_000_000:
        direct_tier = "direct_decide_borderline_beyond_precedent"
        direct_note = (
            "4*10^5 < n <= 10^6; beyond the 395819 direct precedent and "
            f"near the ~10^6 soft wall (2^n has approx. {digits} "
            "decimal digits). A kernel `decide` is borderline/risky; "
            "prefer the pair route. Not tested here.")
    else:
        direct_tier = "direct_decide_unlikely"
        direct_note = (
            "n > 10^6; 2^n has over ~301030 decimal digits. Direct "
            "kernel `decide` is unlikely to be practical; use the "
            "pair route. Not tested here.")
    out: dict = {
        "n": n,
        "approx_decimal_digits_of_2_pow_n": digits,
        "direct_decide_on_int_dvd_2_pow_n_sub_6": {
            "tier": direct_tier,
            "n_le_400000": n <= 400_000,
            "n_le_1000000": n <= 1_000_000,
            "assessment": direct_note,
            "lean_tested_here": False,
        },
        "pair_route_reciprocalTwo_mem_A": {
            "route": (
                "reciprocalTwo_mem_A (even k): odd primes p<q, "
                "(p:Int)|2^(2q)-6 and (q:Int)|2^(2p)-6, i.e. "
                "pow(4,q,p)==6%p and pow(4,p,q)==6%q, give 2pq in A(6)"),
            "max_modulus": max(p, q),
            "max_exponent_in_zmod_pow": max(p, q),
            "assessment": (
                "Plausible: ZMod powering is binary (O(log exponent) "
                f"multiplications modulo <={max(p, q)} here) and "
                "primality is by norm_num/decide; no huge integer "
                "2^n is formed. Not Lean-tested here (lead to test)."),
            "lean_tested_here": False,
        },
        "selflog_large_route_selfLog_two_mul_mem_A": None,
        "recommendation": (
            "Prefer the pair/self-log route over direct decide on "
            "(n:Int)|2^n-6; use direct decide only as a backup "
            "pending the lead's kernel test (plausible without "
            "testing only for n <= 4*10^5)."),
    }
    if selflog_large is not None:
        big_p = selflog_large["large_p"]
        big_a = selflog_large["a_p"]
        digits4 = int(big_p * math.log10(4)) + 1
        out["selflog_large_route_selfLog_two_mul_mem_A"] = {
            "route": (
                "selfLog_two_mul_mem_A (k:=6)(p:=large_p)(a:=a_p): "
                "(4:ZMod large_p)^a_p = 6 and (a_p:Int)|4^large_p-6 "
                "give 2*large_p*a_p in A(6) (Phase 11 theorem: needs "
                "Even 6, large_p prime > 2, a_p prime > 2, a_p < large_p, "
                "the two displayed hypotheses)"),
            "large_p": big_p,
            "a_p": big_a,
            "d_large_p": selflog_large.get("d_large_p"),
            "approx_decimal_digits_of_4_pow_large_p": digits4,
            "assessment": (
                "Plausible and smallest: the ZMod check has exponent "
                "a_p and modulus large_p, and the Int divisibility "
                "check forms 4^large_p (see digit estimate), both "
                "tiny for the seeds found with this shape. Not "
                "Lean-tested here (lead to test)."),
            "lean_tested_here": False,
        }
        out["recommendation"] = (
            "Prefer the self-log route selfLog_two_mul_mem_A above "
            "(exact (large_p, a_p) data given; Phase 11 generic "
            "theorem, no k=6 instance formalized yet unless flagged "
            "already_formalized below); direct decide is a backup "
            f"only ({direct_tier}), pending the lead's kernel test.")
    return out


# ------------------------------------------------------------- hit hunt (AP)
def hunt_hits(adm: list[dict], is_prime: bytearray, qmax: int,
              failures: list[str], t0: float) -> tuple[list[dict], dict]:
    hits: list[dict] = []
    ap_steps = 0
    prime_candidates = 0
    first_pow_pass = 0
    for idx, rec in enumerate(adm):
        if idx % 2000 == 0:
            print(f"  AP hunt: admissible {idx}/{len(adm)} (p={rec['p']}), "
                  f"hits so far {len(hits)} ({time.time() - t0:.1f}s)",
                  flush=True)
        p, d, a = rec["p"], rec["d"], rec["a"]
        if p >= qmax:
            continue  # no prime q with p < q <= qmax
        # smallest q > p with q == a (mod d)
        start = a
        if start <= p:
            start += d * ((p + 1 - start + d - 1) // d)
        step = d
        if d % 2 == 1:
            # odd d, start may be even; even terms > 2 are never prime.
            if start % 2 == 0:
                start += d
            step = 2 * d
        q = start
        kmod_p = K % p
        while q <= qmax:
            ap_steps += 1
            if is_prime[q]:
                prime_candidates += 1
                if pow(BASE, p, q) == K % q:
                    first_pow_pass += 1
                    recip = pow(BASE, q, p) == kmod_p
                    n = 2 * p * q
                    full_check = pow(2, n, n) == K % n
                    q_not_div_d = (d % q != 0)
                    q_cong_a = (q % d == a % d)
                    checks_ok = (recip and full_check and q_not_div_d
                                 and q_cong_a and q > p)
                    record = {
                        "p": p, "q": q, "n": n,
                        "d_p": d, "a_p": a,
                        "checks": {
                            "pow_4_p_mod_q_eq_6": True,
                            "pow_4_q_mod_p_eq_6": recip,
                            "pow_2_2pq_mod_2pq_eq_6": full_check,
                            "q_gt_p": q > p,
                            "q_not_divides_d_p": q_not_div_d,
                            "q_congruent_a_p_mod_d_p": q_cong_a,
                            "q_prime_sieve": bool(is_prime[q]),
                        },
                        "certified": bool(checks_ok),
                    }
                    if not checks_ok:
                        failures.append(
                            f"CERTIFICATION FAILED p={p} q={q} n={n} "
                            f"recip={recip} full_2pq={full_check} "
                            f"q_not_div_d={q_not_div_d} q_cong_a={q_cong_a}")
                    else:
                        hits.append(record)
            q += step
    stats = {
        "ap_steps_visited": ap_steps,
        "ap_prime_candidates_pow_tested": prime_candidates,
        "first_pow_pass_count": first_pow_pass,
        "certified_hit_count": len(hits),
    }
    return hits, stats


# ------------------------------------------------------------- self-log hunts
def hunt_self_log_prime(adm: list[dict]) -> list[dict]:
    """Admissible p with p | 4^p - 6; test the degenerate n = 2p."""
    out: list[dict] = []
    for rec in adm:
        p = rec["p"]
        if pow(BASE, p, p) == K % p:
            n2p = 2 * p
            out.append({
                "p": p, "d_p": rec["d"], "a_p": rec["a"],
                "p_divides_4powp_minus_6": True,
                "two_p_in_A6_direct_pow2_check": pow(2, n2p, n2p) == K % n2p,
                "p_in_A6_direct_pow2_check": pow(2, p, p) == K % p,
                "note": "degenerate 2p candidate, not a pq-seed",
            })
    return out


def hunt_prime_scans(primes_all: list[int], pmax: int) -> dict:
    """Direct scans over ALL odd primes p <= pmax with p not dividing 6.

    self-log primes: p | 4^p - 6 (then 2p tested directly);
    prime elements:  2^p == 6 (mod p).
    Both are empty for odd p by Fermat's little theorem (see docstring);
    the scans confirm this empirically in the box.
    """
    t0 = time.time()
    selflog: list[dict] = []
    prime_elems: list[dict] = []
    checked = 0
    for p in primes_all:
        if p > pmax:
            break
        if p <= 2 or K % p == 0:
            continue
        checked += 1
        if pow(BASE, p, p) == K % p:
            n2p = 2 * p
            selflog.append({
                "p": p,
                "p_divides_4powp_minus_6": True,
                "two_p_in_A6_direct_pow2_check": pow(2, n2p, n2p) == K % n2p,
                "p_in_A6_direct_pow2_check": pow(2, p, p) == K % p,
                "note": "self-log prime (all-odd-prime scan), not a pq-seed",
            })
        if pow(2, p, p) == K % p:
            prime_elems.append({
                "p": p,
                "p_in_A6_direct_pow2_check": True,
                "note": "odd prime element of A(6), not a pq-seed",
            })
    return {
        "odd_primes_checked_p_not_dvd_6_le_pmax": checked,
        "pmax": pmax,
        "self_log_prime_count": len(selflog),
        "self_log_prime_ps": [r["p"] for r in selflog],
        "self_log_primes": selflog,
        "prime_element_count": len(prime_elems),
        "prime_element_ps": [r["p"] for r in prime_elems],
        "prime_elements": prime_elems,
        "flt_note": (
            "For prime p not dividing 4, Fermat gives 4^p == 4 (mod p), "
            "so p | 4^p-6 iff p | 2; and 2^p == 2 (mod p), so an odd "
            "prime p in A(6) would need p | 4. Hence both lists are "
            "empty for every odd prime, in particular in this box; "
            "the direct scans above are the empirical confirmation"),
        "runtime_seconds": round(time.time() - t0, 3),
    }


def hunt_selflog_large_pairs(adm: list[dict], is_prime_p: bytearray,
                             failures: list[str]) -> list[dict]:
    """Admissible P with a_P prime, a_P < P, a_P | 4^P - 6.

    This is the Phase 11 selfLog_two_mul_mem_A shape.  Each such pair
    {a_P, P} is a reciprocal pair, also found by the AP hunt as a hit
    at p = a_P (the smaller prime is admissible in any reciprocal
    pair); these records are reported separately, not double-counted.
    """
    out: list[dict] = []
    for rec in adm:
        big_p, d, a = rec["p"], rec["d"], rec["a"]
        if a <= 2 or a >= big_p or a >= len(is_prime_p) or not is_prime_p[a]:
            continue
        if pow(BASE, big_p, a) == K % a:
            n = 2 * big_p * a
            full_check = pow(2, n, n) == K % n
            entry = {
                "large_p": big_p, "a_p": a, "d_large_p": d, "n": n,
                "pow_4_a_mod_large_p_eq_6": pow(BASE, a, big_p) == K % big_p,
                "pow_4_large_p_mod_a_eq_6": True,
                "pow_2_n_mod_n_eq_6": full_check,
                "certified_2pa_in_A6": bool(full_check),
                "corresponding_sorted_pair": [a, big_p],
            }
            known = KNOWN_FORMALIZED_2PQ.get((a, big_p))
            entry["already_formalized_in_repo"] = known
            if known is not None:
                entry["recommendation"] = (
                    f"ALREADY FORMALIZED in the repo: {known}. "
                    "No new formalization needed; re-finding it here "
                    "is a cross-check of the hunt, not a new witness.")
            if not full_check:
                failures.append(
                    f"SELFLOG-LARGE full check failed P={big_p} a={a} n={n}")
            out.append(entry)
    return out


# ------------------------------------------------------------- brute cross-check
def brute_crosscheck(adm: list[dict], primes_all: list[int], hits: list[dict],
                     brute_p_max: int, brute_q_max: int) -> dict:
    adm_small = {r["p"]: r for r in adm if r["p"] <= brute_p_max}
    primes_q = [q for q in primes_all if 3 <= q <= brute_q_max]
    brute_hits: set[tuple[int, int]] = set()
    pow_tests = 0
    for p, rec in adm_small.items():
        d, a = rec["d"], rec["a"]
        kmod_p_d = a % d
        for q in primes_q:
            if q <= p:
                continue
            pow_tests += 1
            if pow(BASE, p, q) == K % q and q % d == kmod_p_d and d % q != 0:
                brute_hits.add((p, q))
    # every brute candidate in the box must also pass the full checks
    full_failures = []
    for (p, q) in sorted(brute_hits):
        n = 2 * p * q
        if not (pow(BASE, q, p) == K % p and pow(2, n, n) == K % n):
            full_failures.append({"p": p, "q": q, "n": n})
    ap_hits = {(h["p"], h["q"]) for h in hits
               if h["p"] <= brute_p_max and h["q"] <= brute_q_max}
    mismatches = sorted(brute_hits ^ ap_hits)
    return {
        "brute_p_max": brute_p_max,
        "brute_q_max": brute_q_max,
        "admissible_p_checked": len(adm_small),
        "odd_prime_q_count_le_brute_q_max": len(primes_q),
        "direct_pow_tests": pow_tests,
        "direct_pow_test": "pow(4,p,q)==6%q for every admissible p<=brute_p_max "
                           "and every prime q with p<q<=brute_q_max, no AP filter",
        "brute_hit_count_in_box": len(brute_hits),
        "ap_hit_count_in_box": len(ap_hits),
        "mismatch_count": len(mismatches),
        "mismatches_sample": [{"p": p, "q": q} for p, q in mismatches[:10]],
        "brute_hits_in_box": [{"p": p, "q": q}
                              for p, q in sorted(brute_hits)],
        "brute_candidates_failing_full_reciprocal_or_2pq_check": full_failures,
        "brute_candidates_failing_full_check_count": len(full_failures),
    }


# ------------------------------------------------------------- independent sample
def independent_verify(p: int, q: int, primes_all: list[int]) -> dict:
    n = 2 * p * q
    exact_p = ((1 << (2 * p)) - K) % q == 0 if p <= 1_000_000 else None
    # recompute the discrete log at the larger prime q (informational:
    # a_q == p is the self-log-large shape, not required for validity)
    d_q, a_q = discrete_log_base4(q, primes_all)
    return {
        "p": p, "q": q, "n": n,
        "p_prime_trial_division": trial_prime(p),
        "q_prime_trial_division": trial_prime(q),
        "pow_4_p_mod_q_eq_6": pow(BASE, p, q) == K % q,
        "pow_4_q_mod_p_eq_6": pow(BASE, q, p) == K % p,
        "pow_2_2pq_mod_2pq_eq_6": pow(2, n, n) == K % n,
        "exact_4powp_minus_6_divisible_by_q": exact_p,
        "larger_prime_discrete_log_recomputed": {
            "q": q, "d_q": d_q, "a_q": a_q,
            "a_q_eq_p": a_q == p,
            "gcd_a_q_d_q": math.gcd(a_q, d_q) if a_q is not None else None,
            "pow_4_a_q_mod_q_eq_6": (
                pow(BASE, a_q, q) == K % q if a_q is not None else None),
            "ord_q_6_eq_d_q": order_mod_prime(
                K % q, q, factor_small(q - 1, primes_all)) == d_q,
        },
    }


def sample_hits(hits_sorted: list[dict], sample_max: int) -> list[dict]:
    """Deterministic evenly spaced sample (includes first and last)."""
    if len(hits_sorted) <= sample_max or sample_max <= 0:
        chosen = list(hits_sorted)
    elif sample_max == 1:
        chosen = [hits_sorted[0]]
    else:
        idxs = sorted({round(i * (len(hits_sorted) - 1) / (sample_max - 1))
                       for i in range(sample_max)})
        chosen = [hits_sorted[i] for i in idxs]
    return [{"p": h["p"], "q": h["q"]} for h in chosen]


# ------------------------------------------------------------- prior knowledge
def prior_knowledge_checks(hits: list[dict]) -> dict:
    """Direct-powmod re-verification of pre-existing k=6 witnesses."""
    hit_pairs = {(h["p"], h["q"]) for h in hits}
    # 6611474 = 2*211*15667 (Phase 9, form 2pq)
    p9, q9 = 211, 15667
    n9 = 2 * p9 * q9
    # 10669 = 47*227 (SubclassClassification, ODD form pq, not 2pq)
    o1, o2 = 47, 227
    n_odd = o1 * o2
    return {
        "note": (
            "Pre-existing k=6 witnesses found by grepping the repo for "
            "explicit 'in A 6' statements. Phase 11 "
            "(Phase11DivisorSpectrum.lean) contains NO k=6 selfLog "
            "witness: its selfLog_witness_* theorems are for "
            "k=-30 (3634), k=36 (1738), k=-7 (15) and k=7 (1727); "
            "only the generic theorem selfLog_two_mul_mem_A applies "
            "to k=6. The two explicit k=6 witnesses below are "
            "re-verified here by direct powmod and cross-referenced "
            "against this hunt's certified list."),
        "entries": [
            {
                "name": "even_six_anchored_witness",
                "source": ("ProofGen/Erdos479/Phase9DirectSeed.lean:270-328 "
                           "(theorem even_six_anchored_witness : "
                           "2 in A 6 /\\ 6611474 in A 6, via "
                           "reciprocalTwo_mem_A at (211, 15667))"),
                "n": n9, "p": p9, "q": q9, "form": "n = 2*p*q",
                "checks": {
                    "pow_4_p_mod_q_eq_6": pow(BASE, p9, q9) == K % q9,
                    "pow_4_q_mod_p_eq_6": pow(BASE, q9, p9) == K % p9,
                    "pow_2_2pq_mod_2pq_eq_6": pow(2, n9, n9) == K % n9,
                },
                "refound_in_this_hunt_as_certified_seed": (p9, q9) in hit_pairs,
                "status": (
                    "DUPLICATE of a formalized witness if refound: "
                    "re-finding is a completeness cross-check, not a "
                    "new result"),
            },
            {
                "name": "10669 odd witness (inside even_ne_zero_exists_two_gt_one_mem_A)",
                "source": ("ProofGen/Erdos479/SubclassClassification.lean:1321-1329 "
                           "(have h10669 : 10669 in A 6, used for k=6 in "
                           "even_ne_zero_exists_two_gt_one_mem_A)"),
                "n": n_odd, "factors": [o1, o2],
                "form": "n = p*q with p,q odd primes (NOT 2*p*q); outside this hunt's seed form",
                "checks": {
                    "pow_2_n_mod_n_eq_6": pow(2, n_odd, n_odd) == K % n_odd,
                    "n_is_composite_47_times_227": n_odd == 47 * 227,
                    "pow_2_2n_mod_2n_value": pow(2, 2 * n_odd, 2 * n_odd),
                    "pow_4_47_mod_227_value": pow(BASE, o1, o2),
                    "pow_4_227_mod_47_value": pow(BASE, o2, o1),
                    "note": ("2*47*227 = 21338 is NOT in A(6) (the "
                             "powmods above are 36, not 6, mod the "
                             "respective moduli): the pair (47,227) is "
                             "the k=36 seed pair and an odd k=6 "
                             "element only in the form 47*227; it must "
                             "not be conflated with a 2pq k=6 seed"),
                },
                "refound_in_this_hunt_as_certified_seed": False,
                "status": ("already formalized; different shape (odd pq) "
                           "from this hunt's 2pq seeds, reported for "
                           "completeness and to prevent conflation"),
            },
            {
                "name": "trivial even witness 2 in A 6 (and 1 in A 6)",
                "source": ("Phase 9 even_six_anchored_witness first "
                           "component (by decide); generic "
                           "two_mem_A_of_even"),
                "n": 2, "form": "n = 2",
                "checks": {
                    "pow_2_2_mod_2_eq_6_mod_2": pow(2, 2, 2) == K % 2,
                    "pow_2_1_mod_1_eq_6_mod_1": pow(2, 1, 1) == K % 1,
                },
                "refound_in_this_hunt_as_certified_seed": False,
                "status": "already formalized; not of the form 2*p*q with q>p",
            },
        ],
        "summary": (
            "Exactly one pre-existing formalized witness is of this "
            "hunt's form 2*p*q: 6611474 = 2*211*15667 (Phase 9). "
            "Whether it is refound is recorded per entry above and "
            "per certified seed (already_formalized_in_repo). "
            "10669 = 47*227 is formalized but odd-shaped, hence "
            "outside the 2pq hunt; it is not a prime element "
            "(10669 is composite) and there are no odd prime "
            "elements of A(6) at all (Fermat, see prime scans)."),
    }


# --------------------------------------------------------------------- main
def main() -> int:
    ap = argparse.ArgumentParser(
        description="Phase 27 seed hunt for k=6, base 4 (certified 2pq in A(6)).")
    ap.add_argument("--p-max", type=int, default=DEFAULT_P_MAX)
    ap.add_argument("--q-max", type=int, default=DEFAULT_Q_MAX)
    ap.add_argument("--brute-p-max", type=int, default=DEFAULT_BRUTE_P_MAX)
    ap.add_argument("--brute-q-max", type=int, default=DEFAULT_BRUTE_Q_MAX)
    ap.add_argument("--direct-recount-max", type=int,
                    default=DEFAULT_DIRECT_RECOUNT_MAX)
    ap.add_argument("--sample-max", type=int, default=DEFAULT_SAMPLE_MAX)
    ap.add_argument("--out", type=Path, default=None)
    args = ap.parse_args()

    pmax, qmax = args.p_max, args.q_max
    brute_p = min(args.brute_p_max, pmax)
    brute_q = min(args.brute_q_max, qmax)
    recount_max = min(args.direct_recount_max, pmax)
    script_dir = Path(__file__).resolve().parent
    out_path = args.out or (script_dir / "phase27_seed6.json")

    failures: list[str] = []
    t0 = time.time()
    print(f"Phase 27 seed hunt base={BASE} k={K}: p_max={pmax} q_max={qmax} "
          f"brute=({brute_p},{brute_q}) recount_max={recount_max} "
          f"sample_max={args.sample_max}", flush=True)

    primes_all = sieve_primes(max(pmax, qmax))
    is_prime = sieve_is_prime(qmax)
    is_prime_p = sieve_is_prime(pmax)
    print(f"primes up to {max(pmax, qmax)}: {len(primes_all)} "
          f"({time.time() - t0:.1f}s)", flush=True)

    adm = compute_admissible(pmax, primes_all, failures)
    print(f"admissible base4 k={K} p<={pmax}: {len(adm)} "
          f"({time.time() - t0:.1f}s)", flush=True)

    # S = sum 1/phi(d_p) over admissible p (Phase 20-style diagnostic;
    # no Phase 20 k=6 track exists for comparison)
    s_total = 0.0
    for r in adm:
        fac_d = factor_small(r["d"], primes_all)
        s_total += 1.0 / totient_from_factorisation(r["d"], fac_d)

    print("independent direct-order recount ...", flush=True)
    if recount_max >= 5:
        recount = direct_recount(primes_all, recount_max, adm)
    else:
        recount = {"method": "skipped (direct-recount-max < 5)",
                   "bound": recount_max, "set_mismatch_count": None,
                   "counts_match": None}
    if recount.get("set_mismatch_count"):
        failures.append(
            f"direct-recount set mismatch count {recount['set_mismatch_count']}: "
            f"{recount['mismatches_sample']}")
    print(f"direct recount <= {recount_max}: "
          f"direct={recount.get('direct_admissible_count')} "
          f"main={recount.get('main_admissible_count_in_range')} "
          f"mismatches={recount.get('set_mismatch_count')} "
          f"({time.time() - t0:.1f}s)", flush=True)

    hits, hunt_stats = hunt_hits(adm, is_prime, qmax, failures, t0)
    print(f"AP hunt done: {len(hits)} certified hits "
          f"({time.time() - t0:.1f}s)", flush=True)

    self_log_prime = hunt_self_log_prime(adm)
    print(f"self-log primes among admissible p|4^p-6: "
          f"{[r['p'] for r in self_log_prime]} ({time.time() - t0:.1f}s)",
          flush=True)

    prime_scans = hunt_prime_scans(primes_all, pmax)
    print(f"all-odd-prime scans: self-log "
          f"{prime_scans['self_log_prime_ps']}, prime elements "
          f"{prime_scans['prime_element_ps']} "
          f"({time.time() - t0:.1f}s)", flush=True)

    selflog_large = hunt_selflog_large_pairs(adm, is_prime_p, failures)
    print(f"self-log-large pairs (P,a_P): "
          f"{[(r['large_p'], r['a_p']) for r in selflog_large]} "
          f"({time.time() - t0:.1f}s)", flush=True)
    # map sorted pair -> selflog-large record (for formalization notes)
    selflog_by_pair = {
        tuple(r["corresponding_sorted_pair"]): r for r in selflog_large
    }

    hits_sorted = sorted(hits, key=lambda h: (h["n"], h["p"], h["q"]))

    print("brute-force cross-check (no AP filter) ...", flush=True)
    brute = brute_crosscheck(adm, primes_all, hits, brute_p, brute_q)
    if brute["mismatch_count"]:
        failures.append(
            f"brute/AP mismatch count {brute['mismatch_count']}")
    if brute["brute_candidates_failing_full_check_count"]:
        failures.append(
            "brute candidates failing full reciprocal/2pq check: "
            f"{brute['brute_candidates_failing_full_check_count']}")
    print(f"brute cross-check: {brute['direct_pow_tests']} pow tests, "
          f"{brute['mismatch_count']} mismatches "
          f"({time.time() - t0:.1f}s)", flush=True)

    sample_spec = sample_hits(hits_sorted, args.sample_max)
    sample_results = [independent_verify(s["p"], s["q"], primes_all)
                      for s in sample_spec]
    sample_all_ok = all(
        r["p_prime_trial_division"] and r["q_prime_trial_division"]
        and r["pow_4_p_mod_q_eq_6"] and r["pow_4_q_mod_p_eq_6"]
        and r["pow_2_2pq_mod_2pq_eq_6"]
        and (r["exact_4powp_minus_6_divisible_by_q"] is not False)
        for r in sample_results)
    if not sample_all_ok:
        failures.append("independent sample verification failed")
    print(f"independent sample: {len(sample_results)} seeds, "
          f"all_ok={sample_all_ok} ({time.time() - t0:.1f}s)", flush=True)

    prior = prior_knowledge_checks(hits)
    # sanity: prior 2pq entry must itself certify (it is a known seed)
    e9 = prior["entries"][0]
    if not all(e9["checks"].values()):
        failures.append(f"prior Phase 9 pair (211,15667) failed re-check: {e9['checks']}")
    e10669 = prior["entries"][1]
    if not e10669["checks"]["pow_2_n_mod_n_eq_6"]:
        failures.append("prior 10669 odd witness failed re-check")

    # checkpoints and density
    p_cps = sorted({c for c in P_CHECKPOINTS if c <= pmax} | {pmax})
    q_cps = sorted({c for c in Q_CHECKPOINTS if c <= qmax} | {qmax})
    adm_counts = {str(c): sum(1 for r in adm if r["p"] <= c) for c in p_cps}
    matrix = {}
    for pc in p_cps:
        row = {}
        for qc in q_cps:
            row[str(qc)] = sum(1 for h in hits
                               if h["p"] <= pc and h["q"] <= qc)
        matrix[str(pc)] = row
    distinct_p = len({h["p"] for h in hits})
    distinct_q = len({h["q"] for h in hits})
    distinct_n = len({h["n"] for h in hits})

    def seed_entry(h: dict) -> dict:
        sl = selflog_by_pair.get((h["p"], h["q"]))
        feas = formalization_assessment(h["p"], h["q"], h["n"], sl)
        known = KNOWN_FORMALIZED_2PQ.get((h["p"], h["q"]))
        if known is not None:
            feas["recommendation"] = (
                f"ALREADY FORMALIZED in the repo: {known}. No new "
                "formalization needed; re-finding it here is a "
                "completeness cross-check, not a new witness.")
        return {"p": h["p"], "q": h["q"], "n": h["n"],
                "d_p": h["d_p"], "a_p": h["a_p"], "checks": h["checks"],
                "certified": h["certified"],
                "already_formalized_in_repo": known,
                "formalization_feasibility": feas}

    payload = {
        "parameters": {
            "base": BASE, "k": K,
            "A_definition": "A(6) = {n>=1 : n | 2^n-6} = {n : 2^n == 6 (mod n)}",
            "p_max": pmax, "q_max": qmax,
            "achieved_bounds": (
                f"admissible p <= {pmax}; hit primes q with p < q <= {qmax} "
                "(defaults achieve the full p<=10^6, q<=10^7 box)"),
            "brute_p_max": brute_p, "brute_q_max": brute_q,
            "direct_recount_max": recount_max,
            "sample_max": args.sample_max,
            "deterministic": "no randomness used; standard library only",
            "hit_definition": (
                "admissible p (odd prime, p not dividing 6, "
                "ord_p(6)=ord_p(4)=d_p, 4^{a_p}==6 mod p, "
                "gcd(a_p,d_p)=1), prime q with p<q<=q_max, "
                "q not dividing d_p, q | 4^p-6, q == a_p (mod d_p)"),
            "certified_seed_definition": (
                "n=2*p*q with (p,q) a hit and direct powmod checks "
                "pow(4,p,q)==6%q, pow(4,q,p)==6%p, "
                "pow(2,2*p*q,2*p*q)==6%(2*p*q) all true; "
                "hence n in A(6). Only such seeds are recorded."),
            "method": (
                "admissible enumeration (sieve, orders via "
                "factorisations of p-1, BSGS/direct discrete log for "
                "a_p base 4); hit hunt by stepping primes q>p in the "
                "progression q==a_p (mod d_p) and testing "
                "pow(4,p,q)==6%q (odd terms only when d_p is odd); "
                "every first-pow pass is then certified by the "
                "reciprocal powmod pow(4,q,p)==6%p and the full "
                "pow(2,2pq,2pq) check. Checkpoint counts at smaller "
                "Qu are counts of the same deterministic hit set with "
                "q<=Qu, i.e. exactly what a staged run to Qu finds. "
                "This covers every unordered reciprocal pair {r,s} "
                "with r<s, s<=q_max and r<=p_max: 4^s==6 (mod r) "
                "gives a_r==s (mod d_r), and gcd(s,d_r)=1 (s prime "
                "> d_r) gives gcd(a_r,d_r)=1, so r is admissible "
                "and is enumerated; the larger prime need not be "
                "admissible for the hit, though for the seeds found "
                "with the self-log-large shape it too is admissible "
                "with a_q = p (reported separately)"),
            "cross_validation_note": (
                "No Phase 20 k=6 track exists (phase20 tracks: "
                "a=4,k=18/36/10/-30/-6; a=2,k=-3/5/9/27/-7), so "
                "admissible counts are validated instead by (i) the "
                "independent direct-order recount for p <= 10^5 "
                "(see run_info.direct_recount) and (ii) the "
                "brute-force completeness sub-box p<=5000, q<=10^6 "
                "with direct pow tests and no AP filter (expected "
                "0 mismatches; see run_info.brute_crosscheck)"),
            "formalization_tier_definition": (
                "Direct-decide tiers are size estimates in "
                "formalization_assessment(): n<=4*10^5 plausible "
                "within repo precedent (direct A(-3) witnesses up "
                "to 395819); 4*10^5<n<=10^6 borderline beyond "
                "precedent; n>10^6 unlikely direct, use pair route. "
                "Pair route = reciprocalTwo_mem_A with the two ZMod "
                "congruences; self-log-large route = "
                "selfLog_two_mul_mem_A (k:=6)(p:=large_p)(a:=a_p) "
                "with exact (large_p, a_p, d_large_p) data where "
                "available. No Lean kernel test is performed by "
                "this script"),
            "p_checkpoints": p_cps, "q_checkpoints": q_cps,
        },
        "run_info": {
            "runtime_seconds": round(time.time() - t0, 3),
            "inconsistencies": len(failures),
            "failure_notes_sample": failures[:50],
            "hunt_stats": hunt_stats,
            "admissible_count_total": len(adm),
            "admissible_counts_by_checkpoint": adm_counts,
            "S_sum_inv_phi_d_p_over_admissible_le_pmax": s_total,
            "direct_recount": recount,
            "brute_crosscheck": brute,
            "independent_sample": {
                "sample_size": len(sample_results),
                "all_ok": sample_all_ok,
                "results": sample_results,
            },
        },
        "prior_knowledge_overlap": prior,
        "self_log_prime": {
            "definition": ("admissible p with p | 4^p-6 (direct pow "
                           "test); the degenerate candidate n=2p is "
                           "then tested directly. Not a pq-seed. "
                           "Additionally scanned over ALL odd primes "
                           "p <= p_max with p not dividing 6 "
                           "(all_odd_prime_scan below); by Fermat "
                           "4^p == 4 (mod p) both scans are empty "
                           "for every odd prime"),
            "count_among_admissible": len(self_log_prime),
            "ps_among_admissible": [r["p"] for r in self_log_prime],
            "details_among_admissible": self_log_prime,
            "all_odd_prime_scan": prime_scans,
        },
        "selflog_large_pairs": {
            "definition": ("admissible large P with a_P prime, "
                           "a_P < P, a_P | 4^P-6 (Phase 11 "
                           "selfLog_two_mul_mem_A shape); each entry "
                           "is the same reciprocal pair as one "
                           "certified pq-seed, listed here for the "
                           "formalization route, not double-counted"),
            "count": len(selflog_large),
            "details": selflog_large,
        },
        "certified_seeds": {
            "count": len(hits),
            "distinct_n_count": distinct_n,
            "distinct_p_count": distinct_p,
            "distinct_q_count": distinct_q,
            "smallest_n": hits_sorted[0]["n"] if hits_sorted else None,
            "largest_n": hits_sorted[-1]["n"] if hits_sorted else None,
            "smallest_20_by_n": [seed_entry(h) for h in hits_sorted[:20]],
            "largest_20_by_n": [seed_entry(h) for h in hits_sorted[-20:]],
            "all_seeds_sorted_by_n": [seed_entry(h) for h in hits_sorted],
        },
        "checkpoints": {
            "admissible_counts_by_p_checkpoint": adm_counts,
            "hit_counts_matrix_p_rows_q_cols": matrix,
            "density": {
                "hits_per_admissible_p": (len(hits) / len(adm)) if adm else None,
                "admissible_count_total_le_pmax": len(adm),
                "hits_per_ap_prime_candidate_tested": (
                    len(hits) / hunt_stats["ap_prime_candidates_pow_tested"]
                    if hunt_stats["ap_prime_candidates_pow_tested"] else None),
                "distinct_p_with_at_least_one_hit": distinct_p,
                "note": ("density denominators are the searched "
                         "admissible p (<=p_max) and the AP prime "
                         "candidates actually pow-tested (p<=p_max, "
                         "p<q<=q_max, q==a_p mod d_p); not a density "
                         "over all integers"),
            },
        },
        "conclusion": {
            "certified_seed_count_in_box": len(hits),
            "scope": (
                f"admissible p <= {pmax}, prime hits q with "
                f"p<q<={qmax}; each listed seed is individually "
                "certified by direct powmod. Absence of hits beyond "
                "q_max (or p beyond p_max) proves nothing."),
            "interpretation": (
                "A certified seed n=2pq is one finite element of "
                "A(6). It is NOT a proof of infinitude of A(6), "
                "nor of hits at larger p or q."),
            "self_log_prime_ps_among_admissible": [r["p"] for r in self_log_prime],
            "self_log_prime_ps_all_odd_primes_le_pmax": prime_scans["self_log_prime_ps"],
            "prime_element_ps_le_pmax": prime_scans["prime_element_ps"],
            "selflog_large_pairs_P_a": [[r["large_p"], r["a_p"]]
                                        for r in selflog_large],
            "refound_prior_formalized_2pq_pairs": sorted(
                [list(pr) for pr in KNOWN_FORMALIZED_2PQ
                 if pr in {(h["p"], h["q"]) for h in hits}]),
        },
    }

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(payload, indent=1) + "\n", encoding="utf-8")
    print(f"JSON written to {out_path} ({time.time() - t0:.1f}s total)",
          flush=True)
    print(f"inconsistencies: {len(failures)}", flush=True)
    print(f"certified seeds: {len(hits)}; smallest few by n: "
          f"{[(h['p'], h['q'], h['n']) for h in hits_sorted[:5]]}", flush=True)
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
