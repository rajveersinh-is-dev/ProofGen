#!/usr/bin/env python3
"""Phase 24 (S1) seed hunt for k = 36, base 4.

A(36) = {n >= 1 : n | 2^n - 36} = {n : 2^n == 36 (mod n)}.

Admissible primes (base-4 track, Phase 20 track a=4,k=36): odd primes p
not dividing 36 with ord_p(36) = ord_p(4).  Put d_p = ord_p(4) and
a_p in [0, d_p) with 4^{a_p} == 36 (mod p) (then gcd(a_p, d_p) = 1).

A *hit* at admissible p is a prime q with p < q <= Q, q not dividing
d_p, q | 4^p - 36, and q == a_p (mod d_p).  Because d_p <= p-1 < q the
condition q not dividing d_p is automatic.  The congruence gives
4^q == 4^{a_p} == 36 (mod p), i.e. p | 4^q - 36, so (p, q) is a
reciprocal pair in base 4, and n = 2*p*q in A(36) by the even-k
construction (cf. Phase 9 `reciprocalTwo_mem_A` and Phase 11
`selfLog_two_mul_mem_A` patterns).  For every candidate hit this script
verifies by direct powmod that

    pow(4, p, q) == 36 % q,  pow(4, q, p) == 36 % p,
    pow(2, 2*p*q, 2*p*q) == 36 % (2*p*q),

and certifies n = 2*p*q in A(36) only when all checks pass.

Method (adapted from phase23_seed_hunt.py for base 2 / k=-3): sieve,
orders from factorisations of p-1, BSGS discrete logs for a_p.  Hits are
found by stepping q through the arithmetic progression q == a_p
(mod d_p) above p instead of testing every prime q; every prime in that
progression is then tested with the first powmod above.  Only odd terms
are stepped through when d_p is odd (even terms > 2 are not prime),
which does not change the prime set reached.

Also hunted, reported separately and never counted as pq-seeds:
  * self-log primes: admissible p with p | 4^p - 36 (direct test); for
    such p the degenerate candidate n = 2*p is tested directly.
  * large-orientation self-log pairs: admissible P > a_P with a_P prime
    and a_P | 4^P - 36.  These are the Phase 11 `selfLog_two_mul_mem_A`
    shape; when they occur they correspond to one of the reciprocal
    pq-seeds already found (with the smaller prime as the hit's p).

Cross-validation:
  * admissible counts at p <= 1000, 10000, 50000, 100000, 200000,
    500000, 1000000 and S = sum 1/phi(d_p) are compared with
    research/phase20/computational/phase20_reciprocal_attack.json,
    track a=4,k=36 (that JSON contains counts/sums, not per-prime
    records, so no record-by-record comparison is possible there);
  * a brute-force subrange (all admissible p <= brute_p_max, all
    primes q with p < q <= brute_q_max, direct pow(4,p,q) test, no AP
    filter) is compared with the AP hits in that box;
  * a deterministic sample of certified seeds is recomputed
    independently: trial-division primality (not the sieve),
    direct powmods, exact-integer divisibility (4^p - 36) % q for the
    sampled p, and a recomputed discrete log at the larger prime.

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
K = 36
DEFAULT_P_MAX = 1_000_000
DEFAULT_Q_MAX = 10_000_000
DEFAULT_BRUTE_P_MAX = 5000
DEFAULT_BRUTE_Q_MAX = 1_000_000
DEFAULT_SAMPLE_MAX = 25
P_CHECKPOINTS = [1000, 10_000, 50_000, 100_000, 200_000, 500_000, 1_000_000]
Q_CHECKPOINTS = [100_000, 1_000_000, 10_000_000]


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
    """Return (ord_prime(4), a) with 4^a == 36 (mod prime), a in [0, d)."""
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


# ------------------------------------------------------------- formalization sizes
def formalization_assessment(p: int, q: int, n: int,
                             selflog_large: dict | None) -> dict:
    """Size estimates only; no Lean kernel test is performed here.

    Tiers for a hypothetical direct `decide` on (n : Int) | 2^n - 36,
    based solely on n and the decimal size of 2^n (the lead runs the
    actual kernel test):
      n <= 10^4: high plausibility; n <= 10^5: moderate;
      n <= 10^6: borderline;        n > 10^6: unlikely.
    The pair/self-log routes only need congruences modulo p and q,
    where binary powering costs O(log exponent) multiplications of
    numbers below max(p, q) <= 10^7 in the searched box.
    """
    digits = int(n * math.log10(2)) + 1  # approx. decimal digits of 2^n
    if n <= 10_000:
        direct_tier = "direct_decide_plausible_high"
        direct_note = (
            "n <= 10^4 and 2^n has only a few thousand decimal digits; "
            "a kernel `decide` on (n:Int) | 2^n-36 is plausible, but "
            "was not tested here (lead to test).")
    elif n <= 100_000:
        direct_tier = "direct_decide_plausible_moderate"
        direct_note = (
            f"10^4 < n <= 10^5; 2^n has approx. {digits} decimal "
            "digits here. A kernel `decide` may work with GMP-backed "
            "Nat arithmetic but is not assured; treat as a backup "
            "only unless the lead's kernel test passes. "
            "Not tested here.")
    elif n <= 1_000_000:
        direct_tier = "direct_decide_borderline"
        direct_note = (
            "10^5 < n <= 10^6; 2^n has up to ~301030 decimal digits. "
            "Direct kernel `decide` is borderline/risky; prefer the "
            "pair route. Not tested here.")
    else:
        direct_tier = "direct_decide_unlikely"
        direct_note = (
            "n > 10^6; 2^n has over ~301030 decimal digits. Direct "
            "kernel `decide` is unlikely to be practical; use the "
            "pair route. Not tested here.")
    out: dict = {
        "n": n,
        "approx_decimal_digits_of_2_pow_n": digits,
        "direct_decide_on_int_dvd_2_pow_n_sub_36": {
            "tier": direct_tier,
            "n_le_1_000_000": n <= 1_000_000,
            "assessment": direct_note,
            "lean_tested_here": False,
        },
        "pair_route_reciprocalTwo_mem_A": {
            "route": (
                "reciprocalTwo_mem_A (even k): odd primes p<q, "
                "(p:Int)|2^(2q)-36 and (q:Int)|2^(2p)-36, i.e. "
                "pow(4,q,p)==36%p and pow(4,p,q)==36%q, give 2pq in A(36)"),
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
            "(n:Int)|2^n-36; use direct decide only as a backup "
            "pending the lead's kernel test."),
    }
    if selflog_large is not None:
        big_p = selflog_large["large_p"]
        big_a = selflog_large["a_p"]
        digits4 = int(big_p * math.log10(4)) + 1
        out["selflog_large_route_selfLog_two_mul_mem_A"] = {
            "route": (
                "selfLog_two_mul_mem_A (k:=36)(p:=large_p)(a:=a_p): "
                "(4:ZMod large_p)^a_p = 36 and (a_p:Int)|4^large_p-36 "
                "give 2*large_p*a_p in A(36)"),
            "large_p": big_p,
            "a_p": big_a,
            "approx_decimal_digits_of_4_pow_large_p": digits4,
            "assessment": (
                "Plausible and smallest: the ZMod check has exponent "
                "a_p and modulus large_p, and the Int divisibility "
                "check forms 4^large_p (see digit estimate), both "
                "tiny for the seeds found. Not Lean-tested here "
                "(lead to test)."),
            "lean_tested_here": False,
        }
        out["recommendation"] = (
            "Prefer the self-log route selfLog_two_mul_mem_A above "
            "(same shape as the existing Phase 11 witness for "
            "1738 = 2*79*11); direct decide on (n:Int)|2^n-36 is a "
            f"backup only ({direct_tier}), pending the lead's "
            "kernel test.")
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
                            "pow_4_p_mod_q_eq_36": True,
                            "pow_4_q_mod_p_eq_36": recip,
                            "pow_2_2pq_mod_2pq_eq_36": full_check,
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
    """Admissible p with p | 4^p - 36; test the degenerate n = 2p."""
    out: list[dict] = []
    for rec in adm:
        p = rec["p"]
        if pow(BASE, p, p) == K % p:
            n2p = 2 * p
            out.append({
                "p": p, "d_p": rec["d"], "a_p": rec["a"],
                "p_divides_4powp_minus_36": True,
                "two_p_in_A36_direct_pow2_check": pow(2, n2p, n2p) == K % n2p,
                "p_in_A36_direct_pow2_check": pow(2, p, p) == K % p,
                "note": "degenerate 2p candidate, not a pq-seed",
            })
    return out


def hunt_selflog_large_pairs(adm: list[dict], is_prime_p: bytearray,
                             failures: list[str]) -> list[dict]:
    """Admissible P with a_P prime, a_P < P, a_P | 4^P - 36.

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
                "pow_4_a_mod_large_p_eq_36": pow(BASE, a, big_p) == K % big_p,
                "pow_4_large_p_mod_a_eq_36": True,
                "pow_2_n_mod_n_eq_36": full_check,
                "certified_2pa_in_A36": bool(full_check),
                "corresponding_sorted_pair": [a, big_p],
            }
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
        "direct_pow_test": "pow(4,p,q)==36%q for every admissible p<=brute_p_max "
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
        "pow_4_p_mod_q_eq_36": pow(BASE, p, q) == K % q,
        "pow_4_q_mod_p_eq_36": pow(BASE, q, p) == K % p,
        "pow_2_2pq_mod_2pq_eq_36": pow(2, n, n) == K % n,
        "exact_4powp_minus_36_divisible_by_q": exact_p,
        "larger_prime_discrete_log_recomputed": {
            "q": q, "d_q": d_q, "a_q": a_q,
            "a_q_eq_p": a_q == p,
            "gcd_a_q_d_q": math.gcd(a_q, d_q) if a_q is not None else None,
            "pow_4_a_q_mod_q_eq_36": (
                pow(BASE, a_q, q) == K % q if a_q is not None else None),
            "ord_q_36_eq_d_q": order_mod_prime(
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


# ------------------------------------------------------------- Phase20 comparison
def phase20_comparison(adm: list[dict], phase20_path: Path | None,
                       pmax: int, primes_all: list[int]) -> dict:
    display_path = None
    if phase20_path is not None:
        try:
            display_path = str(phase20_path.resolve().relative_to(
                Path(__file__).resolve().parents[3]))
        except ValueError:
            display_path = str(phase20_path)
    result: dict = {"path": display_path, "available": False,
                    "track": "a=4,k=36"}
    if phase20_path is None or not phase20_path.exists():
        return result
    data = json.loads(phase20_path.read_text(encoding="utf-8"))
    track = data["tracks"]["a=4,k=36"]
    bound = int(data["meta"]["xmax"])
    eff_bound = min(bound, pmax)
    theirs_CP = {int(c["X"]): int(c["adm_count"]) for c in track["checkpoints"]
                 if int(c["X"]) <= eff_bound}
    ours_counts = {str(x): sum(1 for r in adm if r["p"] <= x)
                   for x in sorted(theirs_CP)}
    theirs_counts = {str(x): theirs_CP[x] for x in sorted(theirs_CP)}
    counts_match = ours_counts == theirs_counts
    # S = sum 1/phi(d_p) over admissible p <= eff_bound
    s_ours = 0.0
    for r in adm:
        if r["p"] <= eff_bound:
            fac_d = factor_small(r["d"], primes_all)
            phi_d = totient_from_factorisation(r["d"], fac_d)
            s_ours += 1.0 / phi_d
    if eff_bound == bound:
        s_theirs = float(track["final"]["S"])
    else:
        s_theirs = next((float(c["S_sum_inv_phi"]) for c in track["checkpoints"]
                         if int(c["X"]) == eff_bound), None)
    result.update({
        "available": True,
        "phase20_xmax": bound,
        "phase20_admissible_count_total": int(track["final"]["adm_count"]),
        "phase20_S_total": float(track["final"]["S"]),
        "comparison_bound": eff_bound,
        "admissible_counts_ours_by_checkpoint": ours_counts,
        "admissible_counts_phase20_by_checkpoint": theirs_counts,
        "counts_match_at_all_shared_checkpoints": counts_match,
        "our_S_at_comparison_bound": s_ours,
        "phase20_S_at_comparison_bound": s_theirs,
        "S_abs_diff": (abs(s_ours - s_theirs) if s_theirs is not None else None),
        "per_record_comparison_available": False,
        "per_record_note": (
            "phase20_reciprocal_attack.json stores per-track "
            "checkpoints (adm_count, S, R) for a=4,k=36 but no "
            "per-prime (p,d_p,a_p) records; comparison is therefore "
            "counts at shared checkpoints plus S, not record-by-record"),
    })
    return result


# --------------------------------------------------------------------- main
def main() -> int:
    ap = argparse.ArgumentParser(
        description="Phase 24 seed hunt for k=36, base 4 (certified 2pq in A(36)).")
    ap.add_argument("--p-max", type=int, default=DEFAULT_P_MAX)
    ap.add_argument("--q-max", type=int, default=DEFAULT_Q_MAX)
    ap.add_argument("--brute-p-max", type=int, default=DEFAULT_BRUTE_P_MAX)
    ap.add_argument("--brute-q-max", type=int, default=DEFAULT_BRUTE_Q_MAX)
    ap.add_argument("--sample-max", type=int, default=DEFAULT_SAMPLE_MAX)
    ap.add_argument("--out", type=Path, default=None)
    ap.add_argument("--phase20-json", type=Path, default=None)
    args = ap.parse_args()

    pmax, qmax = args.p_max, args.q_max
    brute_p = min(args.brute_p_max, pmax)
    brute_q = min(args.brute_q_max, qmax)
    script_dir = Path(__file__).resolve().parent
    out_path = args.out or (script_dir / "phase24_seed36.json")
    phase20_path = args.phase20_json or (
        script_dir.parents[1] / "phase20" / "computational"
        / "phase20_reciprocal_attack.json")

    failures: list[str] = []
    t0 = time.time()
    print(f"Phase 24 seed hunt base={BASE} k={K}: p_max={pmax} q_max={qmax} "
          f"brute=({brute_p},{brute_q}) sample_max={args.sample_max}",
          flush=True)

    primes_all = sieve_primes(max(pmax, qmax))
    is_prime = sieve_is_prime(qmax)
    is_prime_p = sieve_is_prime(pmax)
    print(f"primes up to {max(pmax, qmax)}: {len(primes_all)} "
          f"({time.time() - t0:.1f}s)", flush=True)

    adm = compute_admissible(pmax, primes_all, failures)
    print(f"admissible base4 k={K} p<={pmax}: {len(adm)} "
          f"({time.time() - t0:.1f}s)", flush=True)

    hits, hunt_stats = hunt_hits(adm, is_prime, qmax, failures, t0)
    print(f"AP hunt done: {len(hits)} certified hits "
          f"({time.time() - t0:.1f}s)", flush=True)

    self_log_prime = hunt_self_log_prime(adm)
    print(f"self-log primes p|4^p-36: {[r['p'] for r in self_log_prime]} "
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

    comp = phase20_comparison(adm, phase20_path if phase20_path.exists()
                              else None, pmax, primes_all)
    if comp.get("available"):
        if not comp["counts_match_at_all_shared_checkpoints"]:
            failures.append(f"Phase20 admissible count mismatch: {comp}")
        if (comp["S_abs_diff"] is not None and comp["S_abs_diff"] > 1e-9):
            failures.append(f"Phase20 S mismatch: diff={comp['S_abs_diff']}")
        print(f"Phase20 comparison: counts_match="
              f"{comp['counts_match_at_all_shared_checkpoints']} "
              f"at checkpoints {sorted(comp['admissible_counts_ours_by_checkpoint'])}; "
              f"ours<={comp['comparison_bound']}="
              f"{comp['admissible_counts_ours_by_checkpoint'].get(str(comp['comparison_bound']), '(no cp)')}, "
              f"phase20 total<={comp['phase20_xmax']}: "
              f"{comp['phase20_admissible_count_total']}, "
              f"S diff={comp['S_abs_diff']}", flush=True)
    else:
        print("Phase20 JSON not found; comparison unavailable", flush=True)

    sample_spec = sample_hits(hits_sorted, args.sample_max)
    sample_results = [independent_verify(s["p"], s["q"], primes_all)
                      for s in sample_spec]
    sample_all_ok = all(
        r["p_prime_trial_division"] and r["q_prime_trial_division"]
        and r["pow_4_p_mod_q_eq_36"] and r["pow_4_q_mod_p_eq_36"]
        and r["pow_2_2pq_mod_2pq_eq_36"]
        and (r["exact_4powp_minus_36_divisible_by_q"] is not False)
        for r in sample_results)
    if not sample_all_ok:
        failures.append("independent sample verification failed")
    print(f"independent sample: {len(sample_results)} seeds, "
          f"all_ok={sample_all_ok} ({time.time() - t0:.1f}s)", flush=True)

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
    ref_adm_count = (comp["phase20_admissible_count_total"]
                     if comp.get("available") else len(adm))

    def seed_entry(h: dict) -> dict:
        sl = selflog_by_pair.get((h["p"], h["q"]))
        return {"p": h["p"], "q": h["q"], "n": h["n"],
                "d_p": h["d_p"], "a_p": h["a_p"], "checks": h["checks"],
                "certified": h["certified"],
                "formalization_feasibility": formalization_assessment(
                    h["p"], h["q"], h["n"], sl)}

    payload = {
        "parameters": {
            "base": BASE, "k": K,
            "A_definition": "A(36) = {n>=1 : n | 2^n-36} = {n : 2^n == 36 (mod n)}",
            "p_max": pmax, "q_max": qmax,
            "achieved_bounds": (
                f"admissible p <= {pmax}; hit primes q with p < q <= {qmax} "
                "(defaults achieve the full p<=10^6, q<=10^7 box)"),
            "brute_p_max": brute_p, "brute_q_max": brute_q,
            "sample_max": args.sample_max,
            "deterministic": "no randomness used; standard library only",
            "hit_definition": (
                "admissible p (odd prime, p not dividing 36, "
                "ord_p(36)=ord_p(4)=d_p, 4^{a_p}==36 mod p, "
                "gcd(a_p,d_p)=1), prime q with p<q<=q_max, "
                "q not dividing d_p, q | 4^p-36, q == a_p (mod d_p)"),
            "certified_seed_definition": (
                "n=2*p*q with (p,q) a hit and direct powmod checks "
                "pow(4,p,q)==36%q, pow(4,q,p)==36%p, "
                "pow(2,2*p*q,2*p*q)==36%(2*p*q) all true; "
                "hence n in A(36). Only such seeds are recorded."),
            "method": (
                "admissible enumeration (sieve, orders via "
                "factorisations of p-1, BSGS/direct discrete log for "
                "a_p base 4); hit hunt by stepping primes q>p in the "
                "progression q==a_p (mod d_p) and testing "
                "pow(4,p,q)==36%q (odd terms only when d_p is odd); "
                "every first-pow pass is then certified by the "
                "reciprocal powmod pow(4,q,p)==36%p and the full "
                "pow(2,2pq,2pq) check. Checkpoint counts at smaller "
                "Qu are counts of the same deterministic hit set with "
                "q<=Qu, i.e. exactly what a staged run to Qu finds. "
                "This covers every unordered reciprocal pair {r,s} "
                "with r<s, s<=q_max and r<=p_max: 4^s==36 (mod r) "
                "gives a_r==s (mod d_r), and gcd(s,d_r)=1 (s prime "
                "> d_r) gives gcd(a_r,d_r)=1, so r is admissible "
                "and is enumerated; the larger prime need not be "
                "admissible for the hit, though for the seeds found "
                "it too is admissible with a_q = p (self-log-large "
                "shape, reported separately)"),
            "formalization_tier_definition": (
                "Direct-decide tiers are size estimates in "
                "formalization_assessment() (n<=10^4 high, <=10^5 "
                "moderate, <=10^6 borderline, else unlikely); no "
                "Lean kernel test is performed by this script"),
            "p_checkpoints": p_cps, "q_checkpoints": q_cps,
        },
        "run_info": {
            "runtime_seconds": round(time.time() - t0, 3),
            "inconsistencies": len(failures),
            "failure_notes_sample": failures[:50],
            "hunt_stats": hunt_stats,
            "admissible_count_total": len(adm),
            "admissible_counts_by_checkpoint": adm_counts,
            "phase20_comparison": comp,
            "brute_crosscheck": brute,
            "independent_sample": {
                "sample_size": len(sample_results),
                "all_ok": sample_all_ok,
                "results": sample_results,
            },
        },
        "self_log_prime": {
            "definition": ("admissible p with p | 4^p-36 (direct pow "
                           "test); the degenerate candidate n=2p is "
                           "then tested directly. Not a pq-seed."),
            "count": len(self_log_prime),
            "ps": [r["p"] for r in self_log_prime],
            "details": self_log_prime,
        },
        "selflog_large_pairs": {
            "definition": ("admissible large P with a_P prime, "
                           "a_P < P, a_P | 4^P-36 (Phase 11 "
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
                "hits_per_reference_admissible_31267": (
                    len(hits) / ref_adm_count if ref_adm_count else None),
                "reference_admissible_count": ref_adm_count,
                "hits_per_ap_prime_candidate_tested": (
                    len(hits) / hunt_stats["ap_prime_candidates_pow_tested"]
                    if hunt_stats["ap_prime_candidates_pow_tested"] else None),
                "distinct_p_with_at_least_one_hit": distinct_p,
                "note": ("density denominators are the searched "
                         "admissible p (<=p_max; 31267 at p_max=10^6 "
                         "per Phase 20) and the AP prime candidates "
                         "actually pow-tested (p<=p_max, p<q<=q_max, "
                         "q==a_p mod d_p); not a density over all "
                         "integers"),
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
                "A(36). It is NOT a proof of infinitude of A(36), "
                "nor of hits at larger p or q."),
            "self_log_prime_ps": [r["p"] for r in self_log_prime],
            "selflog_large_pairs_P_a": [[r["large_p"], r["a_p"]]
                                        for r in selflog_large],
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
