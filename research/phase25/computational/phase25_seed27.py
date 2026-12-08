#!/usr/bin/env python3
"""Phase 25 (S1) seed hunt for k = 27, base 2 (odd track).

A(27) = {n >= 1 : n | 2^n - 27} = {n : 2^n == 27 (mod n)}.

Admissible primes (Phase 18 `admissibleTwoPrimes`, base-2 track):
odd primes p not dividing 27 (p != 3) with ord_p(27) = ord_p(2).
Put d_p = ord_p(2) and a_p in [0, d_p) with 2^{a_p} == 27 (mod p)
(then gcd(a_p, d_p) = 1).

A *hit* at admissible p is a prime q with p < q <= Q, q not dividing
d_p, q | 2^p - 27, and q == a_p (mod d_p).  Because d_p <= p-1 < q
the condition q not dividing d_p is automatic.  The congruence gives
2^q == 2^{a_p} == 27 (mod p), i.e. p | 2^q - 27, so (p, q) is a
reciprocal pair and n = p*q in A(27) (the odd-k pair theorem is
`trackF_pair_mem_A`: (q:Z) | 2^p - k and (p:Z) | 2^q - k give
p*q in A k, for any k).  For every candidate hit this script
verifies by direct powmod that

    pow(2, p, q) == 27 % q,  pow(2, q, p) == 27 % p,
    pow(2, p*q, p*q) == 27 % (p*q),

and certifies n = p*q in A(27) only when all checks pass.

Method (adapted from phase23_seed_hunt.py for base 2 / k=-3, and
phase24_seed36.py for the formalization-size block): sieve, orders
from factorisations of p-1, BSGS discrete logs for a_p.  Hits are
found by stepping q through the arithmetic progression
q == a_p (mod d_p) above p instead of testing every prime q; every
prime in that progression is then tested with the first powmod
above.  Only odd terms are stepped through when d_p is odd (even
terms > 2 are not prime), which does not change the prime set
reached.

Also hunted: prime (self-log) seeds: admissible p with
p | 2^p - 27 directly (for prime p this is exactly p in A(27));
for such p the script also tests p*p in A(27) directly.
(Note: by Fermat 2^p == 2 (mod p), so p | 2^p - 27 iff p | 25,
i.e. p = 5 is the only possible prime seed; the script still
tests every admissible p directly.)

Cross-validation:
  * admissible records for k=27, p <= 500000 are compared record by
    record with research/phase18/.../phase18_smoothness_two.json
    (10310 records, `per_k["27"]`);
  * admissible counts at the Phase 20 checkpoints
    (1000, 10000, 50000, 100000, 200000, 500000, 1000000) and
    S = sum 1/phi(d_p) are compared with
    research/phase20/computational/phase20_reciprocal_attack.json,
    track a=2,k=27 (19448 at 10^6; that JSON stores counts/sums
    per track but no per-prime records, so no record-by-record
    comparison is possible there);
  * a brute-force subrange (all admissible p <= brute_p_max, all
    primes q with p < q <= brute_q_max, direct pow test, no AP
    filter) is compared with the AP hits in that box;
  * a deterministic sample of certified seeds is recomputed
    independently: trial-division primality (not the sieve),
    direct powmods, exact-integer divisibility (2^p - 27) % q
    for the sampled p, and the discrete log at q recomputed.

Formalization feasibility (size estimates only, no Lean test here):
direct kernel `decide` on (n:Z) | 2^n - 27 is tiered by n against
the Phase 23 precedent (witnesses at n = 917, 3223, 62911, 326329,
395819 in Phase23HTAD.lean, all with
`set_option exponentiation.threshold 1000000` and
`set_option maxRecDepth 100000`), the Phase 24 S3 scratch evidence
(pair route: ZMod decides with exponent ~10^6-10^7 and modulus
~10^7 exit 0 via binary npow; direct 21338 in A(36) fails without
the set-options and succeeds with them -- a soft wall at ~10^6),
and the exact pair congruences (p, q, residues).  The pair route
for odd k is `trackF_pair_mem_A` (TrackFAnalyticDynamics.lean),
already used for the k=27 witness 174934013 = 11213*15601 in
Phase9DirectSeed.lean (`gap_twenty_seven_second_witness`).

Standard library only, deterministic (no randomness).  Exit code is
nonzero iff any internal verification fails.
"""
from __future__ import annotations

import argparse
import json
import math
import time
from pathlib import Path

BASE = 2
K = 27
DEFAULT_P_MAX = 1_000_000
DEFAULT_Q_MAX = 10_000_000
DEFAULT_BRUTE_P_MAX = 5000
DEFAULT_BRUTE_Q_MAX = 1_000_000
DEFAULT_SAMPLE_MAX = 25
DEFAULT_DIRECT_D_LIMIT = 2048
P_CHECKPOINTS = [1000, 5000, 10_000, 50_000, 100_000, 200_000, 500_000, 1_000_000]
Q_CHECKPOINTS = [100_000, 1_000_000, 10_000_000]
# Already-formalized reciprocal pairs for k=27 (informational only;
# certification here is by direct powmod regardless):
# Phase9DirectSeed.lean `gap_twenty_seven_second_witness`.
KNOWN_FORMALIZED_PAIRS = {
    (11213, 15601): (
        "ProofGen/Erdos479/Phase9DirectSeed.lean: "
        "gap_twenty_seven_second_witness (174934013 = 11213*15601 in A 27 "
        "via trackF_pair_mem_A)"
    ),
}
KNOWN_FORMALIZED_PRIMES = {
    5: (
        "ProofGen/Erdos479/Phase9DirectSeed.lean: "
        "gap_twenty_seven_second_witness (5 in A 27 by decide)"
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


def discrete_log_at_prime(prime: int, primes_all: list[int]) -> tuple[int, int | None]:
    """Return (ord_prime(2), a) with 2^a == 27 (mod prime), a in [0, d),
    or a=None if 27 is not in the subgroup generated by 2."""
    fac = factor_small(prime - 1, primes_all)
    d = order_mod_prime(BASE, prime, fac)
    return d, bsgs(BASE, K % prime, prime, d)


# ------------------------------------------------------------- admissible set
def compute_admissible(pmax: int, primes_all: list[int],
                       failures: list[str]) -> list[dict]:
    adm: list[dict] = []
    primes_le = [p for p in primes_all if 2 < p <= pmax]
    for idx, p in enumerate(primes_le):
        if idx % 10000 == 0:
            print(f"  admissible: prime index {idx}/{len(primes_le)} "
                  f"(p={p}), found so far {len(adm)}", flush=True)
        if K % p == 0:
            continue
        fac = factor_small(p - 1, primes_all)
        d2 = order_mod_prime(BASE, p, fac)
        if order_mod_prime(K % p, p, fac) != d2:
            continue
        a = bsgs(BASE, K % p, p, d2)
        if a is None or pow(BASE, a, p) != K % p or math.gcd(a, d2) != 1:
            failures.append(
                f"a_p verification failed k={K} p={p} a={a} d={d2}")
            continue
        adm.append({"p": p, "d": d2, "a": a})
    return adm


# ------------------------------------------------------------- formalization sizes
def formalization_assessment(p: int, q: int, n: int, d_p: int, a_p: int) -> dict:
    """Size estimates only; no Lean kernel test is performed here.

    Direct-decide tiers (hypothetical `decide` on (n:Int) | 2^n - 27,
    with the Phase 23 `set_option`s):
      n <= 400000: plausible by Phase 23 precedent (repo witnesses
        up to 395819 = 101*3919 in A(-3), Phase23HTAD.lean, proved
        by exactly that pattern);
      400000 < n <= 10^6: borderline beyond precedent (soft wall
        at ~10^6 per Phase 24 S3 sec. 4.3: direct 21338 in A(36)
        failed without the options, succeeded with them);
      n > 10^6: unlikely direct (2^n has >~301030 decimal digits);
        use the pair route.
    The pair route only needs ZMod congruences modulo p and q with
    exponents q and p (<= 10^7 and <= 10^6 in the searched box);
    binary npow costs O(log exponent) multiplications of numbers
    below max(p,q)^2 <= 10^14.  Phase 24 S3 scratch evidence:
    (4:ZMod 9999991)^10000000 and (4:ZMod 999983)^10000000 by
    `decide` both exit 0, and an end-to-end pair proof
    (21338 in A 36 via reciprocalTwo_mem_A) exit 0 -- i.e. the
    kernel `decide` work at hunt scale is negligible.  For odd
    k=27 the pair theorem is `trackF_pair_mem_A` (any k),
    already used for 174934013 = 11213*15601 in Phase 9.
    """
    digits = int(n * math.log10(2)) + 1  # approx. decimal digits of 2^n
    if n <= 400_000:
        direct_tier = "direct_decide_plausible_by_phase23_precedent"
        direct_note = (
            "n <= 4*10^5, the range of the Phase 23 direct witnesses "
            "(917, 3223, 62911, 326329, 395819 in A(-3), "
            "Phase23HTAD.lean:475-498, each "
            "`<by norm_num, by decide>` under "
            "set_option exponentiation.threshold 1000000 / "
            "maxRecDepth 100000). A kernel decide on "
            "(n:Int) | 2^n-27 is therefore plausible here, but was "
            "not tested here (lead to test).")
    elif n <= 1_000_000:
        direct_tier = "direct_decide_borderline_beyond_precedent"
        direct_note = (
            "4*10^5 < n <= 10^6: beyond the largest Phase 23 direct "
            "witness (395819) and at the soft wall identified in "
            "Phase 24 S3 sec. 4.3 (direct decide failed without "
            "set-options even at n=21338, succeeded with both). "
            "Treat direct decide as risky/backup only; prefer the "
            "pair route. Not tested here.")
    else:
        direct_tier = "direct_decide_unlikely_use_pair_route"
        direct_note = (
            "n > 10^6: 2^n has over ~301030 decimal digits (approx. "
            f"{digits} here). Direct kernel decide is unlikely to "
            "be practical (Phase 24 S3 sec. 4.3: at hunt max the "
            "direct intermediate is astronomically large -- binary "
            "npow compresses exponent depth, not output size); "
            "use the pair route. Not tested here.")
    already = KNOWN_FORMALIZED_PAIRS.get((p, q))
    pair = {
        "route": (
            "trackF_pair_mem_A (TrackFAnalyticDynamics.lean:183-209, "
            "any k incl. odd 27): Nat.Prime p, Nat.Prime q, p != q, "
            "(q:Int) | 2^p-27, (p:Int) | 2^q-27  ==>  p*q in A 27"),
        "exact_congruence_data": {
            "p": p, "q": q, "n": n, "d_p": d_p, "a_p": a_p,
            "q_congruent_a_p_mod_d_p": q % d_p == a_p % d_p,
            "pow_2_p_mod_q": pow(BASE, p, q),
            "pow_2_p_mod_q_eq_27_mod_q": pow(BASE, p, q) == K % q,
            "pow_2_q_mod_p": pow(BASE, q, p),
            "pow_2_q_mod_p_eq_27_mod_p": pow(BASE, q, p) == K % p,
            "zmod_congruence_mod_q": f"(2 : ZMod {q})^{p} = {K % q}",
            "zmod_congruence_mod_p": f"(2 : ZMod {p})^{q} = {K % p}",
        },
        "max_modulus": max(p, q),
        "max_exponent_in_zmod_pow": max(p, q),
        "assessment": (
            "Plausible and uniform for every seed in the box: ZMod "
            "powering is binary (O(log exponent) multiplications "
            "modulo <=max(p,q) <= 10^7 here, intermediate numbers "
            "<= modulus^2 <= 10^14) and primality is by norm_num. "
            "Phase 24 S3 scratch (PHASE24_HTAD_REDTEAM.md sec. 4.2, "
            "App. A): (4:ZMod 9999991)^999983, "
            "(4:ZMod 9999991)^10000000, "
            "(4:ZMod 999983)^10000000 all by `decide` exit 0, and "
            "an end-to-end pair proof via the even-k analogue "
            "reciprocalTwo_mem_A exit 0. Not Lean-tested here for "
            "this seed (lead to test)."),
        "lean_tested_here": False,
        "already_formalized_in_repo": already,
    }
    if already is not None:
        recommendation = (
            "ALREADY FORMALIZED in the repo via the pair route: "
            f"{already}. No new formalization needed; re-finding it "
            "here is a cross-check of the hunt, not a new witness.")
    elif n <= 400_000:
        recommendation = (
            "Lead should formalize via the pair route "
            "trackF_pair_mem_A as primary (two tiny ZMod decides "
            "modulo p and q, norm_num primality, no set-options "
            "needed -- the Phase 24 S3 recommended pattern, and "
            "the pattern already used for "
            "174934013 = 11213*15601 in Phase 9). Direct decide on "
            "(n:Int) | 2^n-27 is a plausible backup/cross-check "
            f"only ({direct_tier}); it was not kernel-tested here.")
    else:
        recommendation = (
            "Lead must formalize via the pair route "
            "trackF_pair_mem_A (the only plausible route at this "
            f"size: {direct_tier}). Do not attempt direct decide "
            "on (n:Int) | 2^n-27 as the primary route.")
    return {
        "n": n,
        "approx_decimal_digits_of_2_pow_n": digits,
        "direct_decide_on_int_dvd_2_pow_n_sub_27": {
            "tier": direct_tier,
            "n_le_400000": n <= 400_000,
            "n_le_1_000_000": n <= 1_000_000,
            "assessment": direct_note,
            "lean_tested_here": False,
        },
        "pair_route_trackF_pair_mem_A": pair,
        "recommendation": recommendation,
    }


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
                    n = p * q
                    pq_check = pow(BASE, n, n) == K % n
                    q_not_div_d = (d % q != 0)
                    q_cong_a = (q % d == a % d)
                    checks_ok = (recip and pq_check and q_not_div_d
                                 and q_cong_a and q > p)
                    record = {
                        "p": p, "q": q, "n": n,
                        "d_p": d, "a_p": a,
                        "checks": {
                            "pow_2_p_mod_q_eq_27": True,
                            "pow_2_q_mod_p_eq_27": recip,
                            "pow_2_pq_mod_pq_eq_27": pq_check,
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
                            f"recip={recip} pq={pq_check} "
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


# ------------------------------------------------------------- self-log hunt
def hunt_self_log(adm: list[dict]) -> list[dict]:
    out: list[dict] = []
    for rec in adm:
        p = rec["p"]
        divides = pow(BASE, p, p) == K % p
        if divides:
            pp = p * p
            out.append({
                "p": p, "d_p": rec["d"], "a_p": rec["a"],
                "p_divides_2powp_minus_27": True,
                "p_in_A27": True,  # n=p: p | 2^p - 27
                "p_squared_in_A27": pow(BASE, pp, pp) == K % pp,
                "already_formalized_in_repo": KNOWN_FORMALIZED_PRIMES.get(p),
            })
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
        for q in primes_q:
            if q <= p:
                continue
            pow_tests += 1
            if pow(BASE, p, q) == K % q and q % d == a % d and d % q != 0:
                brute_hits.add((p, q))
    # every brute candidate in the box must also pass the full checks
    full_failures = []
    for (p, q) in sorted(brute_hits):
        n = p * q
        if not (pow(BASE, q, p) == K % p and pow(BASE, n, n) == K % n):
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
        "direct_pow_test": "pow(2,p,q)==27%q for every admissible "
                           "p<=brute_p_max and every prime q with "
                           "p<q<=brute_q_max, no AP filter",
        "brute_hit_count_in_box": len(brute_hits),
        "ap_hit_count_in_box": len(ap_hits),
        "mismatch_count": len(mismatches),
        "mismatches_sample": [{"p": p, "q": q} for p, q in mismatches[:10]],
        "brute_hits_in_box": [{"p": p, "q": q}
                               for p, q in sorted(brute_hits)],
        "brute_candidates_failing_full_reciprocal_or_pq_check": full_failures,
        "brute_candidates_failing_full_check_count": len(full_failures),
    }


# ------------------------------------------------------------- independent sample
def independent_verify(p: int, q: int, primes_all: list[int]) -> dict:
    n = p * q
    exact_p = ((1 << p) - K) % q == 0 if p <= 1_000_000 else None
    d_q, a_q = discrete_log_at_prime(q, primes_all)
    return {
        "p": p, "q": q, "n": n,
        "p_prime_trial_division": trial_prime(p),
        "q_prime_trial_division": trial_prime(q),
        "pow_2_p_mod_q_eq_27": pow(BASE, p, q) == K % q,
        "pow_2_q_mod_p_eq_27": pow(BASE, q, p) == K % p,
        "pow_2_pq_mod_pq_eq_27": pow(BASE, n, n) == K % n,
        "exact_2powp_minus_27_divisible_by_q": exact_p,
        "larger_prime_discrete_log_recomputed": {
            "q": q, "d_q": d_q, "a_q": a_q,
            "a_q_eq_p": a_q == p,
            "gcd_a_q_d_q": math.gcd(a_q, d_q) if a_q is not None else None,
            "pow_2_a_q_mod_q_eq_27": (
                pow(BASE, a_q, q) == K % q if a_q is not None else None),
            "ord_q_27_eq_d_q": order_mod_prime(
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


# ------------------------------------------------------------- Phase18 comparison
def phase18_comparison(adm: list[dict], phase18_path: Path | None,
                       pmax: int) -> dict:
    display_path = None
    if phase18_path is not None:
        try:
            display_path = str(phase18_path.resolve().relative_to(
                Path(__file__).resolve().parents[3]))
        except ValueError:
            display_path = str(phase18_path)
    result: dict = {"path": display_path, "available": False}
    if phase18_path is None or not phase18_path.exists():
        return result
    data = json.loads(phase18_path.read_text(encoding="utf-8"))
    summ = data["per_k"][str(K)]["summary"]
    records18 = data["per_k"][str(K)]["records"]
    bound = int(summ["p_bound"])
    # compare on the intersection of the searched range and Phase 18's range
    eff_bound = min(bound, pmax)
    ours = [(r["p"], r["d"], r["a"]) for r in adm if r["p"] <= eff_bound]
    theirs = [(r["p"], r["d_p"], r["a_p"]) for r in records18
              if r["p"] <= eff_bound]
    first_mismatch = None
    if ours != theirs:
        for i, (o, t) in enumerate(zip(ours, theirs)):
            if o != t:
                first_mismatch = {"index": i, "ours": o, "phase18": t}
                break
        if first_mismatch is None:
            first_mismatch = {"index": min(len(ours), len(theirs)),
                              "ours_len": len(ours), "phase18_len": len(theirs)}
    result.update({
        "available": True,
        "phase18_p_bound": bound,
        "phase18_admissible_count": int(summ["admissible_count"]),
        "comparison_bound": eff_bound,
        "phase18_admissible_count_le_comparison_bound": len(theirs),
        "our_admissible_count_le_comparison_bound": len(ours),
        "counts_match": len(ours) == len(theirs),
        "full_phase18_count_match_when_pmax_ge_bound": (
            len(ours) == int(summ["admissible_count"])
            if pmax >= bound else None),
        "records_match_exactly": ours == theirs,
        "first_mismatch": first_mismatch,
    })
    return result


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
                    "track": "a=2,k=27"}
    if phase20_path is None or not phase20_path.exists():
        return result
    data = json.loads(phase20_path.read_text(encoding="utf-8"))
    track = data["tracks"]["a=2,k=27"]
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
            "checkpoints (adm_count, S, R) for a=2,k=27 but no "
            "per-prime (p,d_p,a_p) records; comparison is therefore "
            "counts at shared checkpoints plus S, not record-by-record. "
            "Record-by-record comparison is supplied by Phase 18 up "
            "to 500000 (see phase18_comparison)."),
    })
    return result


# --------------------------------------------------------------------- main
def main() -> int:
    ap = argparse.ArgumentParser(
        description="Phase 25 seed hunt for k=27, base 2 (certified pq in A(27)).")
    ap.add_argument("--p-max", type=int, default=DEFAULT_P_MAX)
    ap.add_argument("--q-max", type=int, default=DEFAULT_Q_MAX)
    ap.add_argument("--brute-p-max", type=int, default=DEFAULT_BRUTE_P_MAX)
    ap.add_argument("--brute-q-max", type=int, default=DEFAULT_BRUTE_Q_MAX)
    ap.add_argument("--sample-max", type=int, default=DEFAULT_SAMPLE_MAX)
    ap.add_argument("--out", type=Path, default=None)
    ap.add_argument("--phase18-json", type=Path, default=None)
    ap.add_argument("--phase20-json", type=Path, default=None)
    args = ap.parse_args()

    pmax, qmax = args.p_max, args.q_max
    brute_p = min(args.brute_p_max, pmax)
    brute_q = min(args.brute_q_max, qmax)
    script_dir = Path(__file__).resolve().parent
    out_path = args.out or (script_dir / "phase25_seed27.json")
    phase18_path = args.phase18_json or (
        script_dir.parents[1] / "phase18" / "computational"
        / "phase18_smoothness_two.json")
    phase20_path = args.phase20_json or (
        script_dir.parents[1] / "phase20" / "computational"
        / "phase20_reciprocal_attack.json")

    failures: list[str] = []
    t0 = time.time()
    print(f"Phase 25 seed hunt base={BASE} k={K}: p_max={pmax} q_max={qmax} "
          f"brute=({brute_p},{brute_q}) sample_max={args.sample_max}",
          flush=True)

    primes_all = sieve_primes(max(pmax, qmax))
    is_prime = sieve_is_prime(qmax)
    print(f"primes up to {max(pmax, qmax)}: {len(primes_all)} "
          f"({time.time() - t0:.1f}s)", flush=True)

    adm = compute_admissible(pmax, primes_all, failures)
    print(f"admissible base2 k={K} p<={pmax}: {len(adm)} "
          f"({time.time() - t0:.1f}s)", flush=True)

    hits, hunt_stats = hunt_hits(adm, is_prime, qmax, failures, t0)
    print(f"AP hunt done: {len(hits)} certified hits "
          f"({time.time() - t0:.1f}s)", flush=True)

    self_log = hunt_self_log(adm)
    print(f"self-log p|2^p-27: {[r['p'] for r in self_log]} "
          f"({time.time() - t0:.1f}s)", flush=True)

    hits_sorted = sorted(hits, key=lambda h: (h["n"], h["p"], h["q"]))

    print("brute-force cross-check (no AP filter) ...", flush=True)
    brute = brute_crosscheck(adm, primes_all, hits, brute_p, brute_q)
    if brute["mismatch_count"]:
        failures.append(
            f"brute/AP mismatch count {brute['mismatch_count']}")
    if brute["brute_candidates_failing_full_check_count"]:
        failures.append(
            "brute candidates failing full reciprocal/pq check: "
            f"{brute['brute_candidates_failing_full_check_count']}")
    print(f"brute cross-check: {brute['direct_pow_tests']} pow tests, "
          f"{brute['mismatch_count']} mismatches "
          f"({time.time() - t0:.1f}s)", flush=True)

    comp18 = phase18_comparison(adm, phase18_path if phase18_path.exists()
                                else None, pmax)
    if comp18.get("available"):
        if not comp18["counts_match"] or not comp18["records_match_exactly"]:
            failures.append(f"Phase18 admissible comparison mismatch: {comp18}")
        print(f"Phase18 comparison: ours<={comp18['comparison_bound']}="
              f"{comp18['our_admissible_count_le_comparison_bound']} vs "
              f"phase18<={comp18['comparison_bound']}="
              f"{comp18['phase18_admissible_count_le_comparison_bound']} "
              f"(phase18 total<={comp18['phase18_p_bound']}: "
              f"{comp18['phase18_admissible_count']}), "
              f"records_match={comp18['records_match_exactly']}", flush=True)
    else:
        print("Phase18 JSON not found; comparison unavailable", flush=True)

    comp20 = phase20_comparison(adm, phase20_path if phase20_path.exists()
                                else None, pmax, primes_all)
    if comp20.get("available"):
        if not comp20["counts_match_at_all_shared_checkpoints"]:
            failures.append(f"Phase20 admissible count mismatch: {comp20}")
        if (comp20["S_abs_diff"] is not None and comp20["S_abs_diff"] > 1e-9):
            failures.append(f"Phase20 S mismatch: diff={comp20['S_abs_diff']}")
        print(f"Phase20 comparison: counts_match="
              f"{comp20['counts_match_at_all_shared_checkpoints']} "
              f"at checkpoints "
              f"{sorted(comp20['admissible_counts_ours_by_checkpoint'])}; "
              f"ours<={comp20['comparison_bound']}="
              f"{comp20['admissible_counts_ours_by_checkpoint'].get(str(comp20['comparison_bound']), '(no cp)')}, "
              f"phase20 total<={comp20['phase20_xmax']}: "
              f"{comp20['phase20_admissible_count_total']}, "
              f"S diff={comp20['S_abs_diff']}", flush=True)
    else:
        print("Phase20 JSON not found; comparison unavailable", flush=True)

    sample_spec = sample_hits(hits_sorted, args.sample_max)
    sample_results = [independent_verify(s["p"], s["q"], primes_all)
                      for s in sample_spec]
    sample_all_ok = all(
        r["p_prime_trial_division"] and r["q_prime_trial_division"]
        and r["pow_2_p_mod_q_eq_27"] and r["pow_2_q_mod_p_eq_27"]
        and r["pow_2_pq_mod_pq_eq_27"]
        and (r["exact_2powp_minus_27_divisible_by_q"] is not False)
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

    def seed_entry(h: dict) -> dict:
        return {"p": h["p"], "q": h["q"], "n": h["n"],
                "d_p": h["d_p"], "a_p": h["a_p"], "checks": h["checks"],
                "certified": h["certified"],
                "formalization_feasibility": formalization_assessment(
                    h["p"], h["q"], h["n"], h["d_p"], h["a_p"])}

    payload = {
        "parameters": {
            "base": BASE, "k": K,
            "A_definition": "A(27) = {n>=1 : n | 2^n-27} = {n : 2^n == 27 (mod n)}",
            "p_max": pmax, "q_max": qmax,
            "achieved_bounds": (
                f"admissible p <= {pmax}; hit primes q with p < q <= {qmax} "
                "(defaults achieve the full p<=10^6, q<=10^7 box)"),
            "brute_p_max": brute_p, "brute_q_max": brute_q,
            "sample_max": args.sample_max,
            "deterministic": "no randomness used; standard library only",
            "hit_definition": (
                "admissible p (odd prime, p not dividing 27, "
                "ord_p(27)=ord_p(2)=d_p, 2^{a_p}==27 mod p, "
                "gcd(a_p,d_p)=1), prime q with p<q<=q_max, "
                "q not dividing d_p, q | 2^p-27, q == a_p (mod d_p)"),
            "certified_seed_definition": (
                "n=p*q with (p,q) a hit and direct powmod checks "
                "pow(2,p,q)==27%q, pow(2,q,p)==27%p, "
                "pow(2,p*q,p*q)==27%(p*q) all true; hence n in A(27). "
                "Only such seeds are recorded."),
            "method": (
                "admissible enumeration as in Phase 18 (sieve, orders via "
                "factorisations of p-1, BSGS/direct discrete log for a_p); "
                "hit hunt by stepping primes q>p in the progression "
                "q==a_p (mod d_p) and testing pow(2,p,q)==27%q (odd terms "
                "only when d_p is odd); every first-pow pass is then "
                "certified by the reciprocal and pq powmods. Checkpoint "
                "counts at smaller Q are counts of the same deterministic "
                "hit set with q<=Q, i.e. exactly what a staged run to that "
                "Q finds. This also covers every unordered reciprocal pair "
                "{r,s} with r<s, s<=q_max and r<=p_max: 2^s==27 (mod r) "
                "gives a_r==s (mod d_r), and gcd(s,d_r)=1 (s prime > d_r) "
                "gives gcd(a_r,d_r)=1, so r is admissible and is enumerated; "
                "the larger prime need not be admissible"),
            "formalization_tier_definition": (
                "Direct-decide tiers are size estimates in "
                "formalization_assessment(): n<=4*10^5 plausible by "
                "Phase 23 precedent (direct witnesses up to 395819 "
                "with set-options); 4*10^5<n<=10^6 borderline beyond "
                "precedent (soft wall ~10^6, Phase 24 S3 sec. 4.3); "
                "n>10^6 unlikely direct, use pair route. Pair route "
                "= trackF_pair_mem_A with the two ZMod congruences "
                "(2:ZMod q)^p = 27%q and (2:ZMod p)^q = 27%p "
                "(binary npow; Phase 24 S3 scratch evidence at "
                "exponent/modulus ~10^6-10^7). No Lean kernel test "
                "is performed by this script"),
            "p_checkpoints": p_cps, "q_checkpoints": q_cps,
        },
        "run_info": {
            "runtime_seconds": round(time.time() - t0, 3),
            "inconsistencies": len(failures),
            "failure_notes_sample": failures[:50],
            "hunt_stats": hunt_stats,
            "admissible_count_total": len(adm),
            "admissible_counts_by_checkpoint": adm_counts,
            "phase18_comparison": comp18,
            "phase20_comparison": comp20,
            "brute_crosscheck": brute,
            "independent_sample": {
                "sample_size": len(sample_results),
                "all_ok": sample_all_ok,
                "results": sample_results,
            },
        },
        "self_log": {
            "definition": ("admissible p with p | 2^p-27 (direct pow "
                           "test); for prime p this is exactly p in "
                           "A(27). p^2 in A(27) is also tested "
                           "directly. Prime seeds are reported "
                           "separately and are not pq-seeds. (By "
                           "Fermat, 2^p == 2 mod p, so p | 2^p-27 "
                           "iff p | 25, i.e. p=5 is the only "
                           "possible prime seed.)"),
            "count": len(self_log),
            "ps": [r["p"] for r in self_log],
            "details": self_log,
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
                "hits_per_ap_prime_candidate_tested": (
                    len(hits) / hunt_stats["ap_prime_candidates_pow_tested"]
                    if hunt_stats["ap_prime_candidates_pow_tested"] else None),
                "distinct_p_with_at_least_one_hit": distinct_p,
                "note": ("density denominators are the searched admissible "
                         "p (<=p_max) and the AP prime candidates actually "
                         "pow-tested (p<=p_max, p<q<=q_max, q==a_p mod d_p); "
                         "not a density over all integers"),
            },
        },
        "conclusion": {
            "certified_seed_count_in_box": len(hits),
            "scope": (
                f"admissible p <= {pmax}, prime hits q with p<q<={qmax}; "
                "each listed seed is individually certified by direct "
                "powmod. Absence of hits beyond q_max (or p beyond p_max) "
                "proves nothing."),
            "interpretation": (
                "A certified seed n=p*q is one finite element of A(27). "
                "It is NOT a proof of infinitude of A(27), nor of hits at "
                "larger p or q."),
            "self_log_ps": [r["p"] for r in self_log],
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
