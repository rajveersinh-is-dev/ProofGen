#!/usr/bin/env python3
"""Phase 23 (S1) seed hunt for k = -3, base 2.

A(-3) = {n >= 1 : n | 2^n + 3}  (here 2^n - k with k = -3).

Admissible primes (Phase 18, admissibleTwoPrimes): odd primes p not
dividing k with ord_p(k) = ord_p(2).  Put d_p = ord_p(2) and
a_p in [0, d_p) with 2^{a_p} == k (mod p) (then gcd(a_p, d_p) = 1).

A *hit* at admissible p is a prime q with p < q <= Q, q not dividing
d_p, q | 2^p - k, and q == a_p (mod d_p).  Because d_p < p < q the
condition q not dividing d_p is automatic.  The congruence gives
2^q == 2^{a_p} == k (mod p), i.e. p | 2^q - k, so (p, q) is a
reciprocal pair.  For every candidate hit this script verifies by
direct powmod that

    pow(2, p, q) == k % q,  pow(2, q, p) == k % p,
    pow(2, p*q, p*q) == k % (p*q),

and certifies n = p*q in A(-3) only when all checks pass.

Method (adapted from phase18_smoothness_two.py): sieve, orders from
factorisations of p-1, BSGS discrete logs for a_p.  Hits are found by
stepping q through the arithmetic progression q == a_p (mod d_p)
above p instead of testing every prime q; every prime in that
progression is then tested with the first powmod above.  Only odd
terms are stepped through when d_p is odd (even terms > 2 are not
prime), which does not change the prime set reached.

Also hunted: self-log type p with p | 2^p - k (which is exactly
p in A(-3) for prime p), checked directly for every admissible p;
for such p the script also tests p*p in A(-3) directly.

Cross-validation:
  * admissible records for k=-3, p <= 500000 are compared record by
    record with research/phase18/.../phase18_smoothness_two.json
    (11706 records);
  * a brute-force subrange (all admissible p <= brute_p_max, all
    primes q with p < q <= brute_q_max, direct pow test, no AP
    filter) is compared with the AP hits in that box;
  * a deterministic sample of certified seeds is recomputed
    independently: trial-division primality (not the sieve),
    direct powmods, and exact-integer divisibility (2^p - k) % q
    for the sampled p.

Standard library only, deterministic (no randomness).  Exit code is
nonzero iff any internal verification fails.
"""
from __future__ import annotations

import argparse
import json
import math
import time
from pathlib import Path

K = -3
DEFAULT_P_MAX = 1_000_000
DEFAULT_Q_MAX = 10_000_000
DEFAULT_BRUTE_P_MAX = 5000
DEFAULT_BRUTE_Q_MAX = 1_000_000
DEFAULT_SAMPLE_MAX = 25
DEFAULT_DIRECT_D_LIMIT = 2048
P_CHECKPOINTS = [5000, 50_000, 500_000, 1_000_000]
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


# ------------------------------------------------------------- admissible set
def compute_admissible(pmax: int, primes_all: list[int], k: int,
                       failures: list[str]) -> list[dict]:
    adm: list[dict] = []
    primes_le = [p for p in primes_all if 2 < p <= pmax]
    for idx, p in enumerate(primes_le):
        if idx % 10000 == 0:
            print(f"  admissible: prime index {idx}/{len(primes_le)} "
                  f"(p={p}), found so far {len(adm)}", flush=True)
        if k % p == 0:
            continue
        fac = factor_small(p - 1, primes_all)
        d2 = order_mod_prime(2, p, fac)
        if order_mod_prime(k % p, p, fac) != d2:
            continue
        a = bsgs(2, k % p, p, d2)
        if a is None or pow(2, a, p) != k % p or math.gcd(a, d2) != 1:
            failures.append(
                f"a_p verification failed k={k} p={p} a={a} d={d2}")
            continue
        adm.append({"p": p, "d": d2, "a": a})
    return adm


# ------------------------------------------------------------- hit hunt (AP)
def hunt_hits(adm: list[dict], is_prime: bytearray, qmax: int, k: int,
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
        kmod_p = k % p
        while q <= qmax:
            ap_steps += 1
            if is_prime[q]:
                prime_candidates += 1
                if pow(2, p, q) == k % q:
                    first_pow_pass += 1
                    recip = pow(2, q, p) == kmod_p
                    n = p * q
                    pq_check = pow(2, n, n) == k % n
                    q_not_div_d = (d % q != 0)
                    checks_ok = recip and pq_check and q_not_div_d and q > p
                    record = {
                        "p": p, "q": q, "n": n,
                        "d_p": d, "a_p": a,
                        "checks": {
                            "pow_2_p_mod_q_eq_k": True,
                            "pow_2_q_mod_p_eq_k": recip,
                            "pow_2_pq_mod_pq_eq_k": pq_check,
                            "q_gt_p": q > p,
                            "q_not_divides_d_p": q_not_div_d,
                            "q_prime_sieve": bool(is_prime[q]),
                        },
                        "certified": bool(checks_ok),
                    }
                    if not checks_ok:
                        failures.append(
                            f"CERTIFICATION FAILED p={p} q={q} n={n} "
                            f"recip={recip} pq={pq_check} "
                            f"q_not_div_d={q_not_div_d}")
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
def hunt_self_log(adm: list[dict], k: int) -> list[dict]:
    out: list[dict] = []
    for rec in adm:
        p = rec["p"]
        divides = pow(2, p, p) == k % p
        if divides:
            pp = p * p
            out.append({
                "p": p, "d_p": rec["d"], "a_p": rec["a"],
                "p_divides_2powp_minus_k": True,
                "p_in_A": True,  # n=p: p | 2^p - k
                "p_squared_in_A": pow(2, pp, pp) == k % pp,
            })
    return out


# ------------------------------------------------------------- brute cross-check
def brute_crosscheck(adm: list[dict], primes_all: list[int], hits: list[dict],
                     brute_p_max: int, brute_q_max: int, k: int) -> dict:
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
            if pow(2, p, q) == k % q and q % d == a % d and d % q != 0:
                brute_hits.add((p, q))
    ap_hits = {(h["p"], h["q"]) for h in hits
               if h["p"] <= brute_p_max and h["q"] <= brute_q_max}
    mismatches = sorted(brute_hits ^ ap_hits)
    return {
        "brute_p_max": brute_p_max,
        "brute_q_max": brute_q_max,
        "admissible_p_checked": len(adm_small),
        "odd_prime_q_count_le_brute_q_max": len(primes_q),
        "direct_pow_tests": pow_tests,
        "brute_hit_count_in_box": len(brute_hits),
        "ap_hit_count_in_box": len(ap_hits),
        "mismatch_count": len(mismatches),
        "mismatches_sample": [{"p": p, "q": q} for p, q in mismatches[:10]],
        "brute_hits_in_box": [{"p": p, "q": q}
                               for p, q in sorted(brute_hits)],
    }


# ------------------------------------------------------------- independent sample
def independent_verify(p: int, q: int, k: int) -> dict:
    n = p * q
    exact_p = ((1 << p) - k) % q == 0 if p <= 1_000_000 else None
    return {
        "p": p, "q": q, "n": n,
        "p_prime_trial_division": trial_prime(p),
        "q_prime_trial_division": trial_prime(q),
        "pow_2_p_mod_q_eq_k": pow(2, p, q) == k % q,
        "pow_2_q_mod_p_eq_k": pow(2, q, p) == k % p,
        "pow_2_pq_mod_pq_eq_k": pow(2, n, n) == k % n,
        "exact_2powp_minus_k_divisible_by_q": exact_p,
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


# --------------------------------------------------------------------- main
def main() -> int:
    ap = argparse.ArgumentParser(
        description="Phase 23 seed hunt for k=-3 (certified pq in A(-3)).")
    ap.add_argument("--p-max", type=int, default=DEFAULT_P_MAX)
    ap.add_argument("--q-max", type=int, default=DEFAULT_Q_MAX)
    ap.add_argument("--brute-p-max", type=int, default=DEFAULT_BRUTE_P_MAX)
    ap.add_argument("--brute-q-max", type=int, default=DEFAULT_BRUTE_Q_MAX)
    ap.add_argument("--sample-max", type=int, default=DEFAULT_SAMPLE_MAX)
    ap.add_argument("--out", type=Path, default=None)
    ap.add_argument("--phase18-json", type=Path, default=None)
    args = ap.parse_args()

    pmax, qmax = args.p_max, args.q_max
    brute_p = min(args.brute_p_max, pmax)
    brute_q = min(args.brute_q_max, qmax)
    script_dir = Path(__file__).resolve().parent
    out_path = args.out or (script_dir / "phase23_seed_hunt.json")
    phase18_path = args.phase18_json or (
        script_dir.parents[1] / "phase18" / "computational"
        / "phase18_smoothness_two.json")

    failures: list[str] = []
    t0 = time.time()
    print(f"Phase 23 seed hunt k={K}: p_max={pmax} q_max={qmax} "
          f"brute=({brute_p},{brute_q}) sample_max={args.sample_max}",
          flush=True)

    primes_all = sieve_primes(max(pmax, qmax))
    is_prime = sieve_is_prime(qmax)
    print(f"primes up to {max(pmax, qmax)}: {len(primes_all)} "
          f"({time.time() - t0:.1f}s)", flush=True)

    adm = compute_admissible(pmax, primes_all, K, failures)
    print(f"admissible k={K} p<={pmax}: {len(adm)} "
          f"({time.time() - t0:.1f}s)", flush=True)

    hits, hunt_stats = hunt_hits(adm, is_prime, qmax, K, failures, t0)
    print(f"AP hunt done: {len(hits)} certified hits "
          f"({time.time() - t0:.1f}s)", flush=True)

    self_log = hunt_self_log(adm, K)
    print(f"self-log p|2^p-k: {[r['p'] for r in self_log]} "
          f"({time.time() - t0:.1f}s)", flush=True)

    hits_sorted = sorted(hits, key=lambda h: (h["n"], h["p"], h["q"]))

    print("brute-force cross-check (no AP filter) ...", flush=True)
    brute = brute_crosscheck(adm, primes_all, hits, brute_p, brute_q, K)
    if brute["mismatch_count"]:
        failures.append(
            f"brute/AP mismatch count {brute['mismatch_count']}")
    print(f"brute cross-check: {brute['direct_pow_tests']} pow tests, "
          f"{brute['mismatch_count']} mismatches "
          f"({time.time() - t0:.1f}s)", flush=True)

    comp = phase18_comparison(adm, phase18_path if phase18_path.exists()
                              else None, pmax)
    if comp.get("available"):
        if not comp["counts_match"] or not comp["records_match_exactly"]:
            failures.append(f"Phase18 admissible comparison mismatch: {comp}")
        print(f"Phase18 comparison: ours<={comp['comparison_bound']}="
              f"{comp['our_admissible_count_le_comparison_bound']} vs "
              f"phase18<={comp['comparison_bound']}="
              f"{comp['phase18_admissible_count_le_comparison_bound']} "
              f"(phase18 total<={comp['phase18_p_bound']}: "
              f"{comp['phase18_admissible_count']}), "
              f"records_match={comp['records_match_exactly']}", flush=True)
    else:
        print("Phase18 JSON not found; comparison unavailable", flush=True)

    sample_spec = sample_hits(hits_sorted, args.sample_max)
    sample_results = [independent_verify(s["p"], s["q"], K)
                      for s in sample_spec]
    sample_all_ok = all(
        r["p_prime_trial_division"] and r["q_prime_trial_division"]
        and r["pow_2_p_mod_q_eq_k"] and r["pow_2_q_mod_p_eq_k"]
        and r["pow_2_pq_mod_pq_eq_k"]
        and (r["exact_2powp_minus_k_divisible_by_q"] is not False)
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
                "d_p": h["d_p"], "a_p": h["a_p"], "checks": h["checks"]}

    payload = {
        "parameters": {
            "base": 2, "k": K,
            "A_definition": "A(-3) = {n>=1 : n | 2^n+3} = {n : 2^n == k (mod n)}",
            "p_max": pmax, "q_max": qmax,
            "brute_p_max": brute_p, "brute_q_max": brute_q,
            "sample_max": args.sample_max,
            "deterministic": "no randomness used; standard library only",
            "hit_definition": (
                "admissible p (odd prime, p not dividing k, "
                "ord_p(k)=ord_p(2)=d_p, 2^{a_p}==k mod p), prime q with "
                "p<q<=q_max, q not dividing d_p, q | 2^p-k, "
                "q == a_p (mod d_p)"),
            "certified_seed_definition": (
                "n=p*q with (p,q) a hit and direct powmod checks "
                "pow(2,p,q)==k%q, pow(2,q,p)==k%p, pow(2,p*q,p*q)==k%(p*q) "
                "all true; hence n in A(-3)"),
            "method": (
                "admissible enumeration as in Phase 18 (sieve, orders via "
                "factorisations of p-1, BSGS/direct discrete log for a_p); "
                "hit hunt by stepping primes q>p in the progression "
                "q==a_p (mod d_p) and testing pow(2,p,q)==k%q (odd terms "
                "only when d_p is odd); every first-pow pass is then "
                "certified by the reciprocal and pq powmods. This also "
                "covers every unordered reciprocal pair {r,s} with r<s, "
                "s<=q_max and r<=p_max: 2^s==k (mod r) gives a_r with "
                "a_r==s (mod d_r), and gcd(s,d_r)=1 (s prime > d_r) gives "
                "gcd(a_r,d_r)=1, so r is admissible and is enumerated; "
                "the larger prime need not be admissible"),
            "p_checkpoints": p_cps, "q_checkpoints": q_cps,
        },
        "run_info": {
            "runtime_seconds": round(time.time() - t0, 3),
            "inconsistencies": len(failures),
            "failure_notes_sample": failures[:50],
            "hunt_stats": hunt_stats,
            "admissible_count_total": len(adm),
            "admissible_counts_by_checkpoint": adm_counts,
            "phase18_comparison": comp,
            "brute_crosscheck": brute,
            "independent_sample": {
                "sample_size": len(sample_results),
                "all_ok": sample_all_ok,
                "results": sample_results,
            },
        },
        "self_log": {
            "definition": ("admissible p with p | 2^p-k (direct pow test); "
                           "for prime p this is exactly p in A(-3). "
                           "p^2 in A(-3) is also tested directly."),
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
                "A certified seed n=p*q is one finite element of A(-3). "
                "It is NOT a proof of infinitude of A(-3), nor of hits at "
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
