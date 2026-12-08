#!/usr/bin/env python3
"""Phase 33 (S1): greedy adjoin-prime chain hunting for Erdos Problem 479.

Lean context
------------
`adjoin_prime_of_dvd` (ProofGen/Erdos479/PrimeAdjoining.lean:44) states, for
integer ``k`` and natural ``n, p``:

    n in A(k), p prime, p does not divide n,
    (p : Z) | 2^n - k,  k^p = k (mod n)   ==>   n*p in A(k),

where membership in ``A(k)`` includes the congruence ``2^n = k (mod n)``.
Iterating this lemma would give infinitely many elements of ``A(k)`` from one
seed IF an admissible prime existed at every stage.  This script tests that
iterability computationally, greedily, for finitely many steps only.

Method (exactly as specified for this campaign)
-----------------------------------------------
* Seeds are verified directly: ``pow(2, n0, n0) == k % n0``.
* At each step, primes ``p <= PRIME_BOUND`` (10^7) are searched in increasing
  order.  A prime is a divisor candidate iff ``pow(2, n, p) == k % p``
  (Python ``%`` with a positive modulus gives the residue in ``0..p-1``, which
  is the correct congruence test also for negative ``k``).  ``2^n - k`` itself
  (which may have millions of digits) is never formed.
* A divisor candidate is *admissible* iff additionally ``p`` does not divide
  ``n`` and ``pow(k % n, p, n) == k % n``.
* Greedy rule: take the smallest admissible prime, replace ``n`` by ``n*p``,
  and verify the new element directly: ``pow(2, n*p, n*p) == k % (n*p)``.
* Stop after ``MAX_STEPS`` (10) successful adjoins, or at the first ``n`` for
  which no admissible prime ``<= PRIME_BOUND`` exists.  In the latter case the
  full scan data (divisor count, failure breakdown, smallest failing examples)
  is recorded as obstruction data.

Scope / honesty
---------------
All results are finite computations over ``p <= 10^7`` with the greedy
smallest-prime rule.  A failure means only that no prime ``<= 10^7`` works at
that ``n`` under the choices made so far; larger primes and non-greedy choices
were not searched.  Nothing here proves infinitude or non-existence of an
admissible prime in general.

Output: ``phase33_chains.json`` next to this script (override with ``--output``).
"""

import argparse
import json
import time
from pathlib import Path

PRIME_BOUND = 10_000_000
MAX_STEPS = 10
MAX_STORED_EXAMPLES = 25

# (k, seed n0) pairs specified for this campaign.
SEEDS = [
    (36, 1738),
    (36, 21338),
    (6, 6611474),
    (6, 10669),
    (-3, 5),
    (-3, 917),
    (-3, 3223),
    (-3, 62911),
    (-3, 326329),
    (-3, 395819),
    (27, 5),
    (27, 174934013),
]


def sieve(limit: int) -> list[int]:
    """All primes <= limit, via a bytearray sieve (slice assignment)."""
    if limit < 2:
        return []
    is_prime = bytearray(b"\x01") * (limit + 1)
    is_prime[0:2] = b"\x00\x00"
    for i in range(2, int(limit**0.5) + 1):
        if is_prime[i]:
            start = i * i
            is_prime[start : limit + 1 : i] = b"\x00" * (((limit - start) // i) + 1)
    return [i for i, v in enumerate(is_prime) if v]


def scan_step(k: int, n: int, primes: list[int]):
    """Scan primes in increasing order for the smallest admissible prime.

    Returns ``(picked_p_or_None, info)``.  ``info`` always contains the counts
    over the scanned range; on failure (``picked is None``) the scan ran to the
    full prime bound, so the counts are totals over ``p <= bound`` and
    ``info["failing_examples"]`` holds the smallest failing divisor examples.
    """
    _pow = pow
    kmn = k % n  # n > 0 in every call; Python % is the correct residue for k < 0.
    scanned = 0
    divisor_count = 0
    p_dvd_n_count = 0
    kpow_ok_count = 0
    kpow_fail_count = 0
    failing_examples: list[dict] = []

    for p in primes:
        scanned += 1
        if _pow(2, n, p) != k % p:
            continue
        # p divides 2^n - k.
        divisor_count += 1
        p_dvd_n = (n % p == 0)
        if p_dvd_n:
            p_dvd_n_count += 1
        kpow_ok = (_pow(kmn, p, n) == kmn)
        if kpow_ok:
            kpow_ok_count += 1
        else:
            kpow_fail_count += 1
        if (not p_dvd_n) and kpow_ok:
            info = {
                "primes_scanned_through_pick": scanned,
                "divisor_count_before_pick": divisor_count - 1,
                "divisor_p_dvd_n_count_before_pick": p_dvd_n_count,
                "divisor_kpow_ok_count_before_pick": kpow_ok_count,
                "divisor_kpow_fail_count_before_pick": kpow_fail_count,
                "failing_examples_before_pick": failing_examples,
            }
            return p, info
        reasons = []
        if p_dvd_n:
            reasons.append("p divides n")
        if not kpow_ok:
            reasons.append("k^p != k (mod n)")
        if len(failing_examples) < MAX_STORED_EXAMPLES:
            failing_examples.append(
                {
                    "p": p,
                    "p_dvd_n": p_dvd_n,
                    "kpow_ok_mod_n": kpow_ok,
                    "admissible": False,
                    "failure_reasons": reasons,
                }
            )

    # No admissible prime <= bound: counts above are complete over the bound.
    info = {
        "primes_scanned_total": scanned,
        "prime_divisor_count_le_bound": divisor_count,
        "divisor_p_dvd_n_count": p_dvd_n_count,
        "divisor_kpow_ok_count": kpow_ok_count,
        "divisor_kpow_fail_count": kpow_fail_count,
        "admissible_count_le_bound": 0,
        "smallest_failing_examples": failing_examples,
        "stored_examples_cap": MAX_STORED_EXAMPLES,
        "interpretation": (
            "[COMPUTED] No prime p <= bound satisfies all conditions "
            "(p | 2^n - k, p ∤ n, k^p = k mod n) at this n. Primes > bound "
            "were not searched, and earlier greedy choices may affect this point."
        ),
    }
    return None, info


def run_chain(k: int, n0: int, primes: list[int], max_steps: int) -> dict:
    t0 = time.perf_counter()
    seed_lhs = pow(2, n0, n0) if n0 > 0 else None
    seed_rhs = k % n0 if n0 != 0 else None
    seed_verified = bool(n0 > 0 and seed_lhs == seed_rhs)

    result = {
        "k": k,
        "n0_seed": n0,
        "seed_verified_pow2_eq_k_mod_n0": seed_verified,
        "seed_check": {"pow(2,n0,n0)": seed_lhs, "k % n0": seed_rhs},
        "chain_steps": [],
        "chain_length": 0,
        "status": None,
        "failure": None,
        "elapsed_seconds": None,
    }
    if not seed_verified:
        result["status"] = "seed_invalid_no_chain_attempted"
        result["elapsed_seconds"] = time.perf_counter() - t0
        return result

    current = n0
    status = None
    failure = None
    for step in range(1, max_steps + 1):
        picked, info = scan_step(k, current, primes)
        if picked is None:
            status = "no_admissible_prime_le_bound"
            failure = {
                "attempted_step": step,
                "n_at_failure": current,
                **info,
            }
            break
        n_new = current * picked
        verified = (pow(2, n_new, n_new) == k % n_new)
        result["chain_steps"].append(
            {
                "step": step,
                "n_before": current,
                "p": picked,
                "n_after": n_new,
                "p_dvd_n_before": False,
                "kpow_ok_mod_n_before": True,
                "verified_pow(2,n_after,n_after)==k%n_after": verified,
                **info,
            }
        )
        if not verified:
            # Should be impossible given the checked hypotheses (the Lean
            # lemma), but record honestly rather than assuming.
            status = "new_element_direct_verification_failed"
            break
        current = n_new
    else:
        status = "reached_max_steps"

    result["chain_length"] = len(result["chain_steps"])
    result["status"] = status
    result["failure"] = failure
    result["final_n_if_chain_valid"] = current if status != "new_element_direct_verification_failed" else None
    result["elapsed_seconds"] = time.perf_counter() - t0
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bound", type=int, default=PRIME_BOUND)
    parser.add_argument("--max-steps", type=int, default=MAX_STEPS)
    parser.add_argument(
        "--output",
        type=Path,
        default=Path(__file__).resolve().with_name("phase33_chains.json"),
    )
    args = parser.parse_args()

    t_start = time.perf_counter()
    t_sieve = time.perf_counter()
    primes = sieve(args.bound)
    sieve_seconds = time.perf_counter() - t_sieve

    seeds_out = []
    for k, n0 in SEEDS:
        res = run_chain(k, n0, primes, args.max_steps)
        seeds_out.append(res)
        print(
            f"k={k:>3} n0={n0:>9} verified={res['seed_verified_pow2_eq_k_mod_n0']} "
            f"chain_length={res['chain_length']} status={res['status']} "
            f"elapsed={res['elapsed_seconds']:.2f}s",
            flush=True,
        )

    def label(r):
        return f"k={r['k']}, n0={r['n0_seed']}"

    summary = {
        "seeds_total": len(seeds_out),
        "seeds_verified": sum(1 for r in seeds_out if r["seed_verified_pow2_eq_k_mod_n0"]),
        "chains_reaching_max_steps": [
            label(r) for r in seeds_out if r["status"] == "reached_max_steps"
        ],
        "chains_stopped_no_admissible_prime_le_bound": [
            label(r) for r in seeds_out if r["status"] == "no_admissible_prime_le_bound"
        ],
        "seeds_invalid": [
            label(r) for r in seeds_out if r["status"] == "seed_invalid_no_chain_attempted"
        ],
        "max_chain_length_achieved": max((r["chain_length"] for r in seeds_out), default=0),
        "total_elapsed_seconds": None,  # filled below
    }

    payload = {
        "metadata": {
            "campaign": "Phase 33 S1 (Adjoin-Chain Hunter), Erdos Problem 479",
            "lean_lemma": "adjoin_prime_of_dvd (ProofGen/Erdos479/PrimeAdjoining.lean:44)",
            "prime_bound": args.bound,
            "prime_count_le_bound": len(primes),
            "max_steps": args.max_steps,
            "greedy_rule": "smallest admissible prime p (increasing scan) at each step",
            "candidate_test": "pow(2,n,p) == k % p  (p | 2^n - k); 2^n - k is never formed",
            "admissibility": "p prime <= bound, p | 2^n-k, p ∤ n, pow(k%n,p,n) == k%n",
            "new_element_check": "pow(2, n*p, n*p) == k % (n*p) verified directly after each adjoin",
            "sieve_seconds": sieve_seconds,
            "scope_limitations": [
                "[COMPUTED] Finite chains only: at most max_steps adjoins per seed.",
                "[COMPUTED] Only primes p <= prime_bound were searched; failure does not exclude p > bound.",
                "[COMPUTED] Greedy smallest-prime choices only; other admissible choices were not explored.",
                "Infinitude would follow from the Lean lemma only if an admissible prime existed at every stage; this computation does not test stages beyond those reached.",
            ],
        },
        "summary": summary,
        "seeds": seeds_out,
    }
    payload["summary"]["total_elapsed_seconds"] = time.perf_counter() - t_start

    args.output.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"wrote {args.output}  total_elapsed={payload['summary']['total_elapsed_seconds']:.2f}s")


if __name__ == "__main__":
    main()
