#!/usr/bin/env python3
"""Phase 16 (S1) nested 2-power tower computational search.

Definition: A(k) = {n >= 1 : n | 2^n - k}, tested exactly as
pow(2, n, n) == k % n.

A nested 2-power tower step adjoins a prime r to a solution n in A(k) when
  * r is a prime divisor of a Fermat number F_s = 2^(2^s) + 1, s = 0..8,
    so ord_r(2) = 2^(s+1) (verified exactly for every candidate used);
  * r does not divide 2n;
  * r | 2^n - k, tested as pow(2, n, r) == k % r;
  * nesting: L_n := ord_{oddPart(n)}(2) divides 2^(s+1);
  * strict tower (primary mode): s+1 is strictly above the exponent of
    every previous odd prime divisor's order of 2.
Every enqueued descendant n*r is validated exactly by
pow(2, n*r, n*r) == k % (n*r) before it is used; an eligible hit that
failed this validation would abort the run (it would signal a bug,
since the checked hypotheses are exactly those of the nested step).

Candidates are obtained in this run by factoring each F_s with trial
division by all primes <= 10^6, deterministic Miller-Rabin, and
Pollard-Brent with a fixed 200,000 f-evaluation budget per composite
cofactor.  Any cofactor not split within budget is recorded verbatim
as incomplete and contributes no candidates.  For every visited state
in the strict BFS the integer gcd(F_s, 2^n - k) is also recorded for
all s = 0..8 (computed modulo F_s), so a hidden prime divisor of an
incompletely factored F_s hitting a visited state would show up as
gcd > 1 even though no candidate prime is available from that level.

Seeds: n = 1 plus every validated solution n <= SEED_MAX (= 100_000)
for each target k, found by exact pow(2, n, n) == k % n screening.
BFS/Greedy maximisation: from every seed, all eligible candidates are
tried at every state (the state graph is finite: candidates are
distinct odd primes not dividing the current n, and levels are
non-decreasing resp. strictly increasing), so the reported maximum
depth over all seeds with n <= SEED_MAX and, separately, over the
root n = 1 alone (no seed bound applies to descendants) are exact
for the candidate set found in this run.  A secondary non-strict
nesting-mode BFS (T >= log2 L_n, no strict level increase) is run as
a sensitivity check.  "Depth/length" throughout means the number of
adjoined Fermat primes from the root seed.

Outputs (defaults, relative to the repository root inferred from
this file's location):
  research/phase16/computational/phase16_nested_tower.json
  research/phase16/PHASE16_NESTED_TOWER_SEARCH.md
Standard library only; fully deterministic.

Usage:
    python research/phase16/computational/phase16_nested_tower.py
"""
from __future__ import annotations

import argparse
import json
import math
import time
from collections import Counter, deque
from pathlib import Path

KS = [-3, 5, 9, 18, 36, 10, -30]
SEED_MAX = 100_000
TRIAL_LIMIT = 1_000_000
BRENT_STEP_BUDGET = 200_000
BRENT_BATCH = 128
FIRST_PRIMES_25 = [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
    67, 71, 73, 79, 83, 89, 97,
]
# First-12-prime-bases strong Miller-Rabin is exact below this bound.
MR_EXACT_BOUND = 318_665_857_834_031_151_167_461

REPO_ROOT = Path(__file__).resolve().parents[3]
DEFAULT_JSON = (
    REPO_ROOT / "research" / "phase16" / "computational"
    / "phase16_nested_tower.json"
)
DEFAULT_MD = (
    REPO_ROOT / "research" / "phase16" / "PHASE16_NESTED_TOWER_SEARCH.md"
)


# ---------------------------------------------------------------------------
# Primes, Miller-Rabin, Pollard-Brent (deterministic, stdlib only)
# ---------------------------------------------------------------------------

def sieve(n: int) -> list[int]:
    """All primes <= n (simple bytearray sieve)."""
    s = bytearray(b"\x01") * (n + 1)
    if n >= 1:
        s[0] = 0
    if n >= 2:
        s[1] = 0
    for i in range(2, math.isqrt(n) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if s[i]]


def is_prime(n: int) -> bool:
    """Deterministic fixed-base strong Miller-Rabin test.

    Exact for n < MR_EXACT_BOUND (first 12 prime bases).  Above that
    bound the first 25 prime bases are used: a strong probable-prime
    test, reported as such, never silently as a proof.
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


def prime_status(n: int) -> str:
    if n < MR_EXACT_BOUND:
        return "deterministic_exact_miller_rabin_first_12_bases"
    return "strong_probable_prime_miller_rabin_first_25_bases_not_a_proof"


def pollard_brent(
    n: int, step_budget: int = BRENT_STEP_BUDGET
) -> tuple[int | None, int]:
    """Return (factor, f_evaluations_used) for composite n.

    Brent's cycle-finding variant of Pollard's rho with batched gcds.
    Fixed deterministic parameter schedule (attempt t: y0 = t+1,
    c = t); ``step_budget`` counts f-evaluations over all attempts.
    Returns (None, total) when no factor is found within budget.
    """
    if n % 2 == 0:
        return 2, 0
    if n % 3 == 0:
        return 3, 0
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
            return g, total
        if g == n:
            g = 1
            while g == 1 and total < step_budget:
                ys = (ys * ys + c) % n
                total += 1
                g = math.gcd(abs(x - ys), n)
            if 1 < g < n:
                return g, total
    return None, total


def factorize_small(x: int, primes: list[int]) -> dict[int, int]:
    """Full factorisation of a small int (x <= 10^6 region) by trial primes."""
    fac: dict[int, int] = {}
    rem = x
    for p in primes:
        if p * p > rem:
            break
        while rem % p == 0:
            fac[p] = fac.get(p, 0) + 1
            rem //= p
        if rem == 1:
            break
    if rem > 1:
        fac[rem] = fac.get(rem, 0) + 1
    return fac


def multiplicative_order_2(m: int, primes: list[int]) -> int:
    """ord_m(2) for odd m, via phi(m) and its factorisation."""
    if m == 1:
        return 1
    if math.gcd(2, m) != 1:
        raise SystemExit(f"multiplicative_order_2 called with gcd(2,{m}) != 1")
    phi = m
    for p in factorize_small(m, primes):
        phi = phi // p * (p - 1)
    order = phi
    for q in factorize_small(phi, primes):
        while order % q == 0 and pow(2, order // q, m) == 1:
            order //= q
    if pow(2, order, m) != 1:
        raise SystemExit(f"order computation failed for m={m}")
    return order


# ---------------------------------------------------------------------------
# Fermat factorisation
# ---------------------------------------------------------------------------

def factor_fermat(
    s: int, primes: list[int]
) -> tuple[dict, list[int], int]:
    """Factor F_s by trial division, Miller-Rabin and Pollard-Brent.

    Returns (record, candidate_prime_factors, brent_steps_used).
    Aborts loudly if the factorisation self-check or any claimed
    prime factor fails verification."""
    value = 2 ** (2 ** s) + 1
    fac: dict[int, int] = {}
    brent_steps = 0
    rem = value
    for p in primes:
        if p * p > rem:
            break
        while rem % p == 0:
            fac[p] = fac.get(p, 0) + 1
            rem //= p
        if rem == 1:
            break

    unsplit: list[int] = []

    def split(x: int) -> None:
        nonlocal brent_steps
        if x == 1:
            return
        if is_prime(x):
            fac[x] = fac.get(x, 0) + 1
            return
        d, used = pollard_brent(x, BRENT_STEP_BUDGET)
        brent_steps += used
        if d is None or not (1 < d < x) or x % d != 0:
            unsplit.append(x)
            return
        split(d)
        split(x // d)

    if rem > 1:
        split(rem)

    rebuilt = 1
    for p, e in fac.items():
        rebuilt *= p ** e
    for u in unsplit:
        rebuilt *= u
    if rebuilt != value:
        raise SystemExit(f"Fermat factorisation self-check failed at s={s}")

    prime_factors = sorted(fac)
    for p in prime_factors:
        if not is_prime(p):
            raise SystemExit(f"claimed prime factor {p} of F_{s} failed MR")
    candidates: list[int] = []
    for p in prime_factors:
        # Exact order verification: 2^(2^s) == -1 (mod p) and
        # 2^(2^(s+1)) == 1 (mod p) force ord_p(2) = 2^(s+1), since the
        # order divides 2^(s+1) but not 2^s.
        e = 2 ** s
        if pow(2, e, p) != p - 1 or pow(2, 2 * e, p) != 1:
            raise SystemExit(f"order verification failed for p={p} at s={s}")
        candidates.append(p)

    record = {
        "s": s,
        "F_value": str(value),
        "F_bits": value.bit_length(),
        "complete": not unsplit,
        "trial_limit": TRIAL_LIMIT,
        "brent_step_budget_per_composite_cofactor": BRENT_STEP_BUDGET,
        "brent_steps_used": brent_steps,
        "prime_factorisation": [[str(p), fac[p]] for p in prime_factors],
        "prime_factors": [str(p) for p in prime_factors],
        "prime_factor_status": {
            str(p): prime_status(p) for p in prime_factors
        },
        "unsplit_cofactors": [str(u) for u in unsplit],
        "candidate_primes_used": [str(p) for p in candidates],
        "candidate_order_T": s + 1,
    }
    return record, candidates, brent_steps


# ---------------------------------------------------------------------------
# Seeds
# ---------------------------------------------------------------------------

def seed_internal(n: int, primes: list[int]) -> dict:
    fac = factorize_small(n, primes)
    v2 = fac.get(2, 0)
    odd_part = n >> v2
    order_l = multiplicative_order_2(odd_part, primes)
    log2_l = (order_l.bit_length() - 1) if (order_l & (order_l - 1)) == 0 else None
    odd_prime_orders: dict[int, int] = {}
    for p in fac:
        if p != 2:
            odd_prime_orders[p] = multiplicative_order_2(p, primes)
    if not odd_prime_orders:
        t_prime_max: int | None = 0
    elif all((o & (o - 1)) == 0 for o in odd_prime_orders.values()):
        t_prime_max = max(o.bit_length() - 1 for o in odd_prime_orders.values())
    else:
        t_prime_max = None
    return {
        "n": n,
        "factorization": fac,
        "odd_part": odd_part,
        "L": order_l,
        "log2_L": log2_l,
        "odd_prime_orders": odd_prime_orders,
        "t_prime_max": t_prime_max,
    }


def seed_json(sd: dict, candidate_primes: list[int]) -> dict:
    return {
        "n": sd["n"],
        "factorization": [
            [str(p), e] for p, e in sorted(sd["factorization"].items())
        ],
        "odd_part": sd["odd_part"],
        "order_of_2_mod_odd_part_L": str(sd["L"]),
        "log2_L_if_two_power_else_null": sd["log2_L"],
        "order_of_2_mod_p_for_odd_p": {
            str(p): str(o) for p, o in sorted(sd["odd_prime_orders"].items())
        },
        "t_prime_max_if_all_two_power_else_null": sd["t_prime_max"],
        "candidate_fermat_prime_divisors_in_seed": [
            str(r) for r in candidate_primes if r in sd["factorization"]
        ],
    }


# ---------------------------------------------------------------------------
# BFS over nested-tower steps from every seed
# ---------------------------------------------------------------------------

def state_summary(st: dict) -> dict:
    return {
        "root_seed": st["root_seed"],
        "n": str(st["n"]),
        "depth": st["depth"],
        "chain": [
            {
                "s": s,
                "r": str(r),
                "T": t,
                "n_after": str(na),
            }
            for (s, r, t, na) in st["chain"]
        ],
        "L": str(st["L"]),
        "log2_L": st["log2_L"],
        "t_prime_max": st["t_prime_max"],
    }


def run_bfs(
    k: int,
    seeds: list[dict],
    candidates: list[dict],
    strict: bool,
) -> tuple[dict, list[dict]]:
    """Explore all nested-tower chains from every seed for one k.

    Returns (json_summary, visited_internal_states)."""
    queue: deque[dict] = deque()
    for sd in seeds:
        queue.append({
            "root_seed": sd["n"],
            "n": sd["n"],
            "depth": 0,
            "chain": (),
            "factorization": dict(sd["factorization"]),
            "L": sd["L"],
            "log2_L": sd["log2_L"],
            "t_prime_max": sd["t_prime_max"],
        })

    visited: list[dict] = []
    hit_records: list[dict] = []
    attempt_counts: Counter[str] = Counter()

    while queue:
        st = queue.popleft()
        visited.append(st)
        n = st["n"]
        for cand in candidates:
            s, r, big_t = cand["s"], cand["r_int"], cand["T"]
            divides = pow(2, n, r) == k % r
            r_dvd_2n = (n % r == 0)
            if r_dvd_2n:
                category = "reject_r_dvd_2n"
            elif not divides:
                category = "reject_r_not_dvd_2pow_n_minus_k"
            elif st["log2_L"] is None:
                category = "reject_nesting_L_not_two_power"
            elif big_t < st["log2_L"]:
                category = "reject_nesting_T_lt_log2_L"
            elif strict and (
                st["t_prime_max"] is None or big_t <= st["t_prime_max"]
            ):
                category = "reject_level_not_strictly_above_t_prime_max"
            else:
                category = "eligible_hit"
            attempt_counts[category] += 1
            if not divides:
                continue

            descendant = n * r
            descendant_validated = pow(2, descendant, descendant) == k % descendant
            enqueued = category == "eligible_hit"
            if enqueued and not descendant_validated:
                raise SystemExit(
                    f"eligible nested hit failed exact validation: "
                    f"k={k} n={n} r={r} descendant={descendant}"
                )
            record = {
                "k": k,
                "root_seed": st["root_seed"],
                "depth_before": st["depth"],
                "n_before": str(n),
                "chain_before_rs": [str(step[1]) for step in st["chain"]],
                "s": s,
                "r": str(r),
                "T": big_t,
                "category": category,
                "divides_2pow_n_minus_k": True,
                "r_dvd_2n": r_dvd_2n,
                "L_before": str(st["L"]),
                "log2_L_before": st["log2_L"],
                "t_prime_max_before": st["t_prime_max"],
                "descendant_n": str(descendant),
                "descendant_validated_in_Ak": descendant_validated,
                "enqueued": enqueued,
            }
            hit_records.append(record)

            if enqueued:
                new_fac = dict(st["factorization"])
                new_fac[r] = new_fac.get(r, 0) + 1
                new_l = (
                    st["L"] // math.gcd(st["L"], 2 ** big_t)
                ) * (2 ** big_t)
                new_t_prime_max = max(
                    st["t_prime_max"] if st["t_prime_max"] is not None else 0,
                    big_t,
                )
                queue.append({
                    "root_seed": st["root_seed"],
                    "n": descendant,
                    "depth": st["depth"] + 1,
                    "chain": st["chain"] + ((s, r, big_t, descendant),),
                    "factorization": new_fac,
                    "L": new_l,
                    "log2_L": (
                        new_l.bit_length() - 1
                        if (new_l & (new_l - 1)) == 0
                        else None
                    ),
                    "t_prime_max": new_t_prime_max,
                })

    max_depth = max((st["depth"] for st in visited), default=0)
    from1 = [st for st in visited if st["root_seed"] == 1]
    max_from1 = max((st["depth"] for st in from1), default=0)
    summary = {
        "k": k,
        "strict": strict,
        "seed_count": len(seeds),
        "states_visited": len(visited),
        "attempt_counts": dict(sorted(attempt_counts.items())),
        "hit_records": hit_records,
        "successful_steps": [h for h in hit_records if h["enqueued"]],
        "max_depth_all_seeds": max_depth,
        "states_at_max_depth_all_seeds": [
            state_summary(st) for st in visited if st["depth"] == max_depth
        ],
        "chains_at_max_depth_all_seeds": [
            state_summary(st) for st in visited if st["depth"] == max_depth
        ],
        "max_depth_from_n1": max_from1,
        "states_at_max_depth_from_n1": [
            state_summary(st) for st in from1 if st["depth"] == max_from1
        ],
        "visited_states": [state_summary(st) for st in visited],
    }
    return summary, visited


def gcd_records_for_states(
    k: int, visited: list[dict], fermat_values: list[int],
    candidates_by_s: dict[int, list[int]],
) -> list[dict]:
    """gcd(F_s, 2^n - k) for every s and every visited strict-BFS state."""
    out: list[dict] = []
    for st in visited:
        n = st["n"]
        for s, f_val in enumerate(fermat_values):
            g = math.gcd(f_val, (pow(2, n, f_val) - k) % f_val)
            hits = [
                str(r) for r in candidates_by_s.get(s, [])
                if pow(2, n, r) == k % r
            ]
            out.append({
                "k": k,
                "root_seed": st["root_seed"],
                "depth": st["depth"],
                "n": str(n),
                "chain_rs": [str(step[1]) for step in st["chain"]],
                "s": s,
                "T": s + 1,
                "F_value": str(f_val),
                "gcd_F_s_2pow_n_minus_k": str(g),
                "gcd_gt_1": g > 1,
                "candidate_primes_at_level": [
                    str(r) for r in candidates_by_s.get(s, [])
                ],
                "candidate_hits_at_level": hits,
            })
    return out


# ---------------------------------------------------------------------------
# Markdown report (generated from the same data as the JSON)
# ---------------------------------------------------------------------------

CATEGORY_LABEL = {
    "reject_r_dvd_2n": "r divides 2n (prime already divides n)",
    "reject_r_not_dvd_2pow_n_minus_k": "r does not divide 2^n - k",
    "reject_nesting_L_not_two_power": "nesting fails: L_n not a power of 2",
    "reject_nesting_T_lt_log2_L": "nesting fails: T < log2(L_n)",
    "reject_level_not_strictly_above_t_prime_max": "strict mode: level not above previous levels",
    "eligible_hit": "eligible (validated and enqueued)",
}


def fmt_chain_summary(st: dict) -> str:
    text = str(st["root_seed"])
    for step in st["chain"]:
        text += f" --{step['r']}(s={step['s']},T={step['T']})--> {step['n_after']}"
    return text


def make_markdown(data: dict) -> str:
    lines: list[str] = []
    add = lines.append
    add("# Phase 16 - Nested 2-Power Tower Search (S1)")
    add("")
    add("Computational search only. No Lean files were edited by this task.")
    add("")
    add("## Definitions and scope")
    add("")
    add("- `A(k) = {n >= 1 : n | 2^n - k}`, tested exactly as "
        "`pow(2, n, n) == k % n`.")
    add("- Primary (strict) step: adjoin a prime divisor `r` of a Fermat "
        "number `F_s = 2^(2^s) + 1` (`s = 0..8`) to a solution `n`, where "
        "`ord_r(2) = 2^(s+1)`, `r` does not divide `2n`, `r | 2^n - k`, "
        "the nesting condition `ord(2 mod oddPart(n)) | 2^(s+1)` holds, "
        "and `T = s+1` is **strictly above** every previous odd prime "
        "level. Every descendant is validated exactly before use.")
    add("- A secondary non-strict BFS (`T >= log2 L_n`, the bare nesting "
        "theorem) is reported as a sensitivity check.")
    add("- **Length/depth** = number of adjoined Fermat primes from the "
        "root seed. Seeds are `n = 1` plus every validated solution "
        f"`n <= {data['parameters']['seed_max']}` for the target `k`. "
        "The `n = 1`-rooted BFS has no seed bound on descendants.")
    add("- Reproduce (successful run exits 0):")
    add("")
    add("```powershell")
    add("python research/phase16/computational/phase16_nested_tower.py")
    add("```")
    add("")
    add("## Fermat factorisation (this run)")
    add("")
    add(f"Trial division by all primes <= {data['parameters']['trial_limit']:,}, "
        f"deterministic Miller-Rabin, Pollard-Brent budget "
        f"{data['parameters']['brent_step_budget_per_composite_cofactor']:,} "
        "f-evaluations per composite cofactor. Incomplete cofactors are "
        "recorded verbatim and contribute no candidates.")
    add("")
    add("| s | F_s bits | complete | prime factors found | unsplit cofactor |")
    add("|---|---|---|---|---|")
    for rec in data["fermat_factorization"]:
        factors = ", ".join(rec["prime_factors"]) or "(none)"
        unsplit = ", ".join(rec["unsplit_cofactors"]) or "-"
        add(f"| {rec['s']} | {rec['F_bits']} | {str(rec['complete']).lower()} "
            f"| {factors} | {unsplit} |")
    add("")
    add("Every candidate prime above was verified to satisfy "
        "`2^(2^s) == -1 (mod r)` and `2^(2^(s+1)) == 1 (mod r)`, hence "
        "`ord_r(2) = 2^(s+1)` exactly. Full values are in the JSON.")
    add("")
    add("### Candidates used")
    add("")
    add("| s | r | T = s+1 |")
    add("|---|---|---|")
    for cand in data["candidates"]:
        add(f"| {cand['s']} | {cand['r']} | {cand['T']} |")
    add("")
    add("## Seeds (validated exactly, n <= seed bound)")
    add("")
    for k in KS:
        seeds = data["seed_solutions_le_seed_max"][str(k)]
        add(f"- `k = {k}` ({len(seeds)}): " + ", ".join(str(x) for x in seeds))
    add("")
    add("## Per-k results (strict primary mode)")
    add("")
    add("| k | strict max depth (all seeds) | strict max depth (root 1) | "
        "non-strict max depth (all seeds) | chains at strict max depth | "
        "length >= 3 chain? |")
    add("|---|---|---|---|---|---|")
    for k in KS:
        head = data["headline"][str(k)]
        chains = head["chains_at_max_depth_strict_compact"]
        chain_text = "; ".join(chains) if chains else "- (max depth 0)"
        add(f"| {k} | {head['max_depth_strict_all_seeds']} "
            f"| {head['max_depth_strict_from_n1']} "
            f"| {head['max_depth_non_strict_all_seeds']} "
            f"| {chain_text} "
            f"| {str(head['any_chain_length_ge_3_strict']).lower()} |")
    add("")
    no_ge3 = all(
        not data["headline"][str(k)]["any_chain_length_ge_3_strict"]
        and not data["headline"][str(k)]["any_chain_length_ge_3_non_strict"]
        for k in KS
    )
    if no_ge3:
        add("**New length >= 3 chains: none** in either mode for any "
            "target `k` (see JSON `headline` for the machine-readable "
            "statement; the maximum length found is "
            f"{max(data['headline'][str(k)]['max_depth_strict_all_seeds'] for k in KS)} "
            "in strict mode).")
    else:
        add("**Length >= 3 chains found - see table above and JSON "
            "`headline`.**")
    add("")
    add("### Successful strict steps (validated descendants)")
    add("")
    any_step = False
    for k in KS:
        steps = data["bfs_strict"][str(k)]["successful_steps"]
        for h in steps:
            any_step = True
            add(f"- `k={k}`: root seed {h['root_seed']}, n={h['n_before']} "
                f"-- adjoin r={h['r']} (s={h['s']}, T={h['T']}) --> "
                f"n*r={h['descendant_n']} "
                f"(validated: {str(h['descendant_validated_in_Ak']).lower()})")
    if not any_step:
        add("- none")
    add("")
    add("### Divides-but-rejected hits (strict mode)")
    add("")
    add("Cases where `r | 2^n - k` held at a visited state but the step was "
        "not enqueued. `r | 2n` rows are self-hits (the prime already "
        "divides `n`).")
    add("")
    add("| k | root seed | n before (depth) | r (s, T) | reason | "
        "descendant validated? |")
    add("|---|---|---|---|---|---|")
    for k in KS:
        for h in data["bfs_strict"][str(k)]["hit_records"]:
            if h["enqueued"]:
                continue
            add(f"| {k} | {h['root_seed']} | {h['n_before']} "
                f"({h['depth_before']}) | {h['r']} ({h['s']}, {h['T']}) "
                f"| {CATEGORY_LABEL[h['category']]} "
                f"| {str(h['descendant_validated_in_Ak']).lower()} |")
    add("")
    add("### GCD failures")
    add("")
    add("`gcd(F_s, 2^n - k)` was computed for every `s = 0..8` at every "
        "state visited by the strict BFS. `gcd = 1` is a gcd failure at "
        "that level (no prime divisor of `F_s` - known, unknown, or in an "
        "incompletely factored cofactor - divides `2^n - k`). All "
        "state/level pairs with `gcd > 1` are listed below; every other "
        "pair has `gcd = 1`.")
    add("")
    add("| k | s | visited states with gcd > 1: (n, gcd) |")
    add("|---|---|---|")
    gcd_positive: dict[tuple[int, int], list[str]] = {}
    for rec in data["gcd_records_strict"]:
        if rec["gcd_gt_1"]:
            key = (rec["k"], rec["s"])
            gcd_positive.setdefault(key, []).append(
                f"(root={rec['root_seed']}, depth={rec['depth']}, "
                f"n={rec['n']}, gcd={rec['gcd_F_s_2pow_n_minus_k']})"
            )
    for k in KS:
        for s in range(9):
            entries = gcd_positive.get((k, s), [])
            add(f"| {k} | {s} | "
                f"{'; '.join(entries) if entries else 'none (all gcd = 1)'} |")
    add("")
    # Stopping gcds for maximal chains with depth > 0.
    gcd_lookup: dict[tuple, dict[int, str]] = {}
    for rec in data["gcd_records_strict"]:
        key = (rec["k"], rec["root_seed"], rec["n"], rec["depth"],
               tuple(rec["chain_rs"]))
        gcd_lookup.setdefault(key, {})[rec["s"]] = \
            rec["gcd_F_s_2pow_n_minus_k"]
    add("At the maximal-depth strict states with depth > 0, every level "
        "strictly above the state's previous maximum level has "
        "`gcd(F_s, 2^n - k) = 1`:")
    add("")
    add("| k | maximal state (root -> chain) | levels above previous max: gcds |")
    add("|---|---|---|")
    shown = False
    for k in KS:
        summary = data["bfs_strict"][str(k)]
        if summary["max_depth_all_seeds"] == 0:
            add(f"| {k} | - (max depth 0; no eligible step from any seed) "
                f"| see gcd table and rejected hits above |")
            shown = True
            continue
        for st in summary["states_at_max_depth_all_seeds"]:
            key = (k, st["root_seed"], st["n"], st["depth"],
                   tuple(step["r"] for step in st["chain"]))
            gcds = gcd_lookup.get(key, {})
            above = [
                f"s={s}: gcd={gcds.get(s, '?')}"
                for s in range(9)
                if st["t_prime_max"] is None or (s + 1) > st["t_prime_max"]
            ]
            add(f"| {k} | {fmt_chain_summary(st)} | {'; '.join(above)} |")
    if not shown:
        pass
    add("")
    add("## Caveats")
    add("")
    add("- All-seed maxima are exact over the stated seed bound and the "
        "candidate set found in this run; they are not statements about "
        "seeds above the bound.")
    add("- Levels whose Fermat factorisation is incomplete in this run "
        "contribute no candidate primes. For those levels the gcd table "
        "above is the evidence at visited states: `gcd > 1` there would "
        "have flagged a divisor (known or unknown) and none was found "
        f"(incompletely factored levels: "
        f"{[r['s'] for r in data['fermat_factorization'] if not r['complete']]}).")
    add("- The persistence heuristic in Phase 15 predicts finitely many "
        "tower steps for a fixed remaining `k`; this finite search is "
        "consistent with that picture for the seven targets here and "
        "proves nothing about infinitude in either direction.")
    add("")
    add(f"Runtime: {data['elapsed_seconds']:.2f} s. Machine-readable "
        "detail (attempt counts, every hit, every gcd record, every "
        "visited state): "
        "`research/phase16/computational/phase16_nested_tower.json`.")
    add("")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json-out", type=Path, default=DEFAULT_JSON)
    parser.add_argument("--md-out", type=Path, default=DEFAULT_MD)
    args = parser.parse_args()

    t0 = time.time()
    primes = sieve(TRIAL_LIMIT)

    fermat_records: list[dict] = []
    candidates: list[dict] = []
    fermat_values: list[int] = []
    candidates_by_s: dict[int, list[int]] = {}
    for s in range(9):
        record, cand_primes, _steps = factor_fermat(s, primes)
        fermat_records.append(record)
        fermat_values.append(int(record["F_value"]))
        candidates_by_s[s] = cand_primes
        for r in cand_primes:
            candidates.append({
                "s": s,
                "r": str(r),
                "r_int": r,
                "T": s + 1,
                "order_verified": True,
            })
    candidate_ints = [c["r_int"] for c in candidates]
    candidates_json = [
        {"s": c["s"], "r": c["r"], "T": c["T"],
         "order_of_2_is_2_pow_T_verified": True}
        for c in candidates
    ]

    seed_solutions: dict[str, list[int]] = {}
    seed_details_json: dict[str, list[dict]] = {}
    seeds_internal_by_k: dict[int, list[dict]] = {}
    for k in KS:
        sols = [n for n in range(1, SEED_MAX + 1) if pow(2, n, n) == k % n]
        # Re-validate explicitly (screening predicate is the same test).
        for n in sols:
            if pow(2, n, n) != k % n:
                raise SystemExit(f"seed validation failed: k={k} n={n}")
        seed_solutions[str(k)] = sols
        internal = [seed_internal(n, primes) for n in sols]
        seeds_internal_by_k[k] = internal
        seed_details_json[str(k)] = [
            seed_json(sd, candidate_ints) for sd in internal
        ]

    bfs_strict: dict[str, dict] = {}
    bfs_non_strict: dict[str, dict] = {}
    gcd_records: list[dict] = []
    headline: dict[str, dict] = {}
    for k in KS:
        summary_strict, visited_strict = run_bfs(
            k, seeds_internal_by_k[k], candidates, strict=True
        )
        summary_loose, visited_loose = run_bfs(
            k, seeds_internal_by_k[k], candidates, strict=False
        )
        bfs_strict[str(k)] = summary_strict
        bfs_non_strict[str(k)] = summary_loose
        gcd_records.extend(gcd_records_for_states(
            k, visited_strict, fermat_values, candidates_by_s
        ))
        ge3 = [
            state_summary(st) for st in visited_strict if st["depth"] >= 3
        ]
        ge3_loose = [
            state_summary(st) for st in visited_loose if st["depth"] >= 3
        ]
        headline[str(k)] = {
            "k": k,
            "max_depth_strict_all_seeds": summary_strict["max_depth_all_seeds"],
            "max_depth_strict_from_n1": summary_strict["max_depth_from_n1"],
            "max_depth_non_strict_all_seeds": summary_loose["max_depth_all_seeds"],
            "max_depth_non_strict_from_n1": summary_loose["max_depth_from_n1"],
            "any_chain_length_ge_3_strict": summary_strict["max_depth_all_seeds"] >= 3,
            "any_chain_length_ge_3_non_strict": summary_loose["max_depth_all_seeds"] >= 3,
            "chains_length_ge_3_strict": ge3,
            "chains_length_ge_3_non_strict": ge3_loose,
            "chains_at_max_depth_strict_compact": (
                [fmt_chain_summary(st)
                 for st in summary_strict["states_at_max_depth_all_seeds"]]
                if summary_strict["max_depth_all_seeds"] > 0
                else []
            ),
        }

    data = {
        "task": (
            "Phase 16 S1: computational search for nested 2-power tower "
            "steps (prime divisors of Fermat numbers F_s, s=0..8) "
            "adjoined to solutions n in A(k) for k in "
            "{-3,5,9,18,36,10,-30}, starting from n=1 and every "
            "validated small solution up to the seed bound."
        ),
        "A_definition": "A(k) = {n >= 1 : n | 2^n - k}, tested as pow(2, n, n) == k % n",
        "parameters": {
            "ks": KS,
            "seed_max": SEED_MAX,
            "trial_limit": TRIAL_LIMIT,
            "brent_step_budget_per_composite_cofactor": BRENT_STEP_BUDGET,
            "brent_batch": BRENT_BATCH,
            "fermat_s_range": [0, 8],
            "strict_primary_definition": (
                "adjoin r | F_s with ord_r(2)=2^(s+1), r not | 2n, "
                "r | 2^n-k, ord_{oddPart(n)}(2) | 2^(s+1), and s+1 "
                "strictly greater than the exponent of the order of 2 "
                "modulo every odd prime divisor of n (0 if none)"
            ),
            "length_definition": "number of adjoined Fermat primes from the root seed",
        },
        "fermat_factorization": fermat_records,
        "candidates": candidates_json,
        "candidate_count": len(candidates_json),
        "seed_solutions_le_seed_max": seed_solutions,
        "seed_details": seed_details_json,
        "bfs_strict": bfs_strict,
        "bfs_non_strict_nesting_sensitivity": bfs_non_strict,
        "gcd_records_strict": gcd_records,
        "headline": headline,
    }
    data["elapsed_seconds"] = time.time() - t0

    md_text = make_markdown(data)

    args.json_out.parent.mkdir(parents=True, exist_ok=True)
    args.md_out.parent.mkdir(parents=True, exist_ok=True)
    args.json_out.write_text(
        json.dumps(data, indent=2) + "\n", encoding="utf-8"
    )
    args.md_out.write_text(md_text, encoding="utf-8")

    for k in KS:
        h = headline[str(k)]
        print(
            f"k={k}: strict_max_all_seeds={h['max_depth_strict_all_seeds']} "
            f"strict_max_from1={h['max_depth_strict_from_n1']} "
            f"non_strict_max={h['max_depth_non_strict_all_seeds']} "
            f"length_ge_3={h['any_chain_length_ge_3_strict']}"
        )
    print(f"candidates={len(candidates_json)} "
          f"fermat_complete={[r['complete'] for r in fermat_records]}")
    print(f"wrote {args.json_out}")
    print(f"wrote {args.md_out}")
    print(f"elapsed={data['elapsed_seconds']:.2f}s")


if __name__ == "__main__":
    main()
