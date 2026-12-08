#!/usr/bin/env python3
"""
Phase 12 -- deterministic preseed-chain search for A(k) = {n >= 1 : n | 2^n - k}.

Uses the exact criterion `preseed_adjoin_prime_iff`
(ProofGen/Erdos479/Phase10StructuralAndObstructions.lean, ~line 65):

  M >= 1, p prime, p does not divide 2*M  =>
    M*p in A k  <=>  (2^(v2 M) : Z) | k
                   and (p : Z) | 2^M - k
                   and ((2 : ZMod (oddPart M))^M)^p = (k : ZMod (oddPart M)).

A preseed chain is M_0 | M_1 | ... with M_{i+1} = M_i * p_i, p_i prime,
p_i not dividing 2*M_i, satisfying (A), (B), (C) at each step.  Every M_i with
i >= 1 then lies in A(k) by the iff, and each step is re-validated exactly with
pow(2, M, M) == k % M.

Standard library only.  Deterministic: fixed Miller-Rabin bases, fixed
Pollard-Brent seeds/parameters, sorted branching order.
"""

import json
import math
import os
import sys
import time
from collections import Counter

# ----------------------------------------------------------------------------
# Configuration (finite, explicit budget -- see PHASE12_PRESEED_CHAINS.md)
# ----------------------------------------------------------------------------
K_LIST = [-30, -6, 10, 18, 36, 50, -26, 3, 5, 7, 9, 11, 21, 25, 49, -3, -7, -11]
SEED_MAX = 30
DEPTH = 6                 # maximum number of prime-adjoining steps
NODE_BUDGET_PER_K = 20000  # factorisation/extension nodes per k
M_MAX = 600               # hard cap on |M| so that 2^M stays tractable
TRIAL_LIMIT = 10 ** 7      # trial division bound
RHO_ITERS = 2000000       # bounded Pollard-Brent work per composite cofactor
MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
JSON_PATH = os.path.join(SCRIPT_DIR, "phase12_preseed_chains.json")


# ----------------------------------------------------------------------------
# Number theory helpers
# ----------------------------------------------------------------------------
def v2(n):
    """2-adic valuation of a positive integer."""
    s = 0
    while n % 2 == 0:
        n //= 2
        s += 1
    return s


def odd_part(n):
    return n >> v2(n)


def sieve(limit):
    """All primes <= limit (bytearray sieve)."""
    if limit < 2:
        return []
    bs = bytearray(b"\x01") * (limit + 1)
    bs[0:2] = b"\x00\x00"
    for i in range(2, int(limit ** 0.5) + 1):
        if bs[i]:
            start = i * i
            bs[start:limit + 1:i] = b"\x00" * (((limit - start) // i) + 1)
    return [i for i in range(2, limit + 1) if bs[i]]


def is_prime(n):
    """Miller-Rabin.

    The fixed base set is a *proven* deterministic primality test for
    n < 3.3 * 10^24.  Above that bound it is a strong probable-prime test;
    the report labels any reliance above the bound honestly.
    """
    if n < 2:
        return False
    for p in MR_BASES:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR_BASES:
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


def pollard_brent(n, iters):
    """Deterministic Brent variant of Pollard rho.  Returns a factor or None."""
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    for c in range(1, 8):
        y, r, q, g = 2, 1, 1, 1
        m = 128
        it = 0
        ys = y
        while g == 1 and it < iters:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                for _ in range(min(m, r - k)):
                    y = (y * y + c) % n
                    q = q * abs(x - y) % n
                g = math.gcd(q, n)
                k += m
                it += m
            r *= 2
        if g == 1:
            continue
        if g == n:
            while it < iters:
                ys = (ys * ys + c) % n
                g = math.gcd(abs(x - ys), n)
                it += 1
                if g > 1:
                    break
        if 1 < g < n:
            return g
    return None


def factor_distinct(n, primes, state):
    """Distinct prime factors of n >= 2.

    Trial division by `primes` (up to TRIAL_LIMIT) then bounded Pollard rho.
    `state['incomplete']` counts cofactors left unfactored; `state['above_mr']`
    counts primality decisions taken above the proven Miller-Rabin bound.
    """
    factors = set()
    for p in primes:
        if p * p > n:
            break
        if n % p == 0:
            factors.add(p)
            while n % p == 0:
                n //= p
    if n == 1:
        return factors
    # remaining cofactor
    pending = [n]
    while pending:
        m = pending.pop()
        if m == 1:
            continue
        if is_prime(m):
            if m > 3_317_044_064_679_887_385_961_981:
                state['above_mr'] += 1
            factors.add(m)
            continue
        d = pollard_brent(m, RHO_ITERS)
        if d is None or d == m:
            state['incomplete'] += 1
            continue
        pending.append(d)
        pending.append(m // d)
    return factors


# ----------------------------------------------------------------------------
# Search
# ----------------------------------------------------------------------------
def cond_A(k, M):
    """(2^(v2 M) : Z) | k."""
    return k % (1 << v2(M)) == 0


def cond_B(k, M, p):
    """p | 2^M - k  <=>  2^M = k (mod p)."""
    return (pow(2, M, p) - k) % p == 0


def cond_C(k, M, p):
    """((2 mod oddPart M)^M)^p = k (mod oddPart M)."""
    o = odd_part(M)
    if o == 1:
        return True
    return pow(pow(2, M, o), p, o) == k % o


def exact_member(k, n):
    """Independent exact check n | 2^n - k."""
    return pow(2, n, n) == k % n


def search_k(k, primes):
    seeds = list(range(1, SEED_MAX + 1)) if k % 2 == 0 else list(range(1, SEED_MAX + 1, 2))
    cache = {}
    nodes = [0]
    state = {'incomplete': 0, 'above_mr': 0}
    per_seed = {}
    all_chains = []  # (length, seed, primes tuple, final M)
    truncated = [False]

    def factors_of(M):
        if M not in cache:
            N = abs((1 << M) - k)  # p | 2^M - k  <=>  p | |2^M - k|
            cache[M] = factor_distinct(N, primes, state) if N >= 2 else set()
        return cache[M]

    def record(seed, chain, M):
        per_seed.setdefault(seed, {"length": 0, "primes": [], "final_M": seed,
                                  "validated": exact_member(k, seed) if M == seed else True})
        entry = per_seed[seed]
        if len(chain) > entry["length"]:
            per_seed[seed] = {
                "length": len(chain),
                "primes": list(chain),
                "final_M": M,
                "validated": exact_member(k, M),
            }

    def dfs(M, chain, seed):
        if nodes[0] >= NODE_BUDGET_PER_K:
            truncated[0] = True
            return
        nodes[0] += 1
        record(seed, chain, M)
        if len(chain) >= DEPTH or M >= M_MAX:
            return
        if not cond_A(k, M):
            return  # A depends only on v2(M); odd prime steps never change it
        for p in sorted(factors_of(M)):
            if p < 2:
                continue
            if (2 * M) % p == 0:
                continue
            if not cond_B(k, M, p):       # by construction of the factor, holds
                continue
            if not cond_C(k, M, p):
                continue
            Mp = M * p
            if Mp > M_MAX:
                continue
            if not exact_member(k, Mp):
                # Would contradict the exact iff; never expected.
                continue
            new_chain = chain + (p,)
            all_chains.append((len(new_chain), seed, new_chain, Mp))
            dfs(Mp, new_chain, seed)

    for seed in seeds:
        dfs(seed, (), seed)

    # Longest chain overall (tie-break: smaller seed, then lexicographic).
    longest = max(all_chains, key=lambda c: (c[0], -c[1], tuple(-p for p in c[2])),
                  default=None)
    result = {
        "k": k,
        "seeds_used": seeds,
        "nodes": nodes[0],
        "node_budget_hit": truncated[0],
        "num_valid_extensions": len(all_chains),
        "chains_by_length": dict(sorted(Counter(c[0] for c in all_chains).items())),
        "incomplete_factorisations": state['incomplete'],
        "primality_decisions_above_proven_MR_bound": state['above_mr'],
        "per_seed": {str(s): per_seed[s] for s in sorted(per_seed)},
    }
    if longest is not None:
        length, seed, chain, final_M = longest
        result["longest"] = {
            "length": length,
            "seed": seed,
            "primes": list(chain),
            "final_M": final_M,
            "validated": exact_member(k, final_M),
        }
        # Repeatable-step test: can the last prime be adjoined once more?
        p_last = chain[-1]
        repeatable = ((2 * final_M) % p_last != 0
                      and cond_A(k, final_M)
                      and cond_B(k, final_M, p_last)
                      and cond_C(k, final_M, p_last)
                      and exact_member(k, final_M * p_last))
        result["longest"]["last_prime_repeatable"] = repeatable
        result["longest"]["repeated_prime_in_chain"] = (
            len(set(chain)) != len(chain))
    else:
        result["longest"] = None
    return result


def main():
    t0 = time.time()
    primes = sieve(TRIAL_LIMIT)
    per_k = [search_k(k, primes) for k in K_LIST]
    elapsed = time.time() - t0
    out = {
        "description": "Phase 12 preseed-chain search for A(k) = {n : n | 2^n - k}",
        "criterion": "preseed_adjoin_prime_iff (Phase10StructuralAndObstructions.lean)",
        "parameters": {
            "k_list": K_LIST,
            "seed_max": SEED_MAX,
            "depth": DEPTH,
            "node_budget_per_k": NODE_BUDGET_PER_K,
            "M_max": M_MAX,
            "trial_limit": TRIAL_LIMIT,
            "pollard_brent_iterations": RHO_ITERS,
            "miller_rabin_bases": list(MR_BASES),
            "primes_up_to_trial_limit": len(primes),
        },
        "elapsed_seconds": round(elapsed, 3),
        "per_k": per_k,
    }
    os.makedirs(os.path.dirname(JSON_PATH), exist_ok=True)
    with open(JSON_PATH, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2, sort_keys=False)
        f.write("\n")

    print("k        longest  seed  final_M  repeat  nodes  budget  incomplete  by_length")
    for r in per_k:
        lg = r["longest"]
        if lg:
            print(f"{r['k']:>5}  {lg['length']:>7}  {lg['seed']:>4}  {lg['final_M']:>7}"
                  f"  {str(lg['last_prime_repeatable']):>6}  {r['nodes']:>5}"
                  f"  {str(r['node_budget_hit']):>6}  {r['incomplete_factorisations']:>10}"
                  f"  {r['chains_by_length']}")
        else:
            print(f"{r['k']:>5}  {'-':>7}  {'-':>4}  {'-':>7}  {'-':>6}  {r['nodes']:>5}"
                  f"  {str(r['node_budget_hit']):>6}  {r['incomplete_factorisations']:>10}  {{}}")
    print(f"elapsed: {elapsed:.1f}s -> {JSON_PATH}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
