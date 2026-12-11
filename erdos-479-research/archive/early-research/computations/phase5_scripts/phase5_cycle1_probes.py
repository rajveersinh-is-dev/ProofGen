#!/usr/bin/env python3
"""Phase 5 Cycle 1 Computational Probes for Erdős Problem 479.

Explores:
1. Divisibility chains n_0 | n_1 | n_2 ... inside A(k) for k in K_remaining ∩ [-40, 40]
   (testing H_seeded_noncoprime_adjoin empirically).
2. Prime-power / non-coprime chains n -> n * p^e and n -> n * 2^e inside A(k).
3. Multiplicity gaps for k ≡ 1, 3 (mod 6) with |2 - k| = p^m in K_remaining ∩ [-100, 100]
   up to n = 1_000_000 (searching for a second solution > 1 and testing obstructions).
4. Dynamical system f(x) = 2^x mod M (checking fixed points & cycles for composite moduli M
   and whether n | 2^n - k can be forced by preperiodic/periodic orbits).
"""
import json
import math
from pathlib import Path


def factorize(n: int) -> dict[int, int]:
    fac: dict[int, int] = {}
    x = abs(n)
    d = 2
    while d * d <= x:
        while x % d == 0:
            fac[d] = fac.get(d, 0) + 1
            x //= d
        d += 1 if d == 2 else 2
    if x > 1:
        fac[x] = fac.get(x, 0) + 1
    return fac


def is_pow_two_pm(k: int) -> bool:
    if k in (-1, 0, 1):
        return True
    x = abs(k)
    return (x & (x - 1)) == 0


def in_A(n: int, k: int) -> bool:
    return n >= 1 and (pow(2, n, n) - (k % n)) % n == 0


def longest_divisibility_chain(nums: list[int]) -> list[int]:
    """Longest chain n_0 | n_1 | ... among sorted positive integers > 1."""
    if not nums:
        return []
    s = sorted(nums)
    dp = [[x] for x in s]
    best = dp[0]
    for i in range(len(s)):
        for j in range(i):
            if s[i] % s[j] == 0 and len(dp[j]) + 1 > len(dp[i]):
                dp[i] = dp[j] + [s[i]]
        if len(dp[i]) > len(best):
            best = dp[i]
    return best


def main() -> None:
    limit_chain = 200_000
    k_small = [k for k in range(-40, 41) if not is_pow_two_pm(k)]

    # 1. Collect all n in [2, limit_chain] for k_small in one pass per n!
    # Actually 2^n mod n only depends on n!
    pow2_mod_n = [0] * (limit_chain + 1)
    for n in range(2, limit_chain + 1):
        pow2_mod_n[n] = pow(2, n, n)

    chain_summary = {}
    for k in k_small:
        sols = [n for n in range(2, limit_chain + 1) if (pow2_mod_n[n] - k) % n == 0]
        chain = longest_divisibility_chain(sols)
        odd_sols = [n for n in sols if n % 2 == 1]
        even_sols = [n for n in sols if n % 2 == 0]
        # Check nontrivial pairs (a, b) with a | b, a > 1
        div_pairs = []
        for i in range(len(sols)):
            for j in range(i + 1, len(sols)):
                if sols[j] % sols[i] == 0:
                    div_pairs.append((sols[i], sols[j], sols[j] // sols[i]))
        chain_summary[str(k)] = {
            "count_le_200k": len(sols),
            "sols_sample": sols[:15],
            "longest_chain": chain,
            "div_pairs_sample": div_pairs[:10],
            "num_div_pairs": len(div_pairs),
        }

    # 2. Check unresolved |A(k) ∩ {n > 1}| >= 2 cases for k in [-100, 100]
    # Those are k ≡ 1, 3 (mod 6) in K_remaining where |2 - k| = p^m (p >= 5 prime).
    gap_cases = []
    for k in range(-100, 101):
        if is_pow_two_pm(k):
            continue
        if k % 6 not in (1, 3):
            continue
        diff = abs(2 - k)
        fac = factorize(diff)
        if len(fac) == 1:
            p = next(iter(fac))
            if p >= 5 or k == 3:
                gap_cases.append((k, diff, fac))

    gap_results = []
    limit_gap = 1_000_000
    pow2_gap = pow2_mod_n + [pow(2, n, n) for n in range(limit_chain + 1, limit_gap + 1)]
    for k, diff, fac in gap_cases:
        sols = [n for n in range(2, limit_gap + 1) if (pow2_gap[n] - k) % n == 0]
        gap_results.append({
            "k": k,
            "abs_2_minus_k": diff,
            "fac_2_minus_k": fac,
            "sols_le_1M": sols,
            "sols_fac": {str(s): factorize(s) for s in sols},
        })

    # 3. Check 3-element and higher-element divisibility chains up to 1M for k in [-25, 25]
    chains_1M = {}
    for k in [k for k in range(-25, 26) if not is_pow_two_pm(k)]:
        sols = [n for n in range(2, limit_gap + 1) if (pow2_gap[n] - k) % n == 0]
        chain = longest_divisibility_chain(sols)
        chains_1M[str(k)] = {
            "count_le_1M": len(sols),
            "longest_chain_1M": chain,
            "max_omegaO": max((sum(1 for p in factorize(n) if p != 2) for n in sols), default=0),
        }

    out = {
        "search_range_chains": [2, limit_chain],
        "search_range_gap_1M": [2, limit_gap],
        "chain_summary_200k": chain_summary,
        "gap_cases_1M": gap_results,
        "chains_1M_summary": chains_1M,
    }
    out_path = Path("erdos-479-research/research/computations/phase5_results/cycle1_probes.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Wrote {out_path}; gap_cases={len(gap_results)}")
    for g in gap_results:
        print(f"  gap k={g['k']} (|2-k|={g['abs_2_minus_k']}): sols<=1M = {g['sols_le_1M']}")
    longest_overall = max(
        ((len(v["longest_chain_1M"]), int(k), v["longest_chain_1M"]) for k, v in chains_1M.items()),
        default=(0, 0, []),
    )
    print(f"  longest chain <=1M: {longest_overall}")


if __name__ == "__main__":
    main()
