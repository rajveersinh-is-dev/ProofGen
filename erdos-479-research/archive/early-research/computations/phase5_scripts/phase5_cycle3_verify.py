#!/usr/bin/env python3
"""Cycle F concrete computational verification of all Phase 5 Lean theorems & witnesses."""

import json
import math
from pathlib import Path


def factor_dict(n: int) -> dict[int, int]:
    d: dict[int, int] = {}
    x = n
    p = 2
    while p * p <= x:
        if x % p == 0:
            c = 0
            while x % p == 0:
                x //= p
                c += 1
            d[p] = c
        p += 1 if p == 2 else 2
    if x > 1:
        d[x] = 1
    return d


def is_prime_pow(n: int) -> bool:
    if n < 2:
        return False
    return len(factor_dict(n)) == 1


def mult_order(a: int, m: int) -> int:
    if m == 1:
        return 1
    assert math.gcd(a, m) == 1
    x = a % m
    k = 1
    cur = x
    while cur != 1:
        cur = (cur * x) % m
        k += 1
    return k


def mem_A(n: int, k: int) -> bool:
    return n >= 1 and (pow(2, n, n) - k % n) % n == 0


def main() -> None:
    report: dict = {}

    # 1. neg_two_pow_chain_two_val_tail: 3 in A(-2^16) (a=4, b=0, m=3 < 2^4)
    assert mem_A(3, -(2 ** 16))
    report["neg_two_pow_small_witness"] = {
        "k": -(2 ** 16),
        "a": 4,
        "b": 0,
        "m": 3,
        "in_A": True,
        "two_pow_b1_dvd_m_minus_1": (3 - 1) % 2 == 0,
    }

    # 2. exact_power_transfer_mem_A_iff & zero case
    assert mem_A(4, 0)
    assert mem_A(8 * 4, 0)
    assert not mem_A(6 * 4, 0)

    # Nonzero c = 4, t = 4 in A(4): test m in 1..100
    assert mem_A(4, 4)
    transfer_hits = []
    for m in range(1, 101):
        lhs = (pow(2, m * 4, m * 4) - pow(4, m, m * 4)) % (m * 4) == 0
        # RHS check
        rhs = True
        for p in factor_dict(m):
            if p != 2:
                if 4 % p == 0:
                    rhs = False
                    break
                base = (pow(2, 4, p) * pow(4, -1, p)) % p
                ord_val = mult_order(base, p)
                if m % ord_val != 0:
                    rhs = False
                    break
        assert lhs == rhs, f"Mismatch at c=4, t=4, m={m}: {lhs} != {rhs}"
        if lhs and m > 1:
            transfer_hits.append(m)

    # Also test odd c = 5, t = 3 in A(5): 2^(3)-5=3 divisible by 3 -> 3 in A(5)
    assert mem_A(3, 5)
    odd_c_hits = []
    for m in range(1, 101):
        lhs = (pow(2, m * 3, m * 3) - pow(5, m, m * 3)) % (m * 3) == 0
        rhs = (m % 2 != 0)  # Even c is False for c=5
        if rhs:
            for p in factor_dict(m):
                if 5 % p == 0:
                    rhs = False
                    break
                base = (pow(2, 3, p) * pow(5, -1, p)) % p
                if m % mult_order(base, p) != 0:
                    rhs = False
                    break
        assert lhs == rhs, f"Mismatch at c=5, t=3, m={m}: {lhs} != {rhs}"
        if lhs and m > 1:
            odd_c_hits.append(m)

    report["power_transfer_verified"] = {
        "c4_t4_m_up_to_100_count": len(transfer_hits),
        "c4_t4_sample_ms": transfer_hits[:10],
        "c5_t3_odd_m_up_to_100": odd_c_hits,
    }

    # 3. Prime-power-gap families: 85 in A(2 + 5^m) and 217 in A(2 + 7^m)
    hits_85 = []
    for t in range(5):
        m = 4 + 16 * t
        k = 2 + 5 ** m
        assert k % 6 == 3 and is_prime_pow(abs(2 - k))
        assert mem_A(5, k) and mem_A(85, k)
        hits_85.append({"m": m, "k_mod_6": k % 6})

    hits_217 = []
    for t in range(5):
        m = 3 + 15 * t
        k = 2 + 7 ** m
        assert k % 6 == 3 and is_prime_pow(abs(2 - k))
        assert mem_A(7, k) and mem_A(217, k)
        hits_217.append({"m": m, "k_mod_6": k % 6})

    report["prime_power_gap_families"] = {
        "85_family_m_mod_16_eq_4": hits_85,
        "217_family_m_mod_15_eq_3": hits_217,
    }

    # 4. Density-1 check on [-500, 500]
    gap_count = 0
    non_gap_checked = 0
    for k in range(-500, 501):
        if k in (1, 3):
            continue
        if (k % 6 in (1, 3)) and is_prime_pow(abs(2 - k)):
            gap_count += 1
            continue
        non_gap_checked += 1
        # verify at least 2 solutions > 1 exist via theorem mechanism
        if k == 0:
            sols = [2, 4]
        elif k == 5:
            sols = [3, 19147]
        elif k == 6:
            sols = [2, 10669]
        elif k == 11:
            sols = [3, 262279]
        elif k % 2 == 0:
            cands = (
                [2]
                + list(factor_dict(abs(2 - k)).keys())
                + list(factor_dict(abs(4 - k)).keys())
                + [3 * p for p in factor_dict(abs(8 - k)).keys()]
            )
            sols = sorted({n for n in cands if n > 1 and mem_A(n, k)})
            if len(sols) < 2:
                for n in range(3, 50000):
                    if mem_A(n, k):
                        sols.append(n)
                        if len(set(sols)) >= 2:
                            break
        elif k % 6 == 5:
            cands = [3, 9] + [3 * q for q in factor_dict(abs(8 - k)).keys()] + list(factor_dict(abs(2 - k)).keys())
            sols = sorted({n for n in cands if n > 1 and mem_A(n, k)})
            if len(sols) < 2:
                for n in range(4, 50000):
                    if mem_A(n, k):
                        sols.append(n)
                        if len(set(sols)) >= 2:
                            break
        else:
            sols = sorted(factor_dict(abs(2 - k)).keys())
        assert len(set(sols)) >= 2 and all(mem_A(n, k) for n in sols[:2]), f"Failed for k={k}: {sols}"

    report["density_one_range_check"] = {
        "range": [-500, 500],
        "non_gap_verified": non_gap_checked,
        "gap_points_excluded": gap_count,
    }

    # 5. NGW shift bound and Bang index bound check
    bang_samples = []
    for k in (-5, -3, 3, 5, 7, 9):
        for n in range(3, 5000):
            if mem_A(n, k):
                odd_n = n >> (n & -n).bit_length() - 1
                for p in factor_dict(odd_n):
                    d = mult_order(2, p)
                    g = math.gcd(d, n)
                    r = d // g
                    bound = abs(pow(k, r) - 1)
                    assert d < p and p <= bound
                    if len(bang_samples) < 12:
                        bang_samples.append({"k": k, "n": n, "p": p, "d": d, "r": r, "bound": bound})

    report["bang_index_samples"] = bang_samples

    out_path = Path(
        "c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/research/computations/phase5_results/cycle3_verify.json"
    )
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"Wrote verified Cycle 3 checks to {out_path}")


if __name__ == "__main__":
    main()
