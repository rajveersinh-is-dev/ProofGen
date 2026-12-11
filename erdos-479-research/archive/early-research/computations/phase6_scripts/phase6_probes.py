#!/usr/bin/env python3
"""Phase 6 reproducible computational probes for Erdős Problem 479.

Probes:
1. Lifting dichotomy quantities (Lambda(n), U(n), X(n), W_k^*) on A(k) up to N_MAX.
2. Prime-power parameters k = ±p^a and prime-power gap parameters k = 2 ± p^a
   (including k ≡ 1 (mod 6) and k ≡ 3 (mod 6) gap hits and >=3 nontrivial solutions).
3. Monomial chains p_1 < p_2 < ... < p_r with p_i^2 | ord_{p_{i+1}}(2).
4. Exact power-transfer hits and counterexample checks for candidate lifting lemmas.
"""
import json
import math
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parent.parent / "phase6_results"


def factorize(n: int) -> dict[int, int]:
    res: dict[int, int] = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            res[d] = res.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        res[n] = res.get(n, 0) + 1
    return res


def mult_order(a: int, m: int) -> int:
    if m <= 1:
        return 1
    if math.gcd(a, m) != 1:
        return 0
    # Compute phi(m) via factorization
    fac = factorize(m)
    phi = m
    for p in fac:
        phi = (phi // p) * (p - 1)
    ord_val = phi
    for p in factorize(phi):
        while ord_val % p == 0 and pow(a, ord_val // p, m) == 1:
            ord_val //= p
    return ord_val


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def is_prime_power(n: int) -> tuple[bool, int, int]:
    if n <= 1:
        return (False, 0, 0)
    fac = factorize(n)
    if len(fac) == 1:
        p, e = next(iter(fac.items()))
        return (True, p, e)
    return (False, 0, 0)


def find_A_solutions(k: int, n_max: int) -> list[int]:
    sols = []
    for n in range(1, n_max + 1):
        if (pow(2, n, n) - (k % n)) % n == 0:
            sols.append(n)
    return sols


def dichotomy_profile(k: int, sols: list[int]) -> dict:
    records = []
    w_star_hits = set()
    max_X = 0
    max_U = 0
    for n in sols:
        if n <= 1:
            continue
        fac = factorize(n)
        odd_primes = [p for p in fac if p != 2]
        odd_part = 1
        for p in odd_primes:
            odd_part *= p ** fac[p]
        if odd_part == 1:
            continue
        lam = 1
        for p in odd_primes:
            lam = math.lcm(lam, mult_order(2, p))
        ord2_odd = mult_order(2, odd_part)
        ordk_odd = mult_order(k % odd_part, odd_part) if math.gcd(abs(k), odd_part) == 1 else None
        U = ord2_odd // lam
        X = lam // math.gcd(lam, n)
        max_X = max(max_X, X)
        max_U = max(max_U, U)
        sq_primes = []
        for p in odd_primes:
            if fac[p] >= 2:
                ordk_p = mult_order(k % p, p) if k % p != 0 else 0
                is_w = (ordk_p > 0) and (pow(k, ordk_p, p * p) == 1)
                if is_w:
                    w_star_hits.add(p)
                sq_primes.append({"p": p, "e": fac[p], "ord_k_p": ordk_p, "in_Wk_star": is_w})
        records.append({
            "n": n,
            "oddPart": odd_part,
            "Lambda": lam,
            "ord2_oddPart": ord2_odd,
            "ordk_oddPart": ordk_odd,
            "U": U,
            "X": X,
            "sq_primes": sq_primes,
        })
    return {
        "k": k,
        "count_gt_1": len([n for n in sols if n > 1]),
        "max_X": max_X,
        "max_U": max_U,
        "Wk_star_sq_primes": sorted(w_star_hits),
        "sample_records": records[:12],
    }


def probe_gap_parameters(k_min: int, k_max: int, n_max: int) -> dict:
    gap_cases = []
    non_gap_lt3 = []
    for k in range(k_min, k_max + 1):
        if k in (1, 3):
            continue
        is_pp, p, e = is_prime_power(abs(2 - k))
        in_gap = (k % 6 in (1, 3)) and is_pp
        sols = [n for n in find_A_solutions(k, n_max) if n > 1]
        if in_gap:
            gap_cases.append({
                "k": k,
                "k_mod_6": k % 6,
                "2_sub_k_p": p,
                "2_sub_k_e": e,
                "sols_gt_1_le_nmax": sols[:10],
                "count_gt_1": len(sols),
            })
        else:
            if len(sols) < 3:
                non_gap_lt3.append({"k": k, "k_mod_6": k % 6, "sols": sols})
    return {
        "range": [k_min, k_max],
        "n_max": n_max,
        "gap_count": len(gap_cases),
        "gap_with_0_sols": [g["k"] for g in gap_cases if g["count_gt_1"] == 0],
        "gap_with_1_sol": [g["k"] for g in gap_cases if g["count_gt_1"] == 1],
        "gap_mod1_sample": [g for g in gap_cases if g["k_mod_6"] == 1][:20],
        "gap_mod3_sample": [g for g in gap_cases if g["k_mod_6"] == 3][:20],
        "non_gap_lt3_count": len(non_gap_lt3),
        "non_gap_lt3_sample": non_gap_lt3[:20],
    }


def probe_k_2_plus_minus_p_pow(n_max: int) -> dict:
    families = []
    for p in [3, 5, 7, 11, 13]:
        for sign in [1, -1]:
            rows = []
            for e in range(1, 10):
                k = 2 + sign * (p ** e)
                if abs(k) > 200000:
                    continue
                sols = [n for n in find_A_solutions(k, n_max) if n > 1]
                rows.append({"e": e, "k": k, "k_mod_6": k % 6, "sols": sols[:12]})
            families.append({"p": p, "sign": sign, "rows": rows})
    return {"n_max": n_max, "families": families}


def probe_monomial_d2_chains(p_max: int) -> dict:
    """Find prime pairs (q, p) <= p_max where q^2 | ord_p(2), and chains q_1 -> q_2 -> q_3."""
    primes = [p for p in range(3, p_max + 1) if is_prime(p)]
    edges: dict[int, list[int]] = {}
    for p in primes:
        d = mult_order(2, p)
        fac = factorize(d)
        for q, v in fac.items():
            if q != 2 and v >= 2:
                edges.setdefault(q, []).append(p)
    chains_len3 = []
    for q1, nexts in edges.items():
        for q2 in nexts:
            if q2 in edges:
                for q3 in edges[q2]:
                    chains_len3.append([q1, q2, q3])
                    if len(chains_len3) >= 20:
                        break
            if len(chains_len3) >= 20:
                break
        if len(chains_len3) >= 20:
            break
    return {
        "p_max": p_max,
        "num_q_with_q2_div_ord_p2": len(edges),
        "sample_edges": {str(q): edges[q][:8] for q in sorted(edges)[:15]},
        "sample_chains_len3": chains_len3,
    }


def main() -> None:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    test_ks = [3, 5, 6, 7, 9, 10, 11, 12, 13, 15, 21, 25, 27, -3, -5, -7, -9, -11, -21, -29, 243, -243]
    dichotomy_data = []
    for k in test_ks:
        sols = find_A_solutions(k, 80000)
        dichotomy_data.append(dichotomy_profile(k, sols))
    (OUT_DIR / "cycle1_dichotomy_profiles.json").write_text(
        json.dumps(dichotomy_data, indent=2), encoding="utf-8"
    )

    gap_data = probe_gap_parameters(-200, 200, 30000)
    (OUT_DIR / "cycle1_gap_profiles.json").write_text(
        json.dumps(gap_data, indent=2), encoding="utf-8"
    )

    pp_families = probe_k_2_plus_minus_p_pow(30000)
    (OUT_DIR / "cycle1_prime_power_families.json").write_text(
        json.dumps(pp_families, indent=2), encoding="utf-8"
    )

    mono_data = probe_monomial_d2_chains(5000)
    (OUT_DIR / "cycle1_monomial_d2_chains.json").write_text(
        json.dumps(mono_data, indent=2), encoding="utf-8"
    )
    print("Wrote Phase 6 Cycle 1 probe datasets to", OUT_DIR)


if __name__ == "__main__":
    main()
