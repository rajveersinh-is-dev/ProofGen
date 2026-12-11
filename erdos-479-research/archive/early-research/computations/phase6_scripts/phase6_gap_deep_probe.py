#!/usr/bin/env python3
"""Deep computational checks for Phase 6 Tracks A, B, C."""
import json
import math
from pathlib import Path
from phase6_probes import factorize, mult_order, is_prime, find_A_solutions

OUT_DIR = Path(__file__).resolve().parent.parent / "phase6_results"


def check_exact_ordk_eq_X(k_list: list[int], n_max: int) -> dict:
    mismatches = []
    checked = 0
    dvd_failures = []
    for k in k_list:
        for n in find_A_solutions(k, n_max):
            if n <= 1:
                continue
            fac = factorize(n)
            odd_part = 1
            odd_primes = []
            for p, e in fac.items():
                if p != 2:
                    odd_part *= p ** e
                    odd_primes.append(p)
            if odd_part == 1:
                continue
            checked += 1
            lam = 1
            for p in odd_primes:
                lam = math.lcm(lam, mult_order(2, p))
            X = lam // math.gcd(lam, n)
            ordk = mult_order(k % odd_part, odd_part)
            if ordk != X:
                mismatches.append({"k": k, "n": n, "ordk": ordk, "X": X})
            if (pow(k, X, odd_part) - 1) % odd_part != 0:
                dvd_failures.append({"k": k, "n": n, "oddPart": odd_part, "X": X})
    return {
        "checked": checked,
        "mismatches": mismatches,
        "oddPart_dvd_kX_sub_1_failures": dvd_failures,
    }


def find_crt_gap_pairs(p_list: list[int], q_max: int) -> list[dict]:
    """Find (p, q, sign, e0, mod_period) where {p, p*q} subset A(2 + sign * p^(e0 + (q-1)*t))."""
    hits = []
    primes_q = [q for q in range(3, q_max + 1) if is_prime(q)]
    for p in p_list:
        d_p = mult_order(2, p)
        for q in primes_q:
            if q == p or (q - 1) % d_p != 0:
                continue
            # Check 2^p ≡ 2 + sign * p^e0 (mod q), i.e., sign * p^e0 ≡ 2^p - 2 (mod q)
            target = (pow(2, p, q) - 2) % q
            ord_p_q = mult_order(p % q, q) if p % q != 0 else 0
            if ord_p_q == 0:
                continue
            for sign in [1, -1]:
                # Need p^e0 ≡ sign * target (mod q)
                rhs = (sign * target) % q
                for e0 in range(1, ord_p_q + 1):
                    if pow(p, e0, q) == rhs:
                        # Check residue classes mod 6 of k = 2 + sign * p^(e0 + (q-1)*t)
                        # Sample t=0, t=1
                        k0 = 2 + sign * (p ** e0)
                        k1 = 2 + sign * (p ** (e0 + q - 1))
                        hits.append({
                            "p": p,
                            "q": q,
                            "sign": sign,
                            "e0": e0,
                            "period": q - 1,
                            "k0_mod_6": k0 % 6,
                            "k1_mod_6": k1 % 6,
                            "e0_parity": "even" if e0 % 2 == 0 else "odd",
                            "period_parity": "even" if (q - 1) % 2 == 0 else "odd",
                        })
                        break
    return hits


def main() -> None:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    test_ks = list(range(-30, 31))
    test_ks = [k for k in test_ks if k not in (-1, 0, 1)]
    ord_check = check_exact_ordk_eq_X(test_ks, 25000)

    crt_hits = find_crt_gap_pairs([5, 7, 11, 13, 17, 19, 23, 29, 31], 500)
    mod1_hits = [h for h in crt_hits if h["k0_mod_6"] == 1 or h["k1_mod_6"] == 1]
    mod3_hits = [h for h in crt_hits if h["k0_mod_6"] == 3 or h["k1_mod_6"] == 3]

    out = {
        "exact_ordk_eq_X_check": ord_check,
        "total_crt_gap_pair_families": len(crt_hits),
        "mod1_gap_pair_families_count": len(mod1_hits),
        "mod3_gap_pair_families_count": len(mod3_hits),
        "mod1_sample": mod1_hits[:20],
        "mod3_sample": mod3_hits[:20],
    }
    (OUT_DIR / "cycle1_deep_checks.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(
        f"checked={ord_check['checked']}, mismatches={len(ord_check['mismatches'])}, "
        f"dvd_failures={len(ord_check['oddPart_dvd_kX_sub_1_failures'])}, "
        f"crt_hits={len(crt_hits)} (mod1={len(mod1_hits)}, mod3={len(mod3_hits)})"
    )


if __name__ == "__main__":
    main()
