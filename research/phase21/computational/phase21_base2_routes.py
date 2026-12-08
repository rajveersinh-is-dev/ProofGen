#!/usr/bin/env python3
"""Phase 21 (S2) computational checks for base-2 non-smoothness routes.

Standard library only, deterministic.  Four parts:

A. Re-parse the Phase 18 JSON (research/phase18/computational/
   phase18_smoothness_two.json) and verify: per-k admissible counts,
   smooth counts/lists, total 85465 admissible / 3 smooth, and that each
   smooth case has |2^p - k| = p.

B. Special-k unconstrained scan: for k in {+-1, +-2, +-4, +-8, +-16, +-32}
   and every prime p <= 2000, decide whether |2^p - k| is p-smooth by
   (i) identifying prime divisors q <= p via pow(2, p, q) == k % q and
   (ii) stripping them with multiplicity from the exact integer.
   Remainder 1 iff smooth.  Records smooth (k, p, stripped factors).

C. New-k admissible scan: k = 3 (not in Phase 18).  Enumerate
   admissibleTwoPrimes 3 with p <= 50000 (odd prime, p not dividing 3,
   ord_p(3) = ord_p(2), computed from the factorisation of p-1) and
   test p-smoothness of 2^p - 3 by the same identification+stripping.

D. LTE cancellation example: v_5(2^p - 3) for p = 7 and for the least
   prime in the discrete-log class of 3 modulo 5^E (E = 1..4), showing
   v_5 >= E can be forced with p prime (order of 2 modulo 5^E is
   4*5^(E-1), i.e. 2 generates (Z/5^E)^x).

Output: phase21_base2_routes.json next to this script.  Exit 0 iff all
internal verifications pass.
"""
from __future__ import annotations

import json
import math
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
PHASE18_JSON = HERE.parents[1] / "phase18" / "computational" / "phase18_smoothness_two.json"
OUT = HERE / "phase21_base2_routes.json"

SPECIAL_KS = [1, -1, 2, -2, 4, -4, 8, -8, 16, -16, 32, -32]
SPECIAL_P_MAX = 2000
NEW_K = 3
NEW_K_P_MAX = 50000


def sieve(n: int) -> list[int]:
    if n < 2:
        return []
    s = bytearray(b"\x01") * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(n) + 1):
        if s[i]:
            s[i * i:n + 1:i] = b"\x00" * ((n - i * i) // i + 1)
    return [i for i in range(2, n + 1) if s[i]]


def factorize(n: int, primes: list[int]) -> dict[int, int]:
    out: dict[int, int] = {}
    for q in primes:
        if q * q > n:
            break
        while n % q == 0:
            out[q] = out.get(q, 0) + 1
            n //= q
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def order_mod(a: int, p: int, fac_pminus1: dict[int, int]) -> int:
    """Multiplicative order of a modulo prime p, given factorisation of p-1."""
    ord_val = p - 1
    for q, e in fac_pminus1.items():
        for _ in range(e):
            if pow(a, ord_val // q, p) == 1:
                ord_val //= q
            else:
                break
    return ord_val


def smooth_test(k: int, p: int, primes_le_p: list[int]) -> tuple[bool, dict[int, int]]:
    """Decide p-smoothness of |2^p - k|; return (smooth, stripped factors)."""
    n_val = (1 << p) - k
    if n_val == 0:
        return False, {}
    rem = abs(n_val)
    factors: dict[int, int] = {}
    km = k % 2  # not used directly; per-q test below handles all q
    for q in primes_le_p:
        if pow(2, p, q) == k % q:
            e = 0
            while rem % q == 0:
                rem //= q
                e += 1
            assert e >= 1, (k, p, q)
            factors[q] = e
    return rem == 1, factors


def part_a() -> dict:
    data = json.loads(PHASE18_JSON.read_text(encoding="utf-8"))
    per_k = {}
    smooth_cases = []
    total_adm = 0
    inconsistencies = 0
    for ks, block in data["per_k"].items():
        summ = block["summary"]
        recs = block["records"]
        smooth_recs = [r for r in recs if r["smooth"]]
        # verify summary against records
        if summ["admissible_count"] != len(recs):
            inconsistencies += 1
        if summ["smooth_count"] != len(smooth_recs):
            inconsistencies += 1
        if summ["smooth_ps"] != [r["p"] for r in smooth_recs]:
            inconsistencies += 1
        for r in smooth_recs:
            nabs = abs((1 << r["p"]) - summ["k"])
            smooth_cases.append({
                "k": summ["k"], "p": r["p"], "abs_2powp_minus_k": nabs,
                "abs_equals_p": nabs == r["p"],
                "p_dvd_k_minus_2": (summ["k"] - 2) % r["p"] == 0,
                "stripped_factors": r["stripped_factors"],
            })
            if nabs != r["p"]:
                inconsistencies += 1
        total_adm += len(recs)
        per_k[ks] = {
            "admissible_count": len(recs),
            "smooth_count": len(smooth_recs),
            "smooth_ps": [r["p"] for r in smooth_recs],
            "max_p": max(r["p"] for r in recs),
        }
    run_info = data["run_info"]
    ok = (total_adm == run_info["total_admissible"] == 85465
          and len(smooth_cases) == run_info["total_smooth"] == 3
          and inconsistencies == 0)
    return {
        "source": "research/phase18/computational/phase18_smoothness_two.json",
        "per_k": per_k,
        "total_admissible_records": total_adm,
        "total_smooth": len(smooth_cases),
        "smooth_cases": smooth_cases,
        "inconsistencies": inconsistencies,
        "verified": ok,
    }


def part_b(primes: list[int]) -> dict:
    primes_le_max = [q for q in primes if q <= SPECIAL_P_MAX]
    result = {}
    for k in SPECIAL_KS:
        smooth_ps = []
        smooth_factors = {}
        zero_ps = []
        for p in primes_le_max:
            if (1 << p) - k == 0:
                zero_ps.append(p)
                continue
            le_p = [q for q in primes_le_max if q <= p]
            is_smooth, facs = smooth_test(k, p, le_p)
            if is_smooth:
                smooth_ps.append(p)
                smooth_factors[str(p)] = {str(q): e for q, e in facs.items()}
        result[str(k)] = {
            "p_max": SPECIAL_P_MAX,
            "smooth_ps": smooth_ps,
            "zero_ps_N_eq_0_excluded": zero_ps,
            "smooth_factorizations_of_abs_value": smooth_factors,
        }
    return result


def part_c(primes: list[int]) -> dict:
    k = NEW_K
    primes_le_max = [q for q in primes if q <= NEW_K_P_MAX]
    admissible = []
    smooth_ps = []
    smooth_factors = {}
    for p in primes_le_max:
        if p == 2 or p == 3:
            continue
        fac = factorize(p - 1, primes)
        d2 = order_mod(2, p, fac)
        dk = order_mod(k % p, p, fac)
        if dk != d2:
            continue
        admissible.append(p)
        le_p = [q for q in primes_le_max if q <= p]
        is_smooth, facs = smooth_test(k, p, le_p)
        if is_smooth:
            smooth_ps.append(p)
            smooth_factors[str(p)] = {str(q): e for q, e in facs.items()}
    return {
        "k": k,
        "p_max": NEW_K_P_MAX,
        "admissible_count": len(admissible),
        "admissible_first_last": [admissible[0], admissible[-1]] if admissible else None,
        "smooth_ps": smooth_ps,
        "smooth_factorizations": smooth_factors,
    }


def v_p_int(n_val: int, q: int) -> int:
    e = 0
    while n_val % q == 0:
        n_val //= q
        e += 1
    return e


def part_d(primes: list[int]) -> dict:
    records = []
    # p = 7: 2^7 - 3 = 125 = 5^3 while mu_5 = v_5(2^3 - 3) = 1.
    records.append({
        "p": 7, "v5_of_2powp_minus_3": v_p_int((1 << 7) - 3, 5),
        "note": "2^7-3 = 125 = 5^3; mu_5 = v_5(2^3-3) = 1, nu_5 = v_5(2^4-1) = 1, t=(7-3)/4=1",
    })
    for E in range(1, 5):
        mod = 5 ** E
        phi = 4 * 5 ** (E - 1)
        # order of 2 modulo 5^E
        fac_phi = {2: 2}
        if E >= 2:
            fac_phi[5] = E - 1
        ord_val = phi
        for q in fac_phi:
            while ord_val % q == 0 and pow(2, ord_val // q, mod) == 1:
                ord_val //= q
        # discrete log alpha mod ord_val: smallest a with 2^a == 3 (mod 5^E)
        alpha = None
        val = 1
        for a in range(ord_val):
            if val == 3 % mod:
                alpha = a
                break
            val = (val * 2) % mod
        assert alpha is not None and ord_val == phi, (E, ord_val)
        # least prime p == alpha (mod phi), searching alpha + t*phi
        p_candidate = alpha if alpha >= 2 else alpha + phi
        while p_candidate not in primes or primes.index(p_candidate) < 0:
            # primality via trial division by sieve list up to p_candidate
            is_p = all(p_candidate % q != 0 for q in primes if q * q <= p_candidate)
            if is_p and p_candidate >= 2:
                break
            p_candidate += phi
        # verify directly
        assert pow(2, p_candidate, mod) == 3 % mod, (E, p_candidate)
        records.append({
            "E": E, "modulus_5powE": mod, "ord_of_2": ord_val,
            "alpha_discrete_log_of_3": alpha,
            "least_prime_in_class": p_candidate,
            "v5_at_that_prime_at_least_E": pow(2, p_candidate, mod) == 3 % mod,
            "exact_v5": v_p_int((1 << p_candidate) - 3, 5) if p_candidate < 100000 else None,
        })
    return {"records": records}


def main() -> int:
    t0 = time.time()
    primes = sieve(NEW_K_P_MAX)
    prime_set = set(primes)
    # monkeypatch part_d membership use: rebuild with set for speed is unnecessary;
    # primes.index above is only on small candidates.  Keep deterministic.
    a = part_a()
    b = part_b(primes)
    c = part_c(primes)
    d = part_d(primes)
    ok = a["verified"] and (c["smooth_ps"] == [])
    out = {
        "parameters": {
            "special_ks": SPECIAL_KS, "special_p_max": SPECIAL_P_MAX,
            "new_k": NEW_K, "new_k_p_max": NEW_K_P_MAX,
            "deterministic": "standard library only, no randomness",
        },
        "part_a_phase18_reparse": a,
        "part_b_special_k_scan": b,
        "part_c_new_k_3_admissible_scan": c,
        "part_d_lte_cancellation_v5": d,
        "runtime_seconds": round(time.time() - t0, 3),
        "all_checks_passed": bool(ok),
    }
    OUT.write_text(json.dumps(out, indent=1), encoding="utf-8")
    print("part_a verified:", a["verified"], "total", a["total_admissible_records"],
          "smooth", a["total_smooth"])
    for ks in SPECIAL_KS:
        print(f"part_b k={ks}: smooth p <= {SPECIAL_P_MAX}: {b[str(ks)]['smooth_ps']}")
    print("part_c k=3 admissible <=50000:", c["admissible_count"],
          "smooth:", c["smooth_ps"])
    for r in d["records"]:
        print("part_d:", r)
    print("runtime", out["runtime_seconds"], "->", OUT)
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
