#!/usr/bin/env python3
"""Focused Phase 7 probes:
1. Check odd solutions in A(k) for k in {-2, -6, -10, -14, 4, 6, 8, 10, 14} up to 1,000,000.
2. Check reciprocal prime pairs for k in {3, 9, 10, 14} up to 15,000.
3. Verify Legendre-chain transfer for c == 5 (mod 6) and order-based even transfer.
"""
import json
import math
from pathlib import Path


def in_A(k: int, n: int) -> bool:
    return (pow(2, n, n) - k) % n == 0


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


def factorize(n: int) -> dict[int, int]:
    f: dict[int, int] = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def ord_mod(a: int, m: int) -> int:
    fac = factorize(m)
    phi = 1
    for p, e in fac.items():
        phi *= (p - 1) * (p ** (e - 1))
    d = phi
    for p in factorize(phi):
        while d % p == 0 and pow(a, d // p, m) == 1:
            d //= p
    return d


def main() -> None:
    res: dict = {}

    # 1. Odd solutions up to 1,000,000 for even k
    odd_sols_1m = {}
    for k in [-14, -10, -6, -2, 4, 6, 8, 10, 12, 14]:
        sols = [n for n in range(1, 1_000_001, 2) if in_A(k, n)]
        odd_sols_1m[str(k)] = sols
    res["odd_sols_even_k_le_1M"] = odd_sols_1m

    # 2. Check reciprocal prime pairs for k in [3, 9, 10, 14] up to 15000
    primes = [p for p in range(3, 15_000) if is_prime(p)]
    rec_pairs = {}
    for k in [3, 9, 10, 14]:
        hits = []
        for i, p in enumerate(primes):
            for q in primes[i + 1:]:
                if (pow(2, p, q) - k) % q == 0 and (pow(2, q, p) - k) % p == 0:
                    hits.append((p, q))
                    if len(hits) >= 5:
                        break
            if len(hits) >= 5:
                break
        rec_pairs[str(k)] = hits
    res["reciprocal_pairs_le_15k"] = rec_pairs

    # 3. Verify Legendre-chain transfer for c == 5 (mod 6) and even order-based transfer
    # Example even-base order transfer where p-1 does NOT divide m:
    # p = 73 has ord_73(2) = 9; take m = 2 * 9 * 73 = 1314 (73-1 = 72 does not divide 1314)
    # Test c in {2, 4, 8, 16, 32, 64} or c with ord_73(c) | 9 (e.g., c = 2 or c = 148 = 2 + 146)
    even_order_tests = []
    for c in [2, 4, 8, 16, 148]:
        t_sols = [t for t in range(1, 5001) if in_A(c, t)]
        m = 2 * 9 * 73  # 1314; ord_3(2)=2|m, ord_73(2)=9|m, ord_73(c)|9|m
        ok = all(in_A(c ** m, m * t) for t in t_sols)
        even_order_tests.append({"c": c, "m": m, "t_count": len(t_sols), "all_ok": ok})
    res["even_order_transfer_without_p_sub_1"] = even_order_tests

    # Verify odd transfer c == 5 (mod 6) with q = 7 (m = 21, 63, 147), q = 19 (m = 171), q = 43 (m = 903)
    quad_chain_tests = []
    for c in [-13, -7, -1, 11, 23, 29, 35, 41]:
        t_sols = [t for t in range(1, 20_001) if in_A(c, t)]
        for m in [21, 63, 147, 171, 903]:
            # Check theorem hypotheses: c % 6 == 5, m odd, for prime q | m with q != 3:
            # q nmid c, (q-1)//2 | m, (2*c)^((q-1)//2) == 1 mod q
            m_primes = [q for q in factorize(m) if q != 3]
            hyp_ok = (c % 6 == 5) and (m % 2 == 1) and all(
                (c % q != 0) and (m % ((q - 1) // 2) == 0) and (pow((2 * c) % q, (q - 1) // 2, q) == 1)
                for q in m_primes
            )
            if hyp_ok:
                all_ok = all(in_A(c ** m, m * t) for t in t_sols)
                quad_chain_tests.append({"c": c, "m": m, "t_count": len(t_sols), "all_ok": all_ok})
    res["quad_chain_transfer_verified"] = quad_chain_tests

    out_path = Path("erdos-479-research/research/phase7/computational/phase7_focused_probes.json")
    out_path.write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
