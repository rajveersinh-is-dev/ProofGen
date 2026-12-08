#!/usr/bin/env python3
"""Phase 14 coherent-pool search.

For each k and E <= E_MAX, factor |2^E - k| (trial division + Pollard-Brent +
Miller-Rabin), let pool be its odd prime factors, and search subsets S with
L = lcm_{p in S}(p-1) and prod(S) = E (mod L).  Every accepted S is validated
exactly by pow(2, n, n) == k % n with n = prod(S).

Standard library only; deterministic (fixed rho seed).
"""
from __future__ import annotations

import json
import math
import random
from pathlib import Path

E_MAX = 120
KS = [-3, 18, 36, 5]
OUT = Path("research/phase14/computational/phase14_coherent_search.json")
random.seed(7)


def sieve(n: int) -> list[int]:
    s = bytearray([1]) * (n + 1)
    s[0] = s[1] = 0
    for i in range(2, math.isqrt(n) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if s[i]]


SMALL = sieve(1000)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in SMALL:
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def rho(n: int, budget: int = 300_000) -> int | None:
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    it = 0
    while it < budget:
        c = random.randrange(1, n)
        x = random.randrange(2, n)
        y = x
        g = 1
        while g == 1 and it < budget:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            g = math.gcd(abs(x - y), n)
            it += 1
        if 1 < g < n:
            return g
    return None


def factor(n: int, out: dict[int, int], unsplit: list[int]) -> None:
    if n == 1:
        return
    if is_prime(n):
        out[n] = out.get(n, 0) + 1
        return
    d = rho(n)
    if d is None:
        unsplit.append(n)
        return
    factor(d, out, unsplit)
    factor(n // d, out, unsplit)


def lcm(a: int, b: int) -> int:
    return a // math.gcd(a, b) * b


def main() -> int:
    per_k = []
    for k in KS:
        distinct_n: set[int] = set()
        max_n = 0
        max_size = 0
        max_record = None
        unsplit_total = 0
        for E in range(1, E_MAX + 1):
            D = abs(2 ** E - k)
            if D == 0:
                continue
            fac: dict[int, int] = {}
            unsplit: list[int] = []
            factor(D, fac, unsplit)
            unsplit_total += len(unsplit)
            pool = sorted(p for p in fac if p > 2 and is_prime(p))[:16]
            for mask in range(1, 1 << len(pool)):
                S = [pool[i] for i in range(len(pool)) if (mask >> i) & 1]
                L = 1
                for p in S:
                    L = lcm(L, p - 1)
                prod = 1
                for p in S:
                    prod = prod * p % L
                if prod != E % L:
                    continue
                n = 1
                for p in S:
                    n *= p
                if pow(2, n, n) != k % n:
                    raise SystemExit(f"validation failure k={k} E={E} S={S}")
                distinct_n.add(n)
                if n > max_n:
                    max_n = n
                    max_record = {"E": E, "S": S}
                max_size = max(max_size, len(S))
        per_k.append({
            "k": k,
            "E_max": E_MAX,
            "max_coherent_size": max_size,
            "distinct_validated_n": len(distinct_n),
            "max_n": max_n,
            "max_n_bits": max_n.bit_length(),
            "max_record": max_record,
            "unsplit_cofactors": unsplit_total,
        })
    payload = {"probe": "phase14_coherent_search", "E_max": E_MAX, "ks": KS, "per_k": per_k,
               "scope": "finite search only; proves nothing about infinitude"}
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    for row in per_k:
        print(row)
    print(f"JSON written to {OUT}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
