#!/usr/bin/env python3
"""Phase 5 Cycle 1c: Fast Miller-Rabin + Pollard-Rho FLT divisor-pair and gap probe."""
import json
import math
import random
from pathlib import Path


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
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


def pollard_rho(n: int) -> int:
    if n % 2 == 0:
        return 2
    if is_prime(n):
        return n
    rng = random.Random(479)
    while True:
        c = rng.randrange(1, n)
        x = rng.randrange(0, n)
        y = x
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
        if d != n:
            return d


def factorize(n: int) -> dict[int, int]:
    n = abs(n)
    if n <= 1:
        return {}
    fac: dict[int, int] = {}
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53):
        while n % p == 0:
            fac[p] = fac.get(p, 0) + 1
            n //= p
    stack = [n] if n > 1 else []
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if is_prime(m):
            fac[m] = fac.get(m, 0) + 1
        else:
            d = pollard_rho(m)
            stack.append(d)
            stack.append(m // d)
    return fac


def ord_mod(a: int, m: int) -> int:
    if m <= 1 or math.gcd(a, m) != 1:
        return 1
    # Compute phi(m) using factorize(m)
    fac_m = factorize(m)
    phi = m
    for p in fac_m:
        phi = (phi // p) * (p - 1)
    d = phi
    for p in factorize(phi):
        while d % p == 0 and pow(a, d // p, m) == 1:
            d //= p
    return d


def main() -> None:
    flt_hits = []
    for k in range(-30, 31):
        if k in (-1, 0, 1) or (abs(k) & (abs(k) - 1)) == 0:
            continue
        for n in range(1, 61):
            if (pow(2, n, n) - k) % n != 0:
                continue
            val = (1 << n) - k
            if val == 0:
                continue
            fac = factorize(val)
            odd_ps = [p for p in fac if p != 2 and n % p != 0]
            odd_n = n
            while odd_n % 2 == 0:
                odd_n //= 2
            d0 = ord_mod(k % odd_n, odd_n) if odd_n > 1 else 1
            for p in odd_ps:
                if (p - 1) % d0 == 0:
                    flt_hits.append({"k": k, "n": n, "type": "single", "adjoin": [p], "new_n": n * p})
            for i, p in enumerate(odd_ps):
                dp = ord_mod(k % p, p)
                for q in odd_ps[i + 1 :]:
                    dq = ord_mod(k % q, q)
                    if (p * q - 1) % d0 == 0 and (q - 1) % dp == 0 and (p - 1) % dq == 0:
                        flt_hits.append({"k": k, "n": n, "type": "pair", "adjoin": [p, q], "new_n": n * p * q})

    stubborn = [-99, -39, -29, -21, -11, 3, 9, 21, 27, 33, 69, 73, 75, 91, 99]
    primes_small = [p for p in range(3, 62) if is_prime(p)]
    stubborn_2prime = {}
    for k in stubborn:
        found = []
        for p in primes_small:
            val = (1 << p) - k
            fac = factorize(val)
            for q in fac:
                if q != 2 and q != p and pow(2, q, p) == k % p:
                    found.append((p, q, p * q))
        stubborn_2prime[str(k)] = found

    out = {
        "flt_hits_count": len(flt_hits),
        "flt_hits_sample": flt_hits[:30],
        "stubborn_small_p_pairs": stubborn_2prime,
    }
    Path("erdos-479-research/research/computations/phase5_results/cycle1_flt_chains.json").write_text(
        json.dumps(out, indent=2), encoding="utf-8"
    )
    print(f"flt_hits={len(flt_hits)}")
    for k, v in stubborn_2prime.items():
        if v:
            print(f"  FOUND 2-prime for stubborn k={k}: {v}")


if __name__ == "__main__":
    main()
