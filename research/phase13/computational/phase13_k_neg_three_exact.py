#!/usr/bin/env python3
"""Phase 13 exact census for k = -3.

For odd primes p <= P_MAX:
  1. fully factor N = 2^p + 3 (trial division + Pollard-Brent rho + Miller-Rabin);
  2. d = ord_p(2), a = dlog_2(-3) mod p (baby-step giant-step);
  3. keep admissible p (gcd(a, d) = 1);
  4. enumerate every divisor M of N (exact multiplicities) with M = a (mod d);
  5. for each such M test exact membership  p*M in A(-3)  by
     pow(2, p*M, p*M) == (-3) % (p*M);
  6. where computable, test the sharpness condition
     ord_{r^e}(2) | p*(M - 1) for every prime power r^e || M
     (only for r <= ORDER_CAP, since ord_r(2) needs r - 1 factored).

The script exits nonzero if any recorded flag is inconsistent with an exact check.
Standard library only, deterministic (fixed rho seed).
"""
from __future__ import annotations

import json
import math
import random
from pathlib import Path

P_MAX = 130
ORDER_CAP = 10 ** 6
OUT_JSON = Path("research/phase13/computational/phase13_k_neg_three_exact.json")
K = -3
random.seed(20261208)


# ---------------------------------------------------------------- arithmetic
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


def rho(n: int, budget: int = 400_000) -> int | None:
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
        if g != n:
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


def order_mod(a: int, p: int) -> int:
    """Multiplicative order of a mod prime p (p - 1 small here)."""
    d = p - 1
    f: dict[int, int] = {}
    factor(d, f, [])
    for q, e in f.items():
        for _ in range(e):
            if d % q == 0 and pow(a, d // q, p) == 1:
                d //= q
    return d


def bsgs(base: int, target: int, p: int, d: int) -> int | None:
    m = math.isqrt(d) + 1
    table: dict[int, int] = {}
    e = 1
    for j in range(m):
        table.setdefault(e, j)
        e = e * base % p
    inv = pow(pow(base, m, p), p - 2, p)
    g = target % p
    for i in range(m + 1):
        if g in table:
            return i * m + table[g]
        g = g * inv % p
    return None


def divisors(factors: dict[int, int]) -> list[int]:
    divs = [1]
    for r, e in factors.items():
        divs = [m * r ** j for m in divs for j in range(e + 1)]
    return sorted(divs)


def sharp_odd(p: int, M: int, factors_of_M: dict[int, int]) -> bool | None:
    """ord_{r^e}(2) | p*(M-1) for all r^e || M, or None if not computable."""
    for r, e in factors_of_M.items():
        if r > ORDER_CAP:
            return None
        re = r ** e
        if math.gcd(2, re) != 1:
            return None
        # order of 2 modulo the prime power r^e
        d = (r - 1) * r ** (e - 1)
        f: dict[int, int] = {}
        factor(d, f, [])
        for q, eq in f.items():
            for _ in range(eq):
                if d % q == 0 and pow(2, d // q, re) == 1:
                    d //= q
        if p * (M - 1) % d != 0:
            return False
    return True


# ---------------------------------------------------------------- census
def main() -> int:
    stats = []
    records = []
    failures = 0
    for p in sieve(P_MAX):
        if p == 2 or p == 3:
            continue
        N = 2 ** p + 3
        fac: dict[int, int] = {}
        unsplit: list[int] = []
        factor(N, fac, unsplit)
        d = order_mod(2, p)
        a = bsgs(2, (-3) % p, p, d)
        rec = {"p": p, "N_bits": N.bit_length(), "d": d, "a": a,
               "factors": {str(r): e for r, e in sorted(fac.items())},
               "unsplit": [str(u) for u in unsplit]}
        if unsplit:
            rec["admissible"] = None
            stats.append(rec)
            continue
        if a is None or math.gcd(a, d) != 1:
            rec["admissible"] = False
            stats.append(rec)
            continue
        rec["admissible"] = True
        divs = divisors(fac)
        reps = [M for M in divs if M % d == a % d]
        validated = []
        sharp_true = sharp_false = sharp_unknown = 0
        for M in reps:
            mf: dict[int, int] = {}
            x = M
            for r, e in fac.items():
                c = 0
                while x % r == 0:
                    x //= r
                    c += 1
                if c:
                    mf[r] = c
            n = p * M
            exact = pow(2, n, n) == K % n
            sharp = None if M % p == 0 else sharp_odd(p, M, mf)
            if sharp is True:
                sharp_true += 1
            elif sharp is False:
                sharp_false += 1
            else:
                sharp_unknown += 1
            # the theory says sharp=True must imply exact membership
            if sharp is True and not exact:
                failures += 1
            records.append({"p": p, "M": str(M), "M_bits": M.bit_length(),
                            "sharp": sharp, "exact_membership": exact})
            if exact:
                validated.append(str(M))
        rec.update({"num_divisors": len(divs), "representations": len(reps),
                    "sharp_true": sharp_true, "sharp_false": sharp_false,
                    "sharp_unknown": sharp_unknown, "validated": validated})
        stats.append(rec)

    summary = {
        "p_max": P_MAX,
        "k": K,
        "primes_done": len(stats),
        "admissible": sum(1 for s in stats if s.get("admissible")),
        "unsplit_cases": sum(1 for s in stats if s.get("unsplit")),
        "total_representations": sum(s.get("representations", 0) for s in stats),
        "total_sharp_true": sum(s.get("sharp_true", 0) for s in stats),
        "total_validated": sum(len(s.get("validated", [])) for s in stats),
        "max_validated_n_bits": max((r["M_bits"] + r["p"].bit_length()
                                    for r in records if r["exact_membership"]), default=0),
        "inconsistencies": failures,
    }
    payload = {"k": K, "p_max": P_MAX, "order_cap": ORDER_CAP,
               "summary": summary, "stats": stats, "records": records}
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    print(f"k = {K}, p <= {P_MAX}, sharp order cap {ORDER_CAP}")
    print(f"{'p':>3} {'d':>5} {'a':>5} {'divs':>5} {'reps':>5} {'sharp+':>6} "
          f"{'sharp-':>6} {'unk':>4} {'valid':>5}")
    for s in stats:
        if s.get("admissible"):
            print(f"{s['p']:>3} {s['d']:>5} {s['a']:>5} {s['num_divisors']:>5} "
                  f"{s['representations']:>5} {s['sharp_true']:>6} {s['sharp_false']:>6} "
                  f"{s['sharp_unknown']:>4} {len(s['validated']):>5}")
    print("summary:", json.dumps(summary))
    print(f"JSON written to {OUT_JSON}")
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
