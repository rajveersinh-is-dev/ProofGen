"""Phase 42 S1 computational sanity checks (not part of any proof).

A) Elementary divisor bound: for Y = floor(sqrt(X)/(2 log X)),
   #{p <= X : 1 <= ord_p(a) <= Y} <= sum_{d=1}^Y omega(|a^d - 1|),
   for a = 4 and a = k with k not in {1,-1} (plus k=0, where omega=0).
   X <= 1e5 here so Y <= 13 and trial division of |a^d-1| is trivial.

B) Proportions |largeBadSetFour k X| / pi(X) for X up to 1e6,
   for k = 1,-1 (expected: bounded below, NOT o(1)) and
   k = 0,2,3,4 (expected: -> 0 roughly like C_k / log X).
   Matches the Lean definition: primes 3 <= p <= X, prime l | (p-1)/2,
   l > sqrt(X) log X (real), 4^(t/l) == 1 or k^(t/l) == 1 (mod p),
   t = (p-1)/2, t/l exact since l | t.
"""
import math

NMAX = 1_000_000


def spf_sieve(n):
    spf = list(range(n + 1))
    for i in range(2, int(n ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, n + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


SPF = spf_sieve(NMAX)
PRIMES = [i for i in range(2, NMAX + 1) if SPF[i] == i]


def distinct_prime_factors_small(m):
    """Distinct prime divisors of m>=1 by SPF (m <= NMAX)."""
    out = []
    while m > 1:
        q = SPF[m]
        out.append(q)
        while m % q == 0:
            m //= q
    return out


def omega_trial(m):
    """omega(|m|) by trial division; m != 0. Only used for |m| <= ~4^13."""
    m = abs(m)
    if m <= 1:
        return 0
    cnt = 0
    d = 2
    while d * d <= m:
        if m % d == 0:
            cnt += 1
            while m % d == 0:
                m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        cnt += 1
    return cnt


def mult_order(a, p):
    """Multiplicative order of a mod p (p prime), 0 if p | a."""
    a %= p
    if a == 0:
        return 0
    ord_ = p - 1
    for q in distinct_prime_factors_small(p - 1):
        while ord_ % q == 0 and pow(a, ord_ // q, p) == 1:
            ord_ //= q
    return ord_


def part_a():
    print("A) #{p<=X: 1<=ord_p(a)<=Y}  vs  sum_{d<=Y} omega(|a^d-1|),  Y=floor(sqrtX/(2logX))")
    for X in (1_000, 10_000, 100_000):
        Y = math.floor(math.sqrt(X) / (2 * math.log(X)))
        piX = sum(1 for p in PRIMES if p <= X)
        row = []
        for a in (4, 0, 2, 3, -2):
            lhs = sum(1 for p in PRIMES if p <= X and 1 <= mult_order(a, p) <= Y)
            rhs = sum(omega_trial(a ** d - 1) for d in range(1, Y + 1))
            assert lhs <= rhs, (X, a, lhs, rhs)
            row.append(f"a={a}: {lhs} <= {rhs}")
        print(f" X={X:>7} Y={Y:>2} pi(X)={piX:>6} | " + " | ".join(row))
    print(" A) inequality holds in all tested cases (asserted).")


def part_b():
    print("B) |largeBadSetFour k X| / pi(X)")
    ks = (1, -1, 0, 2, 3, 4)
    for X in (1_000, 10_000, 100_000, 1_000_000):
        Z = math.sqrt(X) * math.log(X)
        piX = sum(1 for p in PRIMES if p <= X)
        counts = {k: 0 for k in ks}
        for p in PRIMES:
            if p > X:
                break
            if p < 3:
                continue
            t = (p - 1) // 2
            large_ells = [e for e in distinct_prime_factors_small(t) if e > Z]
            if not large_ells:
                continue
            bad4 = any(pow(4, t // ell, p) == 1 for ell in large_ells)
            for k in ks:
                if bad4 or any(pow(k % p, t // ell, p) == 1 for ell in large_ells):
                    counts[k] += 1
        cells = " | ".join(f"k={k}: {counts[k]} ({counts[k]/piX:.3f})" for k in ks)
        print(f" X={X:>7} pi(X)={piX:>6} Z={Z:9.1f} | {cells}")


def part_c():
    """Cross-check B for k=2 at X=1e6 via the ord criterion:
    Badk at some large ell  <=>  ord_p(k) | t/ell for some prime ell|t, ell>Z
    <=> (when ord|t) t/ord has a prime factor > Z. Also lists the
    (few) candidate primes with ord_p(2) <= Y to show why count is 0."""
    X = 1_000_000
    Z = math.sqrt(X) * math.log(X)
    Y = math.floor(math.sqrt(X) / (2 * math.log(X)))
    direct = 0
    cands = []
    for p in PRIMES:
        if p > X:
            break
        if p < 3:
            continue
        o = mult_order(2, p)
        if 1 <= o <= Y:
            t = (p - 1) // 2
            cands.append((p, o, t))
            if any(ell > Z and pow(2, t // ell, p) == 1
                   for ell in distinct_prime_factors_small(t)):
                direct += 1
    via_ord = sum(
        1 for (p, o, t) in cands
        if t % o == 0 and any(q > Z for q in distinct_prime_factors_small(t // o))
    )
    print(f"C) X=1e6 k=2: candidates 1<=ord_p(2)<={Y}: {len(cands)}; "
          f"direct Badk count={direct}; via t/ord criterion={via_ord}")
    print("   candidates (p, ord, t):", cands)


if __name__ == "__main__":
    part_a()
    part_b()
    part_c()
