"""Phase 45 S1: numeric spot-checks for the psi_K isolation decomposition.

Checks (elementary, exhaustive on a finite range; the proof is on paper):
  1. (Nat.log p x - 1) * log p <= log x   for prime p <= x (split R_p bound / n),
     and  Nat.log p x * log p <= log x     (per-prime-ideal term bound).
  2. For p <= x:  R_p = 0  iff  Nat.log p x <= 1  iff  p^2 > x  (p > sqrt x).
  3. pi(isqrt x) <= isqrt x <= sqrt x, and log x / sqrt x -> 0 numerically.
  4. Galois type arithmetic g*e*f = n: the ramified f=1 subcase main term
     g*log p (for sqrt x < p <= x) is <= n*log x.

Run:  python research/phase45/computational/phase45_isolation_check.py
"""
import math


def nat_log(b: int, x: int) -> int:
    """Largest k with b**k <= x (x >= 1); 0 if x < 1."""
    k, p = 0, 1
    while p * b <= x:
        p *= b
        k += 1
    return k


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    r = int(n ** 0.5)
    return all(n % d for d in range(2, r + 1))


def main() -> None:
    # 1+2: exhaustive for x <= 2000, all primes p <= x
    primes = [p for p in range(2, 2001) if is_prime(p)]
    worst_excess = -1e99  # (k-1)*log p - log x, must stay <= 0
    nchecks = 0
    for x in range(2, 2001):
        lx = math.log(x)
        for p in primes:
            if p > x:
                break
            k = nat_log(p, x)
            assert k >= 1
            assert k * math.log(p) <= lx + 1e-9
            worst_excess = max(worst_excess, (k - 1) * math.log(p) - lx)
            assert (k - 1) * math.log(p) <= lx + 1e-9
            # R_p = 0 iff k <= 1 iff p^2 > x   (given p <= x)
            assert ((k - 1) == 0) == (p * p > x)
            assert ((k - 1) == 0) == (p > math.sqrt(x))
            nchecks += 1
    print(f"[1-2] exhaustive p<=x<=2000: {nchecks} (p,x) pairs PASS; "
          f"max ((log_p x - 1)*log p - log x) = {worst_excess:.3e} (<= 0 required)")

    # 3: pi(isqrt x) <= isqrt x, and log x / sqrt x values at 10^k
    for x in range(0, 5001):
        s = math.isqrt(x)
        cnt = sum(1 for p in range(2, s + 1) if is_prime(p))
        assert cnt <= s
    print("[3]  pi(isqrt x) <= isqrt x for x <= 5000 PASS")
    vals = [(k, math.log(10 ** k) / math.sqrt(10 ** k)) for k in range(2, 13)]
    print("[3]  log(x)/sqrt(x) at x=10^k: " +
          ", ".join(f"10^{k}:{v:.4f}" for k, v in vals))
    assert all(vals[i][1] > vals[i + 1][1] for i in range(len(vals) - 1))

    # 4: Galois types g*e*f = n (illustrative n = 6): ramified f=1 main term g*log p <= n*log x for p <= x
    n = 6
    for (e, f) in [(1, 1), (1, 2), (1, 3), (1, 6), (2, 1), (3, 1), (6, 1), (2, 3), (3, 2)]:
        assert n % (e * f) == 0
        g = n // (e * f)
        for p in primes[:50]:
            for x in (p, p * p + 1, 10 * p):
                if p <= x:
                    assert g * math.log(p) <= n * math.log(x) + 1e-9
    print("[4]  Galois g*e*f=n types (n=6): ramified f=1 main term g*log p <= n*log x PASS")

    print("ALL CHECKS PASS")


if __name__ == "__main__":
    main()
