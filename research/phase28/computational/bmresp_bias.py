"""Phase 28 S1: BMResp gcd-bias numerics (mu-weighted model).

Computes, exactly in (d_p, a_p) and in the Phase-26 model weights
m_p^mu = mu_p / phi(d_p), mu_p = log(p*log4) - log(log p):

  * Main_mu(X) = sum_{adm p<=X} m_p^mu
  * for fixed M, unit r:  B_r(X) from the CRT mean-field formula
        B_r = sum_p (m_p^mu/phi(M)) * (phi(g_p)*1[a_p == r (mod g_p)] - 1),
        g_p = gcd(d_p, M)
  * main-mass fractions of {p : h | d_p} for h = 3, 4
  * m_p^mu-weighted and counting proportions of a_p mod h inside {h | d_p}

No exact omega_p is computed (factoring 4^p-k); the (d_p,a_p,m_p^mu)
census is exact/Phase-26-model respectively.  This tests the bias
formula and the a_p-mod-h equidistribution input only.
"""
import math
from math import gcd, isqrt, log

XMAX = 50000
CHECKPOINTS = [1000, 5000, 20000, 50000]
KS_GENERIC = [36, 18, 6, 10]
KS_SPECIAL = [4, 16, 2, 32, 8, -4, -2]
MS = [3, 4, 6, 12]


def sieve_spf(n):
    spf = list(range(n + 1))
    for i in range(2, isqrt(n) + 1):
        if spf[i] == i:
            for j in range(i * i, n + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def primes_upto(n, spf):
    return [p for p in range(2, n + 1) if spf[p] == p]


def factorize(n, spf):
    out = {}
    while n > 1:
        q = spf[n]
        c = 0
        while n % q == 0:
            n //= q
            c += 1
        out[q] = c
    return out


def phi_of(n, spf):
    if n <= 1:
        return 1
    r = n
    for q in factorize(n, spf):
        r = r // q * (q - 1)
    return r


def order_mod(a, p, spf):
    a %= p
    if a == 0:
        return None
    ord_ = p - 1
    for q in factorize(ord_, spf):
        while ord_ % q == 0 and pow(a, ord_ // q, p) == 1:
            ord_ //= q
    return ord_


def bsgs(g, h, p, ord_):
    """Smallest a in [0, ord_) with g^a = h (mod p), assuming it exists."""
    if ord_ == 1:
        return 0
    m = isqrt(ord_) + 1
    table = {}
    cur = 1
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur = cur * g % p
    factor = pow(g, -m, p)
    cur = h % p
    for i in range(m + 1):
        if cur in table:
            a = i * m + table[cur]
            if a < ord_ and pow(g, a, p) == h % p:
                return a
        cur = cur * factor % p
    # Fallback (should not happen for adm p): linear scan.
    cur = 1
    for a in range(ord_):
        if cur == h % p:
            return a
        cur = cur * g % p
    raise ValueError("no discrete log found")


def census(k, primes, spf):
    recs = []  # (p, d, a, phi_d, m_mu)
    for p in primes:
        if p <= 2:
            continue
        if k % p == 0:
            continue
        d = order_mod(4, p, spf)
        dk = order_mod(k, p, spf)
        if dk != d:
            continue
        a = bsgs(4, k % p, p, d)
        assert pow(4, a, p) == k % p and 0 <= a < d
        ph = phi_of(d, spf)
        mu = log(p * log(4)) - log(log(p))
        recs.append((p, d, a, ph, mu / ph))
    return recs


def units(M):
    return [r for r in range(M) if gcd(r, M) == 1]


def B_r(recs_le, M, r):
    phM = len(units(M))
    tot = 0.0
    for (_p, d, a, _ph, m) in recs_le:
        g = gcd(d, M)
        phig = len(units(g)) if g > 1 else 1
        compat = 1 if (a % g) == (r % g) else 0
        tot += (m / phM) * (phig * compat - 1)
    return tot


def mass_prop(recs_le, h):
    """(weighted mass fraction {h|d}, weighted props of a mod h, count props)."""
    sel = [r for r in recs_le if r[1] % h == 0]
    main = sum(r[4] for r in recs_le)
    mass = sum(r[4] for r in sel)
    us = units(h)
    wprop = {}
    cprop = {}
    for s in us:
        wprop[s] = sum(r[4] for r in sel if r[2] % h == s) / mass if mass else float("nan")
        cprop[s] = (sum(1 for r in sel if r[2] % h == s) / len(sel)) if sel else float("nan")
    return (mass / main if main else float("nan")), len(sel), wprop, cprop


def report(k, recs, tag):
    print(f"\n=== k={k} [{tag}] ===")
    for X in CHECKPOINTS:
        le = [r for r in recs if r[0] <= X]
        main = sum(r[4] for r in le)
        line = f"X={X:6d} n_adm={len(le):5d} Main_mu={main:8.3f}"
        for M in MS:
            bs = {r: B_r(le, M, r) for r in units(M)}
            mx = max((abs(v) for v in bs.values()), default=0.0)
            line += f" | M={M}: max|B_r|={mx:.3f} ({mx/main:.3f})"
        print(line)
    le = recs
    main = sum(r[4] for r in le)
    for M in MS:
        bs = {r: B_r(le, M, r) for r in units(M)}
        print(f"  final X={XMAX} M={M} Main_mu={main:.3f} " +
              " ".join(f"B[{r}]={v:+.3f}({v/main:+.3f})" for r, v in bs.items()))
    for h in (3, 4, 5):
        frac, nsel, wprop, cprop = mass_prop(le, h)
        unif = 1.0 / len(units(h))
        print(f"  h={h}: massfrac(h|d)={frac:.3f} n_sel={nsel} uniform={unif:.3f} " +
              " ".join(f"s={s}:w={wprop[s]:.3f}/c={cprop[s]:.3f}" for s in wprop))
    tail = [r for r in recs if 20000 < r[0] <= XMAX]
    for h in (3, 4, 5):
        frac, nsel, wprop, cprop = mass_prop(tail, h)
        unif = 1.0 / len(units(h))
        print(f"  tail h={h}: massfrac={frac:.3f} n_sel={nsel} uniform={unif:.3f} " +
              " ".join(f"s={s}:w={wprop[s]:.3f}/c={cprop[s]:.3f}" for s in wprop))


def main():
    spf = sieve_spf(XMAX)
    primes = primes_upto(XMAX, spf)
    allk = [(k, "generic") for k in KS_GENERIC] + [(k, "special") for k in KS_SPECIAL]
    for k, tag in allk:
        recs = census(k, primes, spf)
        report(k, recs, tag)


if __name__ == "__main__":
    main()
