import math


def factorize(n):
    d, x, p = {}, n, 2
    while p * p <= x:
        while x % p == 0:
            d[p] = d.get(p, 0) + 1
            x //= p
        p += 1 if p == 2 else 2
    if x > 1:
        d[x] = d.get(x, 0) + 1
    return d


def check(n):
    fac = factorize(n)
    q = min(q for q, e in fac.items() if e >= 2)
    pool = []
    for p, e in fac.items():
        pool.extend([p] * ((e - 1) if p == q else e))
    pool.sort()
    f, idx = {}, 0
    for p, e in sorted([(p, e) for p, e in fac.items() if p != q], reverse=True):
        prod, t = 1, 0
        while prod < e + 1:
            prod *= pool[idx]
            idx += 1
            t += 1
        assert t <= e
        f[p] = prod
    f[q] = math.prod(pool[idx:])
    assert all(f[p] >= e + 1 for p, e in fac.items())
    assert math.prod(f.values()) == n // q
    B = math.prod(p ** (f[p] - 1) for p in fac)
    assert B % n == 0 and math.log(B) < n / 2
    assert all((n // q) // f[p] >= p for p in fac if p != q)


if __name__ == "__main__":
    count = 0
    for n in range(8, 5001):
        if any(e >= 2 for e in factorize(n).values()):
            check(n)
            count += 1
    print(f"greedy lemma checks passed for {count} nonsquarefree n in [8, 5000]")
