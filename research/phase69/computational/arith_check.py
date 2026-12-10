#!/usr/bin/env python3
"""
Phase 69 odd-product assembly -- arithmetic sanity checks.

Question (evidence only, never proof):
  For squarefree m, n with 1 <= m, n <= NMAX (=500), let l = lcm(m, n),
  g = gcd(m, n). Check:
  1. prod_{q odd prime, q|l} q^(1 + [q|g]) == oddPart(l) * oddPart(g)
  2. With S = primeFactors(2l), s2 = v2(2l), e2 = (2l)/2^s2,
     e_q = (2l)/q for odd q in S: gcd{e_i : i in S} == 1.
     Also verify l squarefree and s2 in {1, 2} throughout.
  3. For odd q | 2l: v_q(2l) == v_q(l) == 1.

Method: pure Python (math.gcd, math.lcm, functools.reduce),
own primeFactors / v_p / oddPart via trial division.
Bound: NMAX = 500, squarefree m,n in [1, 500] inclusive (1 included).
This is a finite census: VERIFIED within bound only, not a theorem.

Run: python research/phase69/computational/arith_check.py
Output: stdout and arith_results.txt beside this script.
"""

import math
import os
import sys
from functools import reduce

NMAX = 500


def prime_factors(n: int) -> list[int]:
    """Distinct prime factors of n >= 1 by trial division. [] for n == 1."""
    if n < 1:
        raise ValueError(n)
    out = []
    x = n
    p = 2
    while p * p <= x:
        if x % p == 0:
            out.append(p)
            while x % p == 0:
                x //= p
        p += 1 if p == 2 else 2  # after 2, only odd trial divisors
    if x > 1:
        out.append(x)
    return out


def vp(n: int, p: int) -> int:
    """Exponent of prime p in n >= 1."""
    if n < 1 or p < 2:
        raise ValueError((n, p))
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def odd_part(n: int) -> int:
    """n with all factors 2 removed."""
    s = vp(n, 2) if n >= 1 else 0
    return n // (1 << s)


def is_squarefree(n: int) -> bool:
    """True iff no prime square divides n (n = 1 counts as squarefree)."""
    if n < 1:
        return False
    p = 2
    while p * p <= n:
        if n % (p * p) == 0:
            return False
        p += 1 if p == 2 else 2
    return True


def odd_product(l: int, g: int) -> int:
    prod = 1
    for q in prime_factors(l):
        if q % 2 == 1:
            prod *= q ** (1 + (1 if g % q == 0 else 0))
    return prod


def bezout_es(two_l: int) -> tuple[list[int], int, dict[int, int]]:
    """S = primeFactors(2l), s2 = v2(2l), e-map {prime: e_i}."""
    S = prime_factors(two_l)
    s2 = vp(two_l, 2)
    es: dict[int, int] = {}
    for q in S:
        if q == 2:
            es[q] = two_l // (1 << s2)
        else:
            es[q] = two_l // q
    return S, s2, es


def gcd_of(es) -> int:
    return reduce(math.gcd, es, 0)


def main() -> int:
    # --- machinery validation on known cases (skill: validate new machinery) ---
    assert prime_factors(1) == []
    assert prime_factors(12) == [2, 3]
    assert prime_factors(97) == [97]
    assert prime_factors(360) == [2, 3, 5]
    assert vp(40, 2) == 3 and vp(40, 5) == 1 and vp(40, 3) == 0
    assert odd_part(1) == 1 and odd_part(12) == 3 and odd_part(40) == 5
    assert is_squarefree(1) and is_squarefree(30) and not is_squarefree(12)
    assert not is_squarefree(4) and is_squarefree(2)
    # reconstruction: prod p^vp(p,n) == n for n in [1, 200]
    for n in range(1, 201):
        rec = 1
        for p in prime_factors(n):
            rec *= p ** vp(n, p)
        assert rec == n, n

    sqfree = [n for n in range(1, NMAX + 1) if is_squarefree(n)]
    pairs = [(m, n) for m in sqfree for n in sqfree]

    lines: list[str] = []
    lines.append("Phase 69 -- arithmetic sanity checks (odd-product assembly)")
    lines.append("[EVIDENCE within stated bounds only; never proof]")
    lines.append(f"Bound: squarefree m,n with 1 <= m,n <= {NMAX} (1 included)")
    lines.append("Method: pure Python trial-division primeFactors/vp/oddPart;")
    lines.append("        math.gcd, math.lcm, functools.reduce.")
    lines.append(f"Squarefree values in [1,{NMAX}]: {len(sqfree)}")
    lines.append(f"Ordered pairs (m,n) tested: {len(pairs)}")
    lines.append("")

    # sanity table for requested examples
    lines.append("Sanity table (m, n, l, g, odd product, oddPart(l)*oddPart(g), gcd{e_i}):")
    table_rows = []
    for (m, n) in [(2 * 3, 3 * 5), (2, 2), (6, 10)]:
        l = math.lcm(m, n)
        g = math.gcd(m, n)
        op = odd_product(l, g)
        rhs = odd_part(l) * odd_part(g)
        S, s2, es = bezout_es(2 * l)
        gg = gcd_of(list(es.values()))
        row = (f"  m={m}, n={n}: l={l}, g={g}, oddProduct={op}, "
               f"oddPart(l)*oddPart(g)={rhs}, S={S}, e={es}, gcd(e)={gg}")
        lines.append(row)
        table_rows.append((m, n, l, g, op, rhs, gg))
    lines.append("")

    # --- Check 1 ---
    c1_fail = []
    max_disc = 0
    for (m, n) in pairs:
        l = math.lcm(m, n)
        g = math.gcd(m, n)
        lhs = odd_product(l, g)
        rhs = odd_part(l) * odd_part(g)
        disc = abs(lhs - rhs)
        if disc > max_disc:
            max_disc = disc
        if lhs != rhs:
            c1_fail.append((m, n, l, g, lhs, rhs))
    lines.append("Check 1 (product identity):")
    lines.append(f"  tested pairs: {len(pairs)}")
    lines.append(f"  max |lhs-rhs| discrepancy: {max_disc}")
    lines.append(f"  failures: {len(c1_fail)}")
    for item in c1_fail[:20]:
        lines.append(f"  FAIL m={item[0]} n={item[1]} l={item[2]} g={item[3]} lhs={item[4]} rhs={item[5]}")
    lines.append(f"  result: {'PASS' if not c1_fail and max_disc == 0 else 'FAIL'}")
    lines.append("")

    # --- Checks 2 and 3 in one census pass (l-values repeat; still per-pair) ---
    c2_fail = []
    c3_fail = []
    l_not_sqfree = []
    s2_values: dict[int, int] = {}
    c3_assertions = 0
    for (m, n) in pairs:
        l = math.lcm(m, n)
        two_l = 2 * l
        # l squarefree & s2 range
        if not is_squarefree(l):
            l_not_sqfree.append((m, n, l))
        S, s2, es = bezout_es(two_l)
        s2_values[s2] = s2_values.get(s2, 0) + 1
        gg = gcd_of(list(es.values()))
        if gg != 1:
            c2_fail.append((m, n, l, gg, dict(es)))
        # Check 3
        for q in S:
            if q % 2 == 1:
                c3_assertions += 1
                if not (vp(two_l, q) == 1 and vp(l, q) == 1):
                    c3_fail.append((m, n, l, q, vp(two_l, q), vp(l, q)))
    lines.append("Check 2 (Bezout gcd == 1):")
    lines.append(f"  tested pairs: {len(pairs)}")
    lines.append(f"  l not squarefree: {len(l_not_sqfree)}")
    for item in l_not_sqfree[:20]:
        lines.append(f"  NOT-SQFREE m={item[0]} n={item[1]} l={item[2]}")
    lines.append(f"  s2 = v2(2l) distribution over pairs: {dict(sorted(s2_values.items()))}")
    lines.append(f"  s2 in {{1,2}} for all pairs: {set(s2_values) <= {1, 2}}")
    lines.append(f"  gcd failures: {len(c2_fail)}")
    for item in c2_fail[:20]:
        lines.append(f"  FAIL m={item[0]} n={item[1]} l={item[2]} gcd={item[3]} e={item[4]}")
    c2_pass = (not c2_fail) and (not l_not_sqfree) and (set(s2_values) <= {1, 2})
    lines.append(f"  result: {'PASS' if c2_pass else 'FAIL'}")
    lines.append("")

    lines.append("Check 3 (prime-power exponents, odd q | 2l):")
    lines.append(f"  assertions checked (per pair, per odd q): {c3_assertions}")
    lines.append(f"  failures: {len(c3_fail)}")
    for item in c3_fail[:20]:
        lines.append(f"  FAIL m={item[0]} n={item[1]} l={item[2]} q={item[3]} v_q(2l)={item[4]} v_q(l)={item[5]}")
    lines.append(f"  result: {'PASS' if not c3_fail else 'FAIL'}")
    lines.append("")

    all_pass = (not c1_fail and max_disc == 0 and c2_pass and not c3_fail)
    if all_pass:
        lines.append(
            f"[VERIFIED within bound m,n <= {NMAX} squarefree]")
        lines.append(
            "All three checks passed on every tested pair; "
            "max Check-1 discrepancy = 0, no counterexamples.")
    else:
        lines.append("[REFUTED: counterexample(s) found within bound]")
        if c1_fail:
            lines.append(f"  Check1 first counterexample (m,n,l,g,lhs,rhs): {c1_fail[0]}")
        if c2_fail:
            lines.append(f"  Check2 first counterexample (m,n,l,gcd,e): {c2_fail[0]}")
        if l_not_sqfree:
            lines.append(f"  l-non-squarefree first counterexample: {l_not_sqfree[0]}")
        if c3_fail:
            lines.append(f"  Check3 first counterexample: {c3_fail[0]}")
    lines.append("")
    lines.append("Scope note: finite census only. Passing says nothing about")
    lines.append("m,n beyond 500, non-squarefree m,n, or any general theorem.")

    text = "\n".join(lines) + "\n"
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                            "arith_results.txt")
    with open(out_path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)
    sys.stdout.write(text)
    return 0 if all_pass else 1


if __name__ == "__main__":
    raise SystemExit(main())
