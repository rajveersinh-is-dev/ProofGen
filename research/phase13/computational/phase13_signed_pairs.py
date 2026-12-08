#!/usr/bin/env python3
"""
Phase 13 -- deterministic signed reciprocal-pair probe for
A(k) = {n >= 1 : n | 2^n - k}.

Definition
----------
Fix c in C_VALUES and signs s, t in {+1,-1}.  A *signed pair* is a pair of
distinct odd primes (p, q), B < p, with

    q | 2^p - s*c        and        p | 2^q - t*c.

All divisibility statements are checked exactly with pow(); no huge integer is
ever fully factored unless it is small.

Method (finite, explicit budget)
-------------------------------
For every odd prime p <= P_MAX we look for prime divisors q of 2^p - s*c.
Instead of factoring 2^p - s*c blindly we use the necessary condition

    2^q = t*c (mod p)   ==>   q mod ord_p(2) is a discrete log of +-c,

so only primes q in at most two residue classes modulo d = ord_p(2) can ever
form a signed pair.  Within those classes:

  * every prime q <= TRIAL_LIMIT is tried by trial division (the sieve is
    precomputed once),
  * the remaining cofactor is split with a bounded, deterministic
    Pollard-Brent rho (at most RHO_MAX_DEPTH splits, only while the piece
    has at most RHO_BIT_CAP bits),
  * a cofactor is only submitted to Miller-Rabin when its residue class is
    admissible; above MR_DET_LIMIT the result is labelled a probable prime.

For small p (2^p + max(C) < TRIAL_LIMIT^2) the integer is factored exactly by
trial division instead, which is cheap there.

For each recorded pair we test exactly

    pow(2, p*q, p*q) == (c*c) % (p*q)        (i.e. p*q | 2^(p*q) - c^2)

and also the plain membership

    pow(2, p*q, p*q) == c % (p*q)            (i.e. p*q | 2^(p*q) - c).

Standard library only.  Deterministic: fixed bounds, fixed Miller-Rabin bases,
fixed rho seeds and iteration budget.
"""

import json
import math
import os
import sys
import time
from collections import Counter, defaultdict

# ----------------------------------------------------------------------------
# Configuration (finite, explicit budget)
# ----------------------------------------------------------------------------
C_VALUES = (3, 5, 6, 7, 11)
SIGNS = (1, -1)
P_MAX = 5000
TRIAL_LIMIT = 10 ** 7          # trial-division bound for prime divisors
RHO_WORK = 2_100_000_000       # iteration*bits^2 budget per rho split
RHO_MIN_ITERS = 64
RHO_ITERS_MAX = 50_000
RHO_MAX_DEPTH = 2             # recursive rho splits per (p, c, s)
MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
# Deterministic MR bound for the bases above (Sorenson & Webster).
MR_DET_LIMIT = 3317044064679887385961981
B_BOUND = 0                   # the "B" of the definition; every odd p > B

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
JSON_PATH = os.path.join(SCRIPT_DIR, "phase13_signed_pairs.json")


# ----------------------------------------------------------------------------
# Number theory helpers
# ----------------------------------------------------------------------------
def sieve_flags(limit):
    """Bytearray flag[i] == 1 iff i is prime, for 0 <= i <= limit."""
    flags = bytearray(b"\x01") * (limit + 1)
    flags[0:2] = b"\x00\x00"
    i = 2
    while i * i <= limit:
        if flags[i]:
            start = i * i
            flags[start:limit + 1:i] = b"\x00" * (((limit - start) // i) + 1)
        i += 1
    return flags


def is_prime(n):
    """Deterministic Miller-Rabin below MR_DET_LIMIT, probable prime above.

    The fixed base set is a proven deterministic test below MR_DET_LIMIT.
    Above it only bases (2, 3) are used (the full exponentiation is very
    expensive on 5000-bit cofactors) and the caller labels the result as a
    probable prime.
    """
    if n < 2:
        return False
    for r in MR_BASES:
        if n % r == 0:
            return n == r
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    bases = MR_BASES if n < MR_DET_LIMIT else (2, 3)
    for a in bases:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def pollard_brent(n, iters):
    """Deterministic Brent variant of Pollard rho.  Returns a factor or None.

    `iters` is a global iteration cap shared by all polynomial seeds c, so a
    failed attempt costs at most `iters` modular multiplications in total.
    """
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    remaining = iters
    for c in range(1, 8):
        if remaining <= 0:
            return None
        y, r, q, g = 2, 1, 1, 1
        m = 128
        ys = y
        while g == 1 and r <= remaining:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                for _ in range(min(m, r - k)):
                    y = (y * y + c) % n
                    q = q * abs(x - y) % n
                g = math.gcd(q, n)
                k += m
            remaining -= r
            r *= 2
        if g == 1:
            continue
        if g == n:
            while remaining > 0:
                ys = (ys * ys + c) % n
                g = math.gcd(abs(x - ys), n)
                remaining -= 1
                if g > 1:
                    break
        if 1 < g < n:
            return g
    return None


def multiplicative_order_two(p, primes_small):
    """ord_p(2) for an odd prime p."""
    d = p - 1
    for r in primes_small:
        if r * r > d:
            break
        while d % r == 0 and pow(2, d // r, p) == 1:
            d //= r
    return d


def factor_small(n, primes):
    """Complete prime factorisation of n when every factor is < TRIAL_LIMIT."""
    fs = []
    for r in primes:
        if r * r > n:
            break
        while n % r == 0:
            fs.append(r)
            n //= r
    if n > 1:
        fs.append(n)
    return fs


# ----------------------------------------------------------------------------
# Search
# ----------------------------------------------------------------------------
def main():
    t_start = time.time()
    flags = sieve_flags(TRIAL_LIMIT)
    primes_all = [i for i in range(2, TRIAL_LIMIT + 1) if flags[i]]
    primes_small = [r for r in primes_all if r * r <= P_MAX]
    ps = [p for p in primes_all if 3 <= p <= P_MAX and p % 2 == 1]

    pairs = {}                     # canonical key -> record
    stats = Counter()
    unfactored = []                # huge cofactors left unsplit

    for p in ps:
        d = multiplicative_order_two(p, primes_small)

        # residue -> [(c, t)] with 2^residue = t*c (mod p)
        target = {}
        for c in C_VALUES:
            target.setdefault(c % p, []).append((c, 1))
            target.setdefault((-c) % p, []).append((c, -1))
        classes = defaultdict(list)
        x = 1
        for i in range(d):
            if x in target:
                classes[i].extend(target[x])
            x = (x * 2) % p

        if not classes:
            stats["p_without_admissible_class"] += 1
            continue

        # Small p: 2^p + max(C) < 10^14, factor each N exactly.
        if (1 << p) + max(C_VALUES) < TRIAL_LIMIT * TRIAL_LIMIT:
            for c in C_VALUES:
                for s in SIGNS:
                    N = abs((1 << p) - s * c)
                    if N < 2:
                        continue
                    for q in factor_small(N, primes_all):
                        if q == 2 or q == p:
                            continue
                        for t in SIGNS:
                            if pow(2, q, p) == (t * c) % p:
                                add_pair(pairs, p, q, c, s, t, "small_exact")
                                stats["q_small_exact"] += 1
            continue

        # Large p: one big modular reduction per admissible prime q.
        found = defaultdict(list)      # (c, s) -> [(q, t), ...]
        for a in sorted(classes):
            # odd q with q = a (mod d): one class mod 2d if d is odd, up to
            # two (a and a+d) if d is even.
            starts = []
            for k in (0, 1):
                x = a + k * d
                if x % 2 == 1 and x not in starts:
                    starts.append(x)
            step = 2 * d
            for start in starts:
                while start < 3:
                    start += step
                q = start
                while q <= TRIAL_LIMIT:
                    if flags[q] and q != p:
                        base = (1 << p) % q
                        for (c, t) in classes[a]:
                            for s in SIGNS:
                                if (base - s * c) % q == 0:
                                    found[(c, s)].append((q, t))
                    q += step

        for c in C_VALUES:
            for s in SIGNS:
                N = abs((1 << p) - s * c)
                cof = N
                for q, t in found[(c, s)]:
                    while cof % q == 0:
                        cof //= q
                    add_pair(pairs, p, q, c, s, t, "trial_division_1e7")
                    stats["q_trial_division"] += 1
                if cof == 1:
                    continue

                # Cofactor: exact factorisation if small, else bounded rho.
                pending = [(cof, 0)]
                while pending:
                    m, depth = pending.pop()
                    if m == 1:
                        continue
                    if m < TRIAL_LIMIT * TRIAL_LIMIT:
                        for q in factor_small(m, primes_all):
                            if q == 2 or q == p:
                                continue
                            for t in SIGNS:
                                if pow(2, q, p) == (t * c) % p:
                                    add_pair(pairs, p, q, c, s, t, "cofactor_small")
                                    stats["q_cofactor_small"] += 1
                        continue
                    if m % d in classes:
                        ts = sorted({t for (cc, t) in classes[m % d] if cc == c})
                        if ts and is_prime(m):
                            if m >= MR_DET_LIMIT:
                                stats["q_probable_prime"] += 1
                            for t in ts:
                                add_pair(pairs, p, m, c, s, t,
                                         "cofactor_prime", probable=m >= MR_DET_LIMIT)
                                stats["q_cofactor_prime"] += 1
                            continue
                    if depth >= RHO_MAX_DEPTH:
                        stats["rho_skipped"] += 1
                        unfactored.append({"p": p, "c": c, "s": s,
                                           "cofactor_bits": m.bit_length()})
                        continue
                    bits = m.bit_length()
                    f = pollard_brent(m, max(RHO_MIN_ITERS,
                                             min(RHO_ITERS_MAX, RHO_WORK // (bits * bits))))
                    if f is not None and 1 < f < m:
                        stats["rho_split"] += 1
                        pending.append((f, depth + 1))
                        pending.append((m // f, depth + 1))
                    else:
                        stats["rho_failed"] += 1
                        unfactored.append({"p": p, "c": c, "s": s,
                                           "cofactor_bits": m.bit_length()})

    # Exact validation of every recorded pair.
    for rec in pairs.values():
        p, q, c = rec["p"], rec["q"], rec["c"]
        n = p * q
        r = pow(2, n, n)
        rec["pq_in_A_c2"] = (r == (c * c) % n)
        rec["pq_in_A_c"] = (r == c % n)

    # ------------------------------------------------------------------
    # Tables
    # ------------------------------------------------------------------
    table = {}
    for c in C_VALUES:
        table[str(c)] = {}
        for s in SIGNS:
            for t in SIGNS:
                sel = [r for r in pairs.values() if r["c"] == c and r["s"] == s and r["t"] == t]
                sel.sort(key=lambda r: (r["p"], r["q"]))
                entry = {
                    "count": len(sel),
                    "count_pq_in_A_c2": sum(1 for r in sel if r["pq_in_A_c2"]),
                    "count_pq_in_A_c": sum(1 for r in sel if r["pq_in_A_c"]),
                }
                if sel:
                    small = min(sel, key=lambda r: r["p"] * r["q"])
                    large = max(sel, key=lambda r: r["p"] * r["q"])
                    entry["smallest"] = pair_label(small)
                    entry["largest"] = pair_label(large)
                table[str(c)][f"s={s:+d},t={t:+d}"] = entry

    # ------------------------------------------------------------------
    # Parametric-pattern scan (finite data only)
    # ------------------------------------------------------------------
    patterns = {}
    for c in C_VALUES:
        for s in SIGNS:
            for t in SIGNS:
                sel = sorted((r for r in pairs.values()
                              if r["c"] == c and r["s"] == s and r["t"] == t),
                             key=lambda r: (r["p"], r["q"]))
                if len(sel) < 3:
                    continue
                pvals = sorted({r["p"] for r in sel})
                qvals = sorted({r["q"] for r in sel})
                hit = {}
                ap_p = three_term_aps(pvals)
                if ap_p:
                    hit["p_arithmetic_progressions"] = ap_p
                ap_q = three_term_aps(qvals)
                if ap_q:
                    hit["q_arithmetic_progressions"] = ap_q
                by_q = defaultdict(list)
                by_p = defaultdict(list)
                for r in sel:
                    by_q[r["q"]].append(r["p"])
                    by_p[r["p"]].append(r["q"])
                repeated_q = {str(q): sorted(v) for q, v in by_q.items() if len(v) >= 2}
                repeated_p = {str(p): sorted(v) for p, v in by_p.items() if len(v) >= 2}
                if repeated_q:
                    hit["same_q_several_p"] = repeated_q
                if repeated_p:
                    hit["same_p_several_q"] = repeated_p
                if hit:
                    patterns[f"c={c},s={s:+d},t={t:+d}"] = hit

    # ------------------------------------------------------------------
    # JSON
    # ------------------------------------------------------------------
    out = {
        "meta": {
            "phase": 13,
            "role": "S2 (signed-pair computationalist)",
            "definition": "signed pair: distinct odd primes (p,q), B < p, "
                          "q | 2^p - s*c and p | 2^q - t*c",
            "python": sys.version.split()[0],
            "script": os.path.basename(__file__),
        },
        "budget": {
            "c_values": list(C_VALUES),
            "signs": list(SIGNS),
            "p_max": P_MAX,
            "B": B_BOUND,
            "odd_primes_p": len(ps),
            "trial_division_limit": TRIAL_LIMIT,
            "rho_work_budget": RHO_WORK,
            "rho_min_iters": RHO_MIN_ITERS,
            "rho_max_iters": RHO_ITERS_MAX,
            "rho_max_depth": RHO_MAX_DEPTH,
            "mr_bases": list(MR_BASES),
            "mr_deterministic_limit": str(MR_DET_LIMIT),
        },
        "stats": dict(sorted(stats.items())),
        "counts": {
            "signed_pairs_total": len(pairs),
            "pairs_pq_in_A_c2": sum(1 for r in pairs.values() if r["pq_in_A_c2"]),
            "pairs_pq_in_A_c": sum(1 for r in pairs.values() if r["pq_in_A_c"]),
            "unfactored_cofactors": len(unfactored),
        },
        "table": table,
        "patterns": patterns,
        "pairs": sorted(pairs.values(), key=lambda r: (r["c"], r["s"], r["t"], r["p"], r["q"])),
        "unfactored_cofactors": unfactored[:1000],
        "runtime_seconds": round(time.time() - t_start, 2),
    }
    with open(JSON_PATH, "w", encoding="utf-8") as fh:
        json.dump(out, fh, indent=2)
        fh.write("\n")

    print(f"wrote {JSON_PATH}")
    print(f"p <= {P_MAX}, {len(ps)} odd primes, trial limit {TRIAL_LIMIT}, "
          f"rho work {RHO_WORK} (depth {RHO_MAX_DEPTH})")
    print(f"signed pairs: {len(pairs)}; pq in A(c^2): {out['counts']['pairs_pq_in_A_c2']}; "
          f"pq in A(c): {out['counts']['pairs_pq_in_A_c']}")
    print("per sign pattern:")
    for c in C_VALUES:
        for s in SIGNS:
            for t in SIGNS:
                e = table[str(c)][f"s={s:+d},t={t:+d}"]
                if e["count"]:
                    print(f"  c={c:2d} s={s:+d} t={t:+d}: {e['count']:3d} pairs, "
                          f"{e['count_pq_in_A_c2']:3d} in A(c^2), "
                          f"smallest {e.get('smallest')}, largest {e.get('largest')}")
    print(f"unfactored cofactors: {len(unfactored)}")
    print(f"runtime: {out['runtime_seconds']} s")
    return 0


def pair_label(rec):
    return f"({rec['p']}, {rec['q']})"


def three_term_aps(values):
    """All 3-term arithmetic progressions in a sorted list of ints."""
    vals = sorted(set(values))
    st = set(vals)
    out = []
    for i in range(len(vals)):
        for j in range(i + 1, len(vals)):
            k = 2 * vals[j] - vals[i]
            if k in st:
                out.append([vals[i], vals[j], k])
    return out


def add_pair(pairs, p, q, c, s, t, source, probable=False):
    """Insert one signed pair in canonical form (swap p<->q, s<->t).

    `p` is the base prime and `q` the prime divisor of 2^p - s*c that was
    found; after canonicalisation (smaller prime first) the roles are
    recorded in `witness`, while `factor` stays the prime that was found.
    """
    if p == q:
        return
    if p < q:
        key = (c, p, q, s, t)
        rec = {"c": c, "p": p, "q": q, "s": s, "t": t}
    else:
        key = (c, q, p, t, s)
        rec = {"c": c, "p": q, "q": p, "s": t, "t": s}
    rec["factor"] = q
    rec["factor_source"] = source
    rec["factor_probable_prime"] = probable
    old = pairs.get(key)
    if old is None:
        rec["witness"] = {"base_prime": p, "factor_prime": q,
                          "c": c, "s": s, "t": t}
        pairs[key] = rec
    else:
        srcs = set(old.get("factor_sources", [old["factor_source"]]))
        srcs.add(source)
        old["factor_sources"] = sorted(srcs)
        old["factor_probable_prime"] = old.get("factor_probable_prime", False) or probable


if __name__ == "__main__":
    sys.exit(main())
