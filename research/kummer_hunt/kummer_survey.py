#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Kummer hunt (computation lens): canonical sizes of S_j = kummerCharSum169.

EVIDENCE ONLY, NEVER PROOF.

Canonical proxy: for each prime p, let g0(p) be the LEAST primitive root
mod p (this is a definite, computable choice).  For a in {4,6,10} let
t_p(a) = dlog_{g0(p)}(a) mod p (full discrete log, brute force, p<=10000),
r = t_p(a) mod (2*l).  Then with zeta = exp(2*pi*i/(2*l)),
    S_j = sum_{p in AP} zeta^{j*r_p},   AP = {p<=X prime, 2*l | p-1}
(a=4: E4' subset {2,l}, disjoint from AP; a=k: also exclude p|k, none of
which lie in AP for l>=3 at these k -- checked in split test script).
Counts c_t = #{p: r_p=t} are exact integers; S_j is evaluated from those
exact counts (float only for the norm of an algebraic integer).
This mirrors powResidueVal169/kummerCharSum169 with ONE definite choice
of generator per p; the twist script tests dependence on that choice.
"""
from __future__ import annotations
import cmath, json, math, time
from pathlib import Path

XMAX = 10_000
XCHK = [100, 300, 1000, 3000, 10000]
LSMALL = [3, 5, 7, 11, 13]
KS = [6, 10]
A_OF_K = {6: 6, 10: 10}
OUT = Path(__file__).with_name("kummer_survey.json")

def sieve(n):
    s = bytearray(b"\x01") * (n + 1); s[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(n) + 1):
        if s[i]:
            s[i*i:n+1:i] = b"\x00" * (((n - i*i)//i) + 1)
    return s

def prime_factors_distinct(m):
    out = []; d = 2
    while d * d <= m:
        if m % d == 0:
            out.append(d)
            while m % d == 0: m //= d
        d += 1 if d == 2 else 2
    if m > 1: out.append(m)
    return out

def least_prim_root(p):
    if p == 2: return 1
    fac = prime_factors_distinct(p - 1)
    g = 2
    while any(pow(g, (p - 1)//q, p) == 1 for q in fac):
        g += 1
    return g

def full_dlog(g, a, p):
    """t in [0,p-1) with g^t == a (mod p); None if a%p==0."""
    a %= p
    if a == 0: return None
    x = 1
    for t in range(p - 1):
        if x == a: return t
        x = x * g % p
    return None  # unreachable for g primitive root, a!=0

def main():
    t0 = time.time()
    is_p = sieve(XMAX)
    primes = [n for n in range(2, XMAX + 1) if is_p[n]]
    # events[(a,l)] = list of (p, r) sorted by p ; a in {4,6,10}
    events = {}
    g0 = {}
    tfull = {}
    for p in primes:
        if p < 3: continue
        g = least_prim_root(p); g0[p] = g
        for a in (4, 6, 10):
            tfull[(a, p)] = full_dlog(g, a, p)
        half_factors = [q for q in prime_factors_distinct((p - 1)//2)]
        for l in half_factors:
            if l < 3: continue
            for a in (4, 6, 10):
                t = tfull[(a, p)]
                if t is None: continue
                events.setdefault((a, l), []).append((p, t % (2*l)))
    print(f"events built: {sum(len(v) for v in events.values())} in {time.time()-t0:.1f}s")

    def counts_at(a, l, X):
        c = [0] * (2*l)
        for (p, r) in events.get((a, l), []):
            if p > X: break
            c[r] += 1
        return c

    def norms(c, l):
        z = cmath.exp(2j * math.pi / (2*l))
        out = []
        for j in range(2*l):
            s = sum(ct * (z ** ((j * t) % (2*l))) for t, ct in enumerate(c) if ct)
            out.append(abs(s))
        return out

    def dev_parts(k, l, X):
        c4 = counts_at(4, l, X); ck = counts_at(A_OF_K[k], l, X)
        n4 = norms(c4, l); nk = norms(ck, l)
        N4 = sum(c4); Nk = sum(ck)
        s4 = sum(n4[j] for j in range(2*l) if j not in (0, l))
        sk = sum(nk[j] for j in range(2*l) if j != 0)
        return dict(l=l, X=X, k=k, N4=N4, Nk=Nk, c4=c4, ck=ck,
                    norms4=n4, normsk=nk,
                    sum4=s4, sumk=sk,
                    dev4=s4/(2*l), devk=sk/(2*l), dev=s4/(2*l)+sk/(2*l),
                    trivial4=(2*l-2)*N4/(2*l), trivialk=(2*l-1)*Nk/(2*l),
                    max4=max((n4[j] for j in range(2*l) if j not in (0, l)), default=0.0),
                    maxk=max((nk[j] for j in range(2*l) if j != 0), default=0.0))

    rows = []
    for k in KS:
        for l in LSMALL:
            for X in XCHK:
                d = dev_parts(k, l, X)
                logX = math.log(X)
                d2 = {kk: vv for kk, vv in d.items() if kk not in ("c4", "ck", "norms4", "normsk")}
                d2.update(
                    X_over_log2=X/(logX*logX), X_over_l=X/l,
                    sqrtN4=math.sqrt(d["N4"]) if d["N4"] else 0.0,
                    sqrtNk=math.sqrt(d["Nk"]) if d["Nk"] else 0.0,
                    avgNorm4_over_sqrtN4=(d["sum4"]/(2*l-2)/math.sqrt(d["N4"])) if d["N4"] else None,
                    avgNormk_over_sqrtNk=(d["sumk"]/(2*l-1)/math.sqrt(d["Nk"])) if d["Nk"] else None,
                    max4_over_sqrtN4=(d["max4"]/math.sqrt(d["N4"])) if d["N4"] else None,
                    maxk_over_sqrtNk=(d["maxk"]/math.sqrt(d["Nk"])) if d["Nk"] else None,
                    dev_over_Xlog2=d["dev"]/(X/(logX*logX)),
                    dev_over_sqrtX=d["dev"]/math.sqrt(X),
                    N4_model=X/((l-1)*logX),
                )
                rows.append(d2)
    # growth slopes 1000 -> 10000 for avg ||S_j||
    slopes = []
    bykey = {(r["k"], r["l"], r["X"]): r for r in rows}
    for k in KS:
        for l in LSMALL:
            r1, r2 = bykey[(k, l, 1000)], bykey[(k, l, 10000)]
            def slope(a1, a2):
                return (math.log(a2)-math.log(a1))/math.log(10.0) if a1 > 0 and a2 > 0 else None
            slopes.append(dict(k=k, l=l,
                slope_avgNorm4=slope(r1["sum4"]/(2*l-2), r2["sum4"]/(2*l-2)),
                slope_avgNormk=slope(r1["sumk"]/(2*l-1), r2["sumk"]/(2*l-1)),
                slope_N4=slope(r1["N4"], r2["N4"]),
                ratio_avgNorm4_sqrtN_X1000=r1["avgNorm4_over_sqrtN4"],
                ratio_avgNorm4_sqrtN_X10000=r2["avgNorm4_over_sqrtN4"],
                ratio_avgNormk_sqrtN_X1000=r1["avgNormk_over_sqrtNk"],
                ratio_avgNormk_sqrtN_X10000=r2["avgNormk_over_sqrtNk"]))

    # full level-range l-average, k=6 (primary) and k=10
    lrange_rows = []
    for k in KS:
        for X in XCHK:
            if X < 20: continue
            Lmax = int(math.sqrt(X) * math.log(X))
            lev = [l for l in range(3, Lmax+1) if is_p[l]]
            tot = dev4tot = devktot = trivtot = sqrtprox = 0.0
            partial = {}
            NL = {13: 0.0, 50: 0.0, 100: 0.0}
            npos = 0
            for l in lev:
                d = dev_parts(k, l, X)
                tot += d["dev"]; dev4tot += d["dev4"]; devktot += d["devk"]
                trivtot += d["trivial4"] + d["trivialk"]
                sqrtprox += (math.sqrt(d["N4"]) if d["N4"] else 0) + (math.sqrt(d["Nk"]) if d["Nk"] else 0)
                if d["N4"] > 0: npos += 1
                for cap in NL:
                    if l <= cap: NL[cap] += d["dev"]
            logX = math.log(X)
            lrange_rows.append(dict(k=k, X=X, Lmax=Lmax, nlevels=len(lev), nlevels_Npos=npos,
                sumDev=tot, sumDev4=dev4tot, sumDevk=devktot,
                sumTrivial=trivtot, sumSqrtProxy=sqrtprox,
                X_over_log2=X/(logX*logX), ratio=tot/(X/(logX*logX)),
                logX_over_X14=logX/(X**0.25),
                partial13=NL[13], partial50=NL[50] if Lmax >= 50 else None,
                partial100=NL[100] if Lmax >= 100 else None,
                levelCut_floor=int(math.sqrt(X)/(logX**3)) if logX > 0 else 0))

    payload = dict(label="EVIDENCE ONLY; canonical least-primitive-root proxy, X<=10000",
                   XCHK=XCHK, LSMALL=LSMALL, KS=KS, rows=rows, slopes=slopes,
                   levelrange=lrange_rows, runtime_s=round(time.time()-t0, 2))
    OUT.write_text(json.dumps(payload, indent=1) + "\n", encoding="utf-8")

    print("\nMAIN TABLE (k=6): X l N4 dev4 devk dev | trivial4+trivialk sqrt(N4) dev/(X/log^2)")
    for r in rows:
        if r["k"] == 6:
            print(f"X={r['X']:>5} l={r['l']:>2} N4={r['N4']:>4} Nk={r['Nk']:>4} dev4={r['dev4']:8.2f} devk={r['devk']:8.2f} dev={r['dev']:8.2f} "
                  f"triv={r['trivial4']+r['trivialk']:8.1f} sqrtN4={r['sqrtN4']:6.2f} ratio_dev/Xlog2={r['dev_over_Xlog2']:.3f} avg4/sqrtN={r['avgNorm4_over_sqrtN4']}")
    print("\nSLOPES 1000->10000 (1X-based): slope of avg||S_j|| vs sqrt(N): half of slope_N")
    for s in slopes:
        print(s)
    print("\nLEVEL RANGE (sum over prime l<=sqrt(X)logX of kummerDev172):")
    for r in lrange_rows:
        print(f"k={r['k']} X={r['X']:>5} Lmax={r['Lmax']:>4} nlev={r['nlevels']:>3} sumDev={r['sumDev']:9.2f} (4-part {r['sumDev4']:.2f}, k-part {r['sumDevk']:.2f}) "
              f"X/log^2={r['X_over_log2']:9.2f} ratio={r['ratio']:.3f} trivial={r['sumTrivial']:.1f} sqrtProxy={r['sumSqrtProxy']:.1f} partial13={r['partial13']:.2f} levelCut={r['levelCut_floor']}")
    print(f"\nwritten {OUT} runtime {payload['runtime_s']}s")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
