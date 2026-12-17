#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Large-X trend for canonical least-root a=4 (quotient method, exact counts).

EVIDENCE ONLY.  For (a,l) in {(4,3),(4,5),(6,3)}: track c_t, dev/N,
||S_1||/N, split deviation, fraction with least primitive root 2, at
X = 10^3, 10^4, 10^5, 10^6.  Quotient dlog (eta = g0^((p-1)/(2l)) mod p)
avoids full discrete logs; all tests are exact integer powmod.
"""
from __future__ import annotations
import cmath, json, math
from pathlib import Path

XMAX = 1_000_000
XCHK = [1000, 10000, 100000, 1000000]
OUT = Path(__file__).with_name("trend_large.json")

def sieve(n):
    s = bytearray(b"\x01")*(n+1); s[0:2]=b"\x00\x00"
    for i in range(2, math.isqrt(n)+1):
        if s[i]: s[i*i:n+1:i] = b"\x00"*(((n-i*i)//i)+1)
    return s

def spf_table(n):
    spf = list(range(n+1))
    for i in range(2, math.isqrt(n)+1):
        if spf[i]==i:
            for j in range(i*i, n+1, i):
                if spf[j]==j: spf[j]=i
    return spf

def distinct_factors(m, spf):
    out=[]
    while m>1:
        r=spf[m]; out.append(r)
        while m%r==0: m//=r
    return out

def least_prim_root(p, spf):
    fac = distinct_factors(p-1, spf)
    g=2
    while any(pow(g,(p-1)//q,p)==1 for q in fac): g+=1
    return g

def quotient_t(g, a, p, l):
    m=(p-1)//(2*l); eta=pow(g,m,p); target=pow(a%p,m,p); x=1
    for t in range(2*l):
        if x==target: return t
        x=x*eta%p
    raise RuntimeError("quotient dlog failed")

def main():
    is_p=sieve(XMAX); spf=spf_table(XMAX)
    out_rows=[]
    for (a,l) in [(4,3),(4,5),(6,3)]:
        events=[]
        for p in range(3, XMAX+1):
            if not is_p[p] or (p-1)%(2*l) or a%p==0: continue
            g=least_prim_root(p,spf)
            events.append((p, quotient_t(g,a,p,l), 1 if g==2 else 0))
        for X in XCHK:
            c=[0]*(2*l); N=0; ng2=0
            for (p,t,is2) in events:
                if p>X: break
                c[t]+=1; N+=1; ng2+=is2
            z=cmath.exp(2j*math.pi/(2*l))
            norms=[abs(sum(ct*z**((j*tt)%(2*l)) for tt,ct in enumerate(c) if ct)) for j in range(2*l)]
            if a==4:
                dev=sum(norms[j] for j in range(2*l) if j not in (0,l))/(2*l); nterms=2*l-2
                exp_split=N/l
            else:
                dev=sum(norms[j] for j in range(2*l) if j!=0)/(2*l); nterms=2*l-1
                exp_split=N/(2*l)
            row=dict(a=a,l=l,X=X,N=N,c_t=c,frac_g0eq2=ng2/N if N else None,
                     dev=dev, dev_over_N=dev/N if N else None,
                     avgNorm_over_N=(sum(norms[j] for j in range(2*l) if j!=0)/nterms)/N if N else None,
                     norm1_over_N=norms[1]/N if N else None,
                     split=c[0], expected_split=exp_split, split_dev=c[0]-exp_split,
                     split_dev_over_sqrtN=(c[0]-exp_split)/math.sqrt(N) if N else None,
                     X_over_log2=X/(math.log(X)**2), dev_over_Xlog2=dev/(X/(math.log(X)**2)))
            out_rows.append(row)
            print(f"a={a} l={l} X={X:>7} N={N:>6} c={c} frac_g0=2:{ng2/N:.3f} dev/N={dev/N:.3f} ||S1||/N={norms[1]/N:.3f} splitDev/sqrtN={(c[0]-exp_split)/math.sqrt(N):+.2f} dev/(X/log^2)={dev/(X/math.log(X)**2):.2f}")
    OUT.write_text(json.dumps(out_rows, indent=1)+"\n", encoding="utf-8")
    print(f"written {OUT}")
    return 0

if __name__=="__main__":
    raise SystemExit(main())
