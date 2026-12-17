#!/usr/bin/env python3
"""Composite-seed q-major sweep (NEW experiment for IDEA_C).

For fixed k, prime q<=QMAX (odd), solve 2^c == k (mod q): c == a_q (mod d_q),
d_q=ord_q(2), a_q=dlog.  Then EVERY integer c<=CMAX in that class satisfies
q | 2^c-k, hence q | 2^{cq}-k (cq == c mod ord_q(2)).  Test n=c*q directly:
pow(2,n,n)==k%n.  This enumerates all hits n=c*q with q<=QMAX prime and
cofactor c<=CMAX of ANY shape (prime pair, triple, square, 2^a*odd, ...),
without factoring any 2^c-k.  Evidence only.
Also q=2 separately: n=2c, c<=CMAX direct test.
"""
import argparse, json, math, time, sys
from pathlib import Path

def prime_sieve(n):
    s=bytearray(b"\x01")*(n+1); s[0:2]=b"\x00\x00"
    for i in range(2, math.isqrt(n)+1):
        if s[i]: s[i*i:n+1:i]=b"\x00"*(((n-i*i)//i)+1)
    return s

def spf_list(n):
    spf=list(range(n+1))
    for i in range(2, math.isqrt(n)+1):
        if spf[i]==i:
            for j in range(i*i,n+1,i):
                if spf[j]==j: spf[j]=i
    return spf

def distinct_factors(m, spf):
    out=[]
    while m>1:
        r=spf[m]; out.append(r)
        while m%r==0: m//=r
    return out

def order_mod(base,q,fac):
    d=q-1
    for r in fac:
        while d%r==0 and pow(base,d//r,q)==1: d//=r
    return d

def bsgs(base,target,q,order):
    target%=q
    if order==1: return 0 if target==1 else None
    if order<=64:
        x=1
        for i in range(order):
            if x==target: return i
            x=x*base%q
        return None
    m=math.isqrt(order)+1; table={}; e=1
    for j in range(m):
        table.setdefault(e,j); e=e*base%q
    gi=pow(pow(base,m,q),-1,q); gamma=target
    for i in range(m+1):
        j=table.get(gamma)
        if j is not None:
            x=i*m+j
            if x<order and pow(base,x,q)==target: return x
        gamma=gamma*gi%q
    return None

def factor_tuple(n, spf_small):
    out={}; m=n
    for p in spf_small:
        if p*p>m: break
        while m%p==0: out[p]=out.get(p,0)+1; m//=p
    if m>1: out[m]=out.get(m,0)+1
    return out

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--ks",default="3")
    ap.add_argument("--qmax",type=int,default=200000)
    ap.add_argument("--cmax",type=int,default=20000)
    ap.add_argument("--out",type=Path,default=Path(__file__).with_name("composite_seed_results.json"))
    args=ap.parse_args()
    ks=[int(x) for x in args.ks.split(",")]
    t0=time.time()
    is_p=prime_sieve(args.qmax)
    primes=[i for i in range(3,args.qmax+1) if is_p[i]]
    spf=spf_list(args.qmax)
    small_primes=[i for i in range(2,1000) if is_p[i]] if args.qmax<1000 else [i for i in range(2,10000,1) if prime_sieve(10000)[i]]
    # precompute ord_q(2)
    orders={}
    for q in primes:
        orders[q]=order_mod(2,q,distinct_factors(q-1,spf))
    print(f"precompute primes={len(primes)} time={time.time()-t0:.1f}s",flush=True)
    results=[]
    for k in ks:
        tk=time.time(); hits=[]; cand=0; qsol=0
        # q=2 case
        for c in range(1,args.cmax+1):
            n=2*c
            if pow(2,n,n)==k%n: hits.append({"q":2,"c":c,"n":n,"c_fac":{2:1}})
        for q in primes:
            if k%q==0: continue
            d=orders[q]
            if pow(k%d if False else k%q,1,q)==0: continue
            # k in <2> iff k^d?? subgroup of order d = kernel x^{?} : elements with x^{(q-1)/d?} -- use pow(target, d, q)==1 is for subgroup order d? unique subgroup order d = {x: x^d=1}
            if pow(k%q, d, q)!=1: continue
            a=bsgs(2,k%q,q,d)
            if a is None: raise RuntimeError(f"BSGS fail k={k} q={q}")
            qsol+=1
            c=a
            while c<1: c+=d
            # c=1 gives n=q prime hit possible, keep c>=1 (n=q)
            while c<=args.cmax:
                if math.gcd(c,q)==1:
                    cand+=1
                    n=c*q
                    if pow(2,n,n)==k%n:
                        hits.append({"q":q,"c":c,"n":n,"d_q":d,"a_q":a,"c_fac":factor_tuple(c,small_primes)})
                c+=d
        hits_sorted=sorted(hits,key=lambda h:h["n"])
        # dedupe by n (n may be found via multiple prime factors q of n, both <=QMAX) keep smallest q repr? keep all but count unique n
        uniq={}
        for h in hits_sorted: uniq.setdefault(h["n"],[]).append(h)
        print(f"k={k} qsol={qsol} cand={cand} hits={len(hits)} uniq_n={len(uniq)} time={time.time()-tk:.1f}s",flush=True)
        for n,hs in list(sorted(uniq.items()))[:20]:
            print("  ",n,hs[0],flush=True)
        results.append({"k":k,"qmax":args.qmax,"cmax":args.cmax,"cand":cand,"hits_unique_n":sorted(uniq.keys()),
                        "hits":hits_sorted})
    out={"label":"EVIDENCE ONLY composite-seed sweep","qmax":args.qmax,"cmax":args.cmax,"results":results,"runtime":time.time()-t0}
    args.out.write_text(json.dumps(out,indent=1,default=str)+"\n")
    print("wrote",args.out)

if __name__=="__main__": main()
