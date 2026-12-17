#!/usr/bin/env python3
"""Sector-stratified pair-hit rates (NEW experiment).
q-major base-4 enumeration (phase187 method). For each candidate (p,q),
q | 4^p-k, classify p by d=d_p=ord_p(4), a=a_p=dlog_4(k), s=(p-1)/d,
and test reciprocal hit q==a (mod d) [equivalently 4^q==k mod p].
Aggregate omega/nu/predictions 1/phi(d), 1/d by strata:
 ell|s for ell in 3,5,7,11 (given ell|d), a==1, s==1, d-size buckets.
Evidence only.
"""
import argparse, json, math, time
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent/"phase187"/"computational"))
import census_pairs as cp

def strat(k,QMAX):
    cp.QMAX=QMAX
    is_p=cp.prime_sieve(QMAX); primes=[n for n in range(3,QMAX+1) if is_p[n]]
    spf=cp.smallest_prime_factors(QMAX); phi=cp.totient_table(QMAX)
    order4=[0]*(QMAX+1)
    for q in primes:
        order4[q]=cp.multiplicative_order(4,q,cp.distinct_prime_factors(q-1,spf))
    a_of=[None]*(QMAX+1)
    groups={}
    def add(gname,hit,p):
        d=order4[p]; g=groups.setdefault(gname,{"omega":0,"nu":0,"Ephi":0.0,"Eord":0.0,"p_set":set()})
        g["omega"]+=1; g["nu"]+=1 if hit else 0; g["Ephi"]+=1.0/phi[d]; g["Eord"]+=1.0/d; g["p_set"].add(p)
    cand=0; hits=0
    for q in primes:
        d_q=order4[q]; target=k%q
        if target==0: continue
        if pow(target,d_q,q)!=1: continue
        p0=cp.discrete_log(4,target,q,d_q)
        if p0 is None: raise RuntimeError("bsgs")
        a_of[q]=p0
        start=p0
        while start<3: start+=d_q
        for p in range(start,q,d_q):
            if not is_p[p]: continue
            if k%p==0: continue
            cand+=1
            hit = (q % order4[p] == a_of[p]) if a_of[p] is not None else (pow(4,q,p)==k%p)
            # a_of[p] exists because p<q processed earlier as q' = p if k in subgroup mod p; if None then p not eligible (but then hit impossible since pow check would... keep pow)
            if a_of[p] is None:
                hit = (pow(4,q,p)==k%p)
                if hit: print("WARN hit with a_p None",k,p,q)
                continue
            d=order4[p]; a=a_of[p]
            adm = (math.gcd(a,d)==1)
            if not adm:
                add("nonadm_gcd>1",hit,p); continue
            if hit: hits+=1
            s=(p-1)//d
            add("ALL_adm",hit,p)
            for ell in (3,5,7,11):
                if d%ell==0:
                    add(f"ell{ell}|d,ell|s" if s%ell==0 else f"ell{ell}|d,ell!|s",hit,p)
            if a==1: add("a==1",hit,p)
            else: add("a>1",hit,p)
            if s==1: add("s==1",hit,p)
            if d<=6: add("d<=6",hit,p)
            elif d<=50: add("d 7..50",hit,p)
            elif d<=500: add("d 51..500",hit,p)
            else: add("d>500",hit,p)
            if math.gcd(a-1,d)>1: add("gcd(a-1,d)>1",hit,p)
            else: add("gcd(a-1,d)=1",hit,p)
    out={}
    for gname,g in sorted(groups.items()):
        if g["omega"]==0: continue
        out[gname]={"omega":g["omega"],"nu":g["nu"],"Ephi":round(g["Ephi"],3),"Eord":round(g["Eord"],3),
                    "nu/Ephi":round(g["nu"]/g["Ephi"],3) if g["Ephi"] else None,
                    "nu/Eord":round(g["nu"]/g["Eord"],3) if g["Eord"] else None,"np":len(g["p_set"])}
    print(f"k={k} cand={cand} adm_hits={hits}")
    for gn,v in out.items(): print(" ",gn,v)
    return out

def main():
    ap=argparse.ArgumentParser(); ap.add_argument("--qmax",type=int,default=300000); ap.add_argument("--ks",default="6,10,12,-6,54,-324")
    args=ap.parse_args(); res={}
    for k in [int(x) for x in args.ks.split(",")]:
        t=time.time(); res[str(k)]=strat(k,args.qmax); print(f" ({time.time()-t:.1f}s)",flush=True)
    Path(__file__).with_name("sector_stratify_results.json").write_text(json.dumps({"qmax":args.qmax,"ks":res},indent=1))
    print("wrote sector_stratify_results.json")
if __name__=="__main__": main()
