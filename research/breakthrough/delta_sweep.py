#!/usr/bin/env python3
"""Wide DeltaBasePosFour counterexample hunt (NEW).
Uses phase75 delta_check.py mirror (delta_factorized) which mirrors Lean
deltaSumOver/arithC (Phase75Delta.lean:56,285,1940).  For each k, sign of
delta(y) for y>=max(|k|, max R_k,2) is constant * prod_other>0, so checking
y0=max(2,|k|,max R) suffices for sign (existence of yB with >0 iff delta(y0)>0,
since delta(y)=delta(y0)*prod_{y0<p<=y} L_p and 0<L_p<1).
Cross-check factorized vs brute at y=10 for a sample.
Evidence only.
"""
import sys, math, time, json
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent/"phase75"/"computational"))
import delta_check as dc
from fractions import Fraction

def hrall(k):
    # Phase183: HrAll iff valGcd is power of two.  Gk_of in delta_check is gcd of exponents of odd primes in k (with conventions). Use it as proxy and also direct: use dc.Gk_of
    try:
        G=dc.Gk_of(k)
    except Exception as e:
        return None
    if G==0: return False
    return (G & (G-1))==0

def main():
    KMAX=int(sys.argv[1]) if len(sys.argv)>1 else 120
    # cross-check sample
    print("cross-check factorized vs brute y=10:")
    for k in [6,10,18,30,36,-6,54,108]:
        R,discs=dc.relevant_primes(k)
        fac,ry,po=dc.delta_factorized(k,10,R)
        brute,_,_=dc.delta_brute(k,10,exact=True)
        print(k, "R",R,"fac",fac,"brute",brute,"agree",fac==brute)
    rows=[]; neg=[]; skipped=[]
    t0=time.time()
    for k in range(-KMAX,KMAX+1):
        if k==0: continue
        try:
            R,discs=dc.relevant_primes(k)
        except Exception as e:
            skipped.append((k,str(e))); continue
        y0=max(2,abs(k), max(R) if R else 2)
        Ry=[p for p in R if p<=y0]
        if len(Ry)>9:
            skipped.append((k,f"|R_y|={len(Ry)} R={R}")); continue
        try:
            val,ry,po=dc.delta_factorized(k,y0,R)
        except Exception as e:
            skipped.append((k,str(e))); continue
        h=hrall(k)
        rows.append((k,float(val),h,len(Ry),y0))
        if val<=0: neg.append((k,float(val),h,y0,Ry))
        if k%50==0: print(f"...k={k} elapsed={time.time()-t0:.1f}s rows={len(rows)} neg={len(neg)}",flush=True)
    rows_sorted=sorted(rows,key=lambda r:r[1])
    print(f"\nTOTAL rows={len(rows)} neg/zero={len(neg)} skipped={len(skipped)} time={time.time()-t0:.1f}s")
    print("10 smallest delta(y0):")
    for r in rows_sorted[:15]: print(r)
    print("negatives:",neg)
    print("skipped sample:",skipped[:10])
    # stratify min by HrAll
    for h in [True,False]:
        sub=[r for r in rows if r[2]==h]
        if sub: print("HrAll",h,"count",len(sub),"min",min(sub,key=lambda r:r[1]),"neg",sum(1 for r in sub if r[1]<=0))
    Path(__file__).with_name("delta_sweep_results.json").write_text(json.dumps({"rows":rows,"neg":neg,"skipped":skipped},indent=1))
    print("wrote delta_sweep_results.json")

if __name__=="__main__": main()
