#!/usr/bin/env python3
"""Extended corrected pair census (phase187 method) for NEW k sets:
HrAll-failing even k (54,108,216,250,-54), sparse odd k (3,33,-11,-21),
and controls (6,10,-6).  QMAX configurable.  Also sector stratification for
base-4 admissible p: group by ell|d_p & ell|s_p (s=(p-1)/d), a_p==1, etc.
Evidence only.  Reuses phase187 census_variant for H/E, plus own loop for strata
only for base4 variants to avoid double work?  Simpler: own q-major loop
mirroring census_pairs.py, recording per-p omega/nu and candidate strata.
"""
import argparse, json, math, time, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent/"phase187"/"computational"))
import census_pairs as cp187

def run_variant(k, base, nform, QMAX):
    # monkeypatch module global used in census_variant loops (omega list size)
    cp187.QMAX = QMAX
    is_prime = cp187.prime_sieve(QMAX)
    primes = [n for n in range(3, QMAX+1) if is_prime[n]]
    spf = cp187.smallest_prime_factors(QMAX)
    phi = cp187.totient_table(QMAX)
    arr = [0]*(QMAX+1)
    for q in primes:
        fac = cp187.distinct_prime_factors(q-1, spf)
        arr[q] = cp187.multiplicative_order(base, q, fac)
    res = cp187.census_variant(k, base, nform, is_prime, primes, arr, phi)
    return res

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--qmax",type=int,default=300000)
    ap.add_argument("--ks-even",default="54,108,216,250,-54,6,10,-6")
    ap.add_argument("--ks-odd",default="3,33,-11,-21,5")
    ap.add_argument("--out",type=Path,default=Path(__file__).with_name("extended_pair_results.json"))
    args=ap.parse_args()
    out=[]
    for k in [int(x) for x in args.ks_even.split(",") if x.strip()]:
        t=time.time(); r=run_variant(k,4,"2pq",args.qmax); cp=r["checkpoints"][-1]
        print(f"EVEN k={k} H_A={cp['H_A']} Eord={cp['E_ord_eligible']:.3f} Ephi={cp['E_phi_admissible']:.3f} "
              f"rOrd={cp['ratio_H_A_over_E_ord_eligible']} rPhi={cp['ratio_H_A_over_E_phi_admissible']} adm={cp['admissible_p']} hits={[(h['p'],h['q']) for h in r['A_hits']]} ({time.time()-t:.1f}s)",flush=True)
        out.append({"k":k,"variant":"2pq","checkpoints":r["checkpoints"],"A_hits":r["A_hits"]})
    for k in [int(x) for x in args.ks_odd.split(",") if x.strip()]:
        t=time.time(); r=run_variant(k,2,"pq",args.qmax); cp=r["checkpoints"][-1]
        print(f"ODD k={k} H_A={cp['H_A']} Eord={cp['E_ord_eligible']:.3f} Ephi={cp['E_phi_admissible']:.3f} "
              f"rOrd={cp['ratio_H_A_over_E_ord_eligible']} rPhi={cp['ratio_H_A_over_E_phi_admissible']} adm={cp['admissible_p']} hits={[(h['p'],h['q']) for h in r['A_hits'][:10]]} ({time.time()-t:.1f}s)",flush=True)
        out.append({"k":k,"variant":"pq","checkpoints":r["checkpoints"],"A_hits":r["A_hits"][:50],"n_hits_total":len(r["A_hits"])})
    args.out.write_text(json.dumps({"qmax":args.qmax,"results":out},indent=1)+"\n")
    print("wrote",args.out)

if __name__=="__main__": main()
