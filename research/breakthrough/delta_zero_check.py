import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent/"phase75"/"computational"))
import delta_check as dc
for t in range(1,11):
    k=-4*t**4
    R,discs=dc.relevant_primes(k)
    vals={}
    for y in [2,3,5,7,10,20,30,60]:
        v,ry,po=dc.delta_factorized(k,y,R)
        vals[y]=str(v)
    brute,_ ,_=dc.delta_brute(k,10,exact=True)
    G=dc.Gk_of(k)
    print(f"t={t} k={k} R={R} discs={sorted(discs)} Gk={G} brute10={brute} fac={vals}")
print()
for k in [-4,-9,-16,-25,-36,-2,4,16,-324]:
    R,discs=dc.relevant_primes(k)
    v,ry,po=dc.delta_factorized(k,30,R)
    print(k, "R",R,"delta30",v, float(v))
