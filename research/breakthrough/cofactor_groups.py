import json, collections
from pathlib import Path
root=Path(__file__).resolve().parents[2]
d=json.load(open(root/"research/phase47/computational/phase47_search.json"))
groups=collections.defaultdict(list)
for e in d["per_k"]:
    k=e["k"]
    for h in e["hits"]:
        n=h["n"]; fac=h["factorization"]
        if n<=2: continue
        p,eexp=fac[-1]
        c=n//(p**eexp)
        groups[(k,c)].append((n,p,eexp,h["factorization_str"], pow(2,c,c)==k%c if c>1 else None))
multi={kk:v for kk,v in groups.items() if len(v)>=2}
print(f"{len(multi)} (k,c) groups with >=2 hits (c=n/largest prime power)")
for kk,v in sorted(multi.items(), key=lambda kv:-len(kv[1]))[:25]:
    print(kk, "c_in_A=",v[0][4], [(x[0],x[1]) for x in v])
# also group by c = n/smallest prime? and by n with largest prime removed once (not power)
groups2=collections.defaultdict(list)
for e in d["per_k"]:
    k=e["k"]
    for h in e["hits"]:
        n=h["n"]; fac=h["factorization"]
        if n<=2: continue
        p=fac[-1][0]
        c=n//p
        groups2[(k,c)].append((n,p))
multi2={kk:v for kk,v in groups2.items() if len(v)>=3}
print(f"\n{len(multi2)} groups >=3 by n/largest prime (single)")
for kk,v in sorted(multi2.items(), key=lambda kv:-len(kv[1]))[:15]: print(kk,v)
