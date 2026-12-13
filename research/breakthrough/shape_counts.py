import json, collections
from pathlib import Path
d=json.load(open(Path(__file__).parent.parent/"phase47/computational/phase47_search.json"))
for thresh in [2,200000,3000000]:
    c=collections.Counter(); total=0
    for e in d["per_k"]:
        for h in e["hits"]:
            if h["n"]<=thresh: continue
            total+=1
            fac=h["factorization"]; omega=len(fac); Om=sum(x[1] for x in fac)
            if omega==1 and fac[0][1]==1: key="prime"
            elif omega==1: key="prime_power"
            elif Om==2: key="pq_or_2p"
            elif omega==3 and fac[0]==[2,1] and fac[1][1]==1 and fac[2][1]==1: key="2pq"
            elif omega==3 and fac[0][0]!=2: key="pqr_odd"
            elif omega==3: key="2^a*p*q_other"
            else: key="omega>=4_or_pow"
            c[key]+=1
            c2="even_n" if h["n"]%2==0 else "odd_n"
            c[c2]+=1
            if h["n"]%2==0 and key!="2pq": c["even_non2pq"]+=1
    print(f"n>{thresh} total={total} {dict(c.most_common())}")
# repeated small factor analysis for hits >200k: smallest prime factor distribution
c=collections.Counter()
for e in d["per_k"]:
    for h in e["hits"]:
        if h["n"]>200000:
            c[h["factorization"][0][0]]+=1
print("smallest prime factor for n>200k:", c.most_common(15))
# per-k largest prime factor vs cofactor: n = c*q with q largest prime, c size distribution
import statistics
cs=[]
for e in d["per_k"]:
    for h in e["hits"]:
        if h["n"]>200000:
            fac=h["factorization"]
            q=fac[-1][0]; cofactor=h["n"]//(q**fac[-1][1]) if fac[-1][1]>0 else h["n"]
            cs.append(cofactor)
cs.sort()
print("cofactor (n/largest prime power) for n>200k: median",cs[len(cs)//2],"p90",cs[int(len(cs)*0.9)],"max",cs[-1],"frac<=20000",sum(1 for x in cs if x<=20000)/len(cs))
# ks with zero hits >2 in phase47
print("ks with no hit >2:",[e["k"] for e in d["per_k"] if all(h["n"]<=2 for h in e["hits"])])
print("ks with exactly 1 hit >2:",[(e["k"],[h["n"] for h in e["hits"] if h["n"]>2]) for e in d["per_k"] if sum(1 for h in e["hits"] if h["n"]>2)==1])
