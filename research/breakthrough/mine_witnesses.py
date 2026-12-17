#!/usr/bin/env python3
"""Mine phase47 direct census + phase187 pair census shapes. Evidence only."""
import json, collections, math, pathlib
root=pathlib.Path(__file__).resolve().parents[2]

def factorize_small(n, primes):
    out=[]; rem=n
    for p in primes:
        if p*p>rem: break
        if rem%p==0:
            e=0
            while rem%p==0: rem//=p; e+=1
            out.append([p,e])
    if rem>1: out.append([rem,1])
    return out

def sieve(n):
    s=bytearray(b"\x01")*(n+1); s[0:2]=b"\x00\x00"
    for i in range(2, math.isqrt(n)+1):
        if s[i]: s[i*i:n+1:i]=b"\x00"*(((n-i*i)//i)+1)
    return [i for i in range(2,n+1) if s[i]]

print("=== PHASE47 direct scan n<=~20M, 87 k ===")
d=json.load(open(root/"research/phase47/computational/phase47_search.json"))
print(d["summary"])
cnt=collections.Counter(); ex={}
per_k_big=[]
total=0
for e in d["per_k"]:
    k=e["k"]; big=[]
    for h in e["hits"]:
        n=h["n"]
        if n<=2: continue
        total+=1
        fac=h["factorization"]; omega=len(fac); Om=sum(x[1] for x in fac)
        even=h["is_even"]
        # classify
        if omega==1 and fac[0][1]==1: key="prime"
        elif omega==1: key="prime_power"
        elif Om==2 and even and fac[0]==[2,1]: key="2*p (Omega2 even)"  # 2 * prime
        elif Om==2 and even: key="semiprime_even_no2? impossible"
        elif Om==2: key="semiprime_odd_pq"
        elif omega==3 and even and fac[0]==[2,1] and fac[1][1]==1 and fac[2][1]==1: key="2pq (3 distinct,2^1)"
        elif omega==3 and not even: key="pqr_odd_3distinct"
        elif omega==3: key="3distinct_other"
        else: key=f"other omega={omega} Omega={Om} even={even}"
        cnt[key]+=1
        ex.setdefault(key,[]).append((k,n,h["factorization_str"]))
        if n>200000: big.append((n,h["factorization_str"],key))
    if big: per_k_big.append((k,e["nmax_reached"],len(big),big[:6]))
print("nontrivial n>2 hits",total)
for kk,v in cnt.most_common():
    print(f"{v:4d} {kk}  ex={ex[kk][:4]}")
print("\nper-k hits >200k:")
for k,nmax,nb,big in per_k_big:
    print(k, "NMAX",nmax,"count>200k",nb, big)

print("\n=== PHASE47 shape by k parity ===")
for parity in ["evenk","oddk"]:
    c=collections.Counter()
    for e in d["per_k"]:
        if (e["k"]%2==0) != (parity=="evenk"): continue
        for h in e["hits"]:
            if h["n"]<=2: continue
            fac=h["factorization"]; omega=len(fac); Om=sum(x[1] for x in fac)
            if h["n"]%2==0: c["even_n"]+=1
            else: c["odd_n"]+=1
            c[f"Omega={Om}"]+=1
            if omega>=3: c["omega>=3"]+=1
    print(parity, dict(c))

print("\n=== PHASE187 pair census (QMAX=100k) ===")
d187=json.load(open(root/"research/phase187/computational/census_pairs.json"))
for v in d187["variants"]:
    cp=v["checkpoints"][-1]
    print(v["k"], v["variant"], "H_A",cp["H_A"],"H_pair",cp["H_pair"],"Eord",round(cp["E_ord_eligible"],3),"Ephi",round(cp["E_phi_admissible"],3),
          "ratioOrd",cp["ratio_H_A_over_E_ord_eligible"],"ratioPhi",cp["ratio_H_A_over_E_phi_admissible"], "adm_p",cp["admissible_p"])
    hits=v.get("A_hits",[])
    if hits and len(hits)<=8:
        for h in hits: print("  ",h)
    elif hits:
        print("   first5",hits[:5],"... last",hits[-1])

print("\n=== odd-k first hits phase47 (smallest n>2 per odd k) ===")
for e in d["per_k"]:
    if e["k"]%2==1:
        hs=[h for h in e["hits"] if h["n"]>2]
        print(e["k"], "count",len(hs), [(h["n"],h["factorization_str"]) for h in hs[:5]])

print("\n=== k with MANY hits phase47 ===")
for e in sorted(d["per_k"], key=lambda x:-x["total_hits"])[:15]:
    hs=[h for h in e["hits"] if h["n"]>2]
    print(e["k"], len(hs), [(h["n"],h["factorization_str"]) for h in hs[:6]])
