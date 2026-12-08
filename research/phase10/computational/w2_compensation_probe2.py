#!/usr/bin/env python3
import sys, math, itertools, random
import os
# reuse functions by exec of first file up to mem_A definition
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'w2_compensation_probe.py')).read()
cut=src.index('KS=[')
exec(src[:cut])

def info_for(k, pmax):
    info={}
    for p in primes_upto(pmax):
        if p<=2: continue
        if k%p==0: continue
        da=discrete_log4(k,p)
        if da: info[p]=da
    return info

print("=== A. r=3 triples c=1, primes<=2000, wide even k ===")
for k in range(-30,32,2):
    if k==0: continue
    # v2>=1 all
    info=info_for(k,2000)
    plist=sorted(info)
    trips=[]
    for p,q,r in itertools.combinations(plist,3):
        if (q*r)%info[p][0]!=info[p][1]%info[p][0]: continue
        if (p*r)%info[q][0]!=info[q][1]%info[q][0]: continue
        if (p*q)%info[r][0]!=info[r][1]%info[r][0]: continue
        n=2*p*q*r; assert mem_A(k,n)
        trips.append((p,q,r))
    if trips:
        print(f"k={k}: eligible={len(plist)} triples={len(trips)} first={trips[:5]}")

print("\n=== B. r=4 quadruples c=1, primes<=500, wide even k (first examples) ===")
for k in range(-30,32,2):
    if k==0: continue
    info=info_for(k,500)
    plist=sorted(info)
    quads=[]
    for quad in itertools.combinations(plist,4):
        ok=True
        for i,p in enumerate(quad):
            prod=1
            for j,q in enumerate(quad):
                if j!=i: prod*=q
            if prod%info[p][0]!=info[p][1]%info[p][0]: ok=False; break
        if ok:
            n=2*math.prod(quad); assert mem_A(k,n)
            quads.append(quad)
            if len(quads)>=3: break
    if quads:
        print(f"k={k}: eligible={len(plist)} quads(first3)={quads}")

print("\n=== C. c=2 triples for k with v2>=2 (12,-8,20,24,-12,-20...) primes<=500 ===")
for k in [12,-8,20,24,-12,-20,-24,28,-28]:
    if (abs(k)& -abs(k)).bit_length()-1 <2: pass
    info=info_for(k,500); plist=sorted(info); trips=[]
    for p,q,r in itertools.combinations(plist,3):
        if (2*q*r)%info[p][0]!=info[p][1]%info[p][0]: continue
        if (2*p*r)%info[q][0]!=info[q][1]%info[q][0]: continue
        if (2*p*q)%info[r][0]!=info[r][1]%info[r][0]: continue
        n=4*p*q*r; assert mem_A(k,n); trips.append((p,q,r))
    print(f"k={k}: c=2 triples<=500: {len(trips)} {trips[:5]}")

print("\n=== D. Subset detail: k=10,p=13 relaxed example; k=-8,p=43 composite-only check ===")
random.seed(999)
for k,p in [(10,13),(-8,43),(-8,11),(6,19)]:
    da=discrete_log4(k,p); d,a=da
    N=4**p-k; fac=sorted(factor(abs(N)))
    odd_distinct=sorted(set(q for q in fac if q%2==1 and q!=p))
    print(f"\nk={k} p={p} d={d} a={a} adm={math.gcd(a,d)==1} 4^p-k factorisation={fac}")
    print(f"  odd distinct={odd_distinct} residues mod d={[q%d for q in odd_distinct]} ord_q(4)={[ord_mod(4,q) if q<=10**12 else 'big' for q in odd_distinct]}")
    # subset scan (s may be up to ~8)
    s=len(odd_distinct)
    for mask in range(1,1<<s):
        mem=[odd_distinct[i] for i in range(s) if mask>>i &1]; M=math.prod(mem)
        if M%d!=a%d: continue
        sharp=all((p*(M-1))%ord_mod(4,q)==0 for q in mem)
        print(f"  subset M={M} members={mem} M%d={M%d} sharp={sharp} 2pM in A? {mem_A(k,2*p*M)}")

print("\n=== E. omega vs phi(d_p) table (admissible p<=47) ===")
for k in [6,10,12,-6,-8]:
    print(f"-- k={k}")
    for p in primes_upto(47):
        if p<=2 or k%p==0: continue
        da=discrete_log4(k,p)
        if not da: continue
        d,a=da
        if math.gcd(a,d)!=1: continue
        fac=factor(abs(4**p-k)); odd_distinct=sorted(set(q for q in fac if q%2==1))
        # phi(d)
        phi=d; nn=d; tmp=nn; primeset=set()
        x=2
        while x*x<=tmp:
            if tmp%x==0:
                primeset.add(x)
                while tmp%x==0: tmp//=x
            x+=1 if x==2 else 2
        if tmp>1: primeset.add(tmp)
        for q in primeset: phi=phi//q*(q-1)
        print(f" p={p} d={d} phi(d)={phi} omega_odd={len(odd_distinct)} 2^omega={2**len(odd_distinct)} primes={odd_distinct}")
