#!/usr/bin/env python3
import sys, math, itertools
import os
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'w2_compensation_probe.py')).read()
exec(src[:src.index('KS=[')])

def detail(k,primes_list,c=1):
    n=(2**c)*math.prod(primes_list)
    print(f"\nk={k} c={c} primes={primes_list} n={n} mem={mem_A(k,n)} powcheck={pow(2,n,n)==k%n}")
    info={}
    for p in primes_list:
        da=discrete_log4(k,p); info[p]=da
        d,a=da
        prod_other=1
        for q in primes_list:
            if q!=p: prod_other*=q
        E=(2**(c-1))*prod_other
        print(f" p={p}: d={d} a={a} gcd(a,d)={math.gcd(a,d)} E={E} E mod d={E%d} adm={math.gcd(a,d)==1}")
    def edge(q,p):
        d,a=info[p]; return q%d==a%d
    print(" edges q->p (q=a_p mod d_p):", [(q,p) for q in primes_list for p in primes_list if q!=p and edge(q,p)])
    def pairworks(x,y): return edge(y,x) and edge(x,y)
    print(" subpairs working:", [(x,y) for x,y in itertools.combinations(primes_list,2) if pairworks(x,y)])
    # Hamiltonian cycle?
    cyc=[]
    for perm in itertools.permutations(primes_list):
        if all(edge(perm[i-1],perm[i]) for i in range(len(perm))):
            cyc.append(perm)
    print(" directed Hamiltonian cycles (perm order following edges):", cyc)
    # verify n in A via pow

for k,pl in [(14,[5,61,101]),(22,[3,29,79]),(-30,[11,17,47]),(-26,[3,5,37]),(30,[17,359,1193]),(-8,[3,11,43]),(-8,[3,281,683]),(2,[23,31,151])]:
    detail(k,pl,1)

print("\n=== k=12 c=2 check (-8 example) detail ===")
detail(-8,[3,19,331],2)

print("\n=== Fixed-prime admissibility table for candidate k0 ===")
for k in [6,10,12,-6,-8,14,22,-30]:
    row=[]
    for s in [3,5,7,11,13]:
        if k%s==0: row.append(f"{s}:s|k")
        else:
            da=discrete_log4(k,s)
            row.append(f"{s}:{'none' if da is None else f'd={da[0]},a={da[1]}'}")
    print(f"k={k} v2={abs(k).bit_length()-1 if False else ''} " + " ".join(row))
    # v2 compute
    v=0; kk=abs(k)
    while kk%2==0: kk//=2; v+=1
    print(f"   v2={v}")

print("\n=== Concrete parity/divisibility checks ===")
# k=6, prime5: any squarefree even n with 5|n, c=1: a5=0,d5=2, E odd => fail. brute small n with 5|n up to say 5000 check none in A(6) with 5|n and v2(n)=1 squarefree? just sample
for k,s in [(6,5),(6,3),(12,5),(12,3)]:
    cnt=[n for n in range(2,5000,2) if n%s==0 and pow(2,n,n)==k%n]
    print(f"k={k} s={s}: members <5000 divisible by {s}: {cnt[:10]} count={len(cnt)}")

print("\n=== k=10 fixed C=3 triples search extension primes<=5000 (pairs) ===")
def info_for(k,pmax):
    info={}
    for p in primes_upto(pmax):
        if p<=2 or k%p==0: continue
        da=discrete_log4(k,p)
        if da: info[p]=da
    return info
for k,C,cp in [(10,3,3),(-6,5,5),(22,3,3),(14,5,5)]:
    info=info_for(k,5000); plist=[p for p in sorted(info) if p!=cp]; hits=[]
    dc,ac=info[cp]
    for p,q in itertools.combinations(plist,2):
        if (p*q)%dc!=ac%dc: continue
        if (C*q)%info[p][0]!=info[p][1]%info[p][0]: continue
        if (C*p)%info[q][0]!=info[q][1]%info[q][0]: continue
        hits.append((p,q,2*C*p*q))
    print(f"k={k} C={C}: hits<=5000 count={len(hits)} first={hits[:5]}")
