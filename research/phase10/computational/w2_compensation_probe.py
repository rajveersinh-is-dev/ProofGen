#!/usr/bin/env python3
"""Product-compensation probe for Erdos 479, Cycle 2 Programmes A/C.
No lake build. Pure modular arithmetic + Pollard-rho factorisation.
"""
import sys, math, random, itertools, json, time
sys.setrecursionlimit(10000)

def primes_upto(n):
    sieve=[True]*(n+1); sieve[0:2]=[False,False]
    for i in range(2,int(n**0.5)+1):
        if sieve[i]:
            step=i; start=i*i
            sieve[start:n+1:step]=[False]*(((n-start)//step)+1)
    return [i for i,ok in enumerate(sieve) if ok]

def _order_from_factorisation(a, mod, phi_fac):
    ordv=1
    for q in phi_fac: ordv*=q
    for q,e in phi_fac.items():
        for _ in range(e):
            if pow(a,ordv//q,mod)==1: ordv//=q
            else: break
    return ordv

def ord_mod(a, mod):
    """ord of a modulo prime `mod` (all uses here are prime moduli)."""
    if mod==1: return 1
    a%=mod
    if math.gcd(a,mod)!=1: return None
    if mod<=5000:
        cur=1
        for t in range(1,mod+1):
            cur=cur*a%mod
            if cur==1: return t
        return None
    # factor mod-1 by Pollard rho (defined below; resolved at call time)
    fac_list=factor(mod-1)
    fac={}
    for q in fac_list: fac[q]=fac.get(q,0)+1
    return _order_from_factorisation(a,mod,fac)

def discrete_log4(k,p):
    """return (d,a) with 4^a=k mod p, a in [0,d), or None"""
    if p==2: return None
    km=k%p
    if km==0: return None
    d=ord_mod(4,p)
    # find a by iteration (d <= p-1 <= few thousand in searches; for large prime divisors use smaller method below)
    cur=1
    for a in range(d):
        if cur==km: return (d,a)
        cur=cur*4%p
    return None

def is_prime(n):
    if n<2: return False
    small=[2,3,5,7,11,13,17,19,23,29,31,37]
    for p in small:
        if n%p==0: return n==p
    d=n-1; s=0
    while d%2==0: s+=1; d//=2
    # deterministic for <3.3e24 bases; for larger use first primes (probabilistic but n=4^p-k here modest)
    for a in [2,3,5,7,11,13,17,19,23,29,31,37]:
        if a%n==0: continue
        x=pow(a,d,n)
        if x==1 or x==n-1: continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True

def pollard(n):
    if n%2==0: return 2
    if n%3==0: return 3
    while True:
        x=random.randrange(2,n-1); y=x; c=random.randrange(1,n-1); d=1
        while d==1:
            x=(x*x+c)%n; y=(y*y+c)%n; y=(y*y+c)%n; d=math.gcd(abs(x-y),n)
        if d!=n: return d

def factor(n, res=None):
    if res is None: res=[]
    if n==1: return res
    if is_prime(n): res.append(n); return res
    d=pollard(n); factor(d,res); factor(n//d,res); return res

def mem_A(k,n):
    return pow(2,n,n)==k%n

KS=[6,10,12,-6,-8]

print("=== 1. r=3 product-compensation triples, c=1, primes<=300 ===")
PMAX3=300
primes=primes_upto(PMAX3)
odd=[p for p in primes if p>2]
for k in KS:
    info={}
    for p in odd:
        if p!=0 and k%p==0: continue
        da=discrete_log4(k,p)
        if da: info[p]=da
    triples=[]; triples_nopair=[]; triples_nocycle=[]
    # directed edge q->p iff q = a_p mod d_p
    def edge(q,p):
        d,a=info[p]; return q%d==a%d
    plist=sorted(info)
    for p,q,r in itertools.combinations(plist,3):
        if q* r % info[p][0] != info[p][1]%info[p][0]: continue
        if p* r % info[q][0] != info[q][1]%info[q][0]: continue
        if p* q % info[r][0] != info[r][1]%info[r][0]: continue
        n=2*p*q*r
        assert mem_A(k,n), (k,n)
        triples.append((p,q,r))
        # does any 2-subset form a pair in A(k)? pair (x,y) works iff y=a_x mod d_x and x=a_y mod d_y
        def pairworks(x,y):
            return (y%info[x][0]==info[x][1]%info[x][0]) and (x%info[y][0]==info[y][1]%info[y][0])
        if not (pairworks(p,q) or pairworks(p,r) or pairworks(q,r)):
            triples_nopair.append((p,q,r))
        # Hamiltonian directed cycle in edge graph (either orientation exists?)
        cyc=False
        for perm in [(p,q,r),(p,r,q)]:
            # cycle perm0->perm1->perm2->perm0 where edge u->v means u = a_v mod d_v
            if edge(perm[2],perm[0]) and edge(perm[0],perm[1]) and edge(perm[1],perm[2]):
                cyc=True
        if not cyc:
            triples_nocycle.append((p,q,r))
    print(f"k={k}: <4>-primes<={PMAX3}: {len(plist)} triples={len(triples)} no-subpair={len(triples_nopair)} no-cycle={len(triples_nocycle)}")
    print("  first triples:", triples[:8])
    print("  first no-subpair:", triples_nopair[:8])
    print("  first no-cycle:", triples_nocycle[:8])

print("\n=== 2. Fixed cofactor 3 (n=6pq) and 5 (n=10pq), variable p<q<=2000, c=1 ===")
PR=primes_upto(2000); odd=[p for p in PR if p>2]
for k in KS:
    info={}
    for p in odd:
        if k%p==0: continue
        da=discrete_log4(k,p)
        if da: info[p]=da
    for C,cp in [(3,3),(5,5)]:
        if cp not in info:
            print(f"k={k} C={C}: prime {cp} unusable (divides k or k not in <4> mod {cp}); info={info.get(cp)}")
            continue
        dc,ac=info[cp]
        hits=[]
        plist=[p for p in sorted(info) if p!=cp]
        for p,q in itertools.combinations(plist,2):
            # at cp: pq = a_cp (mod d_cp); at p: C*q = a_p; at q: C*p = a_q
            if (p*q)%dc != ac%dc: continue
            if (C*q)%info[p][0] != info[p][1]%info[p][0]: continue
            if (C*p)%info[q][0] != info[q][1]%info[q][0]: continue
            n=2*C*p*q; assert mem_A(k,n)
            hits.append((p,q,n))
            if len(hits)>=5: break
        print(f"k={k} C={C} (d={dc},a={ac}): hits(p<2000) first5={hits}")

print("\n=== 3. Fixed-cofactor gcd obstruction census ===")
PR=primes_upto(2000); odd=[p for p in PR if p>2]
for k in KS:
    adm=[]; bad3=[]; bad5=[]; badC_example=[]
    for p in odd:
        if k%p==0: continue
        da=discrete_log4(k,p)
        if not da: continue
        d,a=da
        if math.gcd(a,d)==1:
            adm.append(p)
            if math.gcd(3,d)>1: bad3.append((p,d,a))
            if math.gcd(5,d)>1: bad5.append((p,d,a))
    print(f"k={k}: admissible<2000={len(adm)} gcd(3,d)>1: {len(bad3)} e.g.{bad3[:4]} ; gcd(5,d)>1: {len(bad5)} e.g.{bad5[:4]}")

print("\n=== 4. One-variable-prime finite pool: p | 4^E0-k for E0=2^{c-1}*C ===")
for k in KS:
    for c in [1]:
        for C in [1,3,5,15]:
            E0=(2**(c-1))*C
            val=abs(4**E0-k)
            if val==0: print(f"k={k} C={C} E0={E0}: 4^E0-k=0 DEGENERATE"); continue
            fac=factor(val); facs=sorted(set(fac))
            print(f"k={k} c={c} C={C} E0={E0}: 4^E0-k={4**E0-k} prime divisors={facs}")

print("\n=== 5. Subset products over prime divisors of 4^p-k (p admissible, p<=47) ===")
random.seed(12345)
for k in KS:
    prime_hits=0; comp_only=[]; relaxed_comp=0; total_p=0; examples_relaxed=[]
    for p in [x for x in primes_upto(47) if x>2]:
        if k%p==0: continue
        da=discrete_log4(k,p)
        if not da: continue
        d,a=da
        if math.gcd(a,d)!=1: continue
        total_p+=1
        N=4**p-k
        fac=factor(abs(N))
        # odd prime divisors distinct, excluding p itself if present
        odd_distinct=sorted(set([q for q in fac if q%2==1 and q!=p]))
        # orders
        ords={q:ord_mod(4,q) for q in odd_distinct}
        has_prime_hit=False
        # enumerate subsets up to size all (2^s; s usually small)
        s=len(odd_distinct)
        if s>16:
            subsets=[]
            # limit to subsets size<=? skip for this probe count
            print(f"  k={k} p={p} s={s} too many, skipped enumeration"); continue
        for mask in range(1,1<<s):
            M=1; members=[]
            for i,q in enumerate(odd_distinct):
                if mask>>i &1: M*=q; members.append(q)
            if M%d != a%d: continue
            # sharp?
            sharp=all( (p*(M-1))%ords[q]==0 for q in members)
            if len(members)==1:
                if sharp: has_prime_hit=True
            else:
                if sharp:
                    n=2*p*M; assert mem_A(k,n),(k,p,M)
                    comp_only.append((p,M,members))
                else:
                    relaxed_comp+=1
                    if len(examples_relaxed)<3: examples_relaxed.append((p,M))
        if has_prime_hit: prime_hits+=1
    print(f"k={k}: admissible p<=47 tested={total_p} prime-hit p={prime_hits} composite-only-sharp={comp_only[:6]} relaxed-nonsharp-composite-subsets={relaxed_comp} ex={examples_relaxed}")
