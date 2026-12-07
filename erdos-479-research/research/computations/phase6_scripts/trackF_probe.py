"""Track F probe: A(k) for small k in K_remaining, T_k(n)=2^n-k one/two-step test.
Bounded and deterministic. No claim beyond stated bounds."""
import json, math

def inA(k,n):
    if n<=0: return False
    if n==1: return True
    return (pow(2,n,n)-k) % n == 0

def factorize(m):
    f={}
    d=2
    while d*d<=m:
        while m%d==0:
            f[d]=f.get(d,0)+1; m//=d
        d += 1 if d==2 else 2
    if m>1: f[m]=f.get(m,0)+1
    return f

def order_mod_prime(a,p):
    if math.gcd(a,p)!=1: return None
    v=1%p
    for i in range(1,p+1):
        v=v*a%p
        if v==1: return i
    return None

def prime(n):
    if n<2: return False
    if n%2==0: return n==2
    r=int(n**0.5)
    d=3
    while d<=r:
        if n%d==0: return False
        d+=2
    return True

out={"bound_A":5000,"Tk_tests":[],"pair_solutions_le_20000":[]}
for k in range(-20,21):
    if k in (0,1,-1) or (abs(k)>=2 and abs(k)&(abs(k)-1)==0):
        continue
    sols=[n for n in range(1,5001) if inA(k,n)]
    out.setdefault("A_small",{})[str(k)]=sols
    for n in sols:
        if n<2 or n>30: continue
        m=(1<<n)-k
        if m<=0: continue
        fac=factorize(m) if m<10**12 else {}
        conds={str(p):[order_mod_prime(2,p), (m-n)%order_mod_prime(2,p)==0 if p!=2 else None] for p in fac if p!=2}
        rec={"k":k,"n":n,"m_bits":m.bit_length(),"m":m if m<10**18 else str(m)[:40]+"...","m_in_A":inA(k,m),"fac":fac,"ord_divides_m_minus_n":conds}
        out["Tk_tests"].append(rec)
        if rec["m_in_A"]:
            # second step only when m <= 5000 (m2 has <=5000 bits; pow modular feasible)
            if m<=5000:
                m2=(1<<m)-k
                rec["second_in_A"]=inA(k,m2)
                rec["second_bits"]=m2.bit_length()
    # pair / prime-power factor shapes up to 20000
    for n in [x for x in range(1,20001) if inA(k,x) and x>1]:
        out["pair_solutions_le_20000"].append({"k":k,"n":n,"fac":factorize(n)})

print(json.dumps(out,indent=1)[:12000])
with open("erdos-479-research/research/computations/phase6_scripts/trackF_probe.json","w") as fh:
    json.dump(out,fh,indent=1)
print("\nTk tests summary:")
for r in out["Tk_tests"]:
    print(r)
print("\nPair-factor shapes:")
for r in out["pair_solutions_le_20000"]:
    print(r)
