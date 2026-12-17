import math, random

def primes_upto(N):
    bs=bytearray(b'\x01')*(N+1); bs[0:2]=b'\x00\x00'
    for i in range(2,int(N**0.5)+1):
        if bs[i]: bs[i*i:N+1:i]=b'\x00'*(((N-i*i)//i)+1)
    return [i for i in range(N+1) if bs[i]]

pr_small=primes_upto(200000)

def is_prob_prime(n):
    if n<2: return False
    for p in [2,3,5,7,11,13,17,19,23,29,31,37]:
        if n%p==0: return n==p
    d=n-1; s=0
    while d%2==0: d//=2; s+=1
    for a in [2,3,5,7,11,13,17,19,23,29,31,37]:
        x=pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True

def pollard(n):
    if n%2==0: return 2
    if n%3==0: return 3
    while True:
        x=random.randrange(2,n); y=x; c=random.randrange(1,n); d=1
        while d==1:
            x=(x*x+c)%n; y=(y*y+c)%n; y=(y*y+c)%n; d=math.gcd(abs(x-y),n)
        if d!=n: return d

def factor(n, out):
    if n==1: return
    for p in pr_small:
        if p*p>n: break
        while n%p==0:
            out.append(p); n//=p
        if n==1: return
    if n==1: return
    if is_prob_prime(n):
        out.append(n); return
    d=pollard(n)
    factor(d,out); factor(n//d,out)

def prime_divisors(n):
    out=[]; factor(abs(n),out); return sorted(set(out))

random.seed(1)
t=3; k=4*t**4
print("k=",k)
results=[]
success=[]
for q in primes_upto(101):
    if q==2: continue
    U=2**((q-1)//2)
    facs={'U-t':U-t,'U+t':U+t,'U2+t2':U*U+t*t}
    tested=set()
    for name,val in facs.items():
        for p in prime_divisors(val):
            if p in tested: continue
            tested.add(p)
            # p | 4^q-k by construction if p|val; verify for small check using pow for q up to 101 fine
            assert pow(4,q,p)==k%p, (q,p,name)
            recip = (pow(4,p,q)==k%q)
            # discrete log a mod ord_q(4): find a
            # order of 4 mod q
            ordq=None; v=1
            for i in range(1,q):
                v=v*4%q
                if v==1: ordq=i; break
            a=None; v=1
            for i in range(ordq):
                if v==k%q: a=i; break
                v=v*4%q
            results.append((q,p,name,recip,a,ordq,p%ordq if ordq else None))
            if recip:
                success.append((q,p,name,a,ordq))
print(f"tested (q,p) distinct pairs: {len(results)}")
print("successes q|4^p-324:", success)
print("first rows q,p,family,recip,a,ord,p mod ord:")
for r in results[:40]: print(r)
# q=11 detail
print("detail q=11: U=32, U-t=29 prime, ord_11(4)=5, 324 mod11=",324%11," 4^29 mod11=",pow(4,29,11)," need a=2 (4^2=16=5), p mod5=",29%5)
