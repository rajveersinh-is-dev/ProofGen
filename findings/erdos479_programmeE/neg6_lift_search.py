import math

def order_mod(a,m):
    a%=m; v=1
    for i in range(1,10000):
        v=v*a%m
        if v==1: return i
    return None

print("ord_5(-6)=",order_mod(-6,5)," ord_103(-6)=",order_mod(-6,103)," lcm=",math.lcm(order_mod(-6,5),order_mod(-6,103)))
for n in [2,10,1030]:
    print(n, "powmod=",pow(2,n,n), "target",(-6)%n, "inA", pow(2,n,n)==(-6)%n)
V=2**1030+6
def primes_upto(N):
    bs=bytearray(b'\x01')*(N+1); bs[0:2]=b'\x00\x00'
    for i in range(2,int(N**0.5)+1):
        if bs[i]: bs[i*i:N+1:i]=b'\x00'*(((N-i*i)//i)+1)
    return [i for i in range(N+1) if bs[i]]
pr=primes_upto(10**6)
x=V; fac={}
for p in pr:
    while x%p==0:
        fac[p]=fac.get(p,0)+1; x//=p
print("prime factors <=1e6 of 2^1030+6:",fac)
print("remainder digits:",len(str(x)), "remainder mod102:", x%102)
for a in [2,3,5,7,11,13,17,19,23,29]:
    if pow(a,x-1,x)!=1:
        print("Fermat witness a=",a,"-> remainder composite (proven)"); break
p=1879; n=1030; np_=n*p
print("1879 mod102=",p%102)
print("(-6)^1879 mod515 =",pow(-6,p,515)," target",(-6)%515," mod5:",pow(-6,p,5),(-6)%5," mod103:",pow(-6,p,103),(-6)%103)
print("2^(1030*1879) mod515 =",pow(2,np_,515)," target",(-6)%515)
print("mod103:",pow(2,np_,103),(-6)%103," mod5:",pow(2,np_,5),(-6)%5)
print("103 mod102=",103%102," V mod103=",V%103)

# targeted search primes =1 mod102 up to 2e8 (repeat compact, sieve)
LIMIT=200_000_000
bs=bytearray(b'\x01')*(LIMIT+1); bs[0:2]=b'\x00\x00'
for i in range(2,int(LIMIT**0.5)+1):
    if bs[i]: bs[i*i:LIMIT+1:i]=b'\x00'*(((LIMIT-i*i)//i)+1)
found=[p for p in range(103,LIMIT+1,102) if bs[p] and pow(2,1030,p)==p-6]
print("primes p<=2e8, p=1 mod102, p|2^1030+6:",found)
del bs
