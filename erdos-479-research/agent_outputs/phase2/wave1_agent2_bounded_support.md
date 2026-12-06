# wave1_agent2_bounded_support.md
Model: `opencode/subq-savant-1.4-free`

[0m
> build · subq-savant-1.4-free
[0m$ [0mpython -c "
from sympy import factorint
for k in [-2,-4,-8,-16,-32,-64,-3,-5,-6,-7]:
    vals=[]
    for n in range(1,20000):
        if pow(2,n,k if abs(k)>1 else 1)==0: pass
        # n | 2^n - k
        if (pow(2,n,abs(n)) - k) % n ==0:
            # omega_o
            fo=factorint(n)
            wo=sum(1 for p in fo if p!=2)
            if wo<=1:
                vals.append((n,fo))
    print(k, vals[:30], 'count', len(vals))
"
Traceback (most recent call last):
  File "<string>", line 2, in <module>
    from sympy import factorint
ModuleNotFoundError: No module named 'sympy'
> build · subq-savant-1.4-free
[0m$ [0mpython -c "
def fac(n):
    f={}; d=2
    while d*d<=n:
        while n%d==0: f[d]=f.get(d,0)+1; n//=d
        d+=1 if d==2 else 2
    if n>1: f[n]=f.get(n,0)+1
    return f
for k in [-2,-4,-8,-16,-32,-64,-3,-5,-6,-7]:
    vals=[]
    for n in range(1,30000):
        if (pow(2,n,n) - k) % n ==0:
            fo=fac(n); wo=sum(1 for p in fo if p!=2)
            if wo<=1: vals.append((n,fo))
    print(k, vals[:25], 'count', len(vals))
"
-2 [(1, {}), (2, {2: 1}), (6, {2: 1, 3: 1})] count 3
-4 [(1, {}), (2, {2: 1}), (3, {3: 1}), (4, {2: 2}), (20, {2: 2, 5: 1})] count 5
-8 [(1, {}), (2, {2: 1}), (4, {2: 2}), (5, {5: 1}), (6, {2: 1, 3: 1}), (8, {2: 3}), (12, {2: 2, 3: 1}), (18, {2: 1, 3: 2}), (24, {2: 3, 3: 1}), (36, {2: 2, 3: 2}), (72, {2: 3, 3: 2}), (88, {2: 3, 11: 1})] count 12
-16 [(1, {}), (2, {2: 1}), (3, {3: 1}), (4, {2: 2}), (8, {2: 3}), (10, {2: 1, 5: 1}), (16, {2: 4}), (136, {2: 3, 17: 1}), (272, {2: 4, 17: 1}), (3856, {2: 4, 241: 1})] count 10
-32 [(1, {}), (2, {2: 1}), (4, {2: 2}), (6, {2: 1, 3: 1}), (8, {2: 3}), (12, {2: 2, 3: 1}), (16, {2: 4}), (17, {17: 1}), (24, {2: 3, 3: 1}), (32, {2: 5}), (48, {2: 4, 3: 1}), (96, {2: 5, 3: 1}), (608, {2: 5, 19: 1}), (10928, {2: 4, 683: 1})] count 14
-64 [(1, {}), (2, {2: 1}), (3, {3: 1}), (4, {2: 2}), (8, {2: 3}), (9, {3: 2}), (11, {11: 1}), (16, {2: 4}), (20, {2: 2, 5: 1}), (32, {2: 5}), (34, {2: 1, 17: 1}), (40, {2: 3, 5: 1}), (64, {2: 6}), (80, {2: 4, 5: 1}), (160, {2: 5, 5: 1}), (320, {2: 6, 5: 1}), (656, {2: 4, 41: 1}), (1696, {2: 5, 53: 1}), (5024, {2: 5, 157: 1})] count 19
-3 [(1, {}), (5, {5: 1})] count 2
-5 [(1, {}), (7, {7: 1})] count 2
-6 [(1, {}), (2, {2: 1}), (10, {2: 1, 5: 1})] count 3
-7 [(1, {}), (3, {3: 1})] count 2
> build · subq-savant-1.4-free
[0m$ [0mpython -c "
import math
# sieve primes
N=2000
isprime=[True]*(N+1); isprime[0]=isprime[1]=False
for i in range(2,int(N**.5)+1):
    if isprime[i]:
        for j in range(i*i,N+1,i): isprime[j]=False
pr=[i for i in range(3,N+1) if isprime[i]]
pairs=[]
for i,p in enumerate(pr):
    for q in pr[i+1:]:
        if (pow(2,q-1,p)==1) and (pow(2,p-1,q)==1):
            pairs.append((p,q))
print(pairs[:30], len(pairs))
"
[(11, 31), (17, 257), (19, 73), (23, 89), (23, 683), (29, 113), (31, 151), (31, 331), (37, 73), (37, 109), (43, 127), (43, 337), (53, 157), (53, 1613), (59, 233), (59, 1103), (61, 1321), (71, 281), (73, 109), (73, 433), (89, 353), (89, 397), (89, 683), (97, 193), (97, 241), (97, 673), (101, 601), (101, 1801), (103, 307), (127, 337)] 89
> build · subq-savant-1.4-free


[ERROR/TIMEOUT after 180.0s]: Command '['opencode', 'run', '--auto', '-m', 'opencode/subq-savant-1.4-free', 'CRITICAL DEFINITION — Erdős Problem 479:\nFor integer k != 1, define A(k) = { n in Z_{>0} : n | 2^n - k }.\nLet omega_o(n) = #{ p : p odd prime, p | n }, and A_{<=r}(k) = { n in A(k) : omega_o(n) <= r }.\nAlready PROVED & FORMALIZED in ProofGen/Erdos479/*.lean (do NOT modify any repository files!):\n- A(k) is infinite for k in {0, -1} union {2^i : i >= 1} union {-2^i : i >= 1}.\n- For all k != 1, exists n > 1 in A(k) (k=3 witness: 4700063497 = 19 * 47 * 5263229).\n- If n in A(k): k odd => n odd; 2^a | n => 2^a | k; odd p | k => p !| n.\n- Global Euler valuation bound: odd prime p, p^a | n in A(k) => p^a | k^(p-1) - 1.\n- Hence for k not in {-1, 0, 1}, any finite prime set S supports finitely many n in A(k).\n- For k not in {2^i : i >= 0}, any fixed M >= 1 admits finitely many primes p with M*p in A(k).\n- Prime-adjoining lemma: n in A(k), p prime, p !| n, p | 2^n - k, k^p == k (mod n) => n*p in A(k).\nRULES: Do NOT edit repo files. Do NOT waste turns browsing huge docs; all needed definitions are above. Use fast inline Python (`python -c ...`) ONLY to test edge cases or verify claims. Be brutally honest: clearly separate PROVED, CONJECTURED, REFUTED, and OPEN/OBSTRUCTED.\n\nROLE: Agent 2 — Bounded Odd-Prime Support Researcher (Track A1 & A2).\n1. Completely classify WHICH integers k != 1 have A_{<=1}(k) infinite vs finite! Explicitly analyze: (a) b = 0 (n = 2^a); (b) k = 0; (c) k = -1 (show {n in A(-1) : omega_o(n)<=1} = {3^b : b>=0}); (d) k = 2^{2^a} (a >= 0: prove 2^a * p in A(2^{2^a}) for all odd primes p!); (e) k = 2^i != 2^{2^a} (e.g. k=8); (f) k = -2^i (i>=1); (g) general k. Give complete, gap-free proofs for BOTH directions.\n2. Analyze A_{<=2}(k) (n = 2^a * p^b * q^c, p < q odd primes, b,c >= 1): Prove A_{<=2}(-1) is infinite (e.g. 3^m * 19 in A(-1) for m>=2), A_{<=2}(2^{2^a}) is infinite, and A_{<=2}(2^{2^s * p^e}) is infinite. Even check whether A_{=2}(2) is infinite (e.g. Aurifeuillean pairs p*q | Phi_{4*l}(2))! For k not in {0, -1} union {2^i : i>=1}, prove finiteness whenever min(p,q) <= X, derive the coupled system when p,q -> infinity, and isolate exact Wieferich/coupled-congruence obstructions.']' timed out after 180 seconds
