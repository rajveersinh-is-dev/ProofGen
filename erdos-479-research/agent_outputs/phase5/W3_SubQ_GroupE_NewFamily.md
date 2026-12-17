**Group E.** For odd \(n>1\), \(\gcd(n,k)=1\) (even \(n\) reduces to the odd part plus \(v_2(n)\le v_2(k)\)):

1. [PROVED] Alignment lemma: if \(n\mid 2^M-k\), then \(n\in A(k)\iff 2^{\,n-M}\equiv1\pmod n\iff \operatorname{ord}_n(2)\mid n-M\). Proof: \(2^n\equiv k\equiv2^M\pmod n\).
2. [PROVED] Hence any cyclotomic/Aurifeuillean family must prove the cross-congruence \(n(t)\equiv M(t)\pmod{\operatorname{ord}_{n(t)}(2)}\); the factorization itself supplies only \(2^{M(t)}\equiv k\).
3. [PROVED] For \(k=c^r\), \(M=rs\), \(\Phi_d(2^s,c)\mid 2^M-k\), and every \(p\mid\Phi_d\) with \(p\nmid c\) satisfies \((2^s c^{-1})^d\equiv1\pmod p\). This controls \(\operatorname{ord}_p(2^s c^{-1})\), not \(\operatorname{ord}_p(2)\); for \(k\in K_{\text{remaining}}\), \(k\ne\pm2^i\), so \(c\) is not a power of \(2\) up to sign and no cyclotomic index forces alignment.
4. [REFUTED] "The factorization is automatically aligned": \(k=9,m=3\) gives \(11\mid2^6-9=55\), but \(11\notin A(9)\), since \(2^{11}-9=2039\equiv4\pmod{11}\).
5. [PROVED] Exact Aurifeuillean criteria for \(2^{2m}-9=(2^m-3)(2^m+3)\): \(2^m+3\in A(9)\iff \operatorname{ord}_{2^m+3}(2)\mid 2^m-2m+3\); and \(2^m-3\in A(9)\iff \operatorname{ord}_{2^m-3}(2)\mid 2^m-2m-3\).
6. [PROVED] The small known elements are fixed points \(M=n\): \(7\in A(9)\), \(5\in A(27)\), and \(5,25\in A(7)\).
7. [OPEN] Whether any family in (5) is infinite, or whether \(A(k)\) is infinite for some \(k\in K_{\text{remaining}}\) (including \(9,27,6,10\)), is not settled by such factorizations. An impossibility theorem would need \(\operatorname{ord}_n(2)\nmid n-M\) for every parameter, which the cyclotomic data do not give.
