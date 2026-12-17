Let \(r=\operatorname{ord}_M(2)\), \(M=2^d-u>0\) (odd), \(N=2^sM\); then \(\gcd(u,M)=\gcd(u,2^d)=1\). [PROVED]

(1) For \(N>0\), \(N\in A(k)\iff N\mid 2^N-k\). Since \(2^N-k=2^s(2^{N-s}-u)\), this is \(M\mid 2^{N-s}-u\). [PROVED]  
Modulo \(M\), \(2^{N-s}=2^{N-n}2^d\equiv u\,2^{N-n}\); hence \(M\mid 2^{N-s}-u\iff M\mid u(2^{N-n}-1)\iff r\mid N-n\). [PROVED]  
\(M=1\): take \(r=1\); the condition is automatic and \(N=2^s\in A(k)\) because \(k=2^n-2^s\), so there is no exception. [PROVED]  
\(M<0\) is impossible when \(N>0\). Without \(N>0\), \(N<0\notin A(k)\) while \(r\mid N-n\) can hold (e.g. \(k=5,n=1\): \(M=-3\), \(r=2\mid -4\)); that variant is [REFUTED].

(2) Let \(g=\gcd(D,d)\). We have \(\gcd(u,M)=1\) as above, and \(\operatorname{ord}_M(u)=r/\gcd(r,d)\). [PROVED]  
Since \(r\mid D\), a prime-valuation check gives \(r/\gcd(r,d)\mid D/g\); hence \(u^{D/g}=2^{dD/g}\equiv1\pmod M\). [PROVED]  
For \(M=1\) this is trivial; for \(M<0\) read \(M\) as \(|M|\). [PROVED]

(3) Take \(D=N-n\) and suppose \(D=Ld\) with fixed \(L\). If \(N\in A(k)\), then \(r\mid D\), \(g=d\), so \(e:=D/g=L\) and \(M\mid u^L-1\). [PROVED]  
For \(M>1\), \(L\ge1\), this gives \(M\le |u|^L+1\), but \(M=2^d-u\to\infty\) as \(n\to\infty\); contradiction for all large \(n\). [PROVED]  
For fixed rational \(L=a/b\), \(d\) a multiple of \(b\) gives \(e=a\), the same contradiction. [PROVED]

Exact sharp bound: \(e\ge\operatorname{ord}_M(u)\). [PROVED]  
For \(e\ge1\), \(M>1\), \(M\mid u^e-1\) gives the closed forms:  
\(u>0\): \(e\ge\left\lceil\log_{|u|}(M+1)\right\rceil=\left\lceil\log_{|u|}(2^d-u+1)\right\rceil\); [PROVED]  
\(u<0\): \(e\ge\left\lceil\log_{|u|}(M-1)\right\rceil=\left\lceil\log_{|u|}(2^d-u-1)\right\rceil\), with \(M+1\) when \(e\) is even. [PROVED]  
Consequently \(e\ge d/\log_2|u|-O(1)\); this is the best consequence of the divisibility alone, so no fixed \(L\) can work. [PROVED]
