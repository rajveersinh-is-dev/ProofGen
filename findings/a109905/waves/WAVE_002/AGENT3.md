# Project A109905 · Wave 2 · Agent 3
## Shifted-Prime Divisor Pairs & Weighted Second Moment

### 1. Exact equivalence and expected pair count

**Proposition (exact).** For \(n\ge 2\), \(a(n)>0\) iff there is a prime \(p\) and a divisor \(d\mid p-1\) with \(d+(p-1)/d=n\).

*Proof.* If \(p\) and \(d\) are given, put \(e=(p-1)/d\). Then \(p=de+1\) and \(d+e=n\). Conversely, if \(d+e=n\) and \(p:=de+1\) is prime, then \(d\mid p-1\) and \((p-1)/d=e\). \(\square\)

Consequently \(r(n)=\#\{1\le d<n:\ d(n-d)+1\text{ prime}\}\) counts the representations (ordered in \(d\)), and \(\gcd(d,n-d)=1\) holds automatically whenever \(d(n-d)+1\) is prime. Positivity is *not* universal: \(r(6)=0\), since \(d(6-d)+1\in\{6,9,10,9,6\}\). Every prime \(n\) is covered via \(d=1,\ p=n\); the content lies in composite \(n\).

**Expected count (heuristic, not proved).** For fixed \(d\), the numbers \(de+1\) with \(e\le X-d\) lie in the residue class \(1\bmod d\); Dirichlet's heuristic gives \(\approx d(X-d)/(\varphi(d)\log X)\) primes. Hence
\[
\sum_{n\le X}r(n)\approx \frac1{\log X}\sum_{d\le X}\frac{d(X-d)}{\varphi(d)}
=\frac{X}{\log X}\sum_{d\le X}\frac d{\varphi(d)}
-\frac1{\log X}\sum_{d\le X}\frac{d^2}{\varphi(d)} .
\]
Using \(\sum_{k\le Y}k/\varphi(k)\sim C Y\) with \(C=\zeta(2)\zeta(3)/\zeta(6)\approx1.9436\) and partial summation \(\sum_{d\le X}d^2/\varphi(d)\sim C X^2/2\), the dominant part is \((X/\log X)\sum_{k\le X/2}k/\varphi(k)\sim C X^2/(2\log X)\). Thus
\[
c=\tfrac12\zeta(2)\zeta(3)/\zeta(6)\approx0.9718 .
\]
This is genuinely only heuristic: the sum is carried by moduli \(d\le X/2\), far beyond the Bombieri–Vinogradov range \(X^{1/2}\).

### 2. Ford's dyadic divisor density does not cover \(n\)

Ford (2008, *Ann. of Math.* **168**, 367–433) determines the density of integers having a divisor in a dyadic interval. Applied to \(m=p-1\), even a positive-density statement for shifted primes only produces many pairs \((d,e)\) with \(d\in[X,2X]\); it says nothing about their sums \(n=d+e\). The map \((d,e)\mapsto d+e\) is many-to-one, so a positive proportion of pairs can concentrate on a thin set of \(n\). Passing from "many representations" to "almost all \(n\)" is a binary additive problem. Goldbach is the model: binary Goldbach is open, while the exceptional set of even \(n\) is known to be small by second-moment methods (Montgomery–Vaughan 1975, improved later by Pintz). A dyadic-divisor density theorem is no substitute for such a covering second moment, and no unconditional coverage of almost all \(n\le X\) follows.

### 3. Weighted second moment

For odd \(p\),
\[
S_p(n)=1-\frac{\chi_p(n)}{p-1},\qquad \chi_p(n)=\Bigl(\frac{n^2+4}{p}\Bigr),
\]
the local factor of the quadratic \(d(n-d)+1\), whose discriminant is \(n^2+4\). Under equidistribution, \(P(\chi=+1)=P(\chi=-1)=(1-1/p)/2\) and \(P(\chi=0)=1/p\). Then \(E[S_p]=1\) exactly, and
\[
E[S_p^2]=\frac{p^2-p+1}{p(p-1)}=1+\frac1{p(p-1)},
\qquad \frac{E[S_p^2]}{E[S_p]^2}=1+\frac1{p(p-1)}.
\]
Because \(\sum_p 1/(p(p-1))<\infty\), the product over odd primes converges to a constant \(>1\) (partial products give \(\approx1.295\)). So the answer is affirmative: \(\prod_p E[S_p^2]/E[S_p]^2\) converges to a constant \(>1\). This is a variance-inflation statement, not a proof of positivity. The \(p=2\) parity factor is separate (\(S_2=2\) for odd \(n\), \(1\) for even \(n\)).

For \(n\in[X,(1+\varepsilon)X]\) the same local computation does not yield \(O(\varepsilon^2)\). If \(\varepsilon X\gg p\), equidistribution gives the factor above; if \(\varepsilon X\ll p\), \(\chi_p\) is essentially constant and the factor is \(1\). The effective product is over \(p\lesssim \varepsilon X\), tending to \(1\) as \(\varepsilon X\to0\) and to \(\approx1.295\) as \(\varepsilon X\to\infty\). I cannot certify the claimed \(28/27\to1+O(\varepsilon^2)\) transition: \(28/27\) is not reproduced by the exact local factors \(7/6,21/20,43/42,\dots\), so it requires the explicit weighting and file-level computation before it can be asserted.

### 4. Verdict

Programme A remains **OPEN**. The equivalence and the local Euler-product computation are rigorous; the pair-count asymptotic and any covering statement are heuristic only.

**Three-line summary**
1. \(a(n)>0\) is exactly a shifted-prime divisor-pair condition; expected count \(cX^2/\log X\) with \(c=\zeta(2)\zeta(3)/(2\zeta(6))\).
2. Ford's dyadic divisor density does not imply \(n\)-coverage; the Goldbach exceptional-set analogy isolates the missing step.
3. The odd-prime weighted ratio is exactly \(1+1/(p(p-1))\), product \(\approx1.295>1\); \(28/27\to1+O(\varepsilon^2)\) is unverified; Programme A is OPEN.