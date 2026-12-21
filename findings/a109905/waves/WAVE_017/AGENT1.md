**A109905 Wave 17 Agent 1**

**0. Setup.** For even \(N=2m\) the identity
\[
P_{2m}(k)=k(2m-k)+1=(m^2+1)-(m-k)^2,\qquad 1\le k\le m,
\]
with \(j=m-k\in[0,m-1]\), is elementary. Hence \(a(2m)=0\) exactly when \(m^2+1\) has no representation \(p+j^2\) with \(p\) prime and \(0\le j\le m-1\). **PROVED.**

**1. Main-term size.** With
\[
R(n)=\sum_{p+j^2=n}(\log p)=\int_0^1 S_P(\alpha)S_Q(\alpha)e(-\alpha n)\,d\alpha,
\]
the Hardy–Littlewood prediction for \(n=m^2+1\) is
\[
R_{\rm main}(m^2+1)\sim \mathfrak S(m^2+1)\,m,
\]
where \(\mathfrak S(n)\) is the singular series for \(p+j^2=n\). The factor \(m\), not \(m/\log m\), comes from the \(\log p\) weight: each admissible \(j\) contributes about \(1\). Thus
\[
\sum_{m\le X}|R_{\rm main}(m^2+1)|^2
 \sim \frac{X^3}{3}\cdot \mathbb E\bigl[\mathfrak S(m^2+1)^2\bigr],
\]
which is \(\asymp X^3\), not \(X^3/(\log X)^2\). The singular-series formula is standard, but the asymptotic itself is **CANDIDATE**; only an average/exceptional-set version is known.

**2. Naive Bessel/Parseval barrier.** Exactly,
\[
\int_0^1|S_P|^2=\sum_{p\le X^2+1}(\log p)^2\sim X^2\log X
\]
(by the prime number theorem), while \(\int|S_Q|^2=X\). On minor arcs \(q>Q\), the Gauss/Weyl bound gives
\[
|S_Q(\alpha)|\ll X Q^{-1/2}+Q^{1/2},
\]
so for \(Q\le X\), \(|S_Q|^2\ll X^2/Q\). Therefore
\[
\int_{\mathfrak m}|S_P|^2|S_Q|^2\ll \frac{X^4\log X}{Q},
\]
and at \(Q\sim X\) this is \(X^3\log X\). To reach \(X^3/(\log X)^2\) one would need \(Q\gg X\log^3 X\); beyond \(Q\asymp X\) the trivial bound \(|S_Q|\le X\) takes over and gives no further gain. The exponent bookkeeping is **PROVED**; the displayed inequality is conditional only on routine Weyl estimates.

**3. Can the sparse sum do better?** Write
\[
\sum_{m\le X}|R_{\mathfrak m}(m^2+1)|^2
=\int_{\mathfrak m}\int_{\mathfrak m}
S_P(a)S_Q(a)\overline{S_P(b)S_Q(b)}\,S_M(b-a)\,da\,db,
\]
with \(S_M(g)=\sum_{m\le X}e(gm^2)\). Using \(|S_M|\le X\) returns the all-\(n\) bound. Using the Weyl bound \(|S_M|\ll X^{1/2+\varepsilon}\) away from rationals gives the worse exponent \(X^{7/2+\varepsilon}\log X\). A genuine saving requires cancellation of \(S_M\) against \(S_P S_Q\), not merely its size; that is **OPEN**.

Miech (1968) and Brüdern–Perelli give exceptional-set bounds \(E(N)\ll N^{1-\delta}\). Here \(N\asymp X^2\), so this is \(E\ll X^{2-2\delta}\). Unless \(\delta>1/2\), it does not even make the exceptional set smaller than the \(X\) sparse values \(m\le X\); and even for \(\delta>1/2\) it controls a count, not \(\sum|R_{\mathfrak m}|^2\). Since a zero requires \(R_{\mathfrak m}\approx -R_{\rm main}\) (sign and size \(X\)), not smallness, this route is **BLOCKED**.

**4. Verdict.** The desired bound \(X^3/(\log X)^2\) is far below the main-term energy \(X^3\). No known method proves it; the best elementary minor-arc exponent here is \(X^3\log X\). Infinitude of \(a(2m)=0\) remains **OPEN**.

**Summary.**  
1. The main term is \(\asymp m\) per \(m\), hence \(\sum_m|R_{\rm main}|^2\asymp X^3\), not \(X^3/(\log X)^2\).  
2. The naive minor-arc/Parseval bound is \(X^4\log X/Q\), i.e. \(X^3\log X\) at \(Q\sim X\); it misses the target by \((\log X)^3\).  
3. Sparse-sequence cancellation, Miech, and Brüdern–Perelli do not give the required saving; the target is **OPEN/BLOCKED**, and \(a(2m)=0\) infinitely often is **OPEN**.