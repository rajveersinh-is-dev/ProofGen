**Project A109905 — Wave 26 Agent 3: Elementary Lower Bound from $P_6$ vs Theorem J2-Brun & Theorem J2**

**Setup.** Assume $a(N)=0$. Let $H_6$ be the $P_6$ set from the zero-black-box theorem, with $|H_6|\ge cN/(\log N)^2$ for absolute $c>0$, and cutoff $z=D^{1/22}$, of effective size $N^{1/22}$ up to logarithmic factors. $Q_{\mathrm{ram}}$ hits only $o(N/(\log N)^2)$ elements of $H_6$. Therefore $Q_{\mathrm{out}}^*(N):=Q_{\mathrm{out}}(N)\cap[z,N/2]$ must hit at least $(1-o(1))cN/(\log N)^2$ distinct elements of $H_6$.

### 1. Exact harmonic-sum bound

Each $q\in Q_{\mathrm{out}}^*$ hits at most $N/q+2$ elements of $H_6$. By the union bound,
$$\sum_{q\in Q_{\mathrm{out}}^*}(N/q+2)\ge(1-o(1))cN/(\log N)^2.\qquad(1)$$

**Critical $+2$ check.** Naively dividing (1) by $N$ leaves an error $2|Q_{\mathrm{out}}^*|/N=O(1/\log N)$, which is *larger* than the target $1/(\log N)^2$, so the $+2$ cannot simply be absorbed additively. But pointwise absorption works: for every $q\le N/2$, $N/q\ge2$, hence $2\le N/q$ and therefore
$$N/q+2\le 2N/q\qquad\text{for all }q\le N/2.$$
Substituting in (1) gives $2N\sum_{q\in Q_{\mathrm{out}}^*}1/q\ge(1-o(1))cN/(\log N)^2$, i.e.
$$\sum_{q\in Q_{\mathrm{out}}^*}1/q\ge(1-o(1))(c/2)/(\log N)^2.\qquad(2)$$
This is fully rigorous given the hit bound; no estimate for $|Q_{\mathrm{out}}^*|$ is needed and there is no $+2$ blowup.

### 2. Cardinality bound

Every $q\in Q_{\mathrm{out}}^*$ satisfies $q\ge z$, so $1/q\le1/z$ and the left side of (2) is at most $|Q_{\mathrm{out}}^*|/z$. Hence
$$|Q_{\mathrm{out}}^*|\ge(1-o(1))(c/2)z/(\log N)^2\gg N^{1/22}/(\log N)^{24/11}.\qquad(3)$$
The extra $(\log N)^{-2/11}$ is the logarithmic loss in $z$. No step beyond $P_6$ and the elementary hit bound has been used.

### 3. Side-by-side comparison

| Route | Input | Conclusion | Localization |
|---|---|---|---|
| Elementary $P_6$ (this report) | Zero J2, zero character sums | $|Q_{\mathrm{out}}\cap[z,N/2]|\gg N^{1/22}/(\log N)^{24/11}$ and $\sum 1/q\gg1/(\log N)^2$ | Primes forced inside $[N^{1/22},N/2]$ |
| Theorem J2-Brun (Waves 8–15) | Zero black box, deeper sieve | $|Q_{\mathrm{out}}|\gg N^{1/11}/(\log N)^{14/11}$, $\max Q_{\mathrm{out}}\gg N^{1/11}/(\log N)^{3/11}$ | $Q_{\mathrm{out}}$ overall; large maximum |
| Theorem J2 (Wave 4) | Cited DHR input $f_2(5)>0$ | $|Q_{\mathrm{out}}|\gg N^{1/5}/(\log N)^{8/5}$ | $Q_{\mathrm{out}}$ overall; strongest cardinality exponent |

**Exact advantage of $P_6$.** Its cardinality exponent $1/22$ is weaker than $1/11$ and $1/5$, but its conclusion is structurally sharper in one respect: under $a(N)=0$ it forces many $Q_{\mathrm{out}}$ primes to lie specifically in the window $[z,N/2]=[N^{1/22},N/2]$ (up to log factors), with a quantitative harmonic sum $\sum_{q}1/q\gg1/(\log N)^2$ over exactly that window — not merely many $Q_{\mathrm{out}}$ primes somewhere, nor merely one very large prime. The proof is a two-line covering argument once $P_6$ is in hand; J2-Brun and J2 buy larger polynomial exponents through substantially deeper machinery (and, for J2, a cited black box).

**Summary:** Assuming $a(N)=0$, $P_6$ alone yields $\sum_{q\in Q_{\mathrm{out}}\cap[z,N/2]}1/q\gg1/(\log N)^2$, via the pointwise bound $N/q+2\le2N/q$ valid for all $q\le N/2$.
Consequently $|Q_{\mathrm{out}}\cap[z,N/2]|\gg N^{1/22}/(\log N)^{24/11}$, entirely elementarily.
It is weaker in exponent than Theorem J2-Brun and Theorem J2, but uniquely forces the primes into $[N^{1/22},N/2]$ itself.