Project A109905 Wave 25 Agent 3: Programme A/B Structural Report
Quantitative Density of $P_7$ Survivors in $S(N)$ and Exact Covering Obstruction Against $a(N)=0$

**1. Exact $P_7$ lower bound**

Let $z=N^{1/23}$, and let $P_N(k)$ be the integer attached to $k\in S(N)$ in the zero-black-box Brun--Richert sieve. The Richert weight satisfies $w(k)\le 1$ pointwise, and $w(k)\le 0$ when $\Omega(P_N(k))\ge 8$. The point is domination, not equality: on $\Omega\ge8$ terms are discarded in the correct direction, while on $\Omega\le7$ each term is at most the indicator of that survivor. Hence
$$\#\{k\in S(N):\Omega(P_N(k))\le7,(P_N(k),P(z))=1\}\ge\sum_{k\in S(N),(P_N(k),P(z))=1}w(k)\ge c_0XV(z)-o(X/(\log N)^2)\gg N/(\log N)^2.$$
Here $X$ is comparable to $N$ and $c_0>0$ is absolute. The error $o(X/(\log N)^2)$ is smaller than $c_0XV(z)$ once $V(z)\gg(\log N)^{-2}$, so it cannot cancel the main term for sufficiently large $N$.

The sifted density is elementary. For odd $p<z$, $\rho_N(p)\le2$, hence $1-\rho_N(p)/p\ge1-2/p>0$, and the $p=2$ factor is harmless in the stated sieve normalization. Moreover $\prod_{p<z,p>2}(1-2/p)\gg(\log z)^{-2}$, because $(1-2/p)=(1-1/p)^2(1-1/(p-1)^2)$, Mertens gives $\prod_{p<z}(1-1/p)\gg1/\log z$, and $\prod_p(1-1/(p-1)^2)$ converges to a positive constant. Since $\log z=(\log N)/23$, we get $V(z)\gg23^2/(\log N)^2$. Therefore, for every sufficiently large $N\ge N_0$,
$$\#\{k\in S(N):\Omega(P_N(k))\le7,(P_N(k),P(z))=1\}\ge cN/(\log N)^2.$$

**2. What $a(N)=0$ would force**

Suppose $a(N)=0$. Then every $P_7$ survivor above must be covered by $Q_{out}(N)\cup Q_{ram}(N)$. Each survivor is composite and has no prime factor below $z$. By smallest_prime_factor_le_half, it therefore has a prime divisor $q$ with $z\le q\le N/2$. Consequently, coverage can occur only through such a prime divisor, belonging either to $Q_{out}(N)$ or to $Q_{ram}(N)$.

A crude capacity count shows why this is not yet impossible. The total number of hits available from all primes in $[z,N/2]$ is $\sum_{z\le q\le N/2}(N/q+2)\sim N\log23+O(N/\log N)$, since $\sum_{q\le N/2}1/q-\sum_{q<z}1/q=\log\log(N/2)-\log\log(N^{1/23})+o(1)=\log23+o(1)$, while the $+2$ term contributes $O(\pi(N))=O(N/\log N)$. This capacity, of order $N$, dwarfs $cN/(\log N)^2$; formally only a proportion $1/(\log(23)(\log(N))^2)$ of that capacity would be needed. Equivalently, survivors occupy only a $1/(\log N)^2$ fraction of scale $N$, while available prime-divisor capacity is $\asymp N$. This comparison uses the trivial bound $N/q+2$ for integers up to $N$, which overcounts points of $S(N)$; it is therefore a capacity upper bound, never a covering construction.

The ramified primes are far more restricted. Each $q\in Q_{ram}(N)$ accounts for at most one residue class modulo $q$, hence at most $N/(2q)+1\le N/(2z)+1$ elements of $S(N)$. Also $|Q_{ram}(N)|\le2\log_5N$. Thus $Q_{ram}(N)$ hits at most $O(N\log N/N^{1/23})=o(N/(\log N)^2)$ $P_7$ survivors, because $(\log N)^3/N^{1/23}\to0$. So $Q_{ram}(N)$ can cover only an $o(1)$ fraction of all $P_7$ survivors. Formally, if $H_{out}$ and $H_{ram}$ are the survivor subsets hit by the two sets respectively, then $H\subseteq H_{out}\cup H_{ram}$ and $|H_{out}|\ge|H|-|H_{ram}|=(1-o(1))|H|$.

**3. Consequence**

Theorem (conditional covering concentration). For all sufficiently large $N$, if $a(N)=0$, then $Q_{out}(N)\cap[N^{1/23},N/2]$ hits at least $(1-o(1))cN/(\log N)^2$ distinct $P_7$ survivors, namely at least a $(1-o(1))$ proportion of them. This follows by subtracting the negligible $Q_{ram}(N)$ contribution from total coverage, which $a(N)=0$ forces to be complete.

Thus $a(N)=0$ is not refuted by density: the interval contains enough potential prime divisors, in aggregate, to cover the $P_7$ survivors many times over. Programme A therefore supplies abundance; Programme B must use the actual construction of $Q_{out}(N)$, not mere counting capacity, to derive any contradiction. The required input is structural rather than numerical: it must exclude the specific residue classes and prime ranges that actual $Q_{out}(N)$ can realize. Programme B needs a quantitative upper bound, for the actual $Q_{out}(N)$, on $\sum_{q\in Q_{out}(N)\cap[z,N/2]}(N/q+2)$, or an equivalent incidence bound below $cN/(\log N)^2$; only then does Programme A abundance become a contradiction.

Summary: Programme A yields $\gg N/(\log N)^2$ distinct $P_7$ survivors in $S(N)$ for all large $N$.
If $a(N)=0$, then $Q_{out}(N)\cap[N^{1/23},N/2]$ must hit $(1-o(1))$ of them, since $Q_{ram}(N)$ is negligible.
Density alone gives no contradiction; Programme B must bound the actual incidence from $Q_{out}(N)$.