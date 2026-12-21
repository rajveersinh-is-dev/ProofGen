**Project A109905 — Wave 24, Agent 1: Ensuring $P_r$ Almost-Primes Lie in $S(N)$ ($\gcd(P_N(k),N)=1$)**

Wave 23, Agent 3 (pending exact $f_2,F_2$ verification) gives a uniform-in-$N$ $\kappa=2$ Richert theorem: for all $N\ge N_0$, with $z=N^{(1-\varepsilon)/s}$, fixed $0<\varepsilon<1$ and fixed level $s$, there is $k\in[1,\lfloor N/2\rfloor]$ with $(P_N(k),P(z))=1$, where $P(z)=\prod_{p<z}p$, and $\Omega(P_N(k))\le7$. Put $S(N)=\{1\le k\le\lfloor N/2\rfloor:\gcd(P_N(k),N)=1\}$. The gap: could that witness have $p\mid P_N(k)$ for some $p\mid N$ with $p\ge z$, escaping $P(z)$-sifting and leaving $S(N)$?

### 1. The bad set and the per-prime count

Let $E_N=\{k\le N/2:(P_N(k),P(z))=1,\ (P_N(k),N)>1\}$. If $p\mid N$ and $p<z$, then $p\mid P(z)$, so $(P_N(k),P(z))=1$ forces $p\nmid P_N(k)$. Hence $k\in E_N$ requires $p\mid P_N(k)$ for some distinct $p\mid N$ with $p\ge z$. The union bound gives
$$|E_N|\le\sum_{p\mid N,p\ge z}\#\{k\le N/2:p\mid P_N(k)\}.\tag{1}$$

For fixed $p\ge z$, $P_N(k)\equiv0\pmod p$ is quadratic in $k$, with at most two solutions modulo $p$ in the Wave 23 setup. Each residue class contributes at most $N/(2p)+1$ values in $[1,\lfloor N/2\rfloor]$. Hence
$$\#\{k\le N/2:p\mid P_N(k)\}\le2\bigl(N/(2p)+1\bigr)=N/p+2=2(N/2)/p+2.\tag{2}$$
Overcounting in (1) only helps an upper bound; no inclusion–exclusion is needed.

### 2. Few large prime divisors of $N$

Let $t_N=\#\{p\mid N:p\ge z\}$ over distinct primes. Counting distinct primes is essential: $p^a\parallel N$ contributes one factor $p$, so multiplicity cannot inflate $t_N$. These coprime factors are each at least $z$ and their product divides $N$, so $\prod_{p\mid N,p\ge z}p\le N$. Therefore $z^{t_N}\le\prod p\le N$, and taking logarithms,
$$t_N\le\frac{\log N}{\log z}=\frac{s}{1-\varepsilon}=O(1).\tag{3}$$
Uniformity in $N$ is the point: $t_N$ is bounded by a constant depending only on fixed $s,\varepsilon$, not on the factorization of $N$.

Combining (1), (2), (3), and $p\ge z$ (so $1/p\le1/z$),
$$|E_N|\le\sum_{p\mid N,p\ge z}(N/p+2)\le t_N(N/z+2)\le\frac{\log N}{\log z}\Bigl(\frac Nz+2\Bigr)=\frac{s}{1-\varepsilon}\bigl(N^{1-(1-\varepsilon)/s}+2\bigr)\ll N^{1-(1-\varepsilon)/s}=o\!\left(\frac{N}{(\log N)^2}\right).\tag{4}$$
Indeed $(\log N)^2N^{-(1-\varepsilon)/s}\to0$, since $(1-\varepsilon)/s>0$ is fixed; e.g. $\varepsilon=1/2$ gives $O(N^{1-1/(2s)})$ bad $k$'s. Each large $p\mid N$ excludes only $O(N/z)$ values, and there are $O(1)$ such $p$.

### 3. Deletion from the Richert sum

The Wave 23 weighted sum is supported on $(P_N(k),P(z))=1$, has bounded weights, has positive weight only when $\Omega(P_N(k))\le7$, and satisfies $W_N\gg N/(\log N)^2$ after the $o(N/(\log N)^2)$ sieve error. Restricting to $S(N)$ deletes only $k\in E_N$, hence changes $W_N$ by $O(|E_N|)=o(N/(\log N)^2)$:
$$W_N^{S(N)}\ge W_N-O(|E_N|)\gg\frac{N}{(\log N)^2}-o\!\left(\frac{N}{(\log N)^2}\right)>0\qquad(N\ge N_0'),$$
after enlarging $N_0$ if needed. Hence some $k\in S(N)$ has positive weight. For that $k$, $\gcd(P_N(k),N)=1$, $(P_N(k),P(z))=1$, and $\Omega(P_N(k))\le7$ (in general notation $\le r$). Its prime divisors are $\ge z$, avoid $N$, and therefore lie in $\mathcal Q_{\rm ram}(N)\cup\mathcal Q_{\rm out}(N)$ for A109905. The $\gcd$ condition is thus obtained by deleting a negligible exceptional set, not by a new sieve.

**Scope.** This closes exactly the $\gcd(P_N(k),N)=1$ gap, conditional on the two Wave 23 inputs: the verified $f_2,F_2$ Richert lower bound and the two-root bound (2) for $p\ge z$. It uses no character sum and no further information about $N$ beyond $z^{t_N}\le N$. If (2) failed for a degenerate $p$, that $p$ would need separate treatment; under the stated A109905 polynomial setup it does not arise for large $p\ge z$.

### 4. Parity: $p=2$ is never the issue

If $N$ is even, $2\mid N$, but $z=N^{(1-\varepsilon)/s}\to\infty$, so $2<z$ for all large $N$ and $2\mid P(z)$; $(P_N(k),P(z))=1$ already excludes $2\mid P_N(k)$, so $p=2$ does not occur in sums over $p\mid N$, $p\ge z$. If $N$ is odd, $2\nmid N$, so $p=2$ is irrelevant to $\gcd(P_N(k),N)$ and, again, $2<z$ is sifted out. In both parities the only possible common divisors in $E_N$ come from odd $p\mid N$ with $p\ge z$, and (1)–(4) apply verbatim.

**Summary.** The $P(z)$-sieve misses only $p\mid N$ with $p\ge z$, of which there are $O(1)$ many.
They account for $o(N/(\log N)^2)$ values of $k$, negligible against the Richert main term.
Deleting them leaves, for all large $N$, a survivor $k\in S(N)$ with $\Omega(P_N(k))\le r=7$.