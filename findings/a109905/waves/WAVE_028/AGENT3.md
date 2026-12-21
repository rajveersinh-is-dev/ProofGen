# A109905 Wave 28 Agent 3 — Programme A

**Answer: No.** Combining PD-1D-BV with P6-Brun-Richert does not improve $\limsup |E(X)|/X\le 3/4$, let alone prove $E(X)=o(X)$. The 25.0% is the exact Paley–Zygmund/Cauchy–Schwarz optimum for the available upper-bound second moment; P6 gives almost-prime values, not prime values, and leaves the pair-correlation parity barrier untouched.

## Moments

Put $X_N=a(N)=\#\{k\le N/2:P_N(k)\ \text{prime}\}$, $P_N(k)=k(N-k)+1$, and work on dyadic blocks $N\asymp X$, where $\mu_N\asymp N/\log N$ is the expected count. Unconditionally $\sum_{n\le X}X_n=\#\{(n,k):n\le X,\ k(n-k)+1\ \text{prime}\}\asymp X^2/\log X$, because values $p=k(n-k)+1\le X^2/4$ have density $1/\log p$. Cauchy–Schwarz, $\#\{n\le X:X_n>0\}\ge(\sum X_n)^2/\sum X_n^2$, therefore reduces the problem to the normalized second moment.

Expanding the square gives pair correlations $\#\{k_1<k_2:P_n(k_1),P_n(k_2)\text{ both prime}\}$, summed over $n$ — equivalently, quadruples $(n,k_1,k_2,p_1,p_2)$ with $p_i=P_n(k_i)$ — which is why the Wave-10 variance of $X_N$ across $N\le X$ is governed by these two-point prime correlations. The upper-bound two-dimensional sieve yields $\sum X_n^2\le(\mathfrak C_2+o(1))\sum\mu_n^2$ with $\mathfrak C_2\le4$, but only $\mathfrak C_2>1$.

Modulo $2$ already forces this: for even $n$, only even $k$ makes $P_n(k)$ odd; for odd $n$, every $k$ can. Pair singular series for $(P_n(k_1),P_n(k_2))$ therefore have sieve majorants with constant $>1$, not the conjectural average $1$. Inserting the bound in Cauchy–Schwarz gives positive proportion $\ge1/\mathfrak C_2\ge1/4$ on dyadic blocks and in every fixed progression — exactly PD-1D-BV plus W27 A4 — and $1/4$ is best possible from first and second moments alone (two-point extremal).

## Why P6-Brun-Richert cannot improve it

P6-Brun-Richert gives, for each large $N$, $\gg N/(\log N)^2$ rough indices $k\in S(N)$ with $\Omega(P_N(k))\le6$.

(i) Wrong target: lower-bound sieves for $\Omega\le6$ cannot isolate $\Omega=1$; Richert weights tune $r$ in $P_r$ but do not force $r=1$. That isolation is precisely the parity barrier.

(ii) Wrong scale/location: $N/(\log N)^2$ indices per $N$ versus $\asymp N/\log N$ expected prime values; over $n\le X$ this totals $\asymp X^2/(\log X)^2$ pairs $(n,k)$, a $\log X$ factor below the $\asymp X^2/\log X$ prime pairs, and nothing excludes concentration on $n$ already known positive.

(iii) No transfer: $P_N(k)=uv$ with $\Omega(uv)\le6$ creates no prime value $P_{N'}(k')$; prime factors of a value are not values. All P6 indices could be composite, or lie over already-positive $n$, without contradicting any hypothesis.

## Truncation and structural equivalence

Restricting to $k\le K=X^\delta$, $0<\delta<1/2$, does not help: $X_N^{(K)}$ has mean $\asymp K/\log X$, but its normalized second moment is still controlled only by a pair-sieve constant $\mathfrak C_2(K)>1$, since small-prime pair densities persist as $\delta\to0^+$; Paley–Zygmund again gives a fixed proportion $<1$, never $1-o(1)$.

On dyadic blocks $\mu_N\asymp\mu$ is essentially constant. Put $R_X=\sum_nX_n^2/\sum_n\mu_n^2$. If $R_X\le R_X^{\mathrm{ub}}$, second-moment methods prove $\#\{n:X_n>0\}\ge(1+o(1))X/R_X^{\mathrm{ub}}$, sharply for moment-only information. Hence, for this route,

$$E(X)=o(X)\ \Longleftrightarrow\ R_X^{\mathrm{ub}}\to1\ \Longleftrightarrow\ \mathfrak C_2=1\ \Longleftrightarrow\ \mathbb E[X_N^2]=(1+o(1))(\mathbb E X_N)^2.$$

In words: $o(X)$ zeros via Chebyshev/Paley–Zygmund is equivalent to averaged pair-prime asymptotics for $(P_N(k_1),P_N(k_2))$ with constant $1$, replacing the unconditional sieve upper-bound constant $\mathfrak C_2\le4$ $>1$ — an open parity-breaking correlation estimate, not a consequence of PD-1D-BV or of $P_6$. Strictly, this equivalence is for arguments using only first/second-moment upper bounds; $E(X)=o(X)$ via some entirely different unconditional input is not logically excluded, but no such input is currently available.

## Conclusion

Best unconditional bound from the two theorems combined: $\limsup_{X\to\infty}|E(X)|/X\le3/4$, in every fixed progression $n\equiv r\pmod M$; no $o(X)$, and no improvement of $3/4$, follows.

**3-line summary**
1. PD-1D-BV's 25.0% is the moment optimum from the sieve pair bound 4; Cauchy–Schwarz caps the zero set at $(3/4+o(1))X$.
2. $P_6$ ($\Omega\le6$, sparse, non-transferable) and $k\le X^\delta$ truncation leave the $>1$ pair constant — hence the barrier — intact.
3. $E(X)=o(X)$ by this route iff the pair constant is $1$, i.e. $\mathbb E[X_N^2]=(1+o(1))(\mathbb E X_N)^2$; until that open correlation asymptotic is proved, $3/4$ in every progression is the ceiling.