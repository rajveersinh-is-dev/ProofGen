# Programme B (Wave 26, Agent 4): Bipartite Incidence Graph for $a(N)=0$ — OEIS A109905

Fix large $N$ and assume $a(N)=0$. Put $z=N^{1/22}$,
$L=H_6=\{k\in S(N):\Omega(P_N(k))\le 6,\ (P_N(k),P(z))=1\}$,
so $|L|\ge cN/(\log N)^2$. Let $R=Q_{\rm out}^*(N)\cap[z,N/2]$.
Delete the $o(1)$-fraction of $L$ meeting $Q_{\rm ram}(N)$,
leaving $L'$ with $|L'|\ge c'N/(\log N)^2$ and every $k\in L'$
hit by $R$. Join $k\sim q$ iff $q\mid P_N(k)$; write
$G_N=(L',R,E)$.

## 1. Exact degrees

**Left.** $\Omega(P_N(k))\le6$ bounds distinct prime divisors
by $6$, so $\deg(k)\le6$. Since $a(N)=0$ covers $k$, and
ramified-hit points were deleted, $k$ has a divisor $q\in R$,
$q\le N/2$. Hence $1\le\deg(k)\le6$.

**Right.** For $q\in R$, the condition $q\mid P_N(k)$ confines
$k\le N$ to few residue classes mod $q$; the standard count
gives $\deg(q)\le N/q+2\le 2N/q$, using $q\le N/2$ so
$2\le N/q$. Note $\deg(q)\le 2N/z=2N^{21/22}=o(|L'|)$:
one prime covers only a negligible fraction of $L'$.

Double counting gives
$|L'|\le |E|\le 6|L'|$ and
$|E|=\sum_{q\in R}\deg(q)\le 2N\sum_{q\in R}1/q$. (1)

## 2. Capacity versus demand

Demand is $\Theta(N/(\log N)^2)$ edges, within factor $6$.
Supply, for maximal $R$ (all $\chi_D(q)=+1$ in $[z,N/2]$),
is far larger: by Mertens for characters,
$\sum 1/q=\tfrac12[\log\log(N/2)-\log\log z]+O(1)
=\tfrac12\log 22+o(1)$, since
$\log\log z=\log\log N-\log22$. Hence capacity
$\le 2N\cdot\tfrac12\log22\approx3.09N$.
Truncating to $q\le N^{1/2}$ still gives $N\log11\approx2.40N$.
Capacity exceeds $6|L'|=\Theta(N/(\log N)^2)$ by
$\gtrsim(\log N)^2$; there is vast slack.

Higher density helps coverage, not refutes it:
$|E|/(|L'||R|)$ is tiny ($( \log N)/N$ for maximal $R$),
but sparsity with left-degree $\ge1$ is no obstacle.

## 3. Hall, expansion, and the missing property

Hall/matching is the wrong tool: a matching saturating $L'$
would assign distinct primes to distinct $k$, whereas
covering permits one $q$ to serve many $k$
($\deg(q)$ up to $2N/q$). Hall failure for $X\subseteq L'$
($|N(X)|<|X|$) would not contradict $a(N)=0$, and degree
bounds only give $|N(X)|\le\sum\deg\le6|X|$, an upper bound,
never the required lower expansion. Expander mixing and
codegree estimates are not consequences of degrees at all.

Indeed degrees alone are consistent with full coverage:
maximal $R$ has $\Theta(N/\log N)$ primes,
$\gg|L'|=\Theta(N/(\log N)^2)$, so abstractly assign each
$k$ a private neighbour $q$ ($\deg_L=1$, $\deg_R=1\le2N/q$).
All stated bounds hold, yet $L'$ is covered. Hence no
argument using only (1), max-degrees, counts, density, or
Hall can refute $a(N)=0$. A contradiction would need
capacity$(R_{\rm actual})<|L'|$, i.e.
$\sum_R 1/q\ll(\log N)^{-2}$ — a sparsity theorem about
$Q_{\rm out}^*$ itself, not about $G_N$.

Pairwise codegrees do not rescue this. CRT gives
$|N(q_1)\cap N(q_2)|=O(N/(q_1q_2))$ for $q_1\ne q_2$.
Bonferroni/second-moment bounds are decisive only if
$\sum_{q\in R}1/q$ is tiny, making pairwise overlaps
negligible versus $\sum\deg(q)$. For maximal $Q_{\rm out}$
the reciprocal sum is $\Theta(1)$ and pair-sums are
$\Theta(N)$, same order as capacity. Horn I-bis supplies
exactly such smallness for $Q_{\rm in}\cup Q_{\rm ram}$,
never for $Q_{\rm out}$. **Missing property:** provably
$\sum_{Q_{\rm out}^*}1/q=o((\log N)^{-2})$ (or equivalent
concentration of $N(q)\cap L'$ beyond CRT), which would
force union coverage $<|L'|$.

**Verdict:** Programme B, as pure bipartite-graph theory
on $G_N$, is refuted as a route to contradict $a(N)=0$:
its inequalities run the wrong way and admit covering
models. Any successful version must import an external
arithmetic input bounding $Q_{\rm out}^*$ itself.

Summary: (i) $1\le\deg_L\le6$ and $\deg_R\le2N/q$ give $|E|=\Theta(N/(\log N)^2)$ versus $\Theta(N)$ maximal capacity — no slack contradiction.
(ii) Hall/expansion and CRT codegrees fail without sparsity of $Q_{\rm out}^*$, which Horn I-bis gives only for $Q_{\rm in}\cup Q_{\rm ram}$.
(iii) The missing theorem is $\sum_{Q_{\rm out}^*}1/q=o((\log N)^{-2})$; degrees alone admit a fully covering abstract $G_N$.