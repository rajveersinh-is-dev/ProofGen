# A109905 Wave 23 Agent 3: Uniform-in-$N$ $P_r$ for $P_N(k)=k(N-k)+1$, $1\le k\le\lfloor N/2\rfloor$

## 1. Route A: $\kappa=2$, zero character sums

Put $X=\lfloor N/2\rfloor$, $M=N^2/4+1$. The $P_N(k)$ are distinct and $\le M$. For odd $p$,
$$p\mid P_N(k)\iff (2k-N)^2\equiv N^2+4\pmod p,$$
so $\rho_N(p)\in\{0,1,2\}$ according as $N^2+4$ is a non-residue, $0$, or a residue mod $p$. Mod $2$, direct check gives $\rho_N(2)\le1$. Hence for **all** $N\ge2$ and all $p$,
$$\rho_N(p)\le 2.$$
For squarefree $d$, CRT gives $\#\{k\le X:d\mid P_N(k)\}=\rho_N(d)X/d+O(\rho_N(d))$ with $\rho_N(d)\le2^{\omega(d)}$. Take level $D=N^{1-\varepsilon}$, $\varepsilon=1/100$ fixed. The total error is $\ll\sum_{d\le D}2^{\omega(d)}\ll D\log D=o\!\left(X(\log z)^{-2}\right)$ for $z=D^{1/s}$ below. Also $\prod_{p<z}(1-\rho_N(p)/p)^{-1}\le\prod_{p<z}(1-2/p)^{-1}\ll(\log z)^2$: this is $\kappa=2$ dimension in the Halberstam–Richert sense. No character sum is ever taken; writing $\rho_N(p)=1+\chi_{N^2+4}(p)$ is never used.

## 2. Richert weights with $s=16$, $\alpha=1/2$

Let $s=\log D/\log z=16$, $y=D^{1/2}$ ($\alpha=\log y/\log D=1/2$), $z\le p<y$. For $t=\log p/\log D$, the $p$-sieved level is $s'=\log(D/p)/\log z=s(1-t)\in[8,15]$. **Cited (flagged) $\beta$-sieve table values:** $f_2(16)\ge0.82$, and $F_2(u)\le1.22$ for $u\ge8$ (Bombieri/Halberstam–Richert tables; not reproved here).

Use Richert weight, counted with multiplicity (the $e\ge2$ part costs $O(X/z)$, negligible):
$$w(k)=1-\frac1\lambda\sum_{\substack{z\le p<y\\ p\mid P_N(k)}}\Bigl(1-\frac{\log p}{\log y}\Bigr).$$
The weighted sum satisfies, with $V_z=\prod_{p<z}(1-\rho_N(p)/p)\gg(\log z)^{-2}$,
$$\sum_{k:(P_N(k),z)=1} w(k)\ \ge\ XV_z\Bigl[f_2(16)-\frac1\lambda\int_{1/16}^{1/2}\Bigl(1-\frac{t}{1/2}\Bigr)\frac{2}{t}F_2\!\bigl(16(1-t)\bigr)dt+o(1)\Bigr].$$
The integral without $F_2$ is exact:
$$\int_{1/16}^{1/2}(1-2t)\frac2t\,dt=2\bigl[\log 8-1+\tfrac18\bigr]=2.4089,$$
so with $F_2\le1.22$ it is $\le2.9388$. Choose $\lambda=3.8$: then $f_2-\lambda^{-1}(2.9388)\ge0.82-0.773=0.047>0$. Hence for $N\ge N_0$ (absolute, $\varepsilon$ fixed) some $k$ has $w(k)>0$.

If $w(k)>0$ then $\sum_{z\le p<y}(1-\log p/\log y)<\lambda$. Splitting prime factors (with multiplicity) into $p<y$ and $p\ge y$, and using $\prod p^{e_p}\le M$,
$$\Omega(P_N(k))<\lambda+\frac{\log M}{\log y}.$$
Here $\log M/\log y\to 2/(0.99\cdot\frac12)=4.0404\ldots$, so $<4.05$ for large $N$. Thus $\Omega<3.8+4.05=7.85$, i.e. $\Omega\le7$.

**Theorem (Route A).** *There is an absolute $N_0$ such that for every $N\ge N_0$ there exists $1\le k\le\lfloor N/2\rfloor$ with $\Omega(P_N(k))\le7$.* This is unconditional and uniform in $N$: $r=7$ is the smallest integer this verified parameter choice certifies (the unweighted $s=5$ sieve gives only $P_{10}$, and $f_2(5)>0$ is far too small for weights to reach $7$).

## 3. Route B: $\kappa=1$ cannot be rescued uniformly

Effective $\kappa=1$ would need $\sum_{p<z}\chi_{N^2+4}(p)\frac{\log p}{p}=O(1)$ for $z$ a power of $N$, uniformly in $N$. The conductor is $\asymp N^2$. Pólya–Vinogradov gives only $O(N\log N)$, trivial here. Burgess is nontrivial only for character sums of length $\gg (N^2)^{1/4+\delta}=N^{1/2+2\delta}$, whereas the sieve needs $z=N^{0.06}$ (indeed any $z=N^{c}$, $c<1/2$, is below threshold). The quadratic large sieve controls averages over moduli, permitting a sparse density-zero exceptional subsequence. Landau–Page/Siegel do not exclude, uniformly for all $N$, a Siegel zero or short-range bias making $\chi_{N^2+4}(p)=+1$ for most $p<z$, i.e. $\rho_N(p)\approx2$ and $\prod_{p<z}(1-\rho_N(p)/p)\asymp(\log z)^{-2}$. CRT already forces $\chi=+1$ for all $p\le c\log N$ on an infinite arithmetic progression of $N$, showing concrete bias mechanisms. No unconditional theorem presently prevents $\kappa=2$ behaviour at polynomial scale; hence no uniform $\kappa=1$ $P_3/P_4$ theorem is available. The $\kappa=2$ bound is the sharp uniform guarantee.

## 4. Verdict

Route A proves uniform $P_7$ with zero character-sum input, zero Siegel-zero dependence, and no $p\mid N$ loss. Improvement to $P_6$ would require flagged $\beta$-sieve values better than those cited above at every $(s,\alpha)$; it is not certified here.

**Summary:** W22's $P_3$ argument is invalid because $\sqrt{N^2+4}\gg z$ and $\chi$ can be biased on small primes.
Honestly, $\rho_N(p)\le2$ gives a zero-character-sum $\kappa=2$ level-$N^{0.99}$ sieve, and Richert weights ($s=16$, $\alpha=1/2$, $\lambda=3.8$) yield uniform $P_7$.
No unconditional Burgess/large-sieve/Siegel result rescues uniform $\kappa=1$; $P_7$ is the certified uniform theorem.