# Theorem PD-1D-BV (A109905, Wave 9, Agent 3) — remaining analytic helpers

Throughout, $X \ge 3$, $k_1,k_2$ are fixed integers with $k_1 \le X$, and $Q_r$ is fixed.

## Lemma A (Divisor-sum bound)

**Claim.** For $D \ge 2$,
$$\sum_{d\le D}\frac{\mu^2(d)\,9^{\omega(d)}}{\varphi(d)}\;\le\;\prod_{p\le D}\Bigl(1+\frac{9}{p-1}\Bigr)\;\le\;\prod_{p\le D}\Bigl(1-\frac1p\Bigr)^{-9}\ll(\log D)^9 .$$

*Proof.* For squarefree $d$, $\omega(d)=\#\{p:p\mid d\}$ and $\varphi(d)=\prod_{p\mid d}(p-1)$, hence $9^{\omega(d)}/\varphi(d)=\prod_{p\mid d}\frac{9}{p-1}=:f(d)$, which is multiplicative with $f(p)=\frac{9}{p-1}$. Since $f\ge 0$ and every $p\mid d$ with $d\le D$ satisfies $p\le D$, the partial sum is at most the full Euler product over squarefree supports:
$$\sum_{d\le D}\mu^2(d)f(d)\;\le\;\prod_{p\le D}\Bigl(1+\frac{9}{p-1}\Bigr),$$
each factor $\bigl(1+\frac{9}{p-1}\bigr)$ being the sum of $f(p^e)$ over $e\in\{0,1\}$. Bernoulli's inequality $(1+t)^9\ge 1+9t$ ($t\ge0$), applied with $t=\frac1{p-1}$, yields
$$1+\frac{9}{p-1}\le\Bigl(1+\frac1{p-1}\Bigr)^9=\Bigl(\frac{p}{p-1}\Bigr)^9=\Bigl(1-\frac1p\Bigr)^{-9}.$$
By Mertens' theorem $\prod_{p\le D}(1-\frac1p)^{-1}=e^{\gamma}\log D\,(1+o(1))$, whose ninth power is $e^{9\gamma}(\log D)^9(1+o(1))\ll(\log D)^9$. $\square$

**The Cauchy–Schwarz factor.** With $D=X$, set $F_1^2:=\bigl(\sum_{d\le X}1\bigr)\bigl(\sum_{d\le X}\mu^2(d)9^{\omega(d)}/\varphi(k_1d)\bigr)$. For any $a,b$ one has $\varphi(ab)=\varphi(a)\varphi(b)\,g/\varphi(g)\ge\varphi(a)\varphi(b)$, $g=\gcd(a,b)$; so $\varphi(k_1d)\ge\varphi(k_1)\varphi(d)$ and, by Lemma A,
$$F_1^2\le X\,\varphi(k_1)^{-1}(\log X)^9 .$$
Thus $F_1\ll X^{1/2}\varphi(k_1)^{-1/2}(\log X)^{9/2}\le (k_1/\varphi(k_1))^{1/2}X^{1/2}(\log X)^{9/2}$. Since $k/\varphi(k)\ll\log\log k$ and $k_1\le X$,
$$F_1\ll X^{1/2}(\log X)^{1/2}(\log X)^{9/2}=X^{1/2}(\log X)^5 . \qquad\square$$

## Lemma B (Tail convergence)

Let $E[S_p]=1+\frac{1}{p(p-1)}$, $E[g_p]=1+\frac{3p-z_p-2}{p(p-1)^2}$ ($z_p\in\{0,2\}$), and $E[g_p']\le E[g_p]\bigl(1+\frac{1}{p(p-1)}\bigr)$. Set $b_p:=2\log E[S_p]-\log E[g_p']$. Since $\frac{3p-z_p-2}{p(p-1)^2}\le\frac{8}{p^2}$ for all $p\ge2$, and $\log(1+t)\le t$ for $t>-1$, we have $\log E[g_p']\le \frac{8}{p^2}+\frac{1}{p(p-1)}\le\frac{10}{p^2}$. Also $E[g_p']\ge1$ gives $\log E[g_p']\ge0$, while $2\log E[S_p]\le\frac{2}{p(p-1)}\le\frac{4}{p^2}$. Hence $|b_p|\le\frac{10}{p^2}$. Because $\sum_p p^{-2}<\infty$,
$$\Bigl|\sum_{p>p_r}b_p\Bigr|\le 10\sum_{p>p_r}\frac1{p^2}\longrightarrow 0\qquad(r\to\infty),$$
and therefore $\prod_{p>p_r}\frac{E[S_p]^2}{E[g_p']}=\exp\bigl(\sum_{p>p_r}b_p\bigr)\to1$. $\square$

## Lemma C (Small-value and $2K$-cutoff bounds)

Let $K=\lfloor(\log X)^2\rfloor$, $M=\lfloor K/Q_r\rfloor$, $z=X^{1/4}/(\log X)^{B/2}$.

1. $\#\{n\in[1,2K):a(n)>0\}\le 2K-1<2K\le 2(\log X)^2=o(X)$, since $(\log X)^2/X\to0$.
2. By the Wave-9 decomposition, the $n$ in the range are in bijection with their $P$-parts $P_n(k_i)$, so $\#\{n\in[2K,X]:P_n(k_i)\le z\}\le\lfloor z\rfloor+1\le z+1$. A union bound over $i=1,2$ gives at most $2z+2$. Finally $K\ge\frac12(\log X)^2$ for large $X$, so $M\ge\frac{(\log X)^2}{2Q_r}$ and
$$\frac{z}{X/M^2}\le \frac{X^{1/4}}{(\log X)^{B/2}}\cdot\frac{4Q_r^2(\log X)^4}{X}=X^{-3/4}(\log X)^{4-B/2}\,4Q_r^2\to0,$$
hence $2z+2=o(X/M^2)$. $\square$

## Summary
- Lemma A: Euler product + Bernoulli + Mertens give the $( \log X)^9$ bound, and $\varphi(k_1d)\ge\varphi(k_1)\varphi(d)$ turns it into $X^{1/2}(\log X)^5$.
- Lemma B: $|b_p|\le 10/p^2$ is summable, so the primorial-index product tends to $1$.
- Lemma C: $2K=o(X)$ trivially, and the two $P$-part events contribute $2z+2=o(X/M^2)$ since $zM^2/X\to0$.