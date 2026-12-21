# Theorem J2-Brun (OEIS A109905, Wave 10, Agent 3)

*Self-contained derivation resolving the two Wave 9 flags. Hand-checked; no black-box displays are cited.*

**Conventions.** $M$ odd, squarefree; $d$ always squarefree; $\nu(d)=\omega(d)$; $\tau(d)$ the divisor count; $\rho(q)=\#\{e\bmod q: e^2\equiv A\}$, $\rho(d)=\prod_{q\mid d}\rho(q)$ by CRT.

## Part 1 (Flag 2): $|r_d|\le 2^{\nu(d)}$

For an odd prime $q$, $x^2\equiv A \pmod q$ has $0$, $1$ (if $q\mid A$) or $2$ solutions, so $\rho(q)\in\{0,1,2\}$, hence by CRT $\rho(d)\le 2^{\nu(d)}$. Write $L=md+\text{rem}$, $0\le \text{rem}<d$. Split $I$ into $m$ complete residue blocks mod $d$ plus a partial block of length $\text{rem}$. Each complete block contains exactly $\rho(d)$ solutions of $d\mid A-e^2$; the partial block contains some integer $c\in[0,\rho(d)]$. Thus $A_d=m\rho(d)+c$ and
$$r_d=A_d-\tfrac{\rho(d)}{d}L=c-\rho(d)\tfrac{\text{rem}}{d},\quad\text{so}\quad -\rho(d)<r_d<\rho(d),\qquad |r_d|\le \rho(d)\le 2^{\nu(d)}.$$
Summing: for squarefree $d$, $\tau(d)=\prod_{q\mid d}(1+1)=2^{\nu(d)}$ **exactly**, so $\sum_{d\le D}2^{\nu(d)}\le \sum_{d\le D}\tau(d)=D\log D+(2\gamma-1)D+O(\sqrt D)$ (Dirichlet). The prompt's "$\le D(\log D+1)$" holds only for large $D$; the display above is the sharp form.

## Part 2 (Flag 1)

$P_1,\dots,P_J$ disjoint, covering $P(z)$; $d=\prod d_j$, $d_j\mid P_j$; $S_j=\sum_{i\le j}\nu(d_i)$; $t_j=2b-1+2(j-1)$ (odd, increasing by $2$); $\chi^-(d)=1$ iff $S_j\le t_j$ for all $j$. Put $t_0=-1$, $S_0=0$.

**(a) Combinatorial inequality.** For $g=\gcd(n,P(z))$: $\sum_{d\mid g}\mu(d)\chi^-(d)\le \mathbf 1_{g=1}$.
If $g=1$ only $d=1$ contributes: $1$. If $g>1$, $\sum_{d\mid g}\mu(d)=0$, so the sum equals $-\sum_j\sum_{\text{first failing }j}\mu(d)$. First-failing means $S_{j-1}\le t_{j-1}$, $S_j\ge t_j+1$. Split $d=a\,d_j\,e$ and set $n_j=\nu(g_j)$, $K=t_j+1-S_{j-1}(a)$. Since $\sum_{e\mid g_{>j}}\mu(e)=\mathbf 1_{g_{>j}=1}$ and $\sum_{k\ge K}(-1)^k\binom{n_j}{k}=(-1)^K\binom{n_j-1}{K-1}$ (for $1\le K\le n_j$, else $0$), the sign is $\mu(a)(-1)^K=(-1)^{S_{j-1}+K}=(-1)^{t_j+1}=+1$, as $t_j$ is odd. Each inner sum is $\ge 0$. *(Correction: the inequality is for the sum, not termwise; $\mu(1)\chi^-(1)=1$.)*

**(b) Error term.** $V(z)=\prod_{q\mid P(z)}(1-\rho(q)/q)=\sum_{d\mid P}\mu(d)\rho(d)/d$, so
$$E_-:=\sum_{d\mid P}\mu(d)\chi^-(d)\tfrac{\rho(d)}{d}-V(z)=-\sum_j T_j .$$
With $X_j=\sum_{q\in P_j}\rho(q)/q$, repeating the split and using $\sum_{\nu(d_j)=k}\rho(d_j)/d_j\le X_j^k/k!$:
$$0\le T_j\le \prod_{i>j}(1+X_i)\cdot\sum_a\tfrac{\rho(a)}{a}\cdot\tfrac{X_j^K}{K!}\le\prod_{i>j}(1+X_i)\cdot\bigl(\textstyle\sum_{i\le j}X_i\bigr)^{t_j+1}/(t_j+1)!,$$
the last step reading the full coefficient $[x^{t_j+1}]\prod_{i\le j}e^{X_i x}$. Hence
$$E_-\le\sum_{j=1}^J\frac{(\sum_{i\le j}X_i)^{t_j+1}}{(t_j+1)!}\prod_{i>j}(1+X_i).$$

**(c) Check at $(b,\delta)=(2,\tfrac14)$.** Honest caveat: if only each $X_j\le 2\delta+\varepsilon$ is assumed, then $\sum_i X_i\le J(2\delta+\varepsilon)$ and $\prod(1+X_i)\le e^{J(2\delta+\varepsilon)}$; already at $J=20$ the crude bound exceeds $1/2$. With the standard *total-mass* hypothesis $\sum_{i=1}^J X_i\le 2\delta+\varepsilon$, we get $\sum_{i\le j}X_i\le 0.5$ and $\prod_{i>j}(1+X_i)\le e^{0.5}$, so with $t_j+1=2j+2$:
$$E_-\le e^{0.5}\Bigl[\tfrac{0.5^4}{4!}+\tfrac{0.5^6}{6!}+\tfrac{0.5^8}{8!}+\dots\Bigr]<1.649\cdot 0.00263<0.005<\tfrac12 .$$

**Summary.** (1) $|r_d|\le\rho(d)\le 2^{\nu(d)}=\tau(d)$ for squarefree $d$, giving $\sum_{d\le D}|r_d|\le D\log D+O(D)$. (2) The lower-sieve sum obeys $\sum_{d\mid g}\mu(d)\chi^-(d)\le\mathbf 1_{g=1}$ because every first-failing partial sum has sign $(-1)^{t_j+1}=+1$. (3) Consequently $E_-\le\sum_j(\sum_{i\le j}X_i)^{t_j+1}/(t_j+1)!\prod_{i>j}(1+X_i)<1/2$ at $(2,\tfrac14)$ under total mass $\le\tfrac12$; the per-set hypothesis alone does not suffice.