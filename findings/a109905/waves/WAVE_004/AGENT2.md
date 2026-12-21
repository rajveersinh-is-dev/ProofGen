# Proof report — A109905 Wave 4, Agent 2

**Scope note.** I verify below the two analytic inputs (lower-bound count, sieve remainder) and the Brun computation in full. The final Horn-I / zero statements depend on project definitions (the "covering primes" of a zero $N$) that are not in the material given to me; I state them only with named hypotheses.

## 1. Local count and the lower bound $\Sigma_2(M)$

Let $M$ be odd, squarefree, $r=\omega(M)$, $p_r$ its largest prime. For odd $p$ the congruence $x^2\equiv A \pmod p$ has $\nu_p\in\{0,1,2\}$ solutions ($0$ if $A$ is a non-residue, $2$ if $A$ is a nonzero square, and $\nu_p=1$ when $p\mid A$, because then $x^2\equiv 0$ forces $x\equiv 0$). Hence
$$\Sigma_2(M)=\prod_{p\mid M}\Bigl(1-\frac{\nu_p}{p}\Bigr)\ \ge\ \prod_{p\mid M}\Bigl(1-\frac{2}{p}\Bigr)\ \ge\ \prod_{p\le p_r}\Bigl(1-\frac{2}{p}\Bigr)\ \ge\ \frac{c_0}{(\log p_r)^2}$$
with an absolute $c_0>0$ (all factors are positive for odd $p$). **Verified**: no hypothesis on $A$ (or on $A/\varphi(A)$) is needed; $p\mid A$ gives $\nu_p=1<2$ and only improves the factor.

## 2. The sieve remainder

For $d\mid M$ let $r_d$ be the discrepancy between the count of $e$ in an interval of length $L$ with $d\mid e^2-A$ and $\nu(d)L/d$, $\nu(d)=\prod_{p\mid d}\nu_p$. Each of the $\nu(d)$ residue classes contributes error $O(1)$, so $|r_d|\le \nu(d)\le 2^{\omega(d)}$ **($\nu(d)$, not $\nu(d)^2$: the discrepancy is per residue class, and there is no squaring anywhere).** Therefore at level $D$
$$|R|\le \sum_{d\mid M,\,d\le D}\nu(d)\le \sum_{d\le D}\mu^2(d)2^{\omega(d)}=\frac{1}{\zeta(2)}D\log D+O(D)\ll D\log D ,$$
using $\sum \mu^2(d)2^{\omega(d)}d^{-s}=\zeta(s)^2/\zeta(2s)$. **Verified.**

## 3. Main term versus remainder

Main term $\ge L\,\Sigma_2(M)\,f_2(s)$ with $s=5$; since $\beta_2\approx4.2665<5$, the cited fact $f_2(5)>0$ holds. With $D=p_r^{5}$ and $p_r\le 2r\log r$ ($r\ge2$):
$$L\,\frac{c_0f_2(5)}{(\log p_r)^2}\ \ge\ 2K\,p_r^{5}\log p_r^{5}\quad\Longrightarrow\quad L\ \ge\ K_5\,r^{5}(\log r)^{8}=K_5\,r^{s}(\log r)^{s+3}.$$
So $g_2(M;A)\le K r^{5}(\log r)^{8}$ for $r\ge2$ (the error is uniform in the interval, so it bounds the maximal gap), hence $g_2\le C_0r^{C}$ for every $C>5$ — **not** for $C=5$ exactly, and the case $M=1$ ($r=0$, $g_2=1$) needs a constant term: the theorem as stated fails at $r=0$.

## 4. Can a pure Brun sieve give $r^{C}$? No.

Truncating at $\omega(d)\le 2m-1$: main term $L\prod(1-\nu_p/p)\bigl(1-O(\sum_{\ell\ge2m}(2S)^\ell/\ell!)\bigr)$, $S=\sum_{p\mid M}1/p\le\log\log r+O(1)$; error $\le\sum_{\ell\le 2m}\binom r\ell 2^\ell\le \exp\bigl(2m(\log r+1)\bigr)$. Taking $2m=\lceil 2e(S+1)\rceil\asymp\log\log r$ makes the tail $\le 2^{-2m}$ but costs
$$g_2\ \ll\ \exp\bigl((2e+o(1))(\log r)(\log\log r)\bigr)=r^{(5.44+o(1))\log\log r}.$$
This is **not** $r^{C}$ for any fixed $C$ (the exponent grows like $5.44\log\log r$; a fixed truncation $2m=10$ stops working once $\log\log r>1.84$, $r\gtrsim400$). It is also far *better* than $\exp(cr/\log r)$, and better than the trivial induction bound $3^{r}$ ($g_2(Mp;A)\le 3g_2(M;A)$, base $g_2(p;A)\le3$). The pure sieve fails; only the $\beta$-sieve (dimension $2$, $s=5$) succeeds.

## 5. Conditional A109905 consequences

Assume **(H1)** the cited $\beta$-sieve input $f_2(5)>0$ (established above) and **(H2)** the project reduction $N/2\le g_2(M_{\mathrm{odd}};m^2+1)$ for a zero $N=2^am$, $m=N/2$. What I can check: for $A=m^2+1$ one always has $e=m$ good, since $\gcd(-1,M)=1$; and $M_{\mathrm{odd}}$ odd is as required. From (H2) plus §3, with $p_{r'}$ the largest prime of $M_{\mathrm{odd}}$, $r'\ge p_{r'}/(2\log p_{r'})$ and $N\le 2K p_{r'}^5(\log p_{r'})^3/32$, hence
$$p_{r'}\ \gg\ N^{1/5}/(\log N)^{3/5}.$$
The claimed $N^{1/5}/(\log N)^{6/5}$ is the same shape; the exact log-power depends on bookkeeping (using only $g_2\le C_0r^{5+\varepsilon}$ gives $p_{r'}\gg N^{1/(5+\varepsilon)}$). If $Q:=\max$ covering prime $=p_{r'}$, this is the "general zero" bound. **Horn I** ("all covering primes divide $N$" forces $N\le N_0$) is *not* consequence of the above alone: $p_{r'}\le M_{\mathrm{odd}}\le N$ is automatic, so Horn I needs extra structure I cannot check here, and I cannot read off $N_0$. The even/odd reduction (H2) is likewise definition-dependent; I verified only its consistency ($m$ good, $M_{\mathrm{odd}}$ odd), not the case split itself.

**Summary.** (i) Local counts and $\Sigma_2\ge c_0/(\log p_r)^2$ hold for all $A$; (ii) the error is $\nu(d)2^{\omega(d)}$, giving $\ll D\log D$; (iii) the $\beta$-sieve gives $g_2\ll r^5(\log r)^8$; (iv) pure Brun gives only $r^{(5.44+o(1))\log\log r}$; (v) $p_{r'}\gg N^{1/5}/(\log N)^{3/5}$ conditionally on (H1)+(H2), while Horn I remains unverified.