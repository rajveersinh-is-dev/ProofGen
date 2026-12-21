# A109905 · Wave 5 · Agent 2

**Exact dimension-2 β-sieve lower bound f₂(5) > 0 and Theorem J2 audit**

*Status labels used below: **[A]** exact algebra checked by hand in this report; **[S]** standard published fact; **[P]** project-recorded, not re-verified here; **[D]** depends on a definition that must be checked.*

## 1. Theorem J2, as recorded in Wave 4 [P]

For every odd squarefree $M$ with $r=\omega(M)\ge 2$ and every $A\in\mathbb Z$,
$$g_2(M;A)\;\le\; K\,r^{5}(\log r)^{8},$$
where $g_2$ is the dimension-2 count: the maximal length $L$ of a run of consecutive integers $d$ such that every odd prime divisor of $A-d^{2}$ is sifted by $M$. This is the Halberstam–Richert / Diamond–Halberstam–Richert β-sieve bound at $s=\log L/\log r=5$, in dimension $\kappa=2$ (the polynomial $d\mapsto A-d^2$ has two roots mod every odd $p$, so $\omega(p)=2$).

## 2. The DHR system and $f_2(5)>0$ [S]

The β-sieve is governed by the pair $(F_\kappa,f_\kappa)$ of continuous functions solving the DHR delay–differential (Volterra) system with initial data on $0<s\le 2$ and kernel $t^{\kappa-1}/\Gamma(\kappa)$. For $\kappa=1$ the system has the classical closed form $F(s)=2e^{\gamma}/s$ on $0<s\le 3$ and $f(s)=2e^{\gamma}\log(s-1)/s$ on $2\le s\le 4$, continued by the standard recursion, with $\beta_1=2$ the right end of the zero interval of $f$. For general $\kappa$ the same scheme defines $F_\kappa,f_\kappa$; the facts used here are standard: $F_\kappa>0$ on $(0,\infty)$, $F_\kappa(s)\to1$, $f_\kappa=0$ on $(0,\beta_\kappa]$, $f_\kappa>0$ on $(\beta_\kappa,\infty)$, and $\beta_\kappa$ is the first zero of $f_\kappa$.

Numerically $\beta_2=4.2665\ldots$ (the prompt quotes $4.2664\ldots$; the two agree to three decimals and differ in the fourth, so at least one is a truncation. **I have not recomputed the root and mark every decimal after $4.266$ as unverified.**) What the argument needs is only the strict inequality $5>\beta_2$, which holds with margin $\approx0.7335$ regardless of the last decimals. Since $f_2$ is positive to the right of its first zero, $f_2(5)>0$ unconditionally. I do not reproduce the exact DHR integrals from memory: they should be copied verbatim from DHR §6.1 (or IK Thm 11.12) before being cited in a proof file.

## 3. The two reductions [A], with one [D]

Write $d=N-2k$, $k=0,\dots,N-1$. Then $N^2+4-d^2=4\,(k(N-k)+1)$, so the odd-prime content of $P_N(k)$ is that of $k(N-k)+1$, and for odd $q$: $q\mid P_N(k)\iff d^2\equiv N^2+4 \pmod q$.

**Even $N=2m$: exact, no congruence classes.** $d=2e$ with $e=m-k$. The full run is $[-m+1,m]$; restricting to $0\le e\le m-1$ gives $m$ consecutive integers, and (as $4$ is invertible mod $q$) $4e^2\equiv4(m^2+1)\iff e^2\equiv m^2+1$. Here $A=m^2+1$ is an actual integer and $A-e^2=m^2+1-e^2$ identically, so the odd prime divisors match exactly and $m=N/2\le g_2(M_{\text{odd}};m^2+1)$.

**Odd $N=2m+1$: exact mod $M_{\text{odd}}$.** $d=2e+1$, $0\le e\le m-1$, so $(2e+1)^2\equiv N^2+4\iff (e+\tfrac12)^2\equiv A:=\tfrac{N^2+4}{4}$. Let $c=2^{-1}\bmod M_{\text{odd}}$ and $e'=e+c$ (as an integer, not reduced). For every odd $q\mid M_{\text{odd}}$, $e'\equiv e+\tfrac12\pmod q$, hence $q\mid A-e'^2\iff q\mid N^2+4-d^2$. As $e$ runs over $[0,m-1]$, $e'$ runs over the consecutive integers $[c,c+m-1]$: the run length $m$ is preserved exactly, and $m=\lfloor N/2\rfloor$ in both parities, so the exponent bookkeeping is parity-independent. **[D]** For $q\nmid M_{\text{odd}}$ the value $A-e'^2$ is uncontrolled, and for odd $N$, $(N^2+4)/4$ is not an integer, so the implication "all odd prime divisors lie in $P$" needs $g_2$ to be defined on residue classes mod $M_{\text{odd}}$, or a size bound excluding $q\nmid M_{\text{odd}}$. This must be checked against the Wave-4 definition of $g_2$ before J2 is invoked.

## 4. Horn I and max $Q$ [P]

J2 gives $N\le K r^5(\log r)^8$, i.e. $r\gtrsim N^{1/5}/(\log N)^{8/5}$. The recorded shapes are Horn I, $N\le 2K(\log_2 N)^5(\log\log_2 N)^8$ (a finite window, since $N$ outgrows every fixed power of $\log N$), and $\max Q\gg N^{1/5}/(\log N)^{3/5}$. The latter's log-power $3/5$ is weaker than the $8/5$ that J2 alone yields, so it must come from the complementary horn or a sharper Mertens product estimate, not from J2 alone; the exponent bookkeeping needs re-derivation.

## Summary

1. $s=5>\beta_2\approx4.2665$ gives $f_2(5)>0$ unconditionally; the exact decimals of $\beta_2$ are unverified here.
2. The even-$N$ reduction is exact; the odd-$N$ shift $e\mapsto e+2^{-1}$ preserves run length exactly, with a definitional caveat for primes outside $M_{\text{odd}}$.
3. J2 is recorded, not re-proved; the Horn I and $\max Q$ exponent shapes are consistent in role but not derivable from J2 alone.