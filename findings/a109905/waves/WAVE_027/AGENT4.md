## Programme A Report — Project A109905, Wave 27, Agent 4: Congruence-Class Refinement of Theorem PD-1D-BV

### Statement
For every fixed $M\ge1$ and $r\in\mathbb Z$,
\[
\liminf_{X\to\infty}
\frac{\#\{n\le X:n\equiv r\pmod M,\ a(n)>0\}}{X/M}\ge \frac14 .
\]
No coprimality assumption on $(r,M)$ is needed.

### Adaptation of the proof
Use the Waves 6–9 argument with two fixed-parameter changes. First choose a primorial cutoff $R_0$, depending only on the fixed $M$ and prescribed $\varepsilon>0$, large enough that every prime divisor of $M$ satisfies $p\le R_0$ and the tail $p>R_0$ in the Paley–Zygmund ratio is within $\varepsilon$ of its limiting value. Keep $k=P_{R_0}^{\#}m\le(\log X)^2$; since $R_0$ and $M$ are fixed, the $m$-range still tends to infinity polylogarithmically and all fixed losses are $o(X/M)$.

Second, apply `paley_zygmund_card_biUnion_ge`, `linear_form_elim`, and `gcd_linear_form_elim` to $n\equiv r\pmod M$, a progression of length $X/M+O(1)$. For each fixed local modulus, Chinese-remainder equidistribution inside the progression gives the same compatible-residue proportions as unrestricted counting. The factor $1/M$ appears in both moments and cancels in $(\mathbb ES)^2/\mathbb E[S^2]$.

### Primes dividing $M$: no loss
If $p\mid M$, then $p\le R_0$, so $p\mid k$ for every $k$ used. In the polynomial form in PD-1D-BV, $p\mid k$ implies $P_n(k)\equiv1\pmod p$ for every $n$. Hence $p$ never divides the relevant values, and the $p$-local factors collapse to $\mathbb E[S_p]=\mathbb E[g_p]=1$, exactly the $R_0\to\infty$ normalization. Swallowing $\operatorname{rad}(M)$ into $P_{R_0}^{\#}$ therefore costs only a fixed constant.

- **$M=6,\ r=0$ ($n=6m$):** $k$ is a multiple of $6$, and $P_{6m}(6j)=36j(m-j)+1\equiv1$ modulo $2$ and $3$. The $2$- and $3$-factors are $1$ in the class containing $6,30,54$.
- **$M=2,\ r=1$ (odd $n$):** $k$ is even, so $P_n(k)$ is odd throughout the class; again the $2$-factor is $1$.
- **$M=4,\ r=0$ versus $r=2$:** both classes are even, $k$ is even, and $P_n(k)\equiv1\pmod2$ in both. The $2$-adic factor is $1$ for both; indeed it is also $1$ for $r=1,3$, because trivialization comes from $p\mid k$, not from $n\bmod4$.

### Bombieri–Vinogradov
The level remains $1/2-\varepsilon$. Write $d=\gcd(r,M)$, $n=dn'$, $M=dM'$, $r=dr'$, so $(r',M')=1$ (if $r=0$, take $d=M$, $M'=1$). Applying BV with modulus $M'q$ instead of $q$ introduces only the fixed factor $M'\le M$; after the usual logarithmic adjustment, $M'q$ is still in BV range. Rescaling by $d$ gives error $o(X/M)$. No new level loss or coprimality obstruction occurs.

Letting $\varepsilon>0$ be arbitrary yields relative density at least $1/4-\varepsilon$ eventually, hence $\liminf\ge1/4$.

### Is $25.0\%$ exceeded in any class?
No strict gain is obtained. Primes $p\le R_0$, including every $p\mid M$, are trivialized by $p\mid k$; primes $p>R_0$ equidistribute in the fixed progression and contribute the same tail product. Thus the limiting Paley–Zygmund constant is $1/4$ uniformly for every fixed $(M,r)$. A larger true density in a special class would require new input; it is neither asserted nor excluded here.

**Exact refined theorem:** for every fixed $M\ge1$ and $r\in\mathbb Z$, $\liminf_{X\to\infty}\#\{n\le X:n\equiv r\ (M),a(n)>0\}/(X/M)\ge1/4$.

Fixing $n\equiv r\pmod M$ costs only fixed primorial and BV constants.  
All $p\mid M$ are trivialized by $p\mid k$, so $6m$, odd $n$, and $0,2\bmod4$ all retain $25.0\%$.  
Uniformly in $(M,r)$, PD-1D-BV gives $\liminf\ge1/4$ in every fixed residue class.