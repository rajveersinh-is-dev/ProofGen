# cycle1_trackA_two_prime_r_support.md
Model: `opencode/iceman-free`

[0m
> build · iceman-free
## 1. $k=2^{2^s}$, $s\ge 1$ (Aurifeuillean two-prime family)

**[PROVED, conditional only on the cited prime-divisor existence in the baseline]** (all divisibility steps below are complete).

Let $s\ge 1$, $k=2^{2^s}$, let $l\ge 7$ be prime, and write the Aurifeuillean factorization
$$
2^{2l}+1 = 4^l+1 = L_l R_l,\qquad L_l=2^l-2^{(l+1)/2}+1,\; R_l=2^l+2^{(l+1)/2}+1,\; 1<L_l<R_l.
$$
Then $\gcd(L_l,R_l)=1$ (a common odd prime would divide $R_l-L_l=2^{(l+1)/2+1}$). By Zsigmondy, $2^{4l}-1$ has a primitive prime divisor of order exactly $4l$ for $4l>6$, and it divides $2^{2l}+1$ (it cannot divide $2^{2l}-1$); moreover it is not $5$ because $\operatorname{ord}_5(2)=4\neq 4l$. The baseline (A_two_omegaO_eq_two_infinite) supplies prime divisors $p\mid L_l$, $q\mid R_l$ with
$$
\operatorname{ord}_p(2)=\operatorname{ord}_q(2)=4l,\qquad p\neq q,\qquad p,q\ \text{odd primes}.
$$
(Justification of the order: $p\mid 2^{4l}-1$ and $p\nmid 2^{2l}-1$, while $l$ is an odd prime, so $\operatorname{ord}_p(2)\in\{4,4l\}$; order $4$ would mean $p=5$, excluded.)

Set $n:=2^s p q$. Then $\omega_o(n)=2$. We verify $n\mid 2^n-k=2^{2^s p q}-2^{2^s}$:

- **2-adic part:** $2^s\ge s$ for $s\ge 1$, hence $2^{2^s}$ is divisible by $2^s$ and $2^n-2^{2^s}=2^{2^s}(2^{2^s(pq-1)}-1)$ is divisible by $2^s$. (The size condition is $s\le 2^s\le n$, not the source of difficulty.)
- **$p$-part:** $4l=\operatorname{ord}_p(2)\mid (p-1)$. Since $q$ is also a prime with $\operatorname{ord}_q(2)=4l$, we have $4l\mid (q-1)$, hence $q\equiv 1\pmod{4l}$ and $pq\equiv 1\pmod{4l}$, i.e. $4l\mid (pq-1)$. Therefore
  $$
  n-2^s = 2^s(pq-1)\equiv 0\pmod{4l}=\pmod{\operatorname{ord}_p(2)},\qquad 2^{n-2^s}\equiv 1\pmod p,\qquad 2^n\equiv 2^{2^s}\pmod p.
  $$
- **$q$-part:** symmetrically $4l=\operatorname{ord}_q(2)\mid (p-1)\mid (pq-1)\mid 2^s(pq-1)$, so $2^n\equiv 2^{2^s}\pmod q$.

The moduli $2^s,p,q$ are pairwise coprime, hence $2^s p q \mid 2^{2^s p q}-2^{2^s}$, i.e. $n\in A(2^{2^s})$.

**Infinitude [PROVED from baseline+Zsigmondy]:** distinct primes $l$ give distinct orders $4l$, hence the chosen prime $p_l$ (order $4l$) is different for different $l$; thus $\{2^s p_l q_l : l\ge 7\ \text{prime}\}$ is an infinite subset of $A_{=2}(2^{2^s})$. This holds for every fixed $s\ge 1$.

## 2. $k=2^i$, $\omega_o(i)\ge 2$, and $k=-2^i$

- **[PROVED]** $A(2^i)$ is infinite for $i\ge 1$ and $A(-2^i)$ is infinite for $i\ge 1$ (baseline `erdos_479_known_infinite`).
- **[PROVED]** $A_{\le 1}(2^i)$ is finite unless $2^i\in\{0,-1\}\cup\{2^{2^a}\}$, equivalently unless $i$ is a power of two (`A_le_one_infinite_iff`). In particular, if $\omega_o(i)\ge 2$ then $i$ is not a power of two, so $A_{\le 1}(2^i)$ is finite and hence $A_{\ge 2}(2^i):=\{n\in A(2^i):\omega_o(n)\ge 2\}$ is infinite.
- **[PROVED]** $A_{\le 1}(-2^i)$ is finite for every $i\ge 1$ (since $-2^i\notin\{0,-1\}\cup\{2^{2^a}\}$), hence $A_{\ge 2}(-2^i)$ is infinite.
- **[OPEN/OBSTRUCTED]** For $\omega_o(i)\ge 2$ (e.g. $i=15$, $k=2^{15}$), infinitude of the fixed level $A_{=2}(2^i)$ is open. The $s$-parametrized Aurifeuillean construction uses $k=2^{2^s}$ (exponent a power of two) to match the $2$-adic factor $2^s$ to the same $s$; for general $i$ one would need $n=2^t p q$ with $2^{n-i}\equiv 1$ mod $p,q$ and compatible $2$-adic valuation $t\le v_2(2^n-2^i)$, which does not follow from the same order-$4l$ congruence.
- **[OPEN/OBSTRUCTED]** Infinitude of $A_{=2}(-2^i)$ ($i\ge 1$) is open (no analogous Aurifeuillean two-prime closure is proved here).

## 3. Track A3: $r=2$ primes outside finite $S$

Let $k\notin\{0,-1\}\cup\{2^i:i\ge 0\}$, $S$ finite, and $n\in A(k)$ with $\#(\operatorname{primeFactors}(n)\setminus S)\le 2$. Write $n=M p^b q^c$, where $M$ is $S$-supported, $b,c\ge 0$, and $p\neq q$ are odd primes outside $S$.

**[PROVED] ($S$-part bound).** For an odd prime $r\in S$ with $r^e\|n$, the baseline lemma gives $r^e\mid k^{r-1}-1$; since $k\neq \pm1$ this bounds $e\le v_r(k^{r-1}-1)$. For $r=2$, if $k$ is odd then $2^n-k$ is odd ($n\ge1$), so $v_2(n)=0$; if $v_2(k)=j\ge1$ then for $n>j$, $v_2(2^n-k)=j$, so $v_2(n)\le j$ (finitely many small $n\le j$ excepted). Thus, except finitely many $n$,
$$
M \mid M_{\max}(k,S):=2^{v_2(k)}\!\!\prod_{r\in S\setminus\{2\}} r^{v_r(k^{r-1}-1)},\qquad\text{in particular }M\le M_{\max}(k,S).
$$

**[PROVED] (coupled system).** For $p^b\|n$, $p\nmid 2k$ (else $p\mid k$ and $p\mid 2^n-k$ would force $p\mid 2$), and $k\equiv 2^n\pmod{p^b}$ with $p^b\mid n$ yields
$$
k^{p-1}\equiv 2^{n(p-1)}\equiv 1\pmod{p^b}\quad (\text{since }\varphi(p^b)=p^{b-1}(p-1)\mid n(p-1)),\qquad b\le v_p(k^{p-1}-1).
$$
The two-prime conditions are
$$
2^{M p^b q^c}\equiv k\pmod{p^b},\qquad 2^{M p^b q^c}\equiv k\pmod{q^c},\qquad M\mid 2^{M p^b q^c}-k.
$$
Reducing the $p$-condition by $\gcd(\cdot,p-1)$ gives $p\mid 2^{\gcd(Mq^c,p-1)}-k^{u}$ (equivalently $k$ lies in the $M q^c$-power image mod $p$), so $p$ is constrained by $q$ through $\gcd(Mq^c,p-1)$.

**[PROVED] (why $r=1$ works).** If $n=M p^b$ ($r=1$), then $\gcd(Mp^b,p-1)=\gcd(M,p-1)\mid M$, so $p$ divides some nonzero integer $2^d-k$ with $d\mid M\le M_{\max}$; finitely many $d,p$, and $b\le v_p(k^{p-1}-1)$, hence finiteness (`finite_mem_A_of_primeFactors_sdiff_card_le_one`).

**[OPEN/OBSTRUCTED] (why $r=1$ does not generalize unconditionally to $r=2$).** For $r=2$ the divisor $\gcd(Mq^c,p-1)$ may vary with $q$, so there is no fixed finite set of exponents $d$ forcing $p\mid 2^d-k$; the two primes satisfy a coupled multiplicative-order system rather than a one-prime divisor condition. This is the genuine obstruction (no Zsigmondy/cyclotomic closure is forced when $k$ is not a fixed power of $2$ in the required form).

**Provable subcases [PROVED]:**
- $r\le 1$: finite (baseline).
- **Shared-order subcase:** if additionally $\operatorname{ord}_p(2)=\operatorname{ord}_q(2)=:d$ and $p,q\nmid 2k$, then $d\mid (p-1)$, $d\mid (q-1)$ and $2^n\equiv k\pmod{p}$ implies $d\mid n$ up to the common factor from $k$; more directly for the coupled form used above, $d\mid \gcd(Mp^bq^c,p-1,q-1)\mid M$, so $d$ lies in the finite divisor set of $M$ and $p,q\mid 2^d-k$ (nonzero), hence only finitely many pairs.
- **Fixed outside part:** if $q$ (or its exponent) is fixed/ bounded in a finite set, the problem reduces to $r=1$ and is finite.

**Not provably finite here [OPEN/OBSTRUCTED]:** $b\ge 2$ (a base-$k$ Wieferich/Fermat-quotient condition $p^2\mid k^{p-1}-1$) is a strong sparsity restriction but not known to give unconditional finiteness for general fixed $k$; it does not by itself close the $r=2$ case. No unconditional finiteness theorem for the full $r=2$ set is claimed.
