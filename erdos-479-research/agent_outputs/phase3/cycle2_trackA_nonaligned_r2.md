# cycle2_trackA_nonaligned_r2.md
Model: `opencode/iceman-free`

[0m
> build · iceman-free
## Audit (Cycle 1)

- **Theorem A (Aurifeuillean, $k=2^{2^s}$)** [PROVED, conditional on factor existence]. Let $l\ge 3$ be an odd prime, $4^l+1=L_lR_l$, $L_l=2^l-2^{(l+1)/2}+1$, $R_l=2^l+2^{(l+1)/2}+1$, $\gcd(L_l,R_l)=1$. If primes $p\mid L_l$, $q\mid R_l$, $p,q\neq 5$, then $\operatorname{ord}_p(2)=\operatorname{ord}_q(2)=4l$ (since $2^{2l}\equiv -1\pmod p$, $4l\nmid 4$, and $2^{p-1}\equiv1\Rightarrow 4l\mid p-1$, similarly for $q$). For $n=2^s p q$, $n\ge 2^s$ gives the $2$-adic condition, and $pq\equiv 1\pmod{4l}$ yields $2^{n-2^s}=2^{2^s(pq-1)}\equiv1\pmod{p,q}$, hence $n\in A(2^{2^s})$, $\omega_o(n)=2$. The unconditional existence of such a prime pair $(p,q)$ for every (or infinitely many) $l$ is [OPEN/OBSTRUCTED] (Zsigmondy gives a primitive divisor of $2^{4l}-1$ in $4^l+1$, but not one in each Aurifeuillean factor).

- **Theorem B (prime-power lift)** [PROVED]. For odd prime $p$, $e\ge1$, $M\ge1$, $p^e\mid 2^{M p^e}-k \Leftrightarrow (p\mid 2^M-k)\wedge (p^e\mid k^{p-1}-1)$. Proof: $(\Rightarrow)$ reducing mod $p$ gives $2^M\equiv k\pmod p$; also $k\equiv (2^{p^e})^M\pmod{p^e}$ and $(2^{p-1})^{p^e}\equiv1\pmod{p^e}$ (LTE), hence $k^{p-1}\equiv1\pmod{p^e}$. $(\Leftarrow)$ from $p\mid2^M-k$, $(2^M)^{p^e}\equiv k^{p^e}\pmod{p^{e+1}}$; from $p^e\mid k^{p-1}-1$ and $p^e-1=(p-1)(1+\cdots+p^{e-1})$, $k^{p^e}\equiv k\pmod{p^e}$.

- **Theorem C (aligned outside-support finiteness)** [PROVED]. Assume $k\notin\{0,-1\}\cup\{2^i:i\ge0\}$, $S$ finite, and $n=MQ\in A(k)$ with $\operatorname{rad}(M)\subseteq S\cup\{2\}$, $Q$ odd, $\gcd(M,Q)=1$, and $\operatorname{ord}_p(2)\mid Q-1$ for all $p\mid Q$. For odd $r^e\|M$, Theorem B (applied to $r^e\mid 2^{MQ}-k$) gives $r^e\mid k^{r-1}-1$, finite since $k\neq\pm1$; for $2^a\|M$, $2^a\mid k$ (as $2^{MQ}$ is a larger $2$-power unless trivial). Thus $M$ lies in a finite set $\mathcal M(S,k)$. For any $p\mid Q$, alignment gives $2^{MQ}\equiv2^M\pmod p$, hence $p\mid 2^M-k\neq0$; and for $p^b\|Q$, Theorem B gives $p^b\mid k^{p-1}-1$. Therefore $Q$ is bounded over $\mathcal M(S,k)$, and the whole set is finite.

## Q1: Peel-off lemma

[PROVED] **Peel-off.** Under the Theorem C hypotheses except only that some (not necessarily all) odd prime $p\mid Q$ satisfies $\operatorname{ord}_p(2)\mid Q-1$: then $2^Q\equiv2\pmod p$, so $p\mid 2^{MQ}-k$ implies $p\mid 2^M-k$. Since $M\in\mathcal M(S,k)$ (bounded by Theorem B, same argument), $p$ belongs to the finite set $\bigcup_{M\in\mathcal M(S,k)}\operatorname{primeFactors}(2^M-k)$. This peels aligned primes but does not bound non-aligned cofactor primes of $Q$.

## Q2: Non-aligned two-prime case

Let $n=Mp^bq^c\in A(k)$ ($k$ in the remaining non-exceptional classes), with $d_p=\operatorname{ord}_p(2)\nmid(q^c-1)$, $d_q=\operatorname{ord}_q(2)\nmid(p^b-1)$. Since $x^{p^b}\equiv x\pmod p$, the local conditions are exactly
\[2^{M q^c}\equiv k\pmod p,\quad 2^{M p^b}\equiv k\pmod q,\qquad p^b\mid k^{p-1}-1,\ q^c\mid k^{q-1}-1\]
(and $2$-adic/$M$-adic constraints on $M$). This is coupled, non-multiplicative in the exponents ($q^c$ mod $d_p$ interacts with $p$).

- **$A_{=2}(2^i)$, $\omega_o(i)\ge2$ (e.g. $i=15$)** [OPEN/OBSTRUCTED]. For $k=2^i$, $M=2^i$, the conditions become $d_p\mid 2^i(q^c-1)$-type reduction to $2^{2^i q^c-i}\equiv1\pmod p$ and $d_p\mid i(p-1)$ (from $p\mid 2^{i(p-1)}-1$). An equal-order Aurifeuillean family would require a factorization of $2^{m}+1$ (or similar) producing primes $p,q$ with common $d$ containing the odd part of $i$ while simultaneously forcing $q^c\equiv 2^{i-2^i q^c}\pmod d$-compatible alignment; the $i=2^s$ case succeeds only because $d=4l$ has odd part $l$ independent of $i$ and $q\equiv1\pmod{4l}$ is Aurifeuillean-forced. For general odd factors of $i$ no analogous split-factor congruence is known [HEURISTIC obstruction].

- **$A_{=2}(-2^i)$** [OPEN/OBSTRUCTED]. Needs $2^{2^i q^c-i}\equiv -1\pmod p$, i.e. a prescribed half-order/anti-alignment condition, incompatible with the same Aurifeuillean $pq\equiv1\pmod d$ mechanism.

- **Generic $k$ barrier** [OPEN/OBSTRUCTED]. Finiteness would require an effective upper bound for coupled exponential congruences $2^{M q^c}\equiv k\pmod p$, $2^{M p^b}\equiv k\pmod q$ (a two-prime ABC/Diophantine-exponential problem beyond Baker/Stewart--Yu in this coupled form). Infinitude would require producing infinitely many prime pairs with prescribed multiplicative orders and simultaneous discrete-log values (stronger than Artin-conjecture/Wieferich-type existence, with no density theorem available). Neither direction is currently reachable by standard tools.
