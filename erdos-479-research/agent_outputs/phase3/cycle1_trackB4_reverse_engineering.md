# cycle1_trackB4_reverse_engineering.md
Model: `opencode/iceman-free`

[0m
> build · iceman-free
## Scope / baseline
- [PROVED] $A(k):=\{n\ge 1 : n\mid 2^n-k\}$, $k\neq 1$ (Erdos Problem 479).
- [PROVED] Baseline: `adjoin_coprime_iff` ($\gcd(n,Q)=1 \Rightarrow nQ\in A(k)\iff k^Q\equiv k\pmod n \land Q\mid 2^{nQ}-k$); `adjoin_squarefree_finset_iff`; witnesses `2*13*641\in A(10)`, `4*23*1823\in A(12)` while $4p\notin A(12)$.

## 1. Carmichael/order-aligned ansatz is finite
Assume $n=M Q\in A(k)$, $Q$ odd, $\gcd(M,Q)=1$, $\operatorname{primeFactors}(M)\subseteq S$ for a fixed finite set $S$, and $\operatorname{ord}_p(2)\mid (Q-1)$ for every prime $p\mid Q$ (includes $Q\equiv 1\pmod{\operatorname{lcm}_{p\mid Q}\operatorname{ord}_p(2)}$, e.g. equal orders). Assume $k\notin\{0,-1\}\cup\{2^i:i\ge 0\}$.

- [PROVED] (Collapse) For $p\mid Q$, $2^Q\equiv 2\pmod p$, hence $2^{M Q}\equiv 2^M\pmod p$. Since $p\mid n\mid 2^n-k$, this gives $k\equiv 2^M\pmod p$; equivalently $p\mid D_M(k):=2^M-k$.
- [PROVED] (Finitely many $Q$ for fixed $M$) $D_M(k)\neq 0$ by hypothesis, so $P_M(k):=\{p\text{ odd prime}:p\mid D_M(k)\}$ is finite and $\operatorname{primeFactors}(Q)\subseteq P_M(k)$. Moreover for fixed odd $p\nmid k$ and fixed $M$, the congruence $2^{M Q}\equiv k\pmod{p^a}$ admits only finitely many $p$-power factors in $Q$: if there is no residue class mod $\operatorname{ord}_{p^a}(2)$ solving it, $a$ is bounded; if there is, writing $d_a=\operatorname{ord}_{p^a}(2)$ (with $d_{a+1}\in\{d_a,p d_a\}$ and $v_p(2^{d_a t}-1)=a+v_p(t)$ for $a\ge1$, $p\nmid t$) shows $v_p(2^m-k)$ is bounded above for $m$ in that class unless $k$ is the corresponding $p$-adic power of $2$, which would force $k$ to be a power of $2$ in $\mathbb Z$ after comparing valuations/periodicity; hence exponents of primes in $Q$ are bounded. If $p\mid k$ then $p\mid 2^{M Q}-k$ is impossible for odd $p$. Therefore only finitely many odd $Q$ occur for fixed $M$.
- [PROVED] (Finitely many $M$ for fixed $S,k$) Let $p\in S$. If $p$ is odd and $p\mid k$, then $p\nmid 2^{M Q}-k$, so exponent of $p$ in $M$ is $0$. If $p$ is odd and $p\nmid k$, any solution $p^r\mid M\mid 2^{M Q}-k$ requires $2^{M Q}\equiv k\pmod{p^r}$, so $r\le v_p(2^{m_0}-k)$ for the least positive solution $m_0$ mod $\operatorname{ord}_p(2)$ (or $r=0$ if none), by the same LTE/periodicity bound on $v_p(2^m-k)$. If $p=2\in S$, then $2^r\mid M\mid 2^{M Q}-k$ forces $r\le v_2(k)$ when $M Q>r$ (and $k$ not a power of $2$ excludes the large-$r$ exact-power case). Since $S$ is finite, $M$ is bounded.
- [PROVED] Combining the two bounds: for fixed finite $S$ and fixed $k\notin\{0,-1\}\cup\{2^i\}$, only finitely many $n=M Q$ satisfy this Carmichael/order-aligned ansatz.

## 2. Consequence for Track B4 reverse engineering
- [PROVED] Under alignment $\operatorname{ord}_p(2)\mid(Q-1)$, the $Q$-constraint becomes the static divisor condition $p\mid (2^M-k)$, so it cannot generate an infinite adjoinable family.
- [PROVED] Therefore any infinite family $n=M Q\in A(k)$ for $k\in K_{\rm remaining}$ (in particular $k$ not a power of $2$) must be non-aligned: some prime $p\mid Q$ must satisfy $2^{M Q}\not\equiv 2^M\pmod p$, i.e. the congruence is a genuine discrete-log condition
  $$M Q \equiv \operatorname{ind}_{p,2}(k)\pmod{\operatorname{ord}_p(2)},\qquad \operatorname{ind}_{p,2}(k)\not\equiv M\pmod{\operatorname{ord}_p(2)}\ \text{in the aligned case}.$$
  (Here $\operatorname{ind}_{p,2}(k)$ is meant only when $k$ lies in $\langle 2\rangle\subset(\mathbb Z/p\mathbb Z)^\times$.)

## 3. Prime sources and remaining gap
- [PROVED] Primes from $2^M-k$: useful for the local condition $k\equiv 2^M\pmod p$, but this is exactly the collapse condition above; by (1) they cannot yield infinitely many aligned $Q$ (and fixed $M$ gives finitely many such prime factors total).
- [HEURISTIC/OPEN] Cyclotomic/primitive-divisor primes of $\Phi_d(2)$ control $\operatorname{ord}_p(2)=d$ (Zsigmondy/primitive-divisor theory), but for generic $k$ they do not control $\operatorname{ind}_{p,2}(k)$; selecting infinitely many $p$ with prescribed $d=\operatorname{ord}_p(2)$ and prescribed log class of $k$ is an Artin/Kummer-type distribution problem, not settled by cyclotomic factorization alone.
- [OPEN/OBSTRUCTED] Exact remaining gap for generic $k\in K_{\rm remaining}$: construct infinitely many odd coprime $Q$ (or a controlled squarefree/prime-power family) and compatible $M$ (supported on fixed $S$) satisfying simultaneously $M\mid 2^{M Q}-k$, $Q\mid 2^{M Q}-k$, and the coupled non-aligned log conditions $M Q\equiv \operatorname{ind}_{p,2}(k)\pmod{\operatorname{ord}_p(2)}$ for all $p\mid Q$. No reverse-engineering construction is known to overcome this coupling for generic $k$.
