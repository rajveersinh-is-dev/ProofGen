**Group D**

Let \(m=\operatorname{oddPart}n\), with odd prime factors \(p_1<\cdots<p_r\). I use only Tinsel’s lemma: \(p\mid n\) and \(\operatorname{ord}_p(2)\mid n\Rightarrow p\mid k-1\).

**1. Removing \(\omega_O(n)\le R\)**

- [PROVED] Triangularity: if \(q\mid \operatorname{ord}_{p_i}(2)\) and \(q\mid C n^d\), then \(q\mid C\) or \(q=p_j\). Since \(q\mid p_i-1\), any \(p_j\) satisfies \(j<i\).
- [PROVED] If \(v_{p_j}(\operatorname{ord}_{p_i}(2))\le v_{p_j}(n)\) for all \(j<i\), and \(C\mid n\), then \(\operatorname{ord}_{p_i}(2)\mid n\); hence \(p_i\mid k-1\). Thus \(r\le \omega(C)+\Omega(k-1)\), so \(\omega_O\le R\) is redundant in this case.
- [PROVED] Prime-order chains do **not** survive: if \(\operatorname{ord}_{p_{i+1}}(2)=p_i\), then \(\operatorname{ord}\mid n\), so Tinsel gives \(p_{i+1}\mid k-1\). Only finitely many such primes.
- [PROVED] The surviving obstruction is prime-power excess. For \(d\ge2\), \(p^2\mid n^2\) even when \(n\) is squarefree. If \(p^+\) is a primitive prime divisor of \(2^{p^2}-1\), then \(\operatorname{ord}_{p^+}(2)=p^2\) and \(p^+>p\). Starting from \(p_1\) with \(\operatorname{ord}_{p_1}(2)\mid C\), the chain \(p_{i+1}=p_i^+\) satisfies triangularity and \(\operatorname{ord}_{p_i}(2)\mid C n^d\) for every \(d\ge2\), with unbounded \(r\). So triangularity alone cannot remove \(\omega_O\le R\). [REFUTED for the triangularity-only argument; membership in \(A(k)\) not yet used]
- [PROVED] For squarefree \(n\in A(k)\), if \(\operatorname{ord}_{p_{i+1}}(2)=p_i^2\), then \(\operatorname{ord}_{p_{i+1}}(k)=p_i\). If \(v_{p_i}(n)\ge2\), then \(k\equiv1\pmod{p_{i+1}}\), so \(p_{i+1}\mid k-1\) and the chain dies.
- [OPEN] The exact remaining case is \(v_{p_i}(n)=1\) with \(p_{i+1}\mid k^{p_i}-1\) and \(\operatorname{ord}_{p_{i+1}}(2)=p_i^2\). Whether infinitely many such \(p_i\) exist for a fixed \(k\in K_{\text{remaining}}\) is not settled by triangularity; if none exist, \(\omega_O\le R\) can be removed for \(d\ge2\).
- [PROVED] External \(C\)-prime chains \(\operatorname{ord}_{p_{i+1}}(2)=c\,p_i\), \(c\mid C\), \(c\nmid n\), also create excess \(v_c\). But for squarefree \(n\), \(\operatorname{ord}_{p_{i+1}}(k)=c\), so \(p_{i+1}\mid k^c-1\); only finitely many occur. They are not an infinite obstruction in \(A(k)\).
- [PROVED] For \(d=1\) and squarefree \(n\), no prime-power excess is possible, so \(\operatorname{ord}_{p_i}(2)\mid n\) for all \(i\), hence \(r\le\Omega(k-1)\) (up to fixed primes of \(C\)). Thus \(\omega_O\le R\) **is** removable in that restricted case.

**2. Bounded-index or averaged relaxations**

- [PROVED] If \(C n^d=E\cdot\operatorname{ord}_{m}(2)\) with \(E\le B\), then, since \(\operatorname{ord}\le m\le n\), one has \(C n^{d-1}\le B\). For \(d\ge2\), \(n\le(B/C)^{1/(d-1)}\): finiteness is immediate and \(\omega_O\le R\) is unnecessary.
- [PROVED] For \(d=1\), bounded index gives only \(\operatorname{ord}\ge C n/B\), which is compatible with infinitely many \(n\); it does not by itself prove finiteness.
- [OPEN] A plain averaged index bound does not imply a pointwise bound. The Zsigmondy chains above are sparse, so any average allowing a density-zero exceptional set cannot eliminate \(\omega_O\le R\). To suffice, an averaged condition must imply bounded index on all but finitely many \(n\), or supply a summable per-prime penalty that controls every excess \(v_{p_j}(\operatorname{ord}_{p_i}(2))-v_{p_j}(n)\).

**Verdict.** [OPEN] for the full \(A(k)\) statement with \(d\ge2\); [PROVED] that the only unresolved mechanism is prime-power growth \(p_i^2\) (or higher) in orders when \(v_{p_i}(n)\) is too small, not ordinary prime-order triangular chains.
