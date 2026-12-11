# Mathematical Strategy — Erdős Problem 479

## 1. Unified Architecture

We decompose Erdős Problem 479 ($\forall k \in \mathbb{Z},\ k \neq 1 \implies A(k) = \{n \in \mathbb{N}_{>0} : n \mid 2^n - k\}$ is infinite) into:
1. **Verified Infinitude Regimes (`erdos_479_known_infinite`):**
   - $k = 0$: $n = 2^m$ ($m \ge 1$).
   - $k = 2$: all odd primes $p$ (and $2^n - 1$ recursion).
   - $k = -1$: Novák numbers $n = 3^m$ via direct induction $3^{m+1} \mid 2^{3^m} + 1$.
   - $k = 2^i$ ($i \ge 1$): $n = ip$ with $p \equiv 1 \pmod{\operatorname{ord}_{m}(2)}$ ($m$ the odd part of $i$), proved via `Nat.exists_prime_gt_modEq_one` (elementary cyclotomic proof in Mathlib, simplifying Quanyu Tang's Dirichlet argument).
   - $k = -2^i$ ($i \ge 1$): iterative Bang lift $n \mapsto np$ from $n = 2^i$ using $\operatorname{ord}_p(2) = 2(n-i)$ via $\Phi_{2(n-i)}(2)$ (adapted from `mnn31/erdos-lean`).

2. **Universal Non-Triviality (`erdos_479_non_trivial`):**
   - For every $k \neq 1$, $\exists n > 1,\ n \in A(k)$:
     - $k$ even $\implies n = 2$;
     - $k$ odd, $k \notin \{1, 3\} \implies$ any odd prime factor $p \mid (2 - k)$ works;
     - $k = 3 \implies n = 4700063497 = 19 \cdot 47 \cdot 5263229 \in A(3)$ (verified mod each prime factor).

3. **Exact Structural Obstruction Theory (`StructuralTheorems.lean`):**
   - **Global Valuation Bound:** For odd prime $p$ and $p^a \mid n \in A(k)$, Euler's theorem forces $p^a \mid k^{p-1} - 1$. Combined with $2^a \mid n \implies 2^a \mid k$, for any $k \notin \{-1, 0, 1\}$, **any finite set of primes $S$ supports only finitely many $n \in A(k)$**.
   - **Fixed-Cofactor Finiteness:** For any $k \notin \{2^i : i \ge 0\}$ and any fixed $M \ge 1$, there are only finitely many primes $p \nmid M$ with $Mp \in A(k)$.

## 2. Why the General Case Remains Open

Every constructive mechanism that works for $k \in \{0, -1, 2^i, -2^i\}$ exploits $2^n - k$ collapsing to a pure power or binomial $2^a(2^{n-a} \pm 1)$ over $\mathbb{Z}$. For any $k \notin \{0, -1, 2^i, -2^i\}$, all attempted extensions reduce to an open distribution problem:
- **Prime-adjoining (`np ∈ A(k)`):** finding a prime $p \mid 2^n - k$ ($p \nmid n$) satisfying $k^p \equiv k \pmod n$ (uncontrolled congruence mod $\lambda(n)$).
- **Direct CRT (`n = ∏ p_j`):** guaranteeing no uncontrolled extra prime factors in the CRT modulus while hitting discrete logs $r_j = \operatorname{ind}_2(k) \pmod{\operatorname{ord}_{p_j}(2)}$.
- **Korselt/Carmichael systems:** controlling $\operatorname{ind}_2(k) \pmod{\operatorname{ord}_{p}(2)}$ simultaneously across primes $p \mid n$.
