# Formalized Informal Proofs — Erdős Problem 479

All proofs below are independently verified and formalized in Lean 4 under `ProofGen/Erdos479/`.

## 1. Statement Equivalence & Boundary at $n = 0$ and $k = 1$
- For $k \neq 1$, $0 \notin \{n \in \mathbb{N} : 2^n \equiv k \pmod n\}$ because $a \equiv b \pmod 0 \iff a = b$, whereas $2^0 = 1 \neq k$. Hence `solutionSet k = A k`.
- For $k = 1$, $A(1) = \{1\}$: if $n > 1$ and $p$ is its least prime factor, then $\operatorname{ord}_p(2) \mid n$ and $\operatorname{ord}_p(2) \mid p - 1$ imply $\operatorname{ord}_p(2) = 1$, i.e., $p \mid 1$, contradiction.

## 2. General Prime-Adjoining Lemma (`adjoin_prime_of_dvd`)
Let $n \in A(k)$, $p$ prime, $p \nmid n$, $p \mid 2^n - k$, and $k^p \equiv k \pmod n$.
- Modulo $n$: $2^{np} = (2^n)^p \equiv k^p \equiv k \pmod n$.
- Modulo $p$: $2^{np} = (2^p)^n \equiv 2^n \equiv k \pmod p$ by Fermat's Little Theorem.
- Since $\gcd(n, p) = 1$, $np \mid 2^{np} - k$, hence $np \in A(k)$.

## 3. Universal Non-Triviality (`exists_gt_one_mem_A`)
For every integer $k \neq 1$, there exists $n > 1$ in $A(k)$:
- If $k$ is even: $n = 2$ satisfies $2 \mid 4 - k$.
- If $k$ is odd and $k \notin \{1, 3\}$: $|2 - k| > 1$ is odd, so its smallest prime factor $p$ is an odd prime dividing $2 - k$, giving $2^p \equiv 2 \equiv k \pmod p$, i.e., $p \in A(k)$.
- If $k = 3$: $n = 4700063497 = 19 \cdot 47 \cdot 5263229$ satisfies $2^n \equiv 3 \pmod{19}$ (since $n \equiv 13 \pmod{18}$), $\pmod{47}$ (since $n \equiv 19 \pmod{23}$), and $\pmod{5263229}$ (since $2^{893} \equiv 3 \pmod{5263229}$).

## 4. Infinitude for $k \in \{0, -1, 2^i, -2^i : i \ge 1\}$ (`erdos_479_known_infinite`)
- **$k = 0$:** $n = 2^{m+1}$ satisfies $m + 1 \le 2^{m+1}$, so $2^{m+1} \mid 2^{2^{m+1}}$.
- **$k = 2$:** Every odd prime $p$ satisfies $p \mid 2 - 2$, so $p \in A(2)$.
- **$k = -1$:** Induction on $m$ gives $3^{m+1} \mid 2^{3^m} + 1$, using $x^3 + 1 = (x + 1)(x^2 - x + 1)$ and $3 \mid x + 1 \implies 3 \mid x^2 - x + 1$.
- **$k = 2^i$ ($i \ge 1$):** Write $i = 2^s m$ with $m$ odd, let $d = \operatorname{ord}_m(2)$, and take any prime $p > \max(a, i)$ with $p \equiv 1 \pmod d$ (guaranteed by `Nat.exists_prime_gt_modEq_one`). Then $n = ip$ satisfies $p \mid 2^{ip} - 2^i$, $2^s \mid 2^i \mid 2^{ip} - 2^i$, and $m \mid 2^{i(p-1)} - 1$.
- **$k = -2^i$ ($i \ge 1$):** Bang's theorem (`exists_prime_orderOf_two_eq`) provides primes $p$ with $\operatorname{ord}_p(2) = 2(n - i)$ from seed $n = 2^i$, preserving $n \mid 2^n + 2^i$, $2i \le n$, $n > 0$, $n \neq i + 3$ under $n \mapsto np$.

## 5. Global Valuation Bound & Barrier Theorems (`StructuralTheorems.lean`)
- **Theorem (`odd_prime_pow_dvd_k_pow_pred_sub_one`):** If $n \in A(k)$ and $p^a \mid n$ for an odd prime $p$, then $\varphi(p^a) = p^{a-1}(p-1) \mid n(p-1)$ implies $k^{p-1} \equiv (2^n)^{p-1} \equiv 1 \pmod{p^a}$, i.e., $p^a \mid k^{p-1} - 1$.
- **Theorem (`finite_mem_A_of_primeFactors_subset`):** For $k \notin \{-1, 0, 1\}$ and any finite set of primes $S$, every $n \in A(k)$ with $\operatorname{primeFactors}(n) \subseteq S$ is bounded by $k.\mathrm{natAbs} \cdot \prod_{p \in S \setminus \{2\}} (k^{p-1} - 1).\mathrm{natAbs}$, hence the set of such $n$ is finite.
- **Theorem (`finite_fixed_cofactor_prime_of_not_two_pow`):** If $k \notin \{2^i : i \ge 0\}$ and $M \ge 1$ is fixed, any prime $p$ with $Mp \in A(k)$ satisfies $p \mid 2^M - k \neq 0$, hence only finitely many such primes exist.
