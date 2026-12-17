# Track 4: Local Number Theory & Structural Obstructions

## 1. Local Restrictions (`PROVED` & `FORMALIZED` in `LocalObstructions.lean`)
1. **Parity (`odd_of_mem_A_of_odd`):** If $k$ is odd and $n \in A(k)$, then $n$ is odd.
2. **$2$-adic Valuation Bound (`two_pow_dvd_k_of_mem_A`):** If $2^a \mid n \in A(k)$, then $2^a \mid k$. Hence for $k \neq 0$, $v_2(n) \le v_2(k)$.
3. **Odd Divisors of $k$ Excluded (`not_dvd_of_mem_A_of_odd_prime_dvd_k`):** If $p$ is an odd prime and $p \mid k$, then $p \nmid n$ for all $n \in A(k)$.
4. **Prime Solutions (`prime_mem_A_iff`):** For prime $p$, $p \in A(k) \iff p \mid 2 - k$.
5. **Universal Non-Triviality (`exists_gt_one_mem_A`):** Every $k \neq 1$ has at least one $n > 1$ in $A(k)$ ($n = 2$ for even $k$; $p \mid 2 - k$ for odd $k \notin \{1, 3\}$; $n = 4700063497 = 19 \cdot 47 \cdot 5263229$ for $k = 3$).

## 2. Global Valuation & Prime-Support Obstructions (`PROVED` & `FORMALIZED` in `StructuralTheorems.lean`)
1. **Euler Valuation Bound (`odd_prime_pow_dvd_k_pow_pred_sub_one`):** For every odd prime $p$ and $p^a \mid n \in A(k)$, since $\varphi(p^a) = p^{a-1}(p-1) \mid n(p-1)$, Euler's theorem gives
   $$k^{p-1} \equiv (2^n)^{p-1} \equiv 1 \pmod{p^a}, \qquad\text{so } p^a \mid k^{p-1} - 1.$$
2. **Finite Prime-Support Theorem (`finite_mem_A_of_primeFactors_subset`):** Consequently, for every $k \notin \{-1, 0, 1\}$ and every finite set of primes $S$, $\{n \in A(k) : \operatorname{primeFactors}(n) \subseteq S\}$ is **finite**.
   - This immediately rules out all pure prime-power lifting towers $p^m u \in A(k)$ ($k \notin \{-1, 0, 1\}$), matching Agent D's $p$-adic Teichmüller limit theorem ($\lim_{m\to\infty} 2^{p^m u} = \omega(2^u) \notin \mathbb{Z} \setminus \{\pm 1\}$) via a completely elementary Euler-theorem proof.
3. **Fixed-Cofactor Finiteness (`finite_fixed_cofactor_prime_of_not_two_pow`):** For any $k \notin \{2^i : i \ge 0\}$ and any fixed $M \ge 1$, $\{p \text{ prime} : p \nmid M \land Mp \in A(k)\}$ is **finite**, because $p \mid 2^M - k \neq 0$.
