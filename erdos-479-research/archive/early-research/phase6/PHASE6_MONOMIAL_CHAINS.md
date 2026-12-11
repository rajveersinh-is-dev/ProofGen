# Phase 6 — Track C & Track F: General `d ≥ 0` Monomial Excess-Height Theorem & Exact `p`-adic LTE Law

## 1. Exact `p`-adic Valuation Law via LTE (Track F)
In Phase 6 Wave 1, `W1_SubQ_TrackF_LTE_pAdic` proposed an exact equality formula for $v_p(2^n - k)$ when $p \mid n \in A(k)$, which lacked boundary guards for $k = \pm 1$ and $k = 2^n$ and assumed equality ($=$) rather than proving lower-bound divisibility unconditionally (though computational tests `cycle4_verify.json` across `3,837` instances also observed `strict_eq_failures = 0` when $k \ne 2^n$ and $k \notin \{-1, 1\}$!).

Antigravity proved and formalized the sound divisibility and order theorem **`padicVal_two_pow_sub_k_dvd_of_mem_A`** (`ProofGen/Erdos479/Phase6MonomialAndAlignment.lean`):
For $k \notin \{-1, 1\}$, odd prime $p$, $p \mid n \in A(k)$, letting $h := \mathrm{ord}_p(2)$ and $e := \mathrm{ord}_p(k)$:
1. $e \mid h$,
2. $h / e = \gcd(h, n)$ (hence $h / e \mid n$),
3. $v_p(n) \le v_p(k^e - 1)$,
4. $p^{\min(v_p(2^h - 1) + v_p(n),\, v_p(k^e - 1))} \mid 2^n - k$.

The proof combines:
- LTE congruence lift `modEq_pow_prime_pow_from_ge` lifting $2^h \equiv 1 \pmod{p^\alpha}$ to $2^{n e} \equiv 1 \pmod{p^{\alpha + v_p(n)}}$ via $p^{v_p(n)} \mid (n / \gcd(h, n))$,
- Euler factorization $2^{n e} - k^e = (2^n - k) \sum_{i=0}^{e-1} (2^n)^i k^{e-1-i}$, where the geometric sum reduces modulo $p$ to $e \cdot k^{e-1} \not\equiv 0 \pmod p$ since $p \nmid e \mid h \mid p-1$ and $p \nmid k$.

## 2. General `d ≥ 0` Excess-Height Finiteness (`Track C`)
Phase 4 proved finiteness under $\mathrm{ord}_{n_{\mathrm{odd}}}(2) \mid C n^d$ assuming bounded $\omega_o(n) \le R$. Phase 5 removed $\omega_o(n) \le R$ unconditionally for **$d = 1$** (`finite_mem_A_of_forall_prime_orderOf_two_dvd_mul_n`). Phase 6 (`W1_Tinsel_TrackC_MonomialD2` + `W1_SubQ_TrackC_MonomialD2` + Antigravity formalization) investigates **$d \ge 2$** (`ProofGen/Erdos479/Phase6MonomialAndAlignment.lean`):

### Definitions
- **`ExcessEdge C n q p`**: for $q, p \in (n_{\mathrm{odd}}).\mathrm{primeFactors}$,
  $$v_q(C) + v_q(n) < v_q(\mathrm{ord}_p(2)).$$
- **`ExcessChain C n l`**: chains $q_1 \to q_2 \to \cdots \to q_m$ of excess edges inside $n_{\mathrm{odd}}$.
- **`ExcessChainBound C n H`**: every excess chain inside $n_{\mathrm{odd}}$ has length $\le H$.

### Main Theorem (`finite_mem_A_of_orderOf_two_dvd_mul_pow_of_excessChainBound_le`)
For $k \notin \{-1, 0, 1\}$, $C \ge 1$, and **any** $d, H \in \mathbb N$:
$$\{n \in A(k) \mid \mathrm{ord}_{n_{\mathrm{odd}}}(2) \mid C \cdot n^d \;\land\; \mathrm{ExcessChainBound}(C, n, H)\} \text{ is FINITE.}$$

**Strict Generalization**:
- When $\omega_o(n) \le R$, every directed simple excess chain has length $\le R$ (indeed strictly decreasing if acyclic, or bounded by $\omega_o$), recovering Phase 4's `finite_mem_A_of_orderOf_two_dvd_mul_pow_of_omegaO_le`.
- When $d = 1$, $v_q(\mathrm{ord}_p(2)) \le v_q(C) + v_q(n)$, so **no** excess edge can exist ($H = 1$ holds vacuously), recovering and extending Phase 5's `d = 1` theorem without any $\omega_o$ assumption!

## 3. The Zsigmondy Square-Chain Obstruction (Why Elementary Order Bounds Fail for `d ≥ 2`)
Both `W1_SubQ_TrackC_MonomialD2` and `W1_Tinsel_TrackC_MonomialD2` observed and `cycle1_monomial_d2_chains.json` confirmed that without a bound on excess chain height $H$, elementary order divisibility $\mathrm{ord}_p(2) \mid C \cdot q^2$ permits arbitrarily long chains of primes:
$$p_1 \to p_2 \to p_3 \to \cdots$$
where $p_i^2 \mid 2^{p_1 \cdots p_{i-1}} - 1$? More concretely, Zsigmondy/Bang ensures at each step a primitive prime factor $p_{i+1} \mid 2^{p_i^2} - 1$ has $\mathrm{ord}_{p_{i+1}}(2) = p_i^2$ (`cycle1_monomial_d2_chains.json` computed explicit chains $3 \to 11 \to \dots$, $5 \to 601 \to 1801$, $7 \to 127 \to \dots$, and arbitrary $p_i^2$-lifting possibilities). Ruling out arbitrarily tall excess chains inside **$A(k)$** itself requires controlling the joint divisibility $p_i \mid 2^n - k$ alongside $\mathrm{ord}_{p_{i+1}}(2) \mid C n^d$, which remains open for $d \ge 2$.
