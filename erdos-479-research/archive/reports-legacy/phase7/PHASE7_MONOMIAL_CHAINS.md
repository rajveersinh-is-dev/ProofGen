# Phase 7 — Track C: Higher-Order Monomial Chains (`d ≥ 2`)

## 1. Exact Audit of Phase 6's `ExcessChainBound` Theorem

In [Phase6MonomialAndAlignment.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase6MonomialAndAlignment.lean):
- `ExcessEdge C n q p` holds iff $q, p \in (n_{\mathrm{odd}}).\mathrm{primeFactors}$ and
  $$v_q(C) + v_q(n) < v_q(\mathrm{ord}_p(2)).$$
- `ExcessChain C n l` is a list of vertices along consecutive `ExcessEdge C n` transitions.
- `ExcessChainBound C n H` asserts $\forall l,\; \mathrm{ExcessChain}\; C\; n\; l \implies l.\mathrm{length} \le H$.
- `finite_mem_A_of_orderOf_two_dvd_mul_pow_of_excessChainBound_le` proves that for $k \notin \{-1, 0, 1\}$, $C \ge 1$, and all $d, H \in \mathbb{N}$:
  $$\{n \in A(k) \mid \mathrm{ord}_{n_{\mathrm{odd}}}(2) \mid C \cdot n^d \;\land\; \mathrm{ExcessChainBound}\; C\; n\; H\}\text{ is finite.}$$

---

## 2. Phase 7 Structural Link: `ExcessChain` Forces Increasing Primes Dividing `X(n)`

### 2.1 `excessEdge_lt_and_dvd_outsideOrderIndex`
- **Classification**: **Proved mathematically and formally verified** ([Phase7MonomialAndAlignment.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase7MonomialAndAlignment.lean))
- **Statement**: For any $k \in \mathbb{Z}$, $C, n \in \mathbb{N}$, $n \in A(k)$, if `ExcessEdge C n q p`, then:
  1. $q < p$ and $q \mid p - 1$ (since $q \mid \mathrm{ord}_p(2) \mid p - 1$),
  2. $q \mid X(n) = \mathrm{outsideOrderIndex}(n)$ (since $v_q(\Lambda(n)) \ge v_q(\mathrm{ord}_p(2)) > v_q(C) + v_q(n) \ge v_q(n)$, so $v_q(X(n)) = v_q(\Lambda(n)) - v_q(n) \ge 1$).

### 2.2 `excessChain_pairwise_lt` & `excessChain_length_bound_of_mem_A`
- **Classification**: **Proved mathematically and formally verified** ([Phase7MonomialAndAlignment.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase7MonomialAndAlignment.lean))
- **Statements**:
  1. Every `ExcessChain C n l` inside $n \in A(k)$ is strictly increasing (`List.Pairwise (· < ·) l`), hence acyclic and duplicate-free.
  2. Every prime $q$ in `l.dropLast` is an odd prime ($\ge 3$) dividing $X(n)$, so:
     $$3^{l.\mathrm{length} - 1} \le X(n) \qquad\text{and}\qquad l.\mathrm{length} \le \omega(X(n)) + 1.$$
  3. **`excessChainBound_outsideOrderIndex_of_mem_A`**: Every $n \in A(k)$ unconditionally satisfies `ExcessChainBound C n ((outsideOrderIndex n).primeFactors.card + 1)`.

---

## 3. Computational Observations & Exact Remaining Obstruction

- In `phase7_deep_probes.py` across all $k \in [-20, 24] \cap K_{\mathrm{remaining}}$ and $n \le 100{,}000$, only **4** solutions have an `ExcessChain` of length $\ge 2$ (`n = 1010 ∈ A(14)` with `5 → 101`, `X = 10`, minimal `d = 2`; `n = 61610 ∈ A(14)` with `5 → 101`, `X = 30`; `n = 53559 ∈ A(17)` with `3 → 541`, `X = 60`; `n = 555 ∈ A(23)` with `3 → 37`, `X = 12`), and **0** have length $\ge 3$.
- **Exact Obstruction for $d \ge 2$**:
  - In `d = 1`, `ord_{n_odd}(2) ∣ C * n` forces $v_q(\mathrm{ord}_p(2)) \le v_q(C) + v_q(n)$, so no `ExcessEdge` exists ($H = 1$).
  - In $d \ge 2$, `finite_mem_A_of_orderOf_two_dvd_mul_pow_of_excessChainBound_le` isolates the exact remaining regime: an infinite subset of $A(k)$ inside $\mathrm{ord}_{n_{\mathrm{odd}}}(2) \mid C \cdot n^d$ must generate arbitrarily long strictly increasing prime chains $q_1 < q_2 < \dots < q_H$ inside $n_{\mathrm{odd}}$ where every $q_i$ divides $\gcd(X(n), n)$ and $q_i^{v_{q_i}(C) + v_{q_i}(n) + 1} \mid \mathrm{ord}_{q_{i+1}}(2)$.
  - Ruling out Zsigmondy square-chains inside $A(k)$ unconditionally remains an **Unresolved Obligation**, because `q_i ∣ X(n)` is consistent with `X(n) → ∞` (which holds whenever $A(k)$ is infinite).
