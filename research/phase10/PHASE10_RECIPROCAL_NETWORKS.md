# Phase 10 — Generalized Reciprocal Structures & Networks (Programme C)

Synthesizes [`w1b_progC_reciprocal_net.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave1/w1b_progC_reciprocal_net.md), [`w2_deepen_compensation.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave2/w2_deepen_compensation.md), Cycle 2 referee audit [`w2_referee_leads1_2.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave2/w2_referee_leads1_2.md), and [`Phase10ReciprocalNetworks.lean`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase10ReciprocalNetworks.lean).

---

## 1. Exact Squarefree Anchored Network Criterion

**Theorem (`squarefree_anchored_network_mem_A_iff`):**
For even `k`, `c ≥ 1`, a finite set `S` of distinct odd primes, and `n = 2^c ∏_{p ∈ S} p`:
$$n \in A(k) \iff 2^c \mid k \;\land\; \forall p \in S,\quad 4^{2^{c-1} \prod_{q \in S \setminus \{p\}} q} \equiv k \pmod p.$$
Equivalently, whenever `p ∤ k` and `k ∈ ⟨4⟩ (mod p)`, `2^{c-1} ∏_{q ≠ p} q ≡ a_p (mod d_p)`.

---

## 2. Directed Cycles (`r ≥ 3`) vs. Product Compensation

- **Neutral-Rest Cycle Criterion (`neutral_rest_cycle_mem_A_iff`):**
  At `c = 1`, if each `p ∈ S` has a designated predecessor `pred(p) ∈ S \ {p}` with `4^{pred(p)} ≡ k (mod p)`, then
  $$2 \prod_{p \in S} p \in A(k) \iff \forall p \in S,\quad k^{\prod_{q \in S \setminus \{p, pred(p)\}} q} \equiv k \pmod p$$
  (i.e. the rest-product `M_p` satisfies `M_p ≡ 1 (mod ord_p(k))`).
- **Cycles are NOT sufficient:**
  - `k_neg_six_three_cycle_not_mem_A`: `5 ∣ 4^{79}+6`, `103 ∣ 4^5+6`, `79 ∣ 4^{103}+6` form a directed 3-cycle, yet `81370 = 2 · 5 · 103 · 79 ∉ A(-6)` (failing at `103` and `79`).
  - `k_four_c2_unweighted_cycle_counterexample`: `(11, 31, 41)` gives `2 · 11 · 31 · 41 ∈ A(4)` at `c = 1`, yet `4 · 11 · 31 · 41 ∉ A(4)` at `c = 2`.
- **Cycles are NOT necessary (Product Compensation):**
  - `k_neg_eight_non_cyclic_mem_A`: `2838 = 2 · 3 · 11 · 43 ∈ A(-8)` has no directed cycle entering `11` or `43`; membership holds by product compensation (`3 · 43 ≡ 4 mod 5`, `3 · 11 ≡ 5 mod 7`).

---

## 3. Cofactor Compensation & Unbounded `X(n)`

- **Fixed-cofactor compensation (`w2_deepen_compensation.md`):**
  Fixing `n = 2^c C_{odd} p q` with `X = 2^{c-1} C_{odd}` replaces `q ≡ a_p (mod d_p)` by `X q ≡ a_p (mod d_p)` (solvable iff `gcd(X, d_p) ∣ a_p`). For admissible `p` (`gcd(a_p, d_p) = 1`), any `gcd(C_{odd}, d_p) > 1` excludes `p` completely; for surviving `p`, the problem reduces to `q ∣ 4^{Cp} - k` in the shifted class `C^{-1} a_p (mod d_p)` — the same bottleneck scaled.
- **Unbounded auxiliary exponents (`w1b_progC_reciprocal_net.md`, `w2_referee_leads1_2.md`):**
  Any infinite squarefree family in `A(k)` (`k ≠ 0`, `c ≥ 1`, `r ≥ 2`) must have unbounded `max_i (2^{c-1} ∏_{j ≠ i} p_j)` (the only bounded-exponent squarefree infinite families are `r = 1`, `k = 4^{2^{c-1}}`).
