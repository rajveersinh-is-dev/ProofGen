# Phase 10 — Independent Non-Reciprocal Approaches (Programme E)

Synthesizes the independent Programme E OpenCode investigations:
- **Independent Approach A (Elementary & CRT):** [`w1b_progE_indep_crt.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave1/w1b_progE_indep_crt.md)
- **Independent Approach B (Group-Theoretic & Algebraic):** [`w1b_progE_indep_group.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave1/w1b_progE_indep_group.md)
- **Independent Approach C (Dynamical & Exponential Congruences):** `w1_progE_indep_dyn` / `w1b_progE_indep_dyn` (`subq-savant-1.4-free`, timed out at 420s/480s; recorded in `PHASE10_AGENT_ACCOUNTING.md`).
- **Cross-examination:** [`w2_referee_leads3_4_5.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave2/w2_referee_leads3_4_5.md), [`w2_deepen_odd_direct.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave2/w2_deepen_odd_direct.md).

---

## 1. Independent Approach A — Elementary & CRT Constructions

- **Independently derived theorem:** For squarefree `n ∈ A(k)` and odd prime `q ∤ n`, `n q ∈ A(k) ↔ q ∣ 2^n - k ∧ L^*(n) ∣ q - 1`, where `L^*(n) = lcm_{p ∣ n odd} ord_p(2) / gcd(ord_p(2), n)` (which coincides with `outsideOrderIndex n`).
- **Test case `k = -6`:** `10 ∈ A(-6)` (`L^*(10) = 2`) adjoins `103 ∣ 2^{10} + 6 = 1030` (`103 ≡ 1 mod 2`) to give `1030 ∈ A(-6)` (`L^*(1030) = 51`), after which no new prime divisor `q ≤ 5 · 10^7` of `2^{1030} + 6` satisfies `q ≡ 1 (mod 51)`.
- **Exact obstruction:** Sequential CRT reduces at each step to finding a prime divisor of the fixed integer `2^n - k` in the arithmetic progression `1 (mod L^*(n))`. Fixed-modulus or bounded-order CRT templates yield only finitely many solutions; the obstruction blocks sequential fixed-step CRT, not necessarily variable-order or non-elementary methods.

---

## 2. Independent Approach B — Group-Theoretic & Algebraic Constructions

- **Odd Squarefree Cross-Criterion (`odd_squarefree_cross_criterion`, formalized in [`Phase10StructuralAndObstructions.lean`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase10StructuralAndObstructions.lean)):**
  For `Odd n` and `Squarefree n`:
  $$n \in A(k) \iff \forall p\text{ prime},\; p \mid n \implies (2 : \mathrm{ZMod}\ p)^{n/p} = (k : \mathrm{ZMod}\ p).$$
  *(Wave 2 referee repair: prime-divisor quantification is essential; literal all-divisor quantification fails at `n = 39, k = 125`.)*
- **Eisenstein norm-form chain for `k = 125 = 5^3`:**
  - `k_125_witnesses` (formalized): `3 ∈ A(125)`, `39 = 3 · 13 ∈ A(125)`, `29991 = 3 · 13 · 769 ∈ A(125)`.
  - For `n = 3m`, `2^n - 125 = (2^m - 5)(2^{2m} + 5 · 2^m + 25)`. Every prime `p ≠ 3` dividing the Eisenstein factor `X^2 + 5X + 25` (with `gcd(X, 5) = 1`) satisfies `p ≡ 1 (mod 3)`, which is sharp (`2239 ∣ 2^{39} - 125` has `2239 ≡ 7 mod 12`) and cannot force `p ≡ 1 (mod L(n))` (`L(29991) = 384`).
