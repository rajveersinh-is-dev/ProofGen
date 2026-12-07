# Phase 7 — Unresolved Mathematical Obligations

After Phase 7, **Erdős Problem 479 remains OPEN** on
$$K_{\mathrm{remaining}} = \mathbb{Z} \setminus \bigl(\{0, -1, 1\} \cup \{\pm 2^i : i \ge 1\}\bigr).$$
Phase 7 resolved one Phase 6 open obligation completely (proving direct negative-target multiplicative transfer $t \mapsto m t$ from $A(c)$ to $A(-c^m)$ is always finite via `finite_neg_power_transfer_domain`), exposed the odd-$k$ circularity of `NAPUnbounded`, linked `ExcessChain` directly to $X(n)$, and generalized positive power transfers. The remaining irreducible mathematical obligations are:

---

## 1. Unconditional Unbounded Outside-Order-Index Inside $A(k)$ (Track A)
- **Exact Missing Lemma**:
  $$\forall k \in K_{\mathrm{remaining}},\quad \forall B \in \mathbb{N},\quad \exists n \in A(k),\; B < \mathrm{outsideOrderIndex}(n).$$
- **Why Unresolved**: Producing $n \in A(k)$ with growing $\mathrm{ord}_{n_{\mathrm{odd}}}(k)$ requires infinitely many odd primes $p$ dividing $2^n - k$ with compatible residue/order constraints. Every known route hits simultaneous prime-divisor equidistribution (modulo $\mathrm{ord}_{m_{\mathrm{odd}}}(k)$ or $p - 1$) and finite valuation caps (`single_prime_exponent_le_factorization`).
- **What Would Close It**: An unconditional construction (or contradiction argument) generating composite $n \in A(k)$ with unbounded $\mathrm{lcm}_{p \mid n_{\mathrm{odd}}} \mathrm{ord}_p(k)$ for each fixed $k \in K_{\mathrm{remaining}}$.

## 2. Prescribed-Exponent / Recurrence / Pair Alignment Supply (Tracks D & E)
- **Exact Missing Lemmas**: Any one of `∃ s, ExpFamSeq k s`, `RecurrenceAlign k`, universal `GoodBlockStep k m Q`, or `TrackFPairHypothesis k` ($\forall B, \exists p > B, q$ distinct primes with $q \mid 2^p - k \land p \mid 2^q - k$).
- **Why Unresolved**: `odd_k_NAPUnbounded_iff_infinite` and `odd_gt_one_exists_lt_aligned` prove that post-hoc `∃ s Q` formulations collapse to `(A k).Infinite` on odd $k$; genuine non-circular alignment requires controlling prime divisors of $2^{s_t} - k$ (or $2^p - k$) modulo $\mathrm{ord}_{Q_t}(2)$ or $p - 1$, which is open even under GRH.
- **What Would Close It**: A prime-existence theorem (e.g. via cyclotomic / Zsigmondy primitive divisors with controllable residue class mod $\mathrm{ord}_{Q_t}(2)$) or a base-case infinite family for a single $k \in K_{\mathrm{remaining}}$.

## 3. Unbounded Excess-Chain Height for Monomial Regime $d \ge 2$ (Track C)
- **Exact Missing Lemma**: Either ruling out $\mathrm{ord}_{n_{\mathrm{odd}}}(2) \mid C \cdot n^d$ ($d \ge 2$) on infinite subsets of $A(k)$ without assuming `ExcessChainBound C n H`, or constructing infinite families with unbounded `ExcessChain` height inside $A(k)$.
- **Why Unresolved**: Phase 7 proved every `ExcessChain` inside $n \in A(k)$ is strictly increasing with `l.dropLast` dividing $\gcd(X(n), n_{\mathrm{odd}})$ (`3 ^ (l.length - 1) ≤ X(n)`). Thus ruling out unbounded chains inside $A(k)$ is compatible with (and nearly as hard as) controlling unbounded $\omega(\gcd(X(n), n_{\mathrm{odd}}))$ inside $A(k)$.
- **What Would Close It**: A valuation/cyclotomic obstruction blocking arbitrarily tall chains $q_1 < q_2 < \dots < q_H$ satisfying $q_i^{v_{q_i}(C) + v_{q_i}(n) + 1} \mid \mathrm{ord}_{q_{i+1}}(2)$ inside $A(k)$ for $d \ge 2$.

## 4. Sporadic Finite-$k$ Multiplicity & Unconditional Power-Transfer Base Cases (Track B)
- **Exact Missing Lemmas**:
  1. Proving $\exists n_1 \ne n_2 > 1$ in $A(k)$ for sporadic parameters where $|2 - k| = p^e$ ($p \ge 5$, e.g. $k = 21, 73$) or $|2 - k| = 1$ ($k = 3$). *(Note: `k = 11` has `262279 ∈ A(11)` computed, and `k = 123` has `35, 1001, 2093, 104897 ∈ A(123)` computed, leaving `k = 3, 21, 73` as the smallest parameters with only 1 known solution $> 1$ below $300{,}000$.)*
  2. Proving $(A(c)).\mathrm{Infinite}$ for **even one** base $c \in K_{\mathrm{remaining}}$ (which would then propagate along `mod_six_eq_five_pow_quad_chain_infinite` or `even_order_power_transfer_infinite`), and finding a non-multiplicative route for $-c^m$ now that `finite_neg_power_transfer_domain` rules out $t \mapsto m t$.
