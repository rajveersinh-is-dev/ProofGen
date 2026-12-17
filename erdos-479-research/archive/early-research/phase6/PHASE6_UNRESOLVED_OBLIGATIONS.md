# Phase 6 — Unresolved Obligations & Open Research Frontier

After Phase 6, **Erdős Problem 479 remains OPEN** on:
$$K_{\mathrm{remaining}} = \mathbb Z \setminus \bigl(\{0, -1, 1\} \cup \{\pm 2^i : i \ge 1\}\bigr).$$
Phase 6 narrowed, clarified, or eliminated several Phase 5 sub-problems while exposing four irreducible mathematical bottlenecks that still block an unconditional proof of `(solutionSet k).Infinite` for arbitrary `k ∈ K_remaining`:

1. **Unconditional Unbounded Outside-Order Growth Inside `A(k)` (Track A)**:
   - *Resolved in Phase 6*: `wieferichOrderPrimes` is completely redundant (`infinite_A_iff_unbounded_outsideOrderIndex`: for $k \notin \{-1,0,1\}$, `(A k).Infinite ↔ ∀ B, ∃ n ∈ A k, B < outsideOrderIndex n`), and `outsideOrderIndex n = orderOf (k : ZMod (oddPart n))` unconditionally for every `n ∈ A k`.
   - *Remaining obligation*: Proving unconditionally for a single $k \in K_{\mathrm{remaining}}$ that arbitrarily large `outsideOrderIndex n` actually occurs on `A(k)` (or proving infinitude via an independent route). Any bounded-order subset `{n ∈ A k | X(n) ≤ B}` is finite, so a genuine construction must produce infinitely many compatible primes dividing `2^n - k`.

2. **Aligned Exponent Constructions (`ExpFamAP`, `NAPUnbounded`, `RecurrenceAlign`, `GoodBlockStep`) (Tracks D & F)**:
   - *Resolved in Phase 6*: Caught and formalized the degeneracy of bare `NAPBare` (`bare_NAP_of_odd_mem_A`); formalized the repaired sufficient criteria `NAPUnbounded`, `RecurrenceAlign`, and `GoodBlockStep`.
   - *Remaining obligation*: Constructing unconditionally, for fixed $k \in K_{\mathrm{remaining}}$, an infinite recursive chain $Q_{t+1} = Q_t \cdot q_{t+1}$ (`RecurrenceAlign`) or unbounded aligned blocks (`NAPUnbounded` / `GoodBlockStep`). No unconditional method is known to align prime divisors $q \mid 2^{s_{t+1}} - k$ with $q \equiv 1 \pmod{\mathrm{ord}_{Q_t}(2)}$ simultaneously with $Q_t \equiv s_{t+1} \pmod{\mathrm{ord}_q(2)}$.

3. **Unbounded Excess-Chain Height for Monomial Regime `d ≥ 2` (Track C)**:
   - *Resolved in Phase 6*: Proved `finite_mem_A_of_orderOf_two_dvd_mul_pow_of_excessChainBound_le` for **all** `d : ℕ`, isolating `ExcessChainBound C n H` as the exact remaining obstacle separating Phase 5's unconditional `d = 1` theorem from `d ≥ 2`.
   - *Remaining obligation*: Either ruling out arbitrarily tall excess prime chains $q_1 \to q_2 \to \cdots \to q_H$ (`v_{q_i}(C n) < v_{q_i}(\mathrm{ord}_{q_{i+1}}(2))`) inside `A(k)`, or showing such Zsigmondy square-chains are compatible with `n ∈ A(k)`. Elementary order divisibility $\mathrm{ord}_{p_{i+1}}(2) \mid C p_i^2$ admits arbitrarily long Zsigmondy chains outside `A(k)`.

4. **Finite-`k` Multiplicity Inside the `p ≥ 5` Prime-Power Gap & General Base-Power Transfer (Track B)**:
   - *Resolved in Phase 6*: Proved exact gap characterization (`|2-k| = p^e` with `p ≥ 5, e ≥ 1`), strengthened density-1 multiplicity to `≥ 3` nontrivial solutions (`> 1`), constructed `k ≡ 1 (mod 6)` gap families (`85 ∈ A(2-5^m)`, `365 ∈ A(2+5^m)`, `133 ∈ A(2-7^m)`), exact negative power transfer (`exact_neg_power_transfer_mem_A_iff`), and unconditional `3^r` infinitude transfer for `c ≡ 5 (mod 6)`.
   - *Remaining obligation*:
     - Proving `∃ n₁ ≠ n₂ > 1, n₁ ∈ A k ∧ n₂ ∈ A k` (let alone infinitude) for remaining sporadic/unaligned prime-power gap values such as `k = 3`, `k = 11`, `k = 21`, `k = 73`, `k = 123`, etc. (note `k = 3` only has the single known nontrivial solution `4700063497` in Phase 1).
     - Transferring infinitude `(A c).Infinite → (A (c^m)).Infinite` unconditionally for general $(c, m)$ outside `c ≡ 5 (mod 6)` with $m = 3^r$ (and resolving whether `(A c).Infinite` implies `(A (-c^m)).Infinite` at all when `t = 2^s` is rare in `A(c)`).
