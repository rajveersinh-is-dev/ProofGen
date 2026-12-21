# A109905 · Wave 14 · Agent 1

## `brun_weighted_multi_block_error_le` — exact weighted multi-block Brun error

**Setup.** Fix `J : ℕ`, `P : Fin J → Finset α` pairwise disjoint, `p : α → ℚ` with `0 ≤ p q ≤ 1`, `b ≥ 1`. Put
`t j := 2b − 1 + 2j`, `T j := t j + 1 = 2b + 2j`, `X j := ∑_{q ∈ P j} p q`, `S j := ∑_{i ≤ j} X i`,
`V_gt j := ∏_{i > j} ∏_{q ∈ P i} (1 − p q)`, `P_{<j} := ⋃_{i < j} P i`, `U := ⋃_{i < J} P i`,
`w(A) := ∏_{q ∈ A} p q`, `e_m(R) := ∑_{A ⊆ R, |A| = m} w(A)`, and let `T_K(R)` be the project's alternating block remainder, with the verified interface `0 ≤ T_K(R) ≤ e_K(R)`. Finally
`goodLt j := {A ⊆ P_{<j} : |A| ≤ t_{j−1}}`, `K(A) := T j − |A|`.

**Theorem.** `0 ≤ ∏_{q∈U}(1−p q) − ∑_{T⊆U, χ⁻(T)} (−1)^{|T|} w(T) ≤ ∑_j V_gt j · S j^{T j} / (T j)!`.

**Step 1 (first-failure identity).** Write each `T = A ⊔ B ⊔ C` with `A ⊆ P_{<j}`, `B ⊆ P j`, `C ⊆ ⋃_{i>j} P i`. A subset is kept (`χ⁻`) while `|A| + |B| ≤ t j` at every block; it is *first* rejected at the least `j` with `|B| ≥ T j − |A| = K(A)`, and then `|A| ≤ t_{j−1}` (otherwise it had already failed at `j−1`). Subtracting the kept part from the full product telescopes over the first-failure index, the outer blocks contributing exactly `V_gt j` and the `B`-tail in block `j` being `(−1)^{K(A)} T_{K(A)}(P j)`:

`∏(1−p q) − ∑_{χ⁻(T)}(−1)^{|T|}w(T) = ∑_j V_gt j ∑_{A∈goodLt j} (−1)^{|A|+K(A)} w(A) T_{K(A)}(P j)`.

**Exact sign.** `|A| + K(A) = |A| + (T j − |A|) = T j = 2b + 2j`, hence
`(−1)^{|A|+K(A)} = (−1)^{2b+2j} = +1` — every block error enters with weight `+1`, and the left side equals `∑_j V_gt j ∑_{A∈goodLt j} w(A) T_{K(A)}(P j)`.

**Step 2 (weighted bounds).** Since `p q ∈ [0,1]`, `0 ≤ V_gt j ≤ 1`, and `w(A) ≥ 0`. By `brun_weighted_single_block_bounds`, `0 ≤ T_K ≤ e_K`; by `brun_esym_le_pow_div_fact`, `K! · e_K(P j) ≤ X j^K`, i.e. `e_K(P j) ≤ X j^K / K!`. Chaining,

`0 ≤ LHS ≤ ∑_j V_gt j ∑_{A∈goodLt j} w(A) · X j^{T j−|A|} / (T j−|A|)!`.

**Step 3 (Cauchy product).** Group by `m = |A|`. Disjointness gives `e_m(P_{<j}) = ∑_{A⊆P_{<j}, |A|=m} w(A)`, and `goodLt j` only discards `A` with `m > T j`, where the factorial is undefined; adding those non-negative terms,

`∑_{A∈goodLt j} w(A) X j^{T j−|A|}/(T j−|A|)! ≤ ∑_{m=0}^{T j} e_m(P_{<j}) X j^{T j−m}/(T j−m)!`.

Because `e` is multiplicative over the disjoint `P i` and `e_{m_i}(P i) ≤ X i^{m_i}/m_i!`, the last sum is a sub-sum of the multinomial expansion of `S j^{T j}/T j!`:

`∑_{m=0}^{T j} e_m(P_{<j}) X j^{T j−m}/(T j−m)! ≤ ∑_{k_0+⋯+k_j=T j} ∏_{i≤j} X i^{k_i}/k_i! = S j^{T j}/T j!`.

Steps 1–3 give the theorem.

**Step 4 (no term is lost).** Every `m` with `m ≤ t_{j−1} ≤ T j − 2` appears exactly once in `e_m(P_{<j})` with `K(A) = T j − m ≥ 2`, so all exponents and factorials are legitimate, and the only dropped terms have `m > T j` and are non-negative. Each inequality is either exact bookkeeping or a verified `≤`; no constant is weakened.

**Summary**
1. The sign is exactly `(−1)^{|A|+K(A)} = (−1)^{T j} = +1` since `T j = 2b + 2j` is even.
2. Each block error is bounded by `T_K ≤ e_K ≤ X j^K/K!`, and the Cauchy product collapses it to `S j^{T j}/T j!`.
3. Hence `0 ≤ ∏(1−p q) − sieve ≤ ∑_j V_gt j · S j^{T j}/T j!`, using only already Lean-verified pieces (`brun_s0_bound_rational`, `s_0 ≤ 91/9 < 11`, fixes the initial weight).