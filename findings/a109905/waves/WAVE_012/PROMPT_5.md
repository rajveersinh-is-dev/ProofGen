Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete Lean 4 code blueprints (Mathlib v4.36.0, NO sorry, NO native_decide) for:
1. brun_multi_block_mobius_le: given pairwise disjoint finite sets `P : Fin J → Finset α` and `b : ℕ` with `1 ≤ b`,
   define `t j := 2 * b - 1 + 2 * j` (0-indexed `j : ℕ`),
   `chiMinus T := ∀ j : Fin J, (∑ i ∈ Finset.univ.filter (· ≤ j), (T ∩ P i).card) ≤ t j.val`,
   and prove for every `S ⊆ Finset.univ.biUnion P`:
     `∑ T ∈ S.powerset.filter chiMinus, (-1 : ℤ) ^ T.card ≤ if S = ∅ then 1 else 0`.
   (Use the exact first-failing-index partition `F_j(S)` + our already-verified `brun_single_block_mobius_nonneg`!)
2. effective_omission_cost_le_two: for any prime `p : ℕ` with `3 ≤ p` (in `ℚ`),
   `((p : ℚ) - 1) / ((p : ℚ) - 2) ≤ 2`!
   (Exact 1-line lemma backing Theorem PD-Effective's single-prime `p*` omission cost!)
3. effective_density_bound_one_eighth: if `c₁ : ℚ` satisfies `1/8 ≤ c₁` and `p* ≥ 3`, then `(1/4) * ((p* - 2)/(p* - 1)) ≥ 1/8`!
4. pow_order_two_three_five_mod_seven: for any `b c : ℕ`,
   `(2 * 3 ^ b * 5 ^ c) ^ 2 + 4 ≡ 4 * 2 ^ (b + 2 * c) + 4 [MOD 7]`!
Conclude with a 3-line summary.