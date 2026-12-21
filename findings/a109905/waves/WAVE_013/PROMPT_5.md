Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete Lean 4 code blueprints (Mathlib v4.36.0, NO sorry, NO native_decide) for:
1. brun_weighted_single_block_bounds (W12 A1's 15-line inductive lemma — monumental Lean 4 building block for `Theorem J2-Brun`!):
   For any finite set `R : Finset α`, weights `p : α → ℚ` with `∀ q ∈ R, 0 ≤ p q ∧ p q ≤ 1`, and `K : ℕ`, define:
     `T R K := ∑ B ∈ R.powerset.filter (fun B => K ≤ B.card), (-1 : ℚ) ^ (B.card - K) * ∏ q ∈ B, p q`
     `e R K := ∑ B ∈ R.powerset.filter (fun B => B.card = K), ∏ q ∈ B, p q`
   Prove: `0 ≤ T R K ∧ T R K ≤ e R K`!
   (Use W12 A1's exact recursion on `insert r R'`: `T (insert r R') (K+1) = T R' (K+1) + p r * T R' K` and `e (insert r R') (K+1) = e R' (K+1) + p r * e R' K`!)
2. brun_esym_le_pow_div_fact: for any finite set `R : Finset α` and `p : α → ℚ` with `∀ q ∈ R, 0 ≤ p q`, and any `K : ℕ`:
   `(Nat.factorial K : ℚ) * (∑ B ∈ R.powerset.filter (fun B => B.card = K), ∏ q ∈ B, p q) ≤ (∑ q ∈ R, p q) ^ K`.
3. effective_small_r_bound_ineq: for `r0 : ℕ`, `c : ℚ` with `0 < c`, and `L : ℚ` with `2 * (3 ^ r0 : ℚ) / c ≤ L`,
   `(1 / 2) * L * c ≥ (3 ^ r0 : ℚ)`.
4. pow_order_two_three_five_mod_thirteen: for any `b c : ℕ`,
   `(2 * 3 ^ b * 5 ^ c) ^ 2 + 4 ≡ 4 * 9 ^ b * (12 : ℕ) ^ c + 4 [MOD 13]`.
Conclude with a 3-line summary.