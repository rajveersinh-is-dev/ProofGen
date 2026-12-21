Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete, zero-`sorry`, zero-`native_decide` Lean 4 blueprints (Mathlib v4.36.0) for **4 substantive theorems** (Wave 30, crossing **209** audited theorems!):
1. **`P_even_two_j_mod_four`**: for all `m j : ℕ`, `j ≤ m → P (2 * m) (2 * j) % 4 = 1`.
2. **`P_two_mod_four_even_j_mod_eight`**: for all `m j : ℕ`, `Odd m → j ≤ m → P (2 * m) (2 * j) % 8 = 1`.
3. **`P_four_mul_even_j_mod_eight`**: for all `m j : ℕ`, `Even m → j ≤ m → P (2 * m) (2 * j) % 8 = if Even j then 1 else 5`.
4. **`a_pos_iff_exists_sum_mul_prime`**: exact divisor-pair sumset characterization of A109905:
   `∀ {n : ℕ}, a n > 0 ↔ ∃ k m : ℕ, 1 ≤ k ∧ k ≤ m ∧ k + m = n ∧ (k * m + 1).Prime`.
   (Use our existing `a_pos_iff` from `BasicLemmas.lean`: `a n > 0 ↔ ∃ k ∈ Finset.Icc 1 (n / 2), (P n k).Prime`! In the forward direction take `m := n - k`; in the backward direction take `k` and note `k ≤ n / 2` and `n - k = m`!)
End with a 3-line summary.