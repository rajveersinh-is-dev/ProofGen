Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete Lean 4 code blueprints (Mathlib v4.36.0, NO `sorry`, NO `native_decide`) for:
1. `P_even_eq_sq_sub_sq`: for all `m k : ℕ` with `k ≤ m`, prove:
   `P (2 * m) k = m ^ 2 + 1 - (m - k) ^ 2`
   and `a_even_eq_zero_iff`: `a (2 * m) = 0 ↔ ∀ j ∈ Finset.range m, ¬ (m ^ 2 + 1 - j ^ 2).Prime` (for `m ≥ 1`, using the bijection `j = m - k` between `k ∈ [1, m]` and `j ∈ [0, m - 1]`).
2. `singular_series_factor_eq`: for any `p : ℚ` with `p ≠ 0` and `p ≠ 1`, prove:
   `(1 - 2 / p) / (1 - 1 / p) = 1 - 1 / (p - 1)`
   and for `p ≥ 3`, `1 - 2 / p ≤ 1 - 1 / (p - 1)` and `1 - 1 / (p - 1) = (p - 2) / (p - 1)`.
3. `a_pos_of_prime_witness`: for any `n k : ℕ` with `1 ≤ k`, `2 * k ≤ n`, and `(k * (n - k) + 1).Prime`, prove `0 < a n` (using `a_pos_iff`).
4. `a_pos_on_small_candidates`: write the clean tactic blueprint proving `a n ≠ 0` (i.e. `0 < a n`) for a list of explicit `(n, k)` witness pairs — e.g. `[(2,1),(3,1),(4,2),(5,2),(7,2),(8,2),(9,2),(10,2),(11,2),(12,2),(14,2),(15,2),(16,2),(18,2),(20,2),(21,2),(22,2),(24,2),(27,2),(33,2),(36,2),(42,2),(45,2),(48,2),(60,2),(66,2),(90,2)]` (check arithmetic for every pair — replace any composite witness with the true minimal `k`!) — and chaining with our verified `survFactor_le_nine_imp_le_ninety` to state:
   `∀ n, 0 < n → a n = 0 → n ∉ ({1, 6, 30, 54} : Finset ℕ) → 10 ≤ survFactor n`.
Conclude with a 3-line summary.