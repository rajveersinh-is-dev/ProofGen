Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete, zero-`sorry`, zero-`native_decide` Lean 4 blueprints (Mathlib v4.36.0) for **4 crystal-clear theorems** (Wave 31, crossing **213** audited theorems!):
1. **`a_even_eq_zero_iff_ne_prime_add_sq`**: for all `m : ℕ` with `1 ≤ m`,
   `a (2 * m) = 0 ↔ ∀ p r : ℕ, p.Prime → p + r ^ 2 ≠ m ^ 2 + 1`.
   (Use `a_eq_zero_iff` or `a_pos_iff` + `P_even_eq_sq_sub_sq`: if `p + r^2 = m^2 + 1`, then `r ≤ m - 1` since `p ≥ 2`, so take `k := m - r ∈ [1, m]` and `P (2*m) k = p`!)
2. **`a_zero_iff_forall_parity_composite`**: for all `n : ℕ` with `2 ≤ n`,
   `a n = 0 ↔ ∀ s : ℕ, s + 2 ≤ n → s % 2 = n % 2 → ¬ ((n ^ 2 + 4 - s ^ 2) / 4).Prime`.
   (Use `k := (n - s) / 2 ∈ [1, n / 2]`, verify `4 * P n k = n^2 + 4 - s^2`!)
3. **`seven_not_dvd_sq_add_four`**: for all `N : ℕ`, `¬ (7 ∣ N ^ 2 + 4)` (so `7 ∉ Q_ram(N)` for ALL `N`!).
4. **`seven_dvd_P_iff_of_mod_two_five`**: for all `N k : ℕ` with `k ≤ N` and `N % 7 = 2 ∨ N % 7 = 5`,
   `7 ∣ P N k ↔ (k % 7 = 4 ∨ k % 7 = 5) ∧ N % 7 = 2 ∨ (k % 7 = 2 ∨ k % 7 = 3) ∧ N % 7 = 5`.
   (Check: for `N ≡ 2 (7)`, `k(2-k)+1 ≡ 0 (7) ⇒ k ∈ {4, 5}`; for `N ≡ 5 (7)`, `k(5-k)+1 ≡ 0 (7) ⇒ k ∈ {2, 3}`!)
End with a 3-line summary.