Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete Lean 4 blueprints (Mathlib v4.36.0, zero `sorry`, zero `native_decide`) for:
1. **`survFactor_le_half_of_even`**: `∀ {n : ℕ}, 2 ≤ n → Even n → survFactor n ≤ n / 2`.
   (And **`survFactor_le_third_of_three_dvd`**: `∀ {n : ℕ}, 1 ≤ n → 3 ∣ n → survFactor n ≤ n / 3`.)
   Hint: prove `2 * survFactor n ≤ n` for even `n` directly from `survFactor_eq_card_survivors` + `surv_half_card_eq` OR directly from `survFactor`: `2 * 2^(v_2 - 1) = 2^(v_2)` and `p^(v_p - 1) * (p - 2) ≤ p^(v_p)`! (Even cleaner: `survFactor_le_third_of_three_dvd` uses `3 * (3^(v_3 - 1) * 1) = 3^v_3`!)
2. **`no_zero_ge_fortynine`**: `∀ {n : ℕ}, 0 < n → a n = 0 → n ∉ ({1, 6, 30, 54} : Finset ℕ) → 49 ≤ n ∧ ¬ n.Prime`
   (using `no_zero_with_survFactor_le_twentythree`, `no_zero_of_prime`, `survFactor_le_half_of_even`, `survFactor_le_third_of_three_dvd`, and Wave 25 A4's clean `Ω`-case split — zero enumeration!).
3. **`brun_p6_saving_check`**: pure real-algebra lemma checking `I_bare(s, 0.5) = 2 * (Real.log (s / 2) - 1 + 2 / s)` at `s = 22.083`:
   `2 * (Real.log (11.0416 : ℝ) - 1 + 2 / 22.083) < 3` (using `Real.log` bound or elementary `exp(2.5) > 11.0416` via Taylor series of `exp`!) and check `s_0^+ = 4 + 2 / (Real.exp (1/4) - 1) < 11.05` (via `Real.exp (1/4) > 1 + 1/4 + (1/4)^2/2 + (1/4)^3/6`!).
4. Check if `ProofGen.A109905` baseline **184** audited theorems needs any structural cleanup.
End with a 3-line summary.