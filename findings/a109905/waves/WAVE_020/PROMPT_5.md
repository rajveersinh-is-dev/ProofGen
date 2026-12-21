Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete Lean 4 code blueprints (Mathlib v4.36.0, NO `sorry`, NO `native_decide`) for:
1. `N_surv_dvd_factor_bounds_fifteen`: extend our verified `N_surv_dvd_factor_bounds` to `survFactor n ≤ 15`:
   prove `(∀ p ∈ n.primeFactors, p ≤ 17) ∧ v₂ ≤ 4 ∧ v₃ ≤ 3 ∧ v₅ ≤ 2 ∧ v₇ ≤ 1 ∧ v₁₁ ≤ 1 ∧ v₁₃ ≤ 1 ∧ v₁₇ ≤ 1`.
2. `survFactor_small_evals`: concrete kernel checks `survFactor 6 = 1`, `survFactor 30 = 3`, `survFactor 54 = 9`, `survFactor 210 = 15` (via a tiny `survFactor_eq_of_factorization` helper or explicit `Nat.factorization` + `Nat.primeFactors` evaluation using `norm_num`!).
3. `a_zero_card_S_ge_eight_of_le_fifteen`: clean statement tying `survFactor n ≤ 15 → n ∈ finset50` + 46 prime witnesses + `survFactor_eq_card_survivors` + `surv_half_card_eq` + `survFactor_even_iff_four_dvd` to prove:
   `∀ n > 0, a n = 0 → n ∉ ({1, 6, 30, 54} : Finset ℕ) → 8 ≤ (S n).card`.
   (Check parity boundary explicitly: `16 ≤ survFactor n`; if `4 ∣ n`, `16 / 2 = 8`; if `4 ∤ n`, odd `≥ 17`, `(17 - 1) / 2 = 8`!)
4. Note cleanly that `ProofGen.A109905` currently has **166** verified theorems with zero `sorry`, zero `native_decide`, zero custom axioms.
Conclude with a 3-line summary.