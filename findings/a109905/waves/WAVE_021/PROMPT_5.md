Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a crisp, exact Lean 4 formalization & adversarial audit report for Project A109905 Wave 21 Agent 5:
**Blueprint for Two High-Value Lean 4 Theorems (`brun_sieve_lower_bound_ratio` and `no_zero_with_card_S_lt_twelve`).**
Currently `ProofGen.A109905` has **169** audited theorems (zero `sorry`, zero `native_decide`, std axioms only, full-repo `lake build` exit 0, 19444 jobs).
1. **Unifying the Brun Sieve Analytic Chain in Lean 4:**
   We already have in `Covering.lean` and `PrimeExistence.lean`:
   - `brun_weighted_multi_block_error_le`
   - `interval_block_rem_abs_le`
   - `inv_one_sub_le_exp_two_mul` & `inv_prod_one_sub_le_exp_two_sum`
   - `brun_exp_ratio_at_quarter_lt_one` (`exp(1/2) * (e/8)^2 < 1`)
   - `brun_stirling_lower` (`(n : ℝ)^n ≤ Real.exp n * n.factorial`)
   - `tau_eq_two_pow_card_primeFactors_of_squarefree`
   Design the exact clean Lean 4 theorem statement and short proof strategy for a **single combined theorem** `brun_block_ratio_le_half`: given `b, c : ℕ` with `c = 2`, `δ = 1/4`, `n ≥ 1`, and a `Finset` of primes `q ≥ 5` with `∑ 1/q ≤ 1/4` (or block product bound `∏ (1 - 2/q)^{-1} ≤ exp(2 ∑ 2/q)`), prove the exact exponential-factor inequality `(∏_{i} (1 - 2/p_i)^{-1}) * (e * (∑ 2/p_i) / (2n))^{2n} ≤ ...` with zero `sorry` and zero `native_decide`! Point out any subtle missing bridge lemma (e.g., `((∑ w) ^ (2n)) / (2n)! ≤ (e * (∑ w) / (2n))^{2n}` from `brun_stirling_lower`!).
2. **Exact Audit of `survFactor n ≤ 23` (`12 ≤ |S(n)|`):**
   Using exact arithmetic, the set `{n > 0 : survFactor n ≤ 23}` has **72** elements (54 already Lean-verified for `≤ 15`, plus **18** new elements for `16 ≤ survFactor n ≤ 23`), and **`max n = 210` is STILL unchanged!**
   Verify the odd prime bound (`p - 2 ≤ 23 ==> p ≤ 23`, since `25` is composite!) and check the 18 new elements' `p`-adic limits (`v_2 ≤ 5` since `2^4 = 16 ≤ 23 < 32`, `v_3 ≤ 3` since `3^2 = 9 ≤ 23 < 27`, `v_5 ≤ 2` since `3*5 = 15 ≤ 23 < 75`, `v_7 ≤ 1` since `5*7 = 35 > 23`, `v_11..v_23 ≤ 1`).
   Verify that `24 ≤ survFactor n` implies `12 ≤ |S(n)|` for BOTH parities (`4 | n`: `24/2 = 12`; `4 ∤ n`: odd `≥ 25`, `(25-1)/2 = 12`!).
3. **Adversarial Check:** Flag any hidden hypothesis or proof pitfall in either theorem.
End with a 3-line summary.