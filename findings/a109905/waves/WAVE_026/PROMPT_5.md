Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete, zero-`sorry`, zero-`native_decide` Lean 4 blueprints (Mathlib v4.36.0) for:
1. **`not_dvd_P_sq_of_ram_simple`**: closing Wave 25 A1's `rho_N(p^2)` gap in Lean 4!
   For any odd prime `p` (`p ≠ 2`) and `N, k : ℕ` (`k ≤ N`):
   if `p ∣ N ^ 2 + 4` and `¬ p ^ 2 ∣ N ^ 2 + 4`, then `¬ p ^ 2 ∣ P N k`!
   (Proof outline: `4 * P N k = (N^2 + 4) - (N - 2*k)^2` in `ℤ`; if `p^2 ∣ P N k`, then `p ∣ N^2 + 4` and `p ∣ 4 * P N k` imply `p ∣ (N - 2*k)^2`, hence `p ∣ N - 2*k` since `p.Prime`, hence `p^2 ∣ (N - 2*k)^2`, hence `p^2 ∣ N^2 + 4`, contradiction!)
2. **`card_hit_le_sum_inv_bound`**: exact Wave 26 A3 harmonic-sum covering lemma!
   For any `N z : ℕ` (`2 ≤ z`), `Q : Finset ℕ` (`∀ q ∈ Q, q.Prime ∧ z ≤ q ∧ q ≤ N / 2`), and `H : Finset ℕ` (`H ⊆ Finset.Icc 1 (N / 2)`):
   if `∀ k ∈ H, ∃ q ∈ Q, q ∣ P N k` and every `q ∈ Q` satisfies the two-root condition, then:
   `(H.card : ℝ) ≤ 2 * (N : ℝ) * ∑ q ∈ Q, (1 : ℝ) / q` (AND `H.card ≤ Q.card * (2 * (N / z))` — wait: check `N / q + 2 ≤ 2 * (N / q)`! At `q = N/2`: `N / q = 2`, `2 + 2 = 4 = 2 * 2`, EXACT! At `q = N/2 - 1`: `N / q = 2`, `2 + 2 = 4 = 2 * 2`, EXACT! Since `q ≤ N / 2 ==> 2 ≤ N / q ==> N / q + 2 ≤ 2 * (N / q) ≤ 2 * N / q`!).
3. **`brun_p6_piecewise_numeric`**: exact real-algebra Lean 4 check of the 2-piece `P_6` bound (`s = 22, t_sp = 0.4072`):
   `1.0008 * (2 * (Real.log (22 * 0.4072) - 4 * 0.4072 + 4 / 22)) + 1.0369 * (2 * (Real.log (0.5 / 0.4072) - 2 * (0.5 - 0.4072))) < 2.99`
   (Give explicit rational Taylor bounds for both `Real.log` terms — check `22 * 0.4072 = 8.9584 < e^{2.2}` and `0.5 / 0.4072 < e^{0.21}`!).
End with a 3-line summary.