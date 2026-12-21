Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete Lean 4 code blueprints (Mathlib v4.36.0, NO `sorry`, NO `native_decide`) for:
1. `surv_even_iff_four_dvd`: for all `n : ℕ` (`0 < n`), prove:
   `Even (survFactor n) ↔ 4 ∣ n`.
   (Every odd prime `p ≥ 3` has `p^(e-1) * (p - 2)` odd, so `survFactor n` is even iff `2 ∣ n` and `n.factorization 2 ≥ 2`, iff `4 ∣ n`!)
2. `a_zero_imp_card_surv_ge_five_of_eq`: given `survFactor n = N_n` (and using our verified `no_zero_with_survFactor_le_nine` + `surv_half_card_eq` + `surv_even_iff_four_dvd`), prove:
   `0 < n → a n = 0 → n ∉ ({1, 6, 30, 54} : Finset ℕ) → 5 ≤ (N_n - 1 + if 4 ∣ n then 1 else 0) / 2`.
   (Check both `4 ∣ n` (`N_n ≥ 10 ⇒ (N_n)/2 ≥ 5`) and `4 ∤ n` (`N_n` odd and `≥ 10 ⇒ N_n ≥ 11 ⇒ (N_n - 1)/2 ≥ 5`)!)
3. `primorial_horn_one_bis`: strengthen our verified `horn_one_bis_combined_bound` using `∏_{p ∈ Q_in} p ≤ N` and `∏_{q ∈ Q_ram} q ≤ N ^ 2 + 4` (for `Q_in ⊆ N.primeFactors` and `Q_ram ⊆ (N ^ 2 + 4).primeFactors`):
   prove `(∏ p ∈ Q_in, p) * (∏ q ∈ Q_ram, q) ≤ N * (N ^ 2 + 4)` (1-liner via `Nat.prod_primeFactors_dvd` / `Finset.prod_dvd_prod`!).
4. `even_n_two_adic_count`: for any odd `m : ℕ` (`m ≥ 1`), prove:
   `((Finset.range m).filter (fun j => Odd (m ^ 2 + 1 - j ^ 2))).card = (m - 1) / 2`.
   (Since `m` is odd, `m^2 + 1` is even, so `m^2 + 1 - j^2` is odd iff `j` is odd; count odd `j < m` via the bijection `t ↦ 2 * t + 1` from `Finset.range ((m - 1) / 2)` — wait, check `m = 3`: odd `j < 3` is `{1}`, count `1 = (3 - 1)/2`; `m = 5`: `{1, 3}`, count `2 = (5 - 1)/2`! Exact!)
Conclude with a 3-line summary.