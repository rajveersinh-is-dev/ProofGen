# Project A109905 — Wave 2, Agent 5: Lean 4 Formalization & Adversarial Proof Audit

You are **Agent 5** in **Wave 2** (five parallel OpenCode Subquadratic agents) for Project A109905.

## Context (DO NOT repeat Wave 1!)
Already **built & axiom-audited** in `ProofGen/A109905/` (49 theorems, exit 0, standard axioms only):
- `Statement.lean`: `P`, `a`, `knownZeros`, `conjecture`, `noAdditionalZeros`, `conjecture_iff_not_noAdditionalZeros`
- `BasicLemmas.lean`: `a_eq_zero_iff`, `a_pos_iff`, `a_1..a_6, a_30, a_54`, `not_isSquare_n_sq_add_four`, `P_two_mul_int`, `P_add_sub_P_int`, `P_add_add_P_sub_int`, `P_bezout_int`, `dvd_bezout_of_dvd_P_pair`, `linear_sub_discriminant_int`, `n_sq_add_four_eq_*`
- `Divisibility.lean`: parity, mod-3, `6 ∣ n`, `dvd_P_of_dvd_n_of_sq_modEq_one`, `dvd_P_iff_zmod_sq`, `not_dvd_P_of_not_isSquare`
- `Congruences.lean`: `P_six_mul_mod_36`, `P_six_mul_mod_72_of_odd`, `P_six_mul_mod_72_eq_37_iff`, `two_dvd_P_iff`, `four_dvd_P_iff`, `eight_dvd_P_iff`, `dvd_P_iff_sq_modEq_one_of_dvd`, **Theorem C** (`not_dvd_P_of_dvd_k`, `exists_not_dvd_P`, `no_finite_covering`, `no_finite_covering_six_mul`)
- `PrimeExistence.lean`: `a_pos_of_three_mul_sub_eight_prime`
- `Covering.lean`: `exists_dvd_P_iff_legendreSym` (`p ≤ n`)

## Mandatory Rules
- **NO `sorry`, `admit`, custom `axiom`, `native_decide`, `ofReduceBool`, `trustCompiler`, or `unsafe`!**
- **Do NOT edit any file under `ProofGen/` in Wave 2** (Antigravity gates integration into `ProofGen/A109905/`).
- **NO brute-force search**, NO integer scanning for zeros!
- Draft and **type-check via `lake env lean <temp_file>`** (outside `ProofGen/`), verifying exit 0 AND `#print axioms`!
- Write ONLY to `findings/a109905/waves/WAVE_002/AGENT5.md`. Finish cleanly within ~7 minutes.

## Wave 2 Assignment: High-Value Formal Theorems + Adversarial Audit
Draft, compile, and axiom-audit ALL of the following reusable Lean 4 theorems (ready for direct Wave 2 integration into `ProofGen/A109905/`):

1. **`a_pos_iff_exists_shifted_prime_factorization`** (Programme A, Wave 2 bridge):
   ```lean
   theorem a_pos_iff_exists_shifted_prime_factorization (n : ℕ) :
       0 < a n ↔ ∃ p u v : ℕ, p.Prime ∧ 1 ≤ u ∧ u ≤ v ∧ u + v = n ∧ u * v = p - 1
   ```
   (Verify edge cases `n = 0, 1, 2` carefully!)

2. **`not_dvd_two_P_of_ge_n`** (Wave 2 Agent 4's pairwise-coprimality theorem!):
   ```lean
   theorem not_dvd_two_P_of_ge_n {p n k₁ k₂ : ℕ} (hp : p.Prime)
       (h1 : 1 ≤ k₁) (h12 : k₁ < k₂) (h2 : k₂ ≤ n / 2) (hpn : n ≤ p) :
       ¬ (p ∣ P n k₁ ∧ p ∣ P n k₂)
   ```
   (Proof: `p ∣ P n k₂ - P n k₁ = (k₂ - k₁) * (n - k₁ - k₂)` in `ℤ`; both factors are strictly between `0` and `n`, so `p ≥ n` can divide neither!)
   Also prove the sharper **`dvd_sub_or_add_of_dvd_two_P`**:
   for any prime `p` dividing both `P n k₁` and `P n k₂` (`1 ≤ k₁ < k₂ ≤ n/2`), `p ∣ (k₂ - k₁) ∨ p ∣ (n - k₁ - k₂)`.

3. **`lcm_covering_gt`** (Agent 4 §2.3, refined period barrier!):
   ```lean
   theorem lcm_covering_gt {n : ℕ} (hn : 2 ≤ n) (Q : Finset ℕ)
       (hQ : ∀ q ∈ Q, q.Prime) (h2 : 2 ∈ Q)
       (hcover : ∀ d ∈ Finset.range (n - 1), d % 2 = n % 2 →
         ∃ q ∈ Q, (d : ZMod q) ^ 2 = (n : ZMod q) ^ 2 + 4) :
       n < Q.lcm id
   ```
   (Double-check edge cases `n = 2, 3, 4`! Wait: check `d = n` — if `M = Q.lcm id ≤ n`, does `M` or `M - n`? **Adversarially test `n = 4`, `Q = {2}`**! For `n = 4`, `range 3 = {0, 1, 2}`, even `d` are `{0, 2}`, both satisfy `d^2 ≡ 0 ≡ 4^2+4 (mod 2)`! **So `Q = {2}` DOES cover `D_4` while `Q.lcm id = 2 ≤ 4`!!** Catching that counterexample means `Q` needs to cover via `q ∣ P n k` — NO! Check `n = 4, k = 1, 2`: `P 4 1 = 4` (div by 2), `P 4 2 = 5` (NOT div by 2), so `d = 0` gives `P 4 2 = 5`, where `2 ∣ d^2 - (n^2+4) = -20` is true ONLY because `4 ∣ 20` fails? No, `2` divides `4 * 5 = 20`! So `q = 2` needs `q ≠ 2` in `d^2 ≡ n^2+4 (mod q)` — for `q = 2` we must use `P n k`, NOT `d^2 ≡ n^2+4 (mod 2)`! **Verify and fix the exact statement!**)

4. **`sq_add_four_poly_natDegree_zero` and `sq_add_four_poly_int_eq_zero`** (corrected Agent 1 Theorem 4.3!):
   ```lean
   theorem sq_add_four_poly_natDegree_zero (g q : Polynomial ℚ) (h : g ^ 2 + 4 = q ^ 2) :
       g.natDegree = 0
   theorem sq_add_four_poly_int_eq_zero (g q : Polynomial ℤ) (h : g ^ 2 + 4 = q ^ 2) :
       g = 0
   ```

5. **`a_eq_zero_iff_forall_exists_prime_dvd_le`** (exact small-factor certificate characterization):
   ```lean
   theorem a_eq_zero_iff_forall_exists_prime_dvd_le {n : ℕ} (hn : 2 ≤ n) :
       a n = 0 ↔ ∀ k ∈ Finset.Icc 1 (n / 2), ∃ p : ℕ, p.Prime ∧ p ∣ P n k ∧ p ≤ n / 2 + 1 ∧ p < P n k
   ```
   (Verify `p = n / 2 + 1` bound for `n = 2, 3, 4, 5, 6`!)

6. **`a_pos_of_four_mul_sub_fifteen_prime`** (`k = 4`, `n ≥ 8`) and **`P_two_mul_three_pow_six_mul`** (`n = 2 * 3^b`, `k = 6 * j`) plus **`five_not_dvd_P_two_mul_three_pow_of_even_b`** (`Even b → b ≥ 2 → ¬ 5 ∣ P (2 * 3^b) (6 * j)` for `j ≤ 3^(b-1)`!).

7. **Report exact `lake env lean` exit code, `#print axioms` output for every theorem, and any edge-case counterexamples found!**

Write `findings/a109905/waves/WAVE_002/AGENT5.md` and conclude with a 3-line summary.
