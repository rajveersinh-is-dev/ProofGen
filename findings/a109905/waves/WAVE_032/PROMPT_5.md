Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete, zero-`sorry`, zero-`native_decide` Lean 4 blueprints (Mathlib v4.36.0) for **4 clean theorems** (Wave 32, crossing **217** audited theorems!):
1. **`eleven_not_dvd_sq_add_four`**: `∀ N : ℕ, ¬ (11 ∣ N ^ 2 + 4)`.
2. **`nineteen_not_dvd_sq_add_four`**: `∀ N : ℕ, ¬ (19 ∣ N ^ 2 + 4)`.
3. **`not_dvd_sq_add_four_of_mod_four_eq_three`**: **GENERAL THEOREM!**
   For any prime `q : ℕ` with `q % 4 = 3` and any `N : ℕ`, `¬ (q ∣ N ^ 2 + 4)`!
   (Proof strategy: `N^2 + 4 ≡ 0 (mod q)` in `ZMod q` implies `(N : ZMod q)^2 = -4 = -(2^2)`, and since `q ≠ 2`, `(N * 2⁻¹)^2 = -1`, contradicting `ZMod.exists_sq_eq_neg_one_iff`!)
   (Wait: once we have this general theorem, `seven_not_dvd_sq_add_four`, `eleven_not_dvd_sq_add_four`, `nineteen_not_dvd_sq_add_four`, `twentythree_not_dvd_sq_add_four` are ALL 1-line corollaries!)
4. **`survFactor_dvd_prime_le`**: for any `n p : ℕ` with `2 ≤ n`, `p.Prime`, `p ∣ n`, and `5 ≤ p`:
   `p - 2 ≤ survFactor n` (hence `survFactor n ≤ B → p ≤ B + 2`, the foundational Wave 31 A2 theorem!).
End with a 3-line summary.