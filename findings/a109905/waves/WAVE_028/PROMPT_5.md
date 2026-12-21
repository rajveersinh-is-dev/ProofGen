Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete, zero-`sorry`, zero-`native_decide` Lean 4 blueprints (Mathlib v4.36.0) to cross **200+ audited theorems** (197 → **201+**!):
1. **`gcd_P_six_mul_step_dvd`**: exact `6 ∣ N` specialization of `gcd_P_shift_dvd` (Wave 28 A1)!
   For all `t j : ℕ` with `j + 1 ≤ t`, if `Nat.Coprime (P (6 * t) (6 * j)) (6 * t)`, then:
   `(Nat.gcd (P (6 * t) (6 * j)) (P (6 * t) (6 * (j + 1))) : ℤ) ∣ 9 * (t : ℤ) ^ 2 - 8`.
   (Proof check: `gcd_P_shift_dvd` at `N = 6t, k = 6j, d = 6` gives `gcd ∣ 36 * (36 t^2 + 4 - 36) = 144 * (9 t^2 - 8)`. Since `P (6t) (6j)` is coprime to `6t`, it's coprime to `2` and `3`, hence to `144 = 2^4 * 3^2`, so `gcd ∣ 9 t^2 - 8`!)
2. **`P_six_mul_mid_eq`**: exact symmetry peak identity (Wave 28 A1)!
   For all `t : ℕ` with `1 ≤ t`, `P (6 * (2 * t + 1)) (6 * t) = 9 * (2 * t + 1) ^ 2 - 8`
   (and `P (6 * (2 * t + 1)) (6 * (t + 1)) = 9 * (2 * t + 1) ^ 2 - 8`, by `P_symm`!).
3. **`gcd_P_add_one_dvd`**: exact `d = 1` specialization:
   `∀ {N k : ℕ}, k + 1 ≤ N → Nat.gcd (P N k) (P N (k + 1)) ∣ N ^ 2 + 3`.
4. **`P_even_mul_coprime_two`**: `∀ {N k : ℕ}, Even N → k ≤ N → Nat.Coprime (P N k) N → Odd (P N k)`.
End with a 3-line summary.