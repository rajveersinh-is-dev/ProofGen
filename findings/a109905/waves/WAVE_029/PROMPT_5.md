Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete, zero-`sorry`, zero-`native_decide` Lean 4 blueprints (Mathlib v4.36.0) for **4 substantive algebraic theorems** (Wave 29, crossing **205** audited theorems!):
1. **`cyclotomic_two_mul_odd_eq`**: for any odd `m : ℕ` (`Odd m`), in `ℤ[X]`:
   `Polynomial.X ^ (2 * m) + 1 = ∏ d ∈ m.divisors, Polynomial.cyclotomic (4 * d) ℤ`.
   (Proof strategy: apply `Polynomial.X_pow_sub_one_eq_prod_cyclotomic` to `4 * m` and `2 * m`! Every divisor of `4 * m` either divides `2 * m` or equals `4 * d` for some `d ∣ m` because `m` is odd! Factor `X^(4*m) - 1 = (X^(2*m) - 1) * (X^(2*m) + 1)` and cancel the nonzero-divisor `X^(2*m) - 1` in the integral domain `ℤ[X]`!)
2. **`P_six_mul_mid_eq_right`**: for all `t : ℕ` with `1 ≤ t`,
   `P (6 * (2 * t + 1)) (6 * (t + 1)) = 9 * (2 * t + 1) ^ 2 - 8`.
3. **`P_six_mul_diff_eq`**: for all `t j r : ℕ` with `j + r ≤ t`,
   `(P (6 * t) (6 * (j + r)) : ℤ) - (P (6 * t) (6 * j) : ℤ) = 36 * (r : ℤ) * ((t : ℤ) - 2 * (j : ℤ) - (r : ℤ))`.
4. **`gcd_P_six_mul_r_dvd_of_coprime`**: for all `t j r : ℕ` with `j + r ≤ t`,
   if `Nat.Coprime (P (6 * t) (6 * j)) (6 * t)` and `Nat.Coprime (Nat.gcd (P (6 * t) (6 * j)) (P (6 * t) (6 * (j + r)))) r`, then
   `(Nat.gcd (P (6 * t) (6 * j)) (P (6 * t) (6 * (j + r))) : ℤ) ∣ 9 * (t : ℤ) ^ 2 + 1 - 9 * (r : ℤ) ^ 2`.
End with a 3-line summary.