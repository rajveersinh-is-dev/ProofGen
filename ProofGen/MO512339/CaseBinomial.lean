import ProofGen.MO512339.Defs

/-!
# Target B: Exact Sharp Cyclic Binomial Inequality & Non-Cyclic `(1, m)` Bound (MO 512339)

We completely resolve **Question 2 of MathOverflow 512339 for `n = 1` and ALL `N ≥ 2`**
(the case explicitly noted as "tricky" by Veronica Phan; all `n ≥ 2` cases fail for even `N`
by ArchiMa, MO 512453, and for prime `p > 2n+1` by Zenodo 24766581), with the **exact sharp
constant `4`**:

For every `m ≥ 1`, every nonnegative `x : Fin 2 → ℝ`, and every nonnegative `y : Fin m → ℝ`,
setting `z_k = x_0 y_k + x_1 y_{k-1}` (indices mod `m`),
`4 * defect x * defect y ≤ defect z`.

Moreover:
1. **Sharpness**: For every even `m = 2k ≥ 2` and every `ε > 0`, taking `x = ![1, a]` and the
   alternating vector `y = (1, a, 1, a, ..., 1, a)` gives
   `defect z / (defect x * defect y) = 2 * (1 + a^2) / a = 4 + 2 * (1 - a)^2 / a → 4⁺` as `a → 1⁻`.
2. **Non-cyclic `(1, m)` corollary**: Appending a single trailing zero to `y : Fin (m + 1) → ℝ`
   identifies the non-cyclic convolution `conv x y : Fin (m + 2) → ℝ` with the cyclic convolution
   of length `m + 2`, yielding the uniform bound
   `4 * defect x * defect y ≤ defect (conv x y)` for ALL `m : ℕ` and ALL `x : Fin 2 → ℝ`,
   `y : Fin (m + 1) → ℝ` with `x, y ≥ 0`.

## Proof Idea (Two-Variable Telescoping Potential)
Using the variational identity `defect v = (∑ v_k) * ∑ v_k (v_k - μ)^2`, rescaling `y` so that
`μ_y = 1` reduces the theorem for `a ∈ [0, 1]` to the fixed-mean cyclic inequality:
`(1 + a) * ∑_k z_k (z_k - (1 + a))^2 ≥ 4 a (1 - a)^2 * ∑_k y_k (y_k - 1)^2`
where `z_k = y_k + a y_{k-1}`.

This follows immediately by cyclically summing the **pointwise two-variable inequality**
`P_a(x, y) := (1 + a)(y + a x)(y + a x - 1 - a)^2 - t(a) x(x-1)^2 - s(a) y(y-1)^2 + b(a)((x-1)^2 - (y-1)^2) ≥ 0`
for all `x, y ≥ 0`, with the piecewise polynomial certificate (continuous in `b` at `a = 1/2`):
- **Regime 1 (`0 ≤ a ≤ 1/2`)**:
  `t(a) = (1 + a) a^3`, `s(a) = 4 a (1 - a)^2 - (1 + a) a^3`, `b(a) = 3 a^2`.
  Here `x^3` cancels identically, making `P_a(x, y) = A(a, y) x^2 + B(a, y) x + C(a, y)` quadratic
  in `x`, with `A = a^2 (3(1+a)y + (1-2a)) ≥ 0`, `C = y C_1(a, y) ≥ 0`, and
  `4 A C - B^2 = a^2 (y - 1)^2 Q(a, y)`, where `Q(a, y) + (1-2a)(1-a)(1+9a) B(a, y)/a ≥ 0` for all `y ≥ 0`
  via exact rational Bernstein decompositions on `[0, 1/2]`.
- **Regime 2 (`1/2 ≤ a ≤ 1`)**:
  `t(a) = 4 a^2 (1 - a)^2 / (1 + a)`, `s(a) = 4 a (1 - a)^2 / (1 + a)`, `b(a) = 2 a (1 - a^2)`.
  Setting `t = (1 - a)/(1 + a) ∈ [0, 1/3]`, `S = x + y`, `u = (x - y)/S ∈ [-1, 1]`,
  `8(1 + a) P_a(x, y) / ((1 + a)^5 S) = A_2 S^2 + A_1 S + A_0` has `A_2 > 0`, `A_0 > 0`, and the
  remarkable exact factorization:
  `4 A_2 A_0 - A_1^2 = 16 t^4 u^2 (1 - t^2) ((1 - 3 t u)(1 - t u) + t^4 (1 - u^2)) ≥ 0`!
-/

open Finset BigOperators

namespace ProofGen.MO512339

/-- Shifting a vector cyclically by `-1` preserves `defect`. -/
theorem defect_shift_sub_one {m : ℕ} [NeZero m] (v : Fin m → ℝ) :
    defect (fun k => v (k - 1)) = defect v := by
  unfold defect
  let e : Fin m ≃ Fin m := Equiv.subRight 1
  have e1 : ∑ k : Fin m, v (k - 1) = ∑ k : Fin m, v k := Equiv.sum_comp e v
  have e2 : ∑ k : Fin m, (v (k - 1)) ^ 2 = ∑ k : Fin m, (v k) ^ 2 :=
    Equiv.sum_comp e (fun k => (v k) ^ 2)
  have e3 : ∑ k : Fin m, (v (k - 1)) ^ 3 = ∑ k : Fin m, (v k) ^ 3 :=
    Equiv.sum_comp e (fun k => (v k) ^ 3)
  rw [e1, e2, e3]

/-- Sum of entries of `binomCyclicConv a y` is `(1 + a) * ∑ y_k`. -/
theorem sum_binomCyclicConv {m : ℕ} [NeZero m] (a : ℝ) (y : Fin m → ℝ) :
    ∑ k : Fin m, binomCyclicConv a y k = (1 + a) * ∑ k : Fin m, y k := by
  unfold binomCyclicConv
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hshift : ∑ k : Fin m, y (k - 1) = ∑ k : Fin m, y k :=
    Equiv.sum_comp (Equiv.subRight 1) y
  rw [hshift]
  ring

/-! ### Regime 2 (`1/2 ≤ a ≤ 1`): Exact One-Line Discriminant Miracle -/

private theorem quad_nonneg {A B C x : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hD : 0 ≤ 4 * A * C - B ^ 2) :
    0 ≤ A * x ^ 2 + B * x + C := by
  by_cases hAz : A = 0
  · subst hAz
    have hBz : B = 0 := by nlinarith only [hD, sq_nonneg B]
    subst hBz; linarith
  · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
    have hcs : 4 * A * (A * x ^ 2 + B * x + C) = (2 * A * x + B) ^ 2 + (4 * A * C - B ^ 2) := by
      ring
    exact nonneg_of_mul_nonneg_right (by rw [hcs]; exact add_nonneg (sq_nonneg _) hD) (by linarith)

private theorem regime2_disc_id (t u : ℝ) :
    let K := 1 - t ^ 2 + t ^ 4
    let A2 := K * (1 - 3 * t * u) + t ^ 4 * u ^ 2 * (3 - t * u)
    let A1 := -4 * K * (1 - 3 * t * u) - 4 * t ^ 4 * u * (u + t)
    let A0 := 4 * K * (1 - 3 * t * u) + 8 * t ^ 5 * u
    4 * A2 * A0 - A1 ^ 2 =
      16 * t ^ 4 * u ^ 2 * (1 - t ^ 2) * ((1 - 3 * t * u) * (1 - t * u) + t ^ 4 * (1 - u ^ 2)) := by
  dsimp only; ring

private theorem regime2_step1 (a x y : ℝ) :
    let S := x + y
    let d := x - y
    8 * (1 + a) ^ 2 * (y + a * x) * (y + a * x - (1 + a)) ^ 2 -
      32 * a ^ 2 * (1 - a) ^ 2 * (x * (x - 1) ^ 2) -
      32 * a * (1 - a) ^ 2 * (y * (y - 1) ^ 2) +
      16 * a * (1 + a) * (1 - a ^ 2) * ((x - 1) ^ 2 - (y - 1) ^ 2) =
    (1 + 14 * a ^ 2 + a ^ 4) * (S - 2) ^ 2 * ((1 + a) * S - 3 * (1 - a) * d) +
      2 * (1 - a) ^ 4 * (S - 2) * d * ((1 + a) * d - 2 * (1 - a)) +
      (1 - a) ^ 4 * ((1 + a) * S - (1 - a) * d) * d ^ 2 := by
  dsimp only; ring

private theorem regime2_step3 (t u S : ℝ) :
    let K := 1 - t ^ 2 + t ^ 4
    let A2 := K * (1 - 3 * t * u) + t ^ 4 * u ^ 2 * (3 - t * u)
    let A1 := -4 * K * (1 - 3 * t * u) - 4 * t ^ 4 * u * (u + t)
    let A0 := 4 * K * (1 - 3 * t * u) + 8 * t ^ 5 * u
    K * (S - 2) ^ 2 * (S - 3 * t * (S * u)) +
      2 * t ^ 4 * (S - 2) * (S * u) * (S * u - 2 * t) +
      t ^ 4 * (S - t * (S * u)) * (S * u) ^ 2 =
    S * (A2 * S ^ 2 + A1 * S + A0) := by
  dsimp only; ring

/-- Pointwise telescoping inequality for Regime 2 (`1/2 ≤ a ≤ 1`):
`θ(a) = 1/(1+a)`, `b(a) = 2 a (1 - a^2)`. -/
theorem pointwise_regime2 {a x y : ℝ} (ha_lo : 1 / 2 ≤ a) (ha_hi : a ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ (1 + a) * (y + a * x) * (y + a * x - (1 + a)) ^ 2 -
        4 * a ^ 2 * (1 - a) ^ 2 / (1 + a) * (x * (x - 1) ^ 2) -
        4 * a * (1 - a) ^ 2 / (1 + a) * (y * (y - 1) ^ 2) +
        2 * a * (1 - a ^ 2) * ((x - 1) ^ 2 - (y - 1) ^ 2) := by
  set S : ℝ := x + y
  by_cases hS0 : S = 0
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    subst hx0; subst hy0
    simp
  have hS_pos : 0 < S := lt_of_le_of_ne (by linarith) (Ne.symm hS0)
  have hS_ne : S ≠ 0 := ne_of_gt hS_pos
  have ha1_pos : 0 < 1 + a := by linarith
  have ha1_ne : 1 + a ≠ 0 := ne_of_gt ha1_pos
  let t : ℝ := (1 - a) / (1 + a)
  let u : ℝ := (x - y) / S
  have ht_nn : 0 ≤ t := div_nonneg (by linarith) (le_of_lt ha1_pos)
  have ht_hi : t ≤ 1 / 3 := by
    dsimp only [t]
    rw [div_le_div_iff₀ ha1_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hu_lo : -1 ≤ u := by
    dsimp only [u]; rw [le_div_iff₀ hS_pos]; linarith
  have hu_hi : u ≤ 1 := by
    dsimp only [u]; rw [div_le_iff₀ hS_pos]; linarith
  have h1m3tu : 0 ≤ 1 - 3 * t * u := by
    have htu : t * u ≤ t := by nlinarith only [ht_nn, hu_hi]
    linarith
  have h1mtu : 0 ≤ 1 - t * u := by
    have htu : t * u ≤ t := by nlinarith only [ht_nn, hu_hi]
    linarith
  have h3mtu : 0 ≤ 3 - t * u := by linarith
  have h1mt2 : 0 ≤ 1 - t ^ 2 := by
    have : t ^ 2 ≤ (1 / 3) ^ 2 := pow_le_pow_left₀ ht_nn ht_hi 2
    linarith
  have h1mu2 : 0 ≤ 1 - u ^ 2 := by nlinarith only [hu_lo, hu_hi]
  let K : ℝ := 1 - t ^ 2 + t ^ 4
  have hK_ge : 8 / 9 ≤ K := by
    have ht2 : t ^ 2 ≤ 1 / 9 := by
      have := pow_le_pow_left₀ ht_nn ht_hi 2; norm_num at this; exact this
    have ht4 : 0 ≤ t ^ 4 := by positivity
    dsimp only [K]; linarith
  let A2 : ℝ := K * (1 - 3 * t * u) + t ^ 4 * u ^ 2 * (3 - t * u)
  let A1 : ℝ := -4 * K * (1 - 3 * t * u) - 4 * t ^ 4 * u * (u + t)
  let A0 : ℝ := 4 * K * (1 - 3 * t * u) + 8 * t ^ 5 * u
  have hA2_nn : 0 ≤ A2 := by
    have h1 : 0 ≤ K * (1 - 3 * t * u) := mul_nonneg (by linarith) h1m3tu
    have h2 : 0 ≤ t ^ 4 * u ^ 2 * (3 - t * u) := by positivity
    exact add_nonneg h1 h2
  have hA0_nn : 0 ≤ A0 := by
    by_cases hu0 : 0 ≤ u
    · exact add_nonneg (mul_nonneg (by linarith) h1m3tu) (by positivity)
    · push Not at hu0
      have h13 : 1 ≤ 1 - 3 * t * u := by
        have : t * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_nn (le_of_lt hu0)
        linarith
      have ht5 : t ^ 5 ≤ 1 / 243 := by
        have := pow_le_pow_left₀ ht_nn ht_hi 5; norm_num at this; exact this
      have hneg : -(8 / 243) ≤ 8 * t ^ 5 * u := by
        have ht5_nn : 0 ≤ t ^ 5 := pow_nonneg ht_nn 5
        have h1 : -1 * t ^ 5 ≤ u * t ^ 5 := mul_le_mul_of_nonneg_right hu_lo ht5_nn
        linarith
      have h4K : 32 / 9 ≤ 4 * K * (1 - 3 * t * u) := by
        calc 32 / 9 ≤ 4 * K * 1 := by linarith
          _ ≤ 4 * K * (1 - 3 * t * u) := mul_le_mul_of_nonneg_left h13 (by linarith)
      dsimp only [A0]; linarith
  have hdisc : 0 ≤ 4 * A2 * A0 - A1 ^ 2 := by
    rw [regime2_disc_id t u]
    have hbr : 0 ≤ (1 - 3 * t * u) * (1 - t * u) + t ^ 4 * (1 - u ^ 2) :=
      add_nonneg (mul_nonneg h1m3tu h1mtu) (mul_nonneg (by positivity) h1mu2)
    have hpre : 0 ≤ 16 * t ^ 4 * u ^ 2 * (1 - t ^ 2) := by positivity
    exact mul_nonneg hpre hbr
  have hquad_nn : 0 ≤ A2 * S ^ 2 + A1 * S + A0 := quad_nonneg hA2_nn hA0_nn hdisc
  have hid :
      8 * (1 + a) *
        ((1 + a) * (y + a * x) * (y + a * x - (1 + a)) ^ 2 -
          4 * a ^ 2 * (1 - a) ^ 2 / (1 + a) * (x * (x - 1) ^ 2) -
          4 * a * (1 - a) ^ 2 / (1 + a) * (y * (y - 1) ^ 2) +
          2 * a * (1 - a ^ 2) * ((x - 1) ^ 2 - (y - 1) ^ 2)) =
      (1 + a) ^ 5 * S * (A2 * S ^ 2 + A1 * S + A0) := by
    have hK_eq : (1 + a) ^ 4 * K = 1 + 14 * a ^ 2 + a ^ 4 := by
      dsimp only [K, t]; field_simp [ha1_ne]; ring
    have ht_mul : (1 + a) * t = 1 - a := by
      dsimp only [t]; field_simp [ha1_ne]
    have hd_eq : x - y = S * u := by
      dsimp only [u]; field_simp [hS_ne]
    have hclear :
        8 * (1 + a) *
          ((1 + a) * (y + a * x) * (y + a * x - (1 + a)) ^ 2 -
            4 * a ^ 2 * (1 - a) ^ 2 / (1 + a) * (x * (x - 1) ^ 2) -
            4 * a * (1 - a) ^ 2 / (1 + a) * (y * (y - 1) ^ 2) +
            2 * a * (1 - a ^ 2) * ((x - 1) ^ 2 - (y - 1) ^ 2)) =
        8 * (1 + a) ^ 2 * (y + a * x) * (y + a * x - (1 + a)) ^ 2 -
          32 * a ^ 2 * (1 - a) ^ 2 * (x * (x - 1) ^ 2) -
          32 * a * (1 - a) ^ 2 * (y * (y - 1) ^ 2) +
          16 * a * (1 + a) * (1 - a ^ 2) * ((x - 1) ^ 2 - (y - 1) ^ 2) := by
      field_simp [ha1_ne]
      ring
    rw [hclear, regime2_step1 a x y]
    rw [← hK_eq, ← ht_mul]
    have hstep2 :
        (1 + a) ^ 4 * K * (S - 2) ^ 2 * ((1 + a) * S - 3 * ((1 + a) * t) * (x - y)) +
        2 * ((1 + a) * t) ^ 4 * (S - 2) * (x - y) * ((1 + a) * (x - y) - 2 * ((1 + a) * t)) +
        ((1 + a) * t) ^ 4 * ((1 + a) * S - (1 + a) * t * (x - y)) * (x - y) ^ 2 =
        (1 + a) ^ 5 * (K * (S - 2) ^ 2 * (S - 3 * t * (x - y)) +
          2 * t ^ 4 * (S - 2) * (x - y) * ((x - y) - 2 * t) +
          t ^ 4 * (S - t * (x - y)) * (x - y) ^ 2) := by ring
    rw [hstep2, hd_eq, regime2_step3 t u S]
    ring
  have hrhs_nn : 0 ≤ (1 + a) ^ 5 * S * (A2 * S ^ 2 + A1 * S + A0) :=
    mul_nonneg (mul_nonneg (by positivity) (le_of_lt hS_pos)) hquad_nn
  exact nonneg_of_mul_nonneg_right (hid ▸ hrhs_nn) (by linarith)

/-! ### Regime 1 (`0 ≤ a ≤ 1/2`): Exact Rational Bernstein Certificates -/

/-- Exact Bernstein proof: `12 - 64a + 91a^2 - 16a^3 + 4a^4 + 4a^5 ≥ 0` on `[0, 1/2]`. -/
theorem bern_discC1_nonneg {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) :
    0 ≤ 12 - 64 * a + 91 * a ^ 2 - 16 * a ^ 3 + 4 * a ^ 4 + 4 * a ^ 5 := by
  by_cases h : a ≤ 3 / 8
  · set t := a / (3 / 8)
    have ht0 : 0 ≤ t := by dsimp only [t]; linarith
    have ht1 : 0 ≤ 1 - t := by dsimp only [t]; linarith
    have ha_eq : a = 3 / 8 * t := by dsimp only [t]; ring
    rw [ha_eq]
    have hbern : 12 - 64 * (3 / 8 * t) + 91 * (3 / 8 * t) ^ 2 - 16 * (3 / 8 * t) ^ 3 +
        4 * (3 / 8 * t) ^ 4 + 4 * (3 / 8 * t) ^ 5 =
        12 * (1 - t) ^ 5 + 36 * t * (1 - t) ^ 4 + 2355 / 64 * t ^ 2 * (1 - t) ^ 3 +
        867 / 64 * t ^ 3 * (1 - t) ^ 2 + 801 / 1024 * t ^ 4 * (1 - t) +
        507 / 8192 * t ^ 5 := by ring
    rw [hbern]; positivity
  · set t := (a - 3 / 8) / (1 / 8)
    have ht0 : 0 ≤ t := by dsimp only [t]; linarith
    have ht1 : 0 ≤ 1 - t := by dsimp only [t]; linarith
    have ha_eq : a = 3 / 8 + 1 / 8 * t := by dsimp only [t]; ring
    rw [ha_eq]
    have hbern : 12 - 64 * (3 / 8 + 1 / 8 * t) + 91 * (3 / 8 + 1 / 8 * t) ^ 2 -
        16 * (3 / 8 + 1 / 8 * t) ^ 3 + 4 * (3 / 8 + 1 / 8 * t) ^ 4 +
        4 * (3 / 8 + 1 / 8 * t) ^ 5 =
        507 / 8192 * (1 - t) ^ 5 + 311 / 2048 * t * (1 - t) ^ 4 +
        311 / 256 * t ^ 2 * (1 - t) ^ 3 + 107 / 32 * t ^ 3 * (1 - t) ^ 2 +
        107 / 32 * t ^ 4 * (1 - t) + 9 / 8 * t ^ 5 := by ring
    rw [hbern]; positivity

/-- Exact Bernstein proof: `6 - 40a + 74a^2 - 8a^3 - 16a^4 - 80a^5 ≥ 0` on `[0, 1/2]`. -/
theorem bern_d1_nonneg {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) :
    0 ≤ 6 - 40 * a + 74 * a ^ 2 - 8 * a ^ 3 - 16 * a ^ 4 - 80 * a ^ 5 := by
  by_cases h : a ≤ 3 / 8
  · set t := a / (3 / 8)
    have ht0 : 0 ≤ t := by dsimp only [t]; linarith
    have ht1 : 0 ≤ 1 - t := by dsimp only [t]; linarith
    have ha_eq : a = 3 / 8 * t := by dsimp only [t]; ring
    rw [ha_eq]
    have hbern : 6 - 40 * (3 / 8 * t) + 74 * (3 / 8 * t) ^ 2 - 8 * (3 / 8 * t) ^ 3 -
        16 * (3 / 8 * t) ^ 4 - 80 * (3 / 8 * t) ^ 5 =
        6 * (1 - t) ^ 5 + 15 * t * (1 - t) ^ 4 + 333 / 32 * t ^ 2 * (1 - t) ^ 3 +
        51 / 64 * t ^ 3 * (1 - t) ^ 2 + 15 / 256 * t ^ 4 * (1 - t) +
        153 / 2048 * t ^ 5 := by ring
    rw [hbern]; positivity
  · set t := (a - 3 / 8) / (1 / 8)
    have ht0 : 0 ≤ t := by dsimp only [t]; linarith
    have ht1 : 0 ≤ 1 - t := by dsimp only [t]; linarith
    have ha_eq : a = 3 / 8 + 1 / 8 * t := by dsimp only [t]; ring
    rw [ha_eq]
    have hbern : 6 - 40 * (3 / 8 + 1 / 8 * t) + 74 * (3 / 8 + 1 / 8 * t) ^ 2 -
        8 * (3 / 8 + 1 / 8 * t) ^ 3 - 16 * (3 / 8 + 1 / 8 * t) ^ 4 -
        80 * (3 / 8 + 1 / 8 * t) ^ 5 =
        153 / 2048 * (1 - t) ^ 5 + 245 / 512 * t * (1 - t) ^ 4 +
        21 / 16 * t ^ 2 * (1 - t) ^ 3 + 49 / 32 * t ^ 3 * (1 - t) ^ 2 +
        5 / 8 * t ^ 4 * (1 - t) := by ring
    rw [hbern]; positivity

/-- Exact Bernstein proof: `6 - 21a - 6a^2 + 39a^3 + 30a^4 + 12a^5 ≥ 0` on `[0, 1/2]`. -/
theorem bern_d2_nonneg {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) :
    0 ≤ 6 - 21 * a - 6 * a ^ 2 + 39 * a ^ 3 + 30 * a ^ 4 + 12 * a ^ 5 := by
  by_cases h1 : a ≤ 3 / 8
  · set t := a / (3 / 8)
    have ht0 : 0 ≤ t := by dsimp only [t]; linarith
    have ht1 : 0 ≤ 1 - t := by dsimp only [t]; linarith
    have ha_eq : a = 3 / 8 * t := by dsimp only [t]; ring
    rw [ha_eq]
    have hbern : 6 - 21 * (3 / 8 * t) - 6 * (3 / 8 * t) ^ 2 + 39 * (3 / 8 * t) ^ 3 +
        30 * (3 / 8 * t) ^ 4 + 12 * (3 / 8 * t) ^ 5 =
        6 * (1 - t) ^ 5 + 177 / 8 * t * (1 - t) ^ 4 + 885 / 32 * t ^ 2 * (1 - t) ^ 3 +
        6285 / 512 * t ^ 3 * (1 - t) ^ 2 + 1383 / 2048 * t ^ 4 * (1 - t) +
        165 / 8192 * t ^ 5 := by ring
    rw [hbern]; positivity
  · by_cases h2 : a ≤ 2 / 5
    · set t := (a - 3 / 8) / (1 / 40)
      have ht0 : 0 ≤ t := by dsimp only [t]; linarith
      have ht1 : 0 ≤ 1 - t := by dsimp only [t]; linarith
      have ha_eq : a = 3 / 8 + 1 / 40 * t := by dsimp only [t]; ring
      rw [ha_eq]
      have hbern : 6 - 21 * (3 / 8 + 1 / 40 * t) - 6 * (3 / 8 + 1 / 40 * t) ^ 2 +
          39 * (3 / 8 + 1 / 40 * t) ^ 3 + 30 * (3 / 8 + 1 / 40 * t) ^ 4 +
          12 * (3 / 8 + 1 / 40 * t) ^ 5 =
          165 / 8192 * (1 - t) ^ 5 + 639 / 10240 * t * (1 - t) ^ 4 +
          1173 / 12800 * t ^ 2 * (1 - t) ^ 3 + 207 / 2000 * t ^ 3 * (1 - t) ^ 2 +
          81 / 1000 * t ^ 4 * (1 - t) + 84 / 3125 * t ^ 5 := by ring
      rw [hbern]; positivity
    · set t := (a - 2 / 5) / (1 / 10)
      have ht0 : 0 ≤ t := by dsimp only [t]; linarith
      have ht1 : 0 ≤ 1 - t := by dsimp only [t]; linarith
      have ha_eq : a = 2 / 5 + 1 / 10 * t := by dsimp only [t]; ring
      rw [ha_eq]
      have hbern : 6 - 21 * (2 / 5 + 1 / 10 * t) - 6 * (2 / 5 + 1 / 10 * t) ^ 2 +
          39 * (2 / 5 + 1 / 10 * t) ^ 3 + 30 * (2 / 5 + 1 / 10 * t) ^ 4 +
          12 * (2 / 5 + 1 / 10 * t) ^ 5 =
          84 / 3125 * (1 - t) ^ 5 + 87 / 250 * t * (1 - t) ^ 4 +
          237 / 125 * t ^ 2 * (1 - t) ^ 3 + 159 / 40 * t ^ 3 * (1 - t) ^ 2 +
          141 / 40 * t ^ 4 * (1 - t) + 9 / 8 * t ^ 5 := by ring
      rw [hbern]; positivity

/-- Pointwise telescoping inequality for Regime 1 (`0 ≤ a ≤ 1/2`):
`t(a) = (1 + a) a^3`, `s(a) = 4 a (1 - a)^2 - (1 + a) a^3`, `b(a) = 3 a^2`. -/
theorem pointwise_regime1 {a x y : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ (1 + a) * (y + a * x) * (y + a * x - (1 + a)) ^ 2 -
        (1 + a) * a ^ 3 * (x * (x - 1) ^ 2) -
        (4 * a * (1 - a) ^ 2 - (1 + a) * a ^ 3) * (y * (y - 1) ^ 2) +
        3 * a ^ 2 * ((x - 1) ^ 2 - (y - 1) ^ 2) := by
  by_cases ha_z : a = 0
  · subst ha_z; simp; positivity
  have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_z)
  set A : ℝ := a ^ 2 * (3 * (1 + a) * y + (1 - 2 * a))
  set B1 : ℝ := 3 * (1 + a) * y ^ 2 - 4 * (1 + a) ^ 2 * y + (1 - a) * (1 - 2 * a)
  set B : ℝ := a * B1
  set c2 : ℝ := 1 - 3 * a + 8 * a ^ 2 - 3 * a ^ 3 + a ^ 4
  set c1 : ℝ := -2 + 4 * a - 21 * a ^ 2 + 6 * a ^ 3 - 2 * a ^ 4
  set c0 : ℝ := 1 - a + 17 * a ^ 2 - 2 * a ^ 3 + a ^ 4
  set C : ℝ := y * (c2 * y ^ 2 + c1 * y + c0)
  have hpoly :
      (1 + a) * (y + a * x) * (y + a * x - (1 + a)) ^ 2 -
        (1 + a) * a ^ 3 * (x * (x - 1) ^ 2) -
        (4 * a * (1 - a) ^ 2 - (1 + a) * a ^ 3) * (y * (y - 1) ^ 2) +
        3 * a ^ 2 * ((x - 1) ^ 2 - (y - 1) ^ 2) =
      A * x ^ 2 + B * x + C := by
    dsimp only [A, B, B1, C, c2, c1, c0]; ring
  rw [hpoly]
  have hA_nn : 0 ≤ A := by
    dsimp only [A]
    have hlin : 0 ≤ 3 * (1 + a) * y + (1 - 2 * a) := by
      have : 0 ≤ 3 * (1 + a) * y := mul_nonneg (by linarith) hy
      linarith
    exact mul_nonneg (sq_nonneg a) hlin
  have hc2_pos : 0 < c2 := by
    dsimp only [c2]
    have h1 : 0 ≤ a ^ 3 * (13 / 2 - 3 * a) := mul_nonneg (pow_nonneg ha0 3) (by linarith)
    have h2 : 0 ≤ a ^ 4 := by positivity
    have h3 : 0 < 1 - 3 * a + 13 / 2 * a ^ 2 := by
      have : 1 - 3 * a + 13 / 2 * a ^ 2 = (1 - 3 / 2 * a) ^ 2 + 17 / 4 * a ^ 2 := by ring
      rw [this]
      by_cases haz : a = 0
      · subst haz; norm_num
      · have : 0 < a ^ 2 := sq_pos_of_ne_zero haz
        linarith [sq_nonneg (1 - 3 / 2 * a)]
    have h4 : 13 / 2 * a ^ 2 ≤ a ^ 2 * (8 - 3 * a) := by
      have := mul_le_mul_of_nonneg_left (show 13 / 2 ≤ 8 - 3 * a by linarith) (sq_nonneg a)
      linarith
    linarith
  have hC1_nn : 0 ≤ c2 * y ^ 2 + c1 * y + c0 := by
    have hdisc_C1 : 4 * c2 * c0 - c1 ^ 2 =
        a ^ 2 * (12 - 64 * a + 91 * a ^ 2 - 16 * a ^ 3 + 4 * a ^ 4 + 4 * a ^ 5) := by
      dsimp only [c2, c1, c0]; ring
    have hdisc_nn : 0 ≤ 4 * c2 * c0 - c1 ^ 2 := by
      rw [hdisc_C1]
      exact mul_nonneg (sq_nonneg a) (bern_discC1_nonneg ha0 ha1)
    have hcs : 4 * c2 * (c2 * y ^ 2 + c1 * y + c0) = (2 * c2 * y + c1) ^ 2 + (4 * c2 * c0 - c1 ^ 2) := by
      ring
    exact nonneg_of_mul_nonneg_right (by rw [hcs]; exact add_nonneg (sq_nonneg _) hdisc_nn) (by linarith)
  have hC_nn : 0 ≤ C := mul_nonneg hy hC1_nn
  by_cases hB_nn : 0 ≤ B
  · have h1 : 0 ≤ A * x ^ 2 := mul_nonneg hA_nn (sq_nonneg x)
    have h2 : 0 ≤ B * x := mul_nonneg hB_nn hx
    linarith
  · push Not at hB_nn
    have hB1_neg : B1 < 0 := by
      by_contra hge; push Not at hge
      have : 0 ≤ B := mul_nonneg (le_of_lt ha_pos) hge
      linarith
    have hA_pos : 0 < A := by
      by_cases hAz : A = 0
      · have hy0 : y = 0 := by
          dsimp only [A] at hAz
          have hlin : 3 * (1 + a) * y + (1 - 2 * a) = 0 :=
            (mul_eq_zero.mp hAz).resolve_left (by positivity)
          have h1 : 0 ≤ 3 * (1 + a) * y := mul_nonneg (by linarith) hy
          have h2 : 0 ≤ 1 - 2 * a := by linarith
          have hzy : 3 * (1 + a) * y = 0 := by linarith
          exact (mul_eq_zero.mp hzy).resolve_left (by linarith)
        have h12 : 1 - 2 * a = 0 := by
          dsimp only [A] at hAz; rw [hy0] at hAz
          have : 1 - 2 * a = 0 := by
            have := (mul_eq_zero.mp hAz).resolve_left (by positivity)
            linarith
          exact this
        exfalso
        dsimp only [B1] at hB1_neg
        rw [hy0, h12] at hB1_neg
        linarith
      · exact lt_of_le_of_ne hA_nn (Ne.symm hAz)
    set Q : ℝ :=
      (-1 + 6 * a - 13 * a ^ 2 + 12 * a ^ 3 - 4 * a ^ 4) +
      (10 - 8 * a + 26 * a ^ 2 - 112 * a ^ 3 + 28 * a ^ 4 - 8 * a ^ 5) * y +
      (3 - 42 * a + 51 * a ^ 2 + 60 * a ^ 3 - 24 * a ^ 4 + 12 * a ^ 5) * y ^ 2
    have hD_fact : 4 * A * C - B ^ 2 = a ^ 2 * (y - 1) ^ 2 * Q := by
      dsimp only [A, B, B1, C, c2, c1, c0, Q]; ring
    set lam : ℝ := (1 - 2 * a) * (1 - a) * (1 + 9 * a)
    have hlam_nn : 0 ≤ lam := by
      dsimp only [lam]
      have h1 : 0 ≤ 1 - 2 * a := by linarith
      have h2 : 0 ≤ 1 - a := by linarith
      have h3 : 0 ≤ 1 + 9 * a := by linarith
      positivity
    have hS_eq : Q + lam * B1 =
        (9 * a * (1 - 2 * a) ^ 2 * (1 - a) ^ 2) +
        (6 - 40 * a + 74 * a ^ 2 - 8 * a ^ 3 - 16 * a ^ 4 - 80 * a ^ 5) * y +
        (6 - 21 * a - 6 * a ^ 2 + 39 * a ^ 3 + 30 * a ^ 4 + 12 * a ^ 5) * y ^ 2 := by
      dsimp only [Q, lam, B1]; ring
    have hS_nn : 0 ≤ Q + lam * B1 := by
      rw [hS_eq]
      have hd0 : 0 ≤ 9 * a * (1 - 2 * a) ^ 2 * (1 - a) ^ 2 := by positivity
      have hd1 : 0 ≤ (6 - 40 * a + 74 * a ^ 2 - 8 * a ^ 3 - 16 * a ^ 4 - 80 * a ^ 5) * y :=
        mul_nonneg (bern_d1_nonneg ha0 ha1) hy
      have hd2 : 0 ≤ (6 - 21 * a - 6 * a ^ 2 + 39 * a ^ 3 + 30 * a ^ 4 + 12 * a ^ 5) * y ^ 2 :=
        mul_nonneg (bern_d2_nonneg ha0 ha1) (sq_nonneg y)
      linarith
    have hQ_nn : 0 ≤ Q := by
      have : lam * B1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam_nn (le_of_lt hB1_neg)
      linarith
    have hD_nn : 0 ≤ 4 * A * C - B ^ 2 := by
      rw [hD_fact]
      exact mul_nonneg (by positivity) hQ_nn
    have hcs : 4 * A * (A * x ^ 2 + B * x + C) = (2 * A * x + B) ^ 2 + (4 * A * C - B ^ 2) := by
      ring
    exact nonneg_of_mul_nonneg_right (by rw [hcs]; exact add_nonneg (sq_nonneg _) hD_nn) (by linarith)

/-! ### Main Cyclic & Non-Cyclic Theorems -/

/-- Fixed-mean cyclic binomial inequality (Target B'): for all `m ≥ 1`, `a ∈ [0, 1]`, and `y ≥ 0`,
`4 a (1 - a)^2 ∑ y_k (y_k - 1)^2 ≤ (1 + a) ∑ z_k (z_k - (1 + a))^2`. -/
theorem cyclic_fixed_mean_ineq {m : ℕ} [NeZero m] {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {y : Fin m → ℝ} (hy : ∀ k, 0 ≤ y k) :
    4 * a * (1 - a) ^ 2 * ∑ k : Fin m, y k * (y k - 1) ^ 2 ≤
      (1 + a) * ∑ k : Fin m, binomCyclicConv a y k * (binomCyclicConv a y k - (1 + a)) ^ 2 := by
  have hshift_g : ∑ k : Fin m, y (k - 1) * (y (k - 1) - 1) ^ 2 = ∑ k : Fin m, y k * (y k - 1) ^ 2 :=
    Equiv.sum_comp (Equiv.subRight 1) (fun k => y k * (y k - 1) ^ 2)
  have hshift_h : ∑ k : Fin m, (y (k - 1) - 1) ^ 2 = ∑ k : Fin m, (y k - 1) ^ 2 :=
    Equiv.sum_comp (Equiv.subRight 1) (fun k => (y k - 1) ^ 2)
  by_cases hmid : a ≤ 1 / 2
  · have hsum : 0 ≤ ∑ k : Fin m,
        ((1 + a) * (y k + a * y (k - 1)) * (y k + a * y (k - 1) - (1 + a)) ^ 2 -
          (1 + a) * a ^ 3 * (y (k - 1) * (y (k - 1) - 1) ^ 2) -
          (4 * a * (1 - a) ^ 2 - (1 + a) * a ^ 3) * (y k * (y k - 1) ^ 2) +
          3 * a ^ 2 * ((y (k - 1) - 1) ^ 2 - (y k - 1) ^ 2)) :=
      Finset.sum_nonneg fun k _ => pointwise_regime1 ha0 hmid (hy (k - 1)) (hy k)
    simp only [mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    simp only [hshift_g, hshift_h, sub_self, mul_zero, add_zero] at hsum
    unfold binomCyclicConv
    linarith
  · push Not at hmid
    have hsum : 0 ≤ ∑ k : Fin m,
        ((1 + a) * (y k + a * y (k - 1)) * (y k + a * y (k - 1) - (1 + a)) ^ 2 -
          4 * a ^ 2 * (1 - a) ^ 2 / (1 + a) * (y (k - 1) * (y (k - 1) - 1) ^ 2) -
          4 * a * (1 - a) ^ 2 / (1 + a) * (y k * (y k - 1) ^ 2) +
          2 * a * (1 - a ^ 2) * ((y (k - 1) - 1) ^ 2 - (y k - 1) ^ 2)) :=
      Finset.sum_nonneg fun k _ => pointwise_regime2 (le_of_lt hmid) ha1 (hy (k - 1)) (hy k)
    simp only [mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    simp only [hshift_g, hshift_h, sub_self, mul_zero, add_zero, ← mul_assoc] at hsum
    have hcoeff : 4 * a ^ 2 * (1 - a) ^ 2 / (1 + a) + 4 * a * (1 - a) ^ 2 / (1 + a) =
        4 * a * (1 - a) ^ 2 := by
      have ha1_ne : 1 + a ≠ 0 := by linarith
      field_simp [ha1_ne]
      ring
    unfold binomCyclicConv
    have heq_rhs : 4 * a * (1 - a) ^ 2 * ∑ k : Fin m, y k * (y k - 1) ^ 2 =
        4 * a ^ 2 * (1 - a) ^ 2 / (1 + a) * ∑ k : Fin m, y k * (y k - 1) ^ 2 +
        4 * a * (1 - a) ^ 2 / (1 + a) * ∑ k : Fin m, y k * (y k - 1) ^ 2 := by
      rw [← add_mul, hcoeff]
    linarith

/-- Cyclic binomial inequality for `a ∈ [0, 1]` and all `m ≥ 1`, `y ≥ 0`.
The key trick is to rescale `y` so that the optimal mean of `z = binomCyclicConv a y`
equals `1 + a`; then `defect_eq_sum_mul_sq` gives equality on the LHS,
`cyclic_fixed_mean_ineq` bridges to `w`, and `defect_le_sum_mul_sq` closes the RHS! -/
theorem cyclic_binom_unit_ineq {m : ℕ} [NeZero m] {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {y : Fin m → ℝ} (hy : ∀ k, 0 ≤ y k) :
    4 * defect ![1, a] * defect y ≤ defect (binomCyclicConv a y) := by
  have hz_nn : ∀ k, 0 ≤ binomCyclicConv a y k := fun k => by
    unfold binomCyclicConv; linarith [hy k, mul_nonneg ha0 (hy (k - 1))]
  by_cases hs1 : ∑ k : Fin m, y k = 0
  · have hy0 : ∀ k, y k = 0 := fun k =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hy i)).mp hs1 k (Finset.mem_univ k)
    have hdy : defect y = 0 := by unfold defect; simp [hy0]
    rw [hdy, mul_zero]
    exact defect_nonneg hz_nn
  have hs1_pos : 0 < ∑ k : Fin m, y k :=
    lt_of_le_of_ne (Finset.sum_nonneg fun k _ => hy k) (Ne.symm hs1)
  have hsz1_pos : 0 < ∑ k : Fin m, binomCyclicConv a y k := by
    rw [sum_binomCyclicConv]; exact mul_pos (by linarith) hs1_pos
  have hsz2_pos : 0 < ∑ k : Fin m, (binomCyclicConv a y k) ^ 2 := by
    by_contra h
    push Not at h
    have hsq0 : ∑ k : Fin m, (binomCyclicConv a y k) ^ 2 = 0 :=
      le_antisymm h (Finset.sum_nonneg fun k _ => sq_nonneg _)
    have hz0 : ∀ k, binomCyclicConv a y k = 0 := fun k =>
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hsq0 k (Finset.mem_univ k))
    linarith [show ∑ k : Fin m, binomCyclicConv a y k = 0 by simp [hz0]]
  set μz : ℝ := (∑ k : Fin m, (binomCyclicConv a y k) ^ 2) / (∑ k : Fin m, binomCyclicConv a y k)
  have hμz_pos : 0 < μz := div_pos hsz2_pos hsz1_pos
  have hμz_ne : μz ≠ 0 := ne_of_gt hμz_pos
  have ha1_pos : 0 < 1 + a := by linarith
  have ha1_ne : 1 + a ≠ 0 := ne_of_gt ha1_pos
  set c : ℝ := (1 + a) / μz
  have hc_pos : 0 < c := div_pos ha1_pos hμz_pos
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  -- Scale y to w = c • y so that the optimal mean of z_w = binomCyclicConv a w is EXACTLY 1 + a.
  let w : Fin m → ℝ := fun k => c * y k
  have hw_nn : ∀ k, 0 ≤ w k := fun k => mul_nonneg (le_of_lt hc_pos) (hy k)
  have hzw_eq : binomCyclicConv a w = fun k => c * binomCyclicConv a y k := by
    funext k; unfold binomCyclicConv; dsimp only [w]; ring
  have hsw_pos : 0 < ∑ k : Fin m, w k := by
    dsimp only [w]; rw [← Finset.mul_sum]; exact mul_pos hc_pos hs1_pos
  have hszw_eq : ∑ k : Fin m, binomCyclicConv a w k = (1 + a) * ∑ k : Fin m, w k :=
    sum_binomCyclicConv a w
  have hszw_pos : 0 < ∑ k : Fin m, binomCyclicConv a w k := by
    rw [hszw_eq]; exact mul_pos ha1_pos hsw_pos
  have hμzw_eq : (∑ k : Fin m, (binomCyclicConv a w k) ^ 2) / (∑ k : Fin m, binomCyclicConv a w k) = 1 + a := by
    have hs2_sc : ∑ k : Fin m, (binomCyclicConv a w k) ^ 2 = c ^ 2 * ∑ k : Fin m, (binomCyclicConv a y k) ^ 2 := by
      rw [hzw_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hs1_sc : ∑ k : Fin m, binomCyclicConv a w k = c * ∑ k : Fin m, binomCyclicConv a y k := by
      rw [hzw_eq, ← Finset.mul_sum]
    rw [hs2_sc, hs1_sc]
    dsimp only [c, μz]
    field_simp [ne_of_gt hsz1_pos, ne_of_gt hsz2_pos, ha1_ne]
  have hmain : 4 * defect ![1, a] * defect w ≤ defect (binomCyclicConv a w) := by
    rw [defect_two]
    have hstep1 : defect w ≤ (∑ k : Fin m, w k) * ∑ k : Fin m, w k * (w k - 1) ^ 2 :=
      defect_le_sum_mul_sq hw_nn 1
    have hstep2 : 4 * a * (1 - a) ^ 2 * ∑ k : Fin m, w k * (w k - 1) ^ 2 ≤
        (1 + a) * ∑ k : Fin m, binomCyclicConv a w k * (binomCyclicConv a w k - (1 + a)) ^ 2 :=
      cyclic_fixed_mean_ineq ha0 ha1 hw_nn
    have hstep3 : defect (binomCyclicConv a w) =
        (∑ k : Fin m, w k) *
          ((1 + a) * ∑ k : Fin m, binomCyclicConv a w k * (binomCyclicConv a w k - (1 + a)) ^ 2) := by
      rw [defect_eq_sum_mul_sq hszw_pos, hμzw_eq, hszw_eq]
      ring
    have hcoeff_nn : 0 ≤ 4 * a * (1 - a) ^ 2 := by positivity
    calc 4 * (1 * a * (1 - a) ^ 2) * defect w
        = 4 * a * (1 - a) ^ 2 * defect w := by ring
      _ ≤ 4 * a * (1 - a) ^ 2 * ((∑ k : Fin m, w k) * ∑ k : Fin m, w k * (w k - 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hstep1 hcoeff_nn
      _ = (∑ k : Fin m, w k) * (4 * a * (1 - a) ^ 2 * ∑ k : Fin m, w k * (w k - 1) ^ 2) := by ring
      _ ≤ (∑ k : Fin m, w k) *
            ((1 + a) * ∑ k : Fin m, binomCyclicConv a w k * (binomCyclicConv a w k - (1 + a)) ^ 2) :=
          mul_le_mul_of_nonneg_left hstep2 (le_of_lt hsw_pos)
      _ = defect (binomCyclicConv a w) := hstep3.symm
  have hdw : defect w = c ^ 4 * defect y := defect_smul c y
  have hdzw : defect (binomCyclicConv a w) = c ^ 4 * defect (binomCyclicConv a y) := by
    rw [hzw_eq, defect_smul]
  rw [hdw, hdzw] at hmain
  have hc4_pos : 0 < c ^ 4 := by positivity
  have hmul : c ^ 4 * (4 * defect ![1, a] * defect y) ≤ c ^ 4 * defect (binomCyclicConv a y) := by
    linarith
  exact le_of_mul_le_mul_left hmul hc4_pos

/-- **Main Theorem B (MO 512339 Question 2 for `n = 1`, ALL `N ≥ 2`):**
For every `m ≥ 1`, every nonnegative `x : Fin 2 → ℝ`, and every nonnegative `y : Fin m → ℝ`,
`4 * defect x * defect y ≤ defect (fun k => x 0 * y k + x 1 * y (k - 1))`. -/
theorem cyclic_binom_ineq {m : ℕ} [NeZero m] (x : Fin 2 → ℝ) (y : Fin m → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ k, 0 ≤ y k) :
    4 * defect x * defect y ≤ defect (fun k => x 0 * y k + x 1 * y (k - 1)) := by
  have hx0 := hx 0; have hx1 := hx 1
  have hdx_eq : defect x = defect ![x 0, x 1] := by
    congr 1; funext i; fin_cases i <;> rfl
  rw [hdx_eq]
  by_cases h0 : x 0 = 0
  · rw [h0, defect_two]; simp
    exact defect_nonneg fun k => mul_nonneg hx1 (hy (k - 1))
  by_cases h1 : x 1 = 0
  · rw [h1, defect_two (x 0) 0]; simp
    exact defect_nonneg fun k => mul_nonneg hx0 (hy k)
  have hx0_pos : 0 < x 0 := lt_of_le_of_ne hx0 (Ne.symm h0)
  have hx1_pos : 0 < x 1 := lt_of_le_of_ne hx1 (Ne.symm h1)
  by_cases hle : x 1 ≤ x 0
  · set a := x 1 / x 0
    have ha0 : 0 ≤ a := div_nonneg hx1 hx0
    have ha1 : a ≤ 1 := (div_le_one hx0_pos).mpr hle
    have hxc : (![x 0, x 1] : Fin 2 → ℝ) = fun i => x 0 * ![1, a] i := by
      funext i; fin_cases i
      · simp
      · simp [a]; field_simp [h0]
    have hzc : (fun k : Fin m => x 0 * y k + x 1 * y (k - 1)) =
        fun k => x 0 * binomCyclicConv a y k := by
      funext k; unfold binomCyclicConv; dsimp only [a]; field_simp [h0]
    rw [hxc, defect_smul, hzc, defect_smul]
    calc 4 * ((x 0) ^ 4 * defect ![1, a]) * defect y
        = (x 0) ^ 4 * (4 * defect ![1, a] * defect y) := by ring
      _ ≤ (x 0) ^ 4 * defect (binomCyclicConv a y) :=
          mul_le_mul_of_nonneg_left (cyclic_binom_unit_ineq ha0 ha1 hy) (by positivity)
  · push Not at hle
    set a := x 0 / x 1
    have ha0 : 0 ≤ a := div_nonneg hx0 hx1
    have ha1 : a ≤ 1 := (div_le_one hx1_pos).mpr (le_of_lt hle)
    have hdx : defect ![x 0, x 1] = (x 1) ^ 4 * defect ![1, a] := by
      rw [defect_two, defect_two]; dsimp only [a]; field_simp [h1]; ring
    let yrev : Fin m → ℝ := fun k => y (-k)
    have hyrev_nn : ∀ k, 0 ≤ yrev k := fun k => hy (-k)
    have hdy_rev : defect yrev = defect y := by
      unfold defect yrev
      let e : Fin m ≃ Fin m := Equiv.neg (Fin m)
      have s1 : ∑ k : Fin m, y (-k) = ∑ k : Fin m, y k := Equiv.sum_comp e y
      have s2 : ∑ k : Fin m, (y (-k)) ^ 2 = ∑ k : Fin m, (y k) ^ 2 :=
        Equiv.sum_comp e (fun k => (y k) ^ 2)
      have s3 : ∑ k : Fin m, (y (-k)) ^ 3 = ∑ k : Fin m, (y k) ^ 3 :=
        Equiv.sum_comp e (fun k => (y k) ^ 3)
      rw [s1, s2, s3]
    have hdz_rev : defect (fun k => x 0 * y k + x 1 * y (k - 1)) =
        (x 1) ^ 4 * defect (binomCyclicConv a yrev) := by
      have hsc : (fun k : Fin m => x 0 * y k + x 1 * y (k - 1)) =
          fun k => x 1 * (y (k - 1) + a * y k) := by
        funext k; dsimp only [a]; field_simp [h1]; ring
      rw [hsc, defect_smul]
      congr 1
      unfold defect binomCyclicConv yrev
      let e : Fin m ≃ Fin m :=
        { toFun := fun k => 1 - k
          invFun := fun k => 1 - k
          left_inv := fun k => sub_sub_cancel 1 k
          right_inv := fun k => sub_sub_cancel 1 k }
      have heq2 : ∀ k : Fin m, y (e k - 1) + a * y (e k) = y (-k) + a * y (-(k - 1)) := by
        intro k
        have h1e : e k - 1 = -k := by
          change (1 - k) - 1 = -k
          exact sub_sub_cancel_left 1 k
        have h2e : e k = -(k - 1) := by
          change 1 - k = -(k - 1)
          rw [neg_sub]
        rw [h1e, h2e]
      have s1 : ∑ k : Fin m, (y (k - 1) + a * y k) = ∑ k : Fin m, (y (-k) + a * y (-(k - 1))) := by
        rw [← Equiv.sum_comp e (fun k => y (k - 1) + a * y k)]
        exact Finset.sum_congr rfl fun k _ => heq2 k
      have s2 : ∑ k : Fin m, (y (k - 1) + a * y k) ^ 2 = ∑ k : Fin m, (y (-k) + a * y (-(k - 1))) ^ 2 := by
        rw [← Equiv.sum_comp e (fun k => (y (k - 1) + a * y k) ^ 2)]
        exact Finset.sum_congr rfl fun k _ => by rw [heq2 k]
      have s3 : ∑ k : Fin m, (y (k - 1) + a * y k) ^ 3 = ∑ k : Fin m, (y (-k) + a * y (-(k - 1))) ^ 3 := by
        rw [← Equiv.sum_comp e (fun k => (y (k - 1) + a * y k) ^ 3)]
        exact Finset.sum_congr rfl fun k _ => by rw [heq2 k]
      rw [s1, s2, s3]
    rw [hdx, hdz_rev, ← hdy_rev]
    calc 4 * ((x 1) ^ 4 * defect ![1, a]) * defect yrev
        = (x 1) ^ 4 * (4 * defect ![1, a] * defect yrev) := by ring
      _ ≤ (x 1) ^ 4 * defect (binomCyclicConv a yrev) :=
          mul_le_mul_of_nonneg_left (cyclic_binom_unit_ineq ha0 ha1 hyrev_nn) (by positivity)

/-- Helper: defect of a 2-periodic alternating vector `(p, q, p, q, ...)` of length `2 * k`. -/
theorem defect_alternating {k : ℕ} (p q : ℝ) :
    defect (fun i : Fin (2 * k) => if i.val % 2 = 0 then p else q) =
      (k : ℝ) ^ 2 * p * q * (p - q) ^ 2 := by
  have sum_alt : ∀ (f : ℝ → ℝ),
      ∑ i : Fin (2 * k), f (if i.val % 2 = 0 then p else q) = (k : ℝ) * (f p + f q) := by
    intro f
    let e : Fin k × Fin 2 ≃ Fin (2 * k) :=
      { toFun := fun ⟨j, r⟩ => ⟨2 * j.val + r.val, by omega⟩
        invFun := fun i => (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
        left_inv := fun ⟨j, r⟩ => by
          apply Prod.ext <;> (ext; dsimp only; omega)
        right_inv := fun i => by ext; dsimp only; omega }
    rw [← Equiv.sum_comp e (fun i => f (if i.val % 2 = 0 then p else q)),
        Fintype.sum_prod_type]
    have hinner : ∀ j : Fin k,
        ∑ r : Fin 2, f (if (e (j, r)).val % 2 = 0 then p else q) = f p + f q := by
      intro j
      rw [Fin.sum_univ_two]
      have h0 : (e (j, 0)).val % 2 = 0 := by
        change (2 * j.val + 0) % 2 = 0; omega
      have h1 : (e (j, 1)).val % 2 ≠ 0 := by
        change (2 * j.val + 1) % 2 ≠ 0; omega
      simp [h0, h1]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold defect
  have hs1 := sum_alt (fun x => x)
  have hs2 := sum_alt (fun x => x ^ 2)
  have hs3 := sum_alt (fun x => x ^ 3)
  rw [hs1, hs2, hs3]
  ring

/-- Sharpness of constant `4` in `cyclic_binom_ineq`: for every even length `2 * k` (`k ≥ 1`)
and every `ε > 0`, taking `x = ![1, a]` and alternating `y = (1, a, 1, a, ...)` yields
`defect (binomCyclicConv a y) < (4 + ε) * defect ![1, a] * defect y` as `a → 1⁻`. -/
theorem cyclic_binom_sharp {k : ℕ} [NeZero (2 * k)] (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      ∃ y : Fin (2 * k) → ℝ,
        (∀ i, 0 ≤ y i) ∧
        0 < defect ![1, a] ∧ 0 < defect y ∧
        defect (binomCyclicConv a y) < (4 + ε) * defect ![1, a] * defect y := by
  set δ : ℝ := min (1 / 4) (ε / 4)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_eps : δ ≤ ε / 4 := min_le_right _ _
  set a : ℝ := 1 - δ
  have ha0 : 0 < a := by dsimp only [a]; linarith
  have ha1 : a < 1 := by dsimp only [a]; linarith
  let y : Fin (2 * k) → ℝ := fun i => if i.val % 2 = 0 then 1 else a
  have hy_nn : ∀ i, 0 ≤ y i := fun i => by
    dsimp only [y]; split_ifs <;> linarith
  have hpar_sub : ∀ i : Fin (2 * k), (i - 1).val % 2 = 0 ↔ i.val % 2 ≠ 0 := by
    intro i
    by_cases hi0 : i.val = 0
    · have hi_eq : i = 0 := Fin.ext hi0
      rw [hi_eq]
      have hneg : ((0 : Fin (2 * k)) - 1).val = 2 * k - 1 := by
        rw [zero_sub]
        have h1 : (1 : Fin (2 * k)).val = 1 := Fin.val_one' (2 * k) |> fun h => by
          rw [h, Nat.mod_eq_of_lt (by omega : 1 < 2 * k)]
        rw [Fin.val_neg' (1 : Fin (2 * k)), h1]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hneg]
      simp only [Fin.val_zero]
      omega
    · have hsub' : (i - 1).val = i.val - 1 :=
        Fin.val_sub_one_of_ne_zero (fun h => hi0 (congr_arg Fin.val h))
      rw [hsub']
      omega
  have hz_eq : binomCyclicConv a y =
      fun i : Fin (2 * k) => if i.val % 2 = 0 then (1 + a ^ 2) else (2 * a) := by
    funext i
    unfold binomCyclicConv
    dsimp only [y]
    by_cases hi : i.val % 2 = 0
    · have hprev : ¬ (i - 1).val % 2 = 0 := by rw [hpar_sub]; exact not_not.mpr hi
      simp [hi, hprev]; ring
    · have hprev : (i - 1).val % 2 = 0 := (hpar_sub i).mpr hi
      simp [hi, hprev]; ring
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hdy : defect y = (k : ℝ) ^ 2 * 1 * a * (1 - a) ^ 2 := defect_alternating 1 a
  have hdz : defect (binomCyclicConv a y) = (k : ℝ) ^ 2 * (1 + a ^ 2) * (2 * a) * ((1 + a ^ 2) - 2 * a) ^ 2 := by
    rw [hz_eq]; exact defect_alternating (1 + a ^ 2) (2 * a)
  refine ⟨a, ha0, ha1, y, hy_nn, ?_, ?_, ?_⟩
  · rw [defect_two]
    have : 0 < 1 - a := by linarith
    positivity
  · rw [hdy]
    have : 0 < 1 - a := by linarith
    positivity
  · rw [hdz, hdy, defect_two]
    have hfactor_pos : 0 < (k : ℝ) ^ 2 * a * (1 - a) ^ 4 := by
      have : 0 < 1 - a := by linarith
      positivity
    have hratio : 2 * (1 + a ^ 2) < (4 + ε) * a := by
      dsimp only [a]
      have h1 : 2 * δ ^ 2 ≤ 1 / 2 * δ := by nlinarith only [hδ_pos, hδ_le]
      have h2 : ε * δ ≤ 1 / 4 * ε := by nlinarith only [hδ_le, hε]
      linarith
    have hlhs_eq : (k : ℝ) ^ 2 * (1 + a ^ 2) * (2 * a) * ((1 + a ^ 2) - 2 * a) ^ 2 =
        (2 * (1 + a ^ 2)) * ((k : ℝ) ^ 2 * a * (1 - a) ^ 4) := by ring
    have hrhs_eq : (4 + ε) * (1 * a * (1 - a) ^ 2) * ((k : ℝ) ^ 2 * 1 * a * (1 - a) ^ 2) =
        ((4 + ε) * a) * ((k : ℝ) ^ 2 * a * (1 - a) ^ 4) := by ring
    rw [hlhs_eq, hrhs_eq]
    exact mul_lt_mul_of_pos_right hratio hfactor_pos

/-- **Corollary (Non-Cyclic `(1, m)` Case of MO 512339, Uniform Constant `4` for ALL `m`):**
For every `m : ℕ` and all nonnegative `x : Fin 2 → ℝ`, `y : Fin (m + 1) → ℝ`,
`4 * defect x * defect y ≤ defect (conv x y)`. -/
theorem noncyclic_one_m_ineq {m : ℕ} (x : Fin 2 → ℝ) (y : Fin (m + 1) → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) :
    4 * defect x * defect y ≤ defect (conv x y) := by
  let ypad : Fin (m + 2) → ℝ := fun k => if h : k.val < m + 1 then y ⟨k.val, h⟩ else 0
  have hypad_nn : ∀ k, 0 ≤ ypad k := fun k => by
    dsimp only [ypad]; split_ifs with h
    · exact hy ⟨k.val, h⟩
    · rfl
  have hdy : defect ypad = defect y := defect_padRight (m := m + 1) (k := 1) y
  have hconv_eq : (fun k : Fin (m + 2) => x 0 * ypad k + x 1 * ypad (k - 1)) =
      fun k : Fin (m + 2) => conv x y (k.cast (by omega)) := by
    funext k
    unfold conv
    rw [Fin.sum_univ_two]
    dsimp only [ypad]
    have hk_lt : k.val < m + 2 := k.isLt
    by_cases hk0 : k.val = 0
    · have hk_eq : k = 0 := Fin.ext hk0
      subst hk_eq
      have hneg : ((0 : Fin (m + 2)) - 1).val = m + 1 := by
        rw [zero_sub]
        have h1 : (1 : Fin (m + 2)).val = 1 := Fin.val_one' (m + 2) |> fun h => by
          rw [h, Nat.mod_eq_of_lt (by omega : 1 < m + 2)]
        rw [Fin.val_neg' (1 : Fin (m + 2)), h1]
        exact Nat.mod_eq_of_lt (by omega)
      have hs0 : ∑ j : Fin (m + 1), (if (0 : Fin 2).val + j.val = (0 : Fin (1 + m + 1)).val then x 0 * y j else 0) =
          x 0 * y 0 := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj; have : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hs1 : ∑ j : Fin (m + 1), (if (1 : Fin 2).val + j.val = (0 : Fin (1 + m + 1)).val then x 1 * y j else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_; simp
      trans (x 0 * y 0)
      · rw [hneg, dite_eq_right (lt_irrefl _), mul_zero, add_zero]
        split_ifs with hlt0
        · congr 1
        · exfalso; exact hlt0 (by exact Nat.zero_lt_succ m)
      · have hcast0 : (0 : Fin (m + 2)).cast (by omega) = (0 : Fin (1 + m + 1)) := rfl
        rw [hcast0, hs0, hs1, add_zero]
    · have hsub_val : (k - 1).val = k.val - 1 :=
        Fin.val_sub_one_of_ne_zero (fun h => hk0 (congr_arg Fin.val h))
      have hprev_lt : (k - 1).val < m + 1 := by omega
      have hs1 : ∑ j : Fin (m + 1), (if (1 : Fin 2).val + j.val = k.val then x 1 * y j else 0) =
          x 1 * y ⟨k.val - 1, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨k.val - 1, by omega⟩]
        · have h1k : (1 : Fin 2).val + (k.val - 1) = k.val := by change 1 + (k.val - 1) = k.val; omega
          rw [ite_eq_left h1k]
        · intro j _ hj
          have : (1 : Fin 2).val + j.val ≠ k.val := fun h => hj (Fin.ext (show j.val = k.val - 1 by
            change 1 + j.val = k.val at h; omega))
          rw [ite_eq_right this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hs0 : ∑ j : Fin (m + 1), (if (0 : Fin 2).val + j.val = k.val then x 0 * y j else 0) =
          if h : k.val < m + 1 then x 0 * y ⟨k.val, h⟩ else 0 := by
        by_cases hkm : k.val < m + 1
        · rw [dite_eq_left hkm, Finset.sum_eq_single ⟨k.val, hkm⟩]
          · simp
          · intro j _ hj; have : j.val ≠ k.val := fun h => hj (Fin.ext h); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [dite_eq_right hkm]
          refine Finset.sum_eq_zero fun j _ => ?_
          have : j.val ≠ k.val := by omega
          simp [this]
      simp only [Fin.val_cast, hprev_lt, ↓reduceDIte]
      rw [hs0, hs1]
      have hidx : (⟨(k - 1).val, hprev_lt⟩ : Fin (m + 1)) = ⟨k.val - 1, by omega⟩ :=
        Fin.ext hsub_val
      rw [hidx]
      split_ifs <;> ring
  have hdz : defect (fun k : Fin (m + 2) => x 0 * ypad k + x 1 * ypad (k - 1)) = defect (conv x y) := by
    rw [hconv_eq]
    unfold defect
    let e : Fin (m + 2) ≃ Fin (1 + m + 1) := finCongr (by omega)
    have s1 : ∑ k : Fin (m + 2), conv x y (k.cast (by omega)) = ∑ k : Fin (1 + m + 1), conv x y k :=
      Equiv.sum_comp e (conv x y)
    have s2 : ∑ k : Fin (m + 2), (conv x y (k.cast (by omega))) ^ 2 = ∑ k : Fin (1 + m + 1), (conv x y k) ^ 2 :=
      Equiv.sum_comp e (fun k => (conv x y k) ^ 2)
    have s3 : ∑ k : Fin (m + 2), (conv x y (k.cast (by omega))) ^ 3 = ∑ k : Fin (1 + m + 1), (conv x y k) ^ 3 :=
      Equiv.sum_comp e (fun k => (conv x y k) ^ 3)
    rw [s1, s2, s3]
  have hcyc := cyclic_binom_ineq x ypad hx hypad_nn
  rwa [hdy, hdz] at hcyc

end ProofGen.MO512339
