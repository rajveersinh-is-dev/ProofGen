import ProofGen.MO512339.Defs

/-!
# Target A: Exact Sharp Constant for Non-Cyclic `n = 1` (MO 512339)

We completely resolve the `n = 1` case of MathOverflow Question 512339 and prove
Peter Mueller's conjecture (comment on MO 512339, 2026-06-17):

For all `x, y : Fin 2 → ℝ` with `x, y ≥ 0`,
`C1Star * defect x * defect y ≤ defect (conv x y)`,
where `C1Star` is the unique real root of Peter Mueller's cubic
`4 * C^3 - 59 * C^2 + 362 * C - 1251 = 0` (`8.4111 < C1Star < 8.4112`).

Moreover, `C1Star` is **sharp**: it is attained at a symmetric pair `x = y = ![1, uStar]`
with `0 < uStar < 1` and `uStar + uStar⁻¹ - 2 = tStar`, where `tStar > 0` is the unique
real root of `t^3 + t - 4 = 0`.

## Proof Outline
1. Zero/equality boundary cases give `LHS = 0 ≤ RHS`.
2. Homogeneity reduces to `x = ![1, a]`, `y = ![1, b]` with `a, b > 0`, `a ≠ 1`, `b ≠ 1`.
3. Reversal symmetry `(a, b) ↦ (a⁻¹, b⁻¹)` preserves the ratio `R(a, b) = F(z) / (F(x) F(y))`,
   and the exact identity `F(b, 1+ab, a) - F(1, a+b, ab) = 3ab(1-a²)(1-b²)` gives
   `R(a, b⁻¹) - R(a, b) = 3(1+a)(1+b)/((1-a)(1-b)) > 0` for `0 < a, b < 1`,
   reducing all cases to `0 < a < 1` and `0 < b < 1`.
4. Setting `g = √(ab) ∈ (0, 1)`, `t = (1-g)²/g > 0`, `u = (a+b-2g)/g ∈ [0, t)`, and `r = t - u ∈ (0, t]`,
   an exact polynomial identity gives:
   `g² (1-g)⁴ ((1-g)² - gu)² (R(a, b) - R(g, g)) = g⁶ u (t³ r² + 2t²(r - 3/4)² + (55/8)t² + 2t(t² - r + 2) + 4r) ≥ 0`.
5. For `a = b = g`, `R(g, g) = 2t + 5 - 2/t + 4/t²`. At the unique real root `tStar` of `t³ + t - 4 = 0`,
   we have the exact factorization:
   `t² tStar² (R(g, g) - C1Star) = (t - tStar)² (2 tStar² t + 4) ≥ 0`!
6. Exact polynomial elimination shows `4 C1Star³ - 59 C1Star² + 362 C1Star - 1251 = 0`,
   and the cubic has strictly positive derivative `12(C - 59/12)² + 863/12 > 0`, so `C1Star`
   is its unique real root.
-/

open Finset BigOperators

namespace ProofGen.MO512339

/-- Peter Mueller's cubic polynomial `P(C) = 4 C^3 - 59 C^2 + 362 C - 1251`. -/
def muellerCubic (c : ℝ) : ℝ :=
  4 * c ^ 3 - 59 * c ^ 2 + 362 * c - 1251

/-- The cubic `muellerCubic` is strictly increasing on `ℝ`, so it has at most one real root. -/
theorem muellerCubic_strictMono : StrictMono muellerCubic := by
  intro x y hxy
  have hdiff : muellerCubic y - muellerCubic x =
      (y - x) * (4 * (x ^ 2 + x * y + y ^ 2) - 59 * (x + y) + 362) := by
    unfold muellerCubic; ring
  have hquad : 0 < 4 * (x ^ 2 + x * y + y ^ 2) - 59 * (x + y) + 362 := by
    nlinarith [sq_nonneg (x - y), sq_nonneg (x + y - 59 / 6)]
  nlinarith

/-- Existence of the unique positive root `tStar` of `t^3 + t - 4 = 0`. -/
theorem exists_tStar : ∃ t : ℝ, 0 < t ∧ t ^ 3 + t - 4 = 0 := by
  have hcont : ContinuousOn (fun t : ℝ => t ^ 3 + t - 4) (Set.Icc 1 2) := by
    fun_prop
  have h1 : (1 : ℝ) ^ 3 + 1 - 4 ≤ 0 := by norm_num
  have h2 : 0 ≤ (2 : ℝ) ^ 3 + 2 - 4 := by norm_num
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont ⟨h1, h2⟩
  exact ⟨t, by linarith [ht_mem.1], ht_eq⟩

/-- The unique real root `tStar` of `t^3 + t - 4 = 0`. -/
noncomputable def tStar : ℝ := Classical.choose exists_tStar

theorem tStar_pos : 0 < tStar := (Classical.choose_spec exists_tStar).1

theorem tStar_eq : tStar ^ 3 + tStar - 4 = 0 := (Classical.choose_spec exists_tStar).2

/-- The exact sharp constant `C1Star = 2 tStar + 5 - 2 / tStar + 4 / tStar^2`. -/
noncomputable def C1Star : ℝ :=
  2 * tStar + 5 - 2 / tStar + 4 / tStar ^ 2

/-- `C1Star` is a root of Peter Mueller's cubic `4 C^3 - 59 C^2 + 362 C - 1251 = 0`. -/
theorem muellerCubic_C1Star : muellerCubic C1Star = 0 := by
  have ht : tStar ≠ 0 := ne_of_gt tStar_pos
  have heq : tStar ^ 3 + tStar - 4 = 0 := tStar_eq
  unfold muellerCubic C1Star
  field_simp [ht]
  linear_combination
    (32 * tStar ^ 6 + 4 * tStar ^ 5 + 16 * tStar ^ 4 - 108 * tStar ^ 3 -
      32 * tStar ^ 2 + 80 * tStar - 64) * heq

/-- Uniqueness characterization: `C1Star` is the UNIQUE real root of Peter Mueller's cubic. -/
theorem eq_C1Star_of_muellerCubic_eq_zero {c : ℝ} (hc : muellerCubic c = 0) : c = C1Star :=
  muellerCubic_strictMono.injective (hc.trans muellerCubic_C1Star.symm)

/-- Numerical enclosure `8.4111 < C1Star < 8.4112`. -/
theorem C1Star_bounds : (8.4111 : ℝ) < C1Star ∧ C1Star < 8.4112 := by
  constructor
  · by_contra h
    push Not at h
    have := muellerCubic_strictMono.monotone h
    rw [muellerCubic_C1Star] at this
    unfold muellerCubic at this
    norm_num at this
  · by_contra h
    push Not at h
    have := muellerCubic_strictMono.monotone h
    rw [muellerCubic_C1Star] at this
    unfold muellerCubic at this
    norm_num at this

/-- Explicit convolution formula for `n = 1`. -/
theorem conv_two (x0 x1 y0 y1 : ℝ) :
    conv ![x0, x1] ![y0, y1] = ![x0 * y0, x0 * y1 + x1 * y0, x1 * y1] := by
  funext k
  fin_cases k <;> simp [conv, Fin.sum_univ_two]

/-- Symmetric lower bound in terms of `t = (1 - g)^2 / g > 0`. -/
theorem sym_ineq_C1Star {g : ℝ} (hg : 0 < g) (hg1 : g ≠ 1) :
    C1Star * (1 * g * (1 - g) ^ 2) ^ 2 ≤
      defect ![1, g + g, g * g] := by
  rw [defect_three]
  set t : ℝ := (1 - g) ^ 2 / g
  have ht_pos : 0 < t := by
    have : (1 - g) ^ 2 > 0 := sq_pos_of_ne_zero (sub_ne_zero.mpr hg1.symm)
    positivity
  have hts_pos : 0 < tStar := tStar_pos
  have hts_ne : tStar ≠ 0 := ne_of_gt hts_pos
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  have hg_ne : g ≠ 0 := ne_of_gt hg
  have hts_eq : tStar ^ 3 + tStar - 4 = 0 := tStar_eq
  have hnum_fact :
      (2 * t ^ 3 + 5 * t ^ 2 - 2 * t + 4) * tStar ^ 2 -
      (2 * tStar ^ 3 + 5 * tStar ^ 2 - 2 * tStar + 4) * t ^ 2 =
      (t - tStar) ^ 2 * (2 * tStar ^ 2 * t + 4) +
      2 * t * (t - tStar) * (tStar ^ 3 + tStar - 4) := by ring
  have hnum_nn : 0 ≤ (2 * t ^ 3 + 5 * t ^ 2 - 2 * t + 4) * tStar ^ 2 -
      (2 * tStar ^ 3 + 5 * tStar ^ 2 - 2 * tStar + 4) * t ^ 2 := by
    rw [hnum_fact, hts_eq]
    have : 0 ≤ (t - tStar) ^ 2 * (2 * tStar ^ 2 * t + 4) := by positivity
    linarith
  have hkey : C1Star ≤ 2 * t + 5 - 2 / t + 4 / t ^ 2 := by
    have hdiff : (2 * t + 5 - 2 / t + 4 / t ^ 2) - C1Star =
        ((2 * t ^ 3 + 5 * t ^ 2 - 2 * t + 4) * tStar ^ 2 -
         (2 * tStar ^ 3 + 5 * tStar ^ 2 - 2 * tStar + 4) * t ^ 2) / (t ^ 2 * tStar ^ 2) := by
      unfold C1Star
      field_simp [ht_ne, hts_ne]
    linarith [div_nonneg hnum_nn (by positivity : 0 ≤ t ^ 2 * tStar ^ 2)]
  have hsym_eq :
      1 * (g + g) * (1 - (g + g)) ^ 2 + 1 * (g * g) * (1 - g * g) ^ 2 +
        (g + g) * (g * g) * (g + g - g * g) ^ 2 =
      (2 * t + 5 - 2 / t + 4 / t ^ 2) * (1 * g * (1 - g) ^ 2) ^ 2 := by
    dsimp only [t]
    field_simp [hg_ne]
    ring
  rw [hsym_eq]
  exact mul_le_mul_of_nonneg_right hkey (sq_nonneg _)

/-- Fundamental symmetry reduction on `(0, 1)^2`: for all `0 < a, b < 1`,
`R(a, b) ≥ R(√(ab), √(ab))`. -/
theorem n1_sym_reduction {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    let g := Real.sqrt (a * b)
    defect ![1, g + g, g * g] * (a * (1 - a) ^ 2 * (b * (1 - b) ^ 2)) ≤
    defect ![1, a + b, a * b] * (g * (1 - g) ^ 2) ^ 2 := by
  intro g
  have hab_pos : 0 < a * b := mul_pos ha0 hb0
  have hg_pos : 0 < g := Real.sqrt_pos.mpr hab_pos
  have hg_sq : g ^ 2 = a * b := Real.sq_sqrt (le_of_lt hab_pos)
  have hg_lt1 : g < 1 := by
    have : a * b < 1 := by nlinarith
    exact (Real.sqrt_lt' one_pos).mpr (by simpa using this)
  have hg_ne : g ≠ 0 := ne_of_gt hg_pos
  set t : ℝ := (1 - g) ^ 2 / g
  set u : ℝ := (a + b - 2 * g) / g
  set r : ℝ := t - u
  have ht_pos : 0 < t := by
    have : 0 < (1 - g) ^ 2 := sq_pos_of_pos (by linarith)
    positivity
  have hu_nn : 0 ≤ u := by
    have hnum : 0 ≤ a + b - 2 * g := by
      have : (Real.sqrt a - Real.sqrt b) ^ 2 ≥ 0 := sq_nonneg _
      have hsqa := Real.sq_sqrt (le_of_lt ha0)
      have hsqb := Real.sq_sqrt (le_of_lt hb0)
      have hmul : Real.sqrt a * Real.sqrt b = g := by
        rw [← Real.sqrt_mul (le_of_lt ha0)]
      nlinarith
    exact div_nonneg hnum (le_of_lt hg_pos)
  have hr_pos : 0 < r := by
    have hnum : 0 < (1 - a) * (1 - b) := mul_pos (by linarith) (by linarith)
    have hr_eq : r = (1 - a) * (1 - b) / g := by
      dsimp only [r, t, u]
      field_simp [hg_ne]
      nlinarith [hg_sq]
    rw [hr_eq]
    exact div_pos hnum hg_pos
  have hr_le_t : r ≤ t := by linarith
  -- Exact polynomial factorization in (g, t, u, r):
  have hQ_pos : 0 ≤ t ^ 2 * (t + 2) * r ^ 2 - r * (3 * t ^ 2 + 2 * t - 4) +
      (2 * t ^ 3 + 8 * t ^ 2 + 4 * t) := by
    have hdecomp : t ^ 2 * (t + 2) * r ^ 2 - r * (3 * t ^ 2 + 2 * t - 4) +
        (2 * t ^ 3 + 8 * t ^ 2 + 4 * t) =
        t ^ 3 * r ^ 2 + 2 * t ^ 2 * (r - 3 / 4) ^ 2 + (55 / 8) * t ^ 2 +
        2 * t * (t ^ 2 - r + 2) + 4 * r := by ring
    rw [hdecomp]
    have h1 : 0 ≤ t ^ 3 * r ^ 2 := by positivity
    have h2 : 0 ≤ 2 * t ^ 2 * (r - 3 / 4) ^ 2 := by positivity
    have h3 : 0 ≤ (55 / 8) * t ^ 2 := by positivity
    have h4 : 0 ≤ 2 * t * (t ^ 2 - r + 2) := by
      have : 0 ≤ t ^ 2 - r + 2 := by
        have : 0 ≤ (t - 1 / 2) ^ 2 := sq_nonneg _
        linarith
      exact mul_nonneg (by linarith) this
    have h5 : 0 ≤ 4 * r := by linarith
    linarith
  have hdiff_eq :
      defect ![1, a + b, a * b] * (g * (1 - g) ^ 2) ^ 2 -
      defect ![1, g + g, g * g] * (a * (1 - a) ^ 2 * (b * (1 - b) ^ 2)) =
      g ^ 8 * u * (t ^ 2 * (t + 2) * r ^ 2 - r * (3 * t ^ 2 + 2 * t - 4) +
        (2 * t ^ 3 + 8 * t ^ 2 + 4 * t)) := by
    simp only [defect_three]
    have hs_eq : a + b = 2 * g + g * u := by
      dsimp only [u]; field_simp [hg_ne]; ring
    have hp_eq : a * b = g ^ 2 := hg_sq.symm
    have hden_eq : (1 - a) * (1 - b) = (1 - g) ^ 2 - g * u := by
      nlinarith [hs_eq, hp_eq]
    have hfact_ab : a * (1 - a) ^ 2 * (b * (1 - b) ^ 2) = g ^ 2 * ((1 - g) ^ 2 - g * u) ^ 2 := by
      have : a * (1 - a) ^ 2 * (b * (1 - b) ^ 2) = (a * b) * ((1 - a) * (1 - b)) ^ 2 := by ring
      rw [this, hp_eq, hden_eq]
    rw [hfact_ab, hs_eq, hp_eq]
    dsimp only [r, t]
    field_simp [hg_ne]
    ring
  have hnn : 0 ≤ g ^ 8 * u * (t ^ 2 * (t + 2) * r ^ 2 - r * (3 * t ^ 2 + 2 * t - 4) +
      (2 * t ^ 3 + 8 * t ^ 2 + 4 * t)) :=
    mul_nonneg (mul_nonneg (by positivity) hu_nn) hQ_pos
  linarith [hdiff_eq]

/-- Exact identity for the mixed case `0 < a < 1 < b`: flipping `b ↦ b⁻¹` strictly decreases `R`. -/
theorem n1_mixed_reduction {a c : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hc0 : 0 < c) (hc1 : c < 1) :
    defect ![1, a + c, a * c] ≤ defect ![c, 1 + a * c, a] := by
  simp only [defect_three]
  have hdiff :
      (c * (1 + a * c) * (c - (1 + a * c)) ^ 2 + c * a * (c - a) ^ 2 +
        (1 + a * c) * a * (1 + a * c - a) ^ 2) -
      (1 * (a + c) * (1 - (a + c)) ^ 2 + 1 * (a * c) * (1 - a * c) ^ 2 +
        (a + c) * (a * c) * (a + c - a * c) ^ 2) =
      3 * a * c * (1 - a ^ 2) * (1 - c ^ 2) := by ring
  have hpos : 0 ≤ 3 * a * c * (1 - a ^ 2) * (1 - c ^ 2) := by
    have h1 : 0 ≤ 1 - a ^ 2 := by nlinarith
    have h2 : 0 ≤ 1 - c ^ 2 := by nlinarith
    positivity
  linarith

/-- Normalized main theorem for `x = ![1, a]`, `y = ![1, b]` with `a, b ≥ 0`. -/
theorem case_n1_normalized {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    C1Star * defect ![1, a] * defect ![1, b] ≤ defect (conv ![1, a] ![1, b]) := by
  rw [conv_two]
  simp only [one_mul, mul_one, add_comm b a]
  by_cases ha0 : a = 0
  · subst ha0; rw [defect_two]; simp
    exact defect_nonneg fun i => by fin_cases i <;> (simp; try positivity)
  by_cases hb0 : b = 0
  · subst hb0; rw [defect_two (1 : ℝ) 0]; simp
    exact defect_nonneg fun i => by fin_cases i <;> (simp; try positivity)
  by_cases ha1 : a = 1
  · subst ha1; rw [defect_two]; simp
    exact defect_nonneg fun i => by fin_cases i <;> simp <;> positivity
  by_cases hb1 : b = 1
  · subst hb1; rw [defect_two (1 : ℝ) 1]; simp
    exact defect_nonneg fun i => by fin_cases i <;> simp <;> positivity
  have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  -- Helper for (0,1) × (0,1)
  have hunit : ∀ u v : ℝ, 0 < u → u < 1 → 0 < v → v < 1 →
      C1Star * defect ![1, u] * defect ![1, v] ≤ defect ![1, u + v, u * v] := by
    intro u v hu0 hu1 hv0 hv1
    set g := Real.sqrt (u * v)
    have hg_pos : 0 < g := Real.sqrt_pos.mpr (mul_pos hu0 hv0)
    have hg_lt1 : g < 1 := (Real.sqrt_lt' one_pos).mpr (by nlinarith)
    have h1 := sym_ineq_C1Star hg_pos (ne_of_lt hg_lt1)
    have h2 := n1_sym_reduction hu0 hu1 hv0 hv1
    have hden_pos : 0 < (g * (1 - g) ^ 2) ^ 2 := by
      have : 0 < 1 - g := by linarith
      positivity
    rw [defect_two, defect_two]
    have hmul : C1Star * (1 * u * (1 - u) ^ 2 * (1 * v * (1 - v) ^ 2)) * (g * (1 - g) ^ 2) ^ 2 ≤
        defect ![1, u + v, u * v] * (g * (1 - g) ^ 2) ^ 2 := by
      have h1' : C1Star * (g * (1 - g) ^ 2) ^ 2 ≤ defect ![1, g + g, g * g] := by
        simpa only [one_mul] using h1
      have hfac_nn : 0 ≤ u * (1 - u) ^ 2 * (v * (1 - v) ^ 2) := by positivity
      calc C1Star * (1 * u * (1 - u) ^ 2 * (1 * v * (1 - v) ^ 2)) * (g * (1 - g) ^ 2) ^ 2
          = (C1Star * (g * (1 - g) ^ 2) ^ 2) * (u * (1 - u) ^ 2 * (v * (1 - v) ^ 2)) := by ring
        _ ≤ defect ![1, g + g, g * g] * (u * (1 - u) ^ 2 * (v * (1 - v) ^ 2)) :=
            mul_le_mul_of_nonneg_right h1' hfac_nn
        _ ≤ defect ![1, u + v, u * v] * (g * (1 - g) ^ 2) ^ 2 := h2
    have hres := le_of_mul_le_mul_right hmul hden_pos
    linarith
  rcases lt_or_gt_of_ne ha1 with ha_lt | ha_gt
  · rcases lt_or_gt_of_ne hb1 with hb_lt | hb_gt
    · exact hunit a b hap ha_lt hbp hb_lt
    · -- 0 < a < 1 < b: put c = b⁻¹ ∈ (0, 1)
      set c := b⁻¹
      have hc0 : 0 < c := inv_pos.mpr hbp
      have hc1 : c < 1 := inv_lt_one_of_one_lt₀ hb_gt
      have hbc : b * c = 1 := mul_inv_cancel₀ hb0
      have hscale : defect ![1, a + b, a * b] = b ^ 4 * defect ![c, 1 + a * c, a] := by
        have hvec : (![1, a + b, a * b] : Fin 3 → ℝ) = fun i => b * ![c, 1 + a * c, a] i := by
          funext i; fin_cases i <;> simp [c, hbc] <;> field_simp [hb0] <;> ring
        rw [hvec, defect_smul]
      have hdb : defect ![1, b] = b ^ 4 * defect ![1, c] := by
        rw [defect_two, defect_two]
        dsimp only [c]; field_simp [hb0]; ring
      rw [hscale, hdb]
      have hm := n1_mixed_reduction hap ha_lt hc0 hc1
      have hu := hunit a c hap ha_lt hc0 hc1
      have hb4 : 0 ≤ b ^ 4 := by positivity
      calc C1Star * defect ![1, a] * (b ^ 4 * defect ![1, c])
          = b ^ 4 * (C1Star * defect ![1, a] * defect ![1, c]) := by ring
        _ ≤ b ^ 4 * defect ![1, a + c, a * c] := mul_le_mul_of_nonneg_left hu hb4
        _ ≤ b ^ 4 * defect ![c, 1 + a * c, a] := mul_le_mul_of_nonneg_left hm hb4
  · rcases lt_or_gt_of_ne hb1 with hb_lt | hb_gt
    · -- 0 < b < 1 < a: swap a and b
      set c := a⁻¹
      have hc0 : 0 < c := inv_pos.mpr hap
      have hc1 : c < 1 := inv_lt_one_of_one_lt₀ ha_gt
      have hscale : defect ![1, a + b, a * b] = a ^ 4 * defect ![c, 1 + b * c, b] := by
        have hvec : (![1, a + b, a * b] : Fin 3 → ℝ) = fun i => a * ![c, 1 + b * c, b] i := by
          funext i; fin_cases i <;> simp [c] <;> field_simp [ha0] <;> ring
        rw [hvec, defect_smul]
      have hda : defect ![1, a] = a ^ 4 * defect ![1, c] := by
        rw [defect_two, defect_two]
        dsimp only [c]; field_simp [ha0]; ring
      rw [hscale, hda]
      have hm := n1_mixed_reduction hbp hb_lt hc0 hc1
      have hu := hunit b c hbp hb_lt hc0 hc1
      have ha4 : 0 ≤ a ^ 4 := by positivity
      calc C1Star * (a ^ 4 * defect ![1, c]) * defect ![1, b]
          = a ^ 4 * (C1Star * defect ![1, b] * defect ![1, c]) := by ring
        _ ≤ a ^ 4 * defect ![1, b + c, b * c] := mul_le_mul_of_nonneg_left hu ha4
        _ ≤ a ^ 4 * defect ![c, 1 + b * c, b] := mul_le_mul_of_nonneg_left hm ha4
    · -- a > 1 and b > 1: reverse both via c = a⁻¹, d = b⁻¹
      set c := a⁻¹
      set d := b⁻¹
      have hc0 : 0 < c := inv_pos.mpr hap
      have hc1 : c < 1 := inv_lt_one_of_one_lt₀ ha_gt
      have hd0 : 0 < d := inv_pos.mpr hbp
      have hd1 : d < 1 := inv_lt_one_of_one_lt₀ hb_gt
      have hscale : defect ![1, a + b, a * b] = (a * b) ^ 4 * defect ![1, c + d, c * d] := by
        have hrev : defect ![1, a + b, a * b] = defect ![a * b, a + b, 1] := by
          rw [← defect_rev (![a * b, a + b, 1] : Fin 3 → ℝ)]
          congr 1; funext i; fin_cases i <;> rfl
        rw [hrev]
        have hvec : (![a * b, a + b, 1] : Fin 3 → ℝ) = fun i => (a * b) * ![1, c + d, c * d] i := by
          funext i; fin_cases i <;> simp [c, d] <;> field_simp [ha0, hb0] <;> ring
        rw [hvec, defect_smul]
      have hda : defect ![1, a] = a ^ 4 * defect ![1, c] := by
        rw [defect_two, defect_two]; dsimp only [c]; field_simp [ha0]; ring
      have hdb : defect ![1, b] = b ^ 4 * defect ![1, d] := by
        rw [defect_two, defect_two]; dsimp only [d]; field_simp [hb0]; ring
      rw [hscale, hda, hdb]
      have hu := hunit c d hc0 hc1 hd0 hd1
      have hnn : 0 ≤ (a * b) ^ 4 := by positivity
      calc C1Star * (a ^ 4 * defect ![1, c]) * (b ^ 4 * defect ![1, d])
          = (a * b) ^ 4 * (C1Star * defect ![1, c] * defect ![1, d]) := by ring
        _ ≤ (a * b) ^ 4 * defect ![1, c + d, c * d] := mul_le_mul_of_nonneg_left hu hnn

/-- **Main Theorem A (Exact Sharp `n = 1` Inequality for MO 512339):**
For all nonnegative `x, y : Fin 2 → ℝ`,
`C1Star * defect x * defect y ≤ defect (conv x y)`,
where `C1Star` is the unique real root of Peter Mueller's cubic `4C^3 - 59C^2 + 362C - 1251 = 0`. -/
theorem case_n1_ineq (x y : Fin 2 → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) :
    C1Star * defect x * defect y ≤ defect (conv x y) := by
  have hx_eq : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
  have hy_eq : y = ![y 0, y 1] := by funext j; fin_cases j <;> rfl
  rw [hx_eq, hy_eq]
  have hx0 := hx 0; have hx1 := hx 1; have hy0 := hy 0; have hy1 := hy 1
  by_cases h0 : x 0 = 0
  · rw [h0, defect_two]; simp
    exact defect_nonneg fun k => by
      rw [conv_two]; fin_cases k <;> simp <;> positivity
  by_cases h1 : y 0 = 0
  · rw [h1, defect_two (0 : ℝ) (y 1)]; simp
    exact defect_nonneg fun k => by
      rw [conv_two]; fin_cases k <;> simp <;> positivity
  have hx_sc : (![x 0, x 1] : Fin 2 → ℝ) = fun i => x 0 * ![1, x 1 / x 0] i := by
    funext i; fin_cases i <;> (simp; try field_simp [h0])
  have hy_sc : (![y 0, y 1] : Fin 2 → ℝ) = fun j => y 0 * ![1, y 1 / y 0] j := by
    funext j; fin_cases j <;> (simp; try field_simp [h1])
  have hz_sc : conv ![x 0, x 1] ![y 0, y 1] =
      fun k => (x 0 * y 0) * conv ![1, x 1 / x 0] ![1, y 1 / y 0] k := by
    funext k; rw [conv_two, conv_two]; fin_cases k <;> simp <;> field_simp [h0, h1]
  rw [hz_sc, defect_smul, hx_sc, hy_sc, defect_smul, defect_smul]
  have hnorm := case_n1_normalized (div_nonneg hx1 hx0) (div_nonneg hy1 hy0)
  have hnn : 0 ≤ (x 0 * y 0) ^ 4 := by positivity
  calc C1Star * ((x 0) ^ 4 * defect ![1, x 1 / x 0]) * ((y 0) ^ 4 * defect ![1, y 1 / y 0])
      = (x 0 * y 0) ^ 4 * (C1Star * defect ![1, x 1 / x 0] * defect ![1, y 1 / y 0]) := by ring
    _ ≤ (x 0 * y 0) ^ 4 * defect (conv ![1, x 1 / x 0] ![1, y 1 / y 0]) :=
        mul_le_mul_of_nonneg_left hnorm hnn

/-- Sharpness of `C1Star`: there exists a symmetric pair `x = y = ![1, uStar]` with
`x, y ≥ 0`, `defect x > 0`, `defect y > 0`, and `defect (conv x y) = C1Star * defect x * defect y`. -/
theorem case_n1_sharp :
    ∃ x y : Fin 2 → ℝ,
      (∀ i, 0 ≤ x i) ∧ (∀ j, 0 ≤ y j) ∧
      0 < defect x ∧ 0 < defect y ∧
      defect (conv x y) = C1Star * defect x * defect y := by
  have ht : 0 < tStar := tStar_pos
  have ht_ne : tStar ≠ 0 := ne_of_gt ht
  set disc := (tStar + 2) ^ 2 - 4
  have hdisc_pos : 0 < disc := by dsimp only [disc]; nlinarith
  set u := ((tStar + 2) - Real.sqrt disc) / 2
  have hsqrt_sq : (Real.sqrt disc) ^ 2 = disc := Real.sq_sqrt (le_of_lt hdisc_pos)
  have hsqrt_pos : 0 < Real.sqrt disc := Real.sqrt_pos.mpr hdisc_pos
  have hsqrt_lt : Real.sqrt disc < tStar + 2 :=
    (Real.sqrt_lt' (by linarith)).mpr (by dsimp only [disc]; linarith)
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have hu_lt1 : u < 1 := by
    have : tStar < Real.sqrt disc :=
      (Real.lt_sqrt (le_of_lt ht)).mpr (by dsimp only [disc]; nlinarith)
    dsimp only [u]; linarith
  have hu_ne : u ≠ 0 := ne_of_gt hu_pos
  have hu_eq : (1 - u) ^ 2 / u = tStar := by
    have hquad : u ^ 2 - (tStar + 2) * u + 1 = 0 := by
      dsimp only [u]; nlinarith [hsqrt_sq]
    field_simp [hu_ne]
    linarith
  refine ⟨![1, u], ![1, u], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp <;> linarith
  · intro j; fin_cases j <;> simp <;> linarith
  · rw [defect_two]
    have : 0 < 1 - u := by linarith
    positivity
  · rw [defect_two]
    have : 0 < 1 - u := by linarith
    positivity
  · rw [conv_two, defect_three, defect_two]
    have hsym_eq :
        1 * 1 * (1 * u + u * 1) * (1 * 1 - (1 * u + u * 1)) ^ 2 +
        1 * 1 * (u * u) * (1 * 1 - u * u) ^ 2 +
        (1 * u + u * 1) * (u * u) * (1 * u + u * 1 - u * u) ^ 2 =
        (2 * ((1 - u) ^ 2 / u) + 5 - 2 / ((1 - u) ^ 2 / u) + 4 / ((1 - u) ^ 2 / u) ^ 2) *
          (1 * u * (1 - u) ^ 2) ^ 2 := by
      have h1u : (1 - u) ^ 2 ≠ 0 := by
        have : 0 < 1 - u := by linarith
        positivity
      field_simp [hu_ne, h1u]
      ring
    simp only [one_mul, mul_one] at hsym_eq ⊢
    rw [hsym_eq, hu_eq]
    unfold C1Star
    ring

/-- Corollary confirming Veronica Phan's WolframAlpha bound `C₁ = 8`. -/
theorem case_n1_eight (x y : Fin 2 → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) :
    8 * defect x * defect y ≤ defect (conv x y) := by
  have h8 : (8 : ℝ) ≤ C1Star := by linarith [C1Star_bounds.1]
  have hprod : 0 ≤ defect x * defect y := mul_nonneg (defect_nonneg hx) (defect_nonneg hy)
  calc 8 * defect x * defect y
      = 8 * (defect x * defect y) := by ring
    _ ≤ C1Star * (defect x * defect y) := mul_le_mul_of_nonneg_right h8 hprod
    _ = C1Star * defect x * defect y := by ring
    _ ≤ defect (conv x y) := case_n1_ineq x y hx hy

end ProofGen.MO512339
