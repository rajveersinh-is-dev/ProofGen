module

public import ProofGen.Erdos479.Phase159MertensRate2

/-!
# Erdős Problem 479: Phase 160 — unconditional polynomial strip lower bound for `ζ`

**Gate outcome (read first). Tier (A), with the strip restricted to
`|Im s| ≥ 2`.** This file discharges a *polynomial variant* of Phase
159's `ZetaInvBoundHyp159`: there are `Cd2 ≥ 1` (Phase 158's derivative
witness), `K > 0` and `A' = 4` with `ZetaInvBoundHyp160 Cd2 K A'`, i.e.
for `2 ≤ |Im s|`, `1 - width159 Cd2 (Im s) ≤ Re s ≤ 2`,
`ζ(s) ≠ 0` and
`‖invZeta s‖ ≤ K·(|Im s|+2)^{15/32}·(4+log(|Im s|+2))^4`.
The polylog form `(4+log)^A` of `ZetaInvBoundHyp159` is *not* claimed,
and the compact piece `|Im s| < 2` of Phase 159's hypothesis is *not*
covered (no input here controls it).

**Route (elementary, no Borel–Carathéodory).** Fix `|t| ≥ 2`, write
`w = width159 Cd2 t`, `D = D159 Cd2 t`, `ℓ = log(|t|+2)`,
`L3 = 4 + log(|t|+3)`, and take `σ₁ = 1 + w` (i.e. `ε = 1` in
`η = ε·w`; the ratio computation below shows `ε = 1` already works
with rational constants, so no small-`ε` optimization is needed).

* (a) At `σ₁`, 3-4-1 (`one_le_norm_riemannZeta_product`, Phase 151):
  `1 ≤ ‖ζ(σ₁)‖³‖ζ(σ₁+it)‖⁴‖ζ(σ₁+2it)‖` with
  `‖ζ(σ₁)‖ ≤ 1 + 1/w ≤ 2/w` (Phase 150 series bound
  `norm_riemannZeta_le_of_one_lt_re`, `w ≤ 1`) and
  `‖ζ(σ₁+2it)‖ ≤ 4 + log(2|t|+2) ≤ 6ℓ` (Phase 151
  `norm_riemannZeta_le_log_of_mem`; this is cleaner than the
  Phase 155 `exists_norm_riemannZeta_le_log_interp` bound
  `C155·(4+log(|2t|+2))`, so no `C155` is needed). Hence
  `‖ζ(σ₁+it)‖⁴ ≥ w³/(48ℓ)`, and the same holds at every
  `σ ∈ [1+w, 2]` (the real-line bound only improves).
* (b) Derivative transfer: for `σ ∈ [1-w, 1+w]` the segment stays in
  `Re ∈ [3/4, 5/4]` (since `w ≤ 1/4`, proved below), so Phase 158's
  derivative bound `‖ζ'‖ ≤ D159 Cd2 t` and the segment mean-value
  lemma give `‖ζ(σ₁+it)‖ ≤ ‖ζ(σ+it)‖ + (σ₁-σ)·D ≤ ‖ζ(σ+it)‖ + 2wD`.
  The key ratio is exact: `(2wD)⁴ = 16w⁴D⁴ = w³/(96ℓ)`, because
  `w·(1536ℓD⁴) = 1` by definition of `width159`; this is *half* of
  the lower bound `w³/(48ℓ)` in (a). Hence `2wD ≤ (7/8)·‖ζ(σ₁+it)‖`
  (since `(7/8)⁴ = 2401/4096 ≥ 1/2`), so
  `‖ζ(σ+it)‖ ≥ ‖ζ(σ₁+it)‖/8` and
  `‖ζ(σ+it)‖⁴ ≥ w³/(196608ℓ)`.
* (c) For `σ ∈ [1+w, 2]`, (a) directly gives the same fourth-power
  bound. Combined: `‖ζ(σ+it)‖⁴ ≥ w³/(196608ℓ)` on the whole strip.
* (d) Fourth-power conversion: `w³/(196608ℓ)` equals (up to the
  explicit constant) `((|t|+3)^{15/32}·L3³·ℓ)^{-4}·Cd2^{-12}`, since
  `D⁴ = Cd2⁴·(|t|+3)^{5/8}·L3⁴`. Taking fourth roots via
  `pow_le_pow_iff_left₀` with rational majorant `6000⁴ ≥ 196608·1536³`
  gives `‖invZeta s‖ ≤ 6000·Cd2³·(|t|+3)^{15/32}·L3³·ℓ`, and
  `|t|+3 ≤ (3/2)(|t|+2)`, `L3 ≤ 2(4+log(|t|+2))`, `ℓ ≤ 4+log(|t|+2)`
  absorb the `+3/+2` shifts into `K = 96000·Cd2³`, `A' = 4`.

**Why not Borel–Carathéodory (secondary route, not used).**
Mathlib's `Complex.borelCaratheodory` bounds `‖f z‖` on a disc of
radius `R` by terms with `(R - ‖z‖)⁻¹`. For `f = log ζ` on a disc
inside the strip around a point at distance `≲ w(t)` from the
zero-free boundary, the admissible radius is `R ≲ 1 + w(t)` in the
usual normalization, and evaluating at distance `≍ 1` from the centre
makes `(R - ‖z‖)⁻¹ ≍ w(t)⁻¹ ≍ |t|^{5/8}` blow up polynomially in
exactly the wrong place: one gets `log ζ ≪ w(t)⁻¹·log|t|`, i.e. a
lower bound `|ζ| ≥ exp(-C|t|^{5/8}polylog)`, not polynomial. The
3-4-1 + derivative-transfer route above avoids this because the
derivative bound `D ≍ |t|^{5/32}` is polynomially small relative to
the width scale: `w·D⁴ ≍ 1/log|t|`.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics
open scoped Topology

/-- The polynomial factor appearing in the Phase 160 lower bound:
`Q160 t = (|t|+3)^{15/32}·(4+log(|t|+3))³·log(|t|+2)`. Its fourth
power is `(|t|+3)^{15/8}·(4+log(|t|+3))^{12}·log(|t|+2)⁴`, matching
`(D159 Cd2 t)^{12}` up to `Cd2^{12}`. -/
noncomputable def Q160 (t : ℝ) : ℝ :=
  ((|t| + 3) ^ ((15 : ℝ) / 32)) * ((4 + Real.log (|t| + 3)) ^ 3)
    * Real.log (|t| + 2)

/-- For `|t| ≥ 2`, `log (|t| + 2) ≥ 1` (as `|t| + 2 ≥ 4 > exp 1`). -/
theorem one_le_log_abs_add_two {t : ℝ} (ht : 2 ≤ |t|) :
    (1 : ℝ) ≤ Real.log (|t| + 2) := by
  rw [Real.le_log_iff_exp_le (by linarith [abs_nonneg t] : (0 : ℝ) < |t| + 2)]
  have h1 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
  linarith

/-- `D159 Cd2 t ≥ 1` for `Cd2 ≥ 1` (all three factors are `≥ 1`). -/
theorem one_le_D159 {Cd2 t : ℝ} (hCd2 : 1 ≤ Cd2) :
    (1 : ℝ) ≤ D159 Cd2 t := by
  have hrpow1 : (1 : ℝ) ≤ (|t| + 3) ^ ((5 : ℝ) / 32) :=
    Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
  have hlog3 : (1 : ℝ) ≤ 4 + Real.log (|t| + 3) := by
    have hlog : (0 : ℝ) ≤ Real.log (|t| + 3) :=
      Real.log_nonneg (by linarith [abs_nonneg t])
    linarith
  rw [D159]
  calc (1 : ℝ) = 1 * (1 * 1) := by norm_num
    _ ≤ Cd2 * (((|t| + 3) ^ ((5 : ℝ) / 32)) * (4 + Real.log (|t| + 3))) :=
        mul_le_mul hCd2 (mul_le_mul hrpow1 hlog3 (by norm_num)
          (Real.rpow_nonneg (by linarith [abs_nonneg t]) _))
          (by norm_num) (le_trans zero_le_one hCd2)

/-- **Per-point width bound:** for `Cd2 ≥ 1` and `|t| ≥ 2`,
`width159 Cd2 t ≤ 1/4` (in fact `≤ 1/1536`), so the strip segment
`[1-w, 1+w]` lies in `[3/4, 5/4]`. -/
theorem width159_le_quarter {Cd2 t : ℝ} (hCd2 : 1 ≤ Cd2) (ht : 2 ≤ |t|) :
    width159 Cd2 t ≤ 1 / 4 := by
  have hCd2pos : 0 < Cd2 := lt_of_lt_of_le zero_lt_one hCd2
  have hlog1 : (1 : ℝ) ≤ Real.log (|t| + 2) := one_le_log_abs_add_two ht
  have hD1 : (1 : ℝ) ≤ D159 Cd2 t := one_le_D159 hCd2
  have hDen : (1536 : ℝ) ≤ 1536 * Real.log (|t| + 2) * (D159 Cd2 t) ^ 4 := by
    have h4 : (1 : ℝ) ≤ (D159 Cd2 t) ^ 4 := one_le_pow₀ hD1
    calc (1536 : ℝ) = 1536 * 1 * 1 := by norm_num
      _ ≤ 1536 * Real.log (|t| + 2) * (D159 Cd2 t) ^ 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlog1 (by norm_num)) h4
            zero_le_one (by
              have hlognn : (0 : ℝ) ≤ Real.log (|t| + 2) := by linarith [hlog1]
              positivity)
  rw [width159]
  calc 1 / (1536 * Real.log (|t| + 2) * (D159 Cd2 t) ^ 4)
      ≤ 1 / 1536 := one_div_le_one_div_of_le (by norm_num) hDen
    _ ≤ 1 / 4 := by norm_num

/-- **Upper bound at `σ + 2it`:** for `σ ∈ [1,2]`, `|t| ≥ 2`,
`‖ζ(σ+2it)‖ ≤ 6·log(|t|+2)`, from Phase 151's
`norm_riemannZeta_le_log_of_mem` and
`log(2|t|+2) ≤ 2·log(|t|+2)`. -/
theorem norm_riemannZeta_add_two_I_le {σ t : ℝ} (hσ1 : 1 ≤ σ) (hσ2 : σ ≤ 2)
    (ht : 2 ≤ |t|) :
    ‖riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))‖
      ≤ 6 * Real.log (|t| + 2) := by
  have hℓ1 : (1 : ℝ) ≤ Real.log (|t| + 2) := one_le_log_abs_add_two ht
  have hre : ((σ : ℂ) + 2 * Complex.I * (t : ℂ)).re = σ := by simp
  have him : ((σ : ℂ) + 2 * Complex.I * (t : ℂ)).im = 2 * t := by simp
  have h2t : |(2 : ℝ) * t| = 2 * |t| := by rw [abs_mul]; norm_num
  have h := norm_riemannZeta_le_log_of_mem (s := (σ : ℂ) + 2 * Complex.I * (t : ℂ))
    (by rw [hre]; linarith) (by rw [hre]; exact hσ2) (by
      rw [him, h2t]; linarith [ht])
  rw [him, h2t] at h
  refine h.trans ?_
  have hle1 : 2 * |t| + 2 ≤ (|t| + 2) ^ 2 := by
    nlinarith [ht, abs_nonneg t]
  have hlog : Real.log (2 * |t| + 2) ≤ 2 * Real.log (|t| + 2) := by
    calc Real.log (2 * |t| + 2) ≤ Real.log ((|t| + 2) ^ 2) :=
          Real.log_le_log (by linarith [abs_nonneg t]) hle1
      _ = 2 * Real.log (|t| + 2) := by rw [Real.log_pow]; norm_num
  linarith [hlog, hℓ1]

/-- **3-4-1 lower bound in fourth-power form:** for `Cd2 ≥ 1`,
`|t| ≥ 2`, `w = width159 Cd2 t` and `1 + w ≤ σ ≤ 2`,
`(w^3)/(48·log(|t|+2)) ≤ ‖ζ(σ+it)‖^4`. -/
theorem width159_pow_three_div_le_norm_pow_four {Cd2 σ t : ℝ} (hCd2 : 1 ≤ Cd2)
    (ht : 2 ≤ |t|) (hσ1 : 1 + width159 Cd2 t ≤ σ) (hσ2 : σ ≤ 2) :
    (width159 Cd2 t) ^ 3 / (48 * Real.log (|t| + 2))
      ≤ ‖riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 := by
  have hCd2pos : 0 < Cd2 := lt_of_lt_of_le zero_lt_one hCd2
  set w : ℝ := width159 Cd2 t with hwdef
  set ℓ : ℝ := Real.log (|t| + 2) with hℓdef
  have hwpos : 0 < w := width159_pos hCd2pos
  have hwle : w ≤ 1 := (width159_le_quarter hCd2 ht).trans (by norm_num)
  have hℓpos : 0 < ℓ := by
    rw [hℓdef]; exact log_abs_add_two_pos t
  have hσgt : 1 < σ := by linarith [hwpos, hσ1]
  have hprod := one_le_norm_riemannZeta_product hσgt t
  -- Real-line upper bound at `σ`, in terms of `w`.
  have hA : ‖riemannZeta (σ : ℂ)‖ ≤ 2 / w := by
    have h := norm_riemannZeta_le_of_one_lt_re (s := (σ : ℂ))
      (show 1 < ((σ : ℂ)).re by simp [hσgt])
    have hre : ((σ : ℂ)).re = σ := by simp
    rw [hre] at h
    have hσ1' : σ - 1 ≥ w := by linarith [hσ1]
    have hinv : 1 / (σ - 1) ≤ 1 / w :=
      one_div_le_one_div_of_le hwpos hσ1'
    have h1w1 : (1 : ℝ) ≤ 1 / w := one_le_one_div hwpos hwle
    have he : (2 : ℝ) / w = 1 / w + 1 / w := by ring
    refine h.trans ?_
    rw [he]
    linarith [hinv, h1w1]
  have hC : ‖riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))‖ ≤ 6 * ℓ :=
    norm_riemannZeta_add_two_I_le (by linarith) hσ2 ht
  have hupper : ‖riemannZeta (σ : ℂ)‖ ^ 3
        * ‖riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4
        * ‖riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))‖
      ≤ (2 / w) ^ 3 * ‖riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4
        * (6 * ℓ) := by
    apply mul_le_mul _ hC (norm_nonneg _) (by positivity)
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hA 3) le_rfl
      (by positivity) (by positivity)
  have heq : (2 / w) ^ 3 * ‖riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4
        * (6 * ℓ)
      = (48 * ℓ * ‖riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4) / w ^ 3 := by
    field_simp
    ring
  have hle1 : (1 : ℝ) ≤ (48 * ℓ
        * ‖riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4) / w ^ 3 :=
    hprod.trans (heq ▸ hupper)
  have hle2 : w ^ 3 ≤ 48 * ℓ
      * ‖riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 := by
    have h := (le_div_iff₀ (pow_pos hwpos 3)).mp hle1
    simpa using h
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 48 * ℓ)]
  calc w ^ 3 ≤ 48 * ℓ * ‖riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 := hle2
    _ = ‖riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 * (48 * ℓ) := by ring

/-- **Derivative transfer:** for `σ ∈ [1-w, 1+w]` (`w = width159 Cd2 t`),
`‖ζ(σ₁+it)‖ ≤ ‖ζ(σ+it)‖ + (σ₁-σ)·D159 Cd2 t` where `σ₁ = 1+w`, by
the segment mean-value lemma applied to `u ↦ ζ(u+it)` with Phase 158's
derivative bound (the segment lies in `Re ∈ [3/4, 5/4]` since
`w ≤ 1/4`). -/
theorem norm_riemannZeta_one_add_width_add_I_le {Cd2 t σ : ℝ} (hCd2 : 1 ≤ Cd2)
    (ht : 2 ≤ |t|)
    (hderiv : ∀ w : ℂ, (3 : ℝ) / 4 ≤ w.re → w.re ≤ (5 : ℝ) / 4 → 2 ≤ |w.im| →
      ‖deriv riemannZeta w‖
        ≤ Cd2 * (((|w.im| + 3) ^ ((5 : ℝ) / 32))
          * (4 + Real.log (|w.im| + 3))))
    (hσlo : 1 - width159 Cd2 t ≤ σ) (hσhi : σ ≤ 1 + width159 Cd2 t) :
    ‖riemannZeta (((1 + width159 Cd2 t : ℝ) : ℂ) + Complex.I * (t : ℂ))‖
      ≤ ‖riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))‖
        + (1 + width159 Cd2 t - σ) * D159 Cd2 t := by
  set w : ℝ := width159 Cd2 t with hwdef
  set σ₁ : ℝ := 1 + w with hσ₁def
  have hwle : w ≤ 1 / 4 := width159_le_quarter hCd2 ht
  have hf : ∀ u ∈ Set.Icc σ σ₁,
      HasDerivWithinAt (fun u : ℝ => riemannZeta ((u : ℂ) + Complex.I * (t : ℂ)))
        (deriv riemannZeta ((u : ℂ) + Complex.I * (t : ℂ))) (Set.Icc σ σ₁) u := by
    intro u _hu
    have hwne : ((u : ℂ) + Complex.I * (t : ℂ)) ≠ 1 := by
      intro hcon
      have him := congrArg Complex.im hcon
      simp at him
      rw [him] at ht; norm_num at ht
    have h1 : HasDerivAt (fun u : ℝ => ((u : ℂ) + Complex.I * (t : ℂ))) 1 u := by
      have h := ((hasDerivAt_id u).ofReal_comp).add_const (Complex.I * (t : ℂ))
      simpa using h
    have h2 := (differentiableAt_riemannZeta hwne).hasDerivAt
    have h3 := h2.comp u h1
    rw [mul_one] at h3
    exact h3.hasDerivWithinAt
  have hbound : ∀ u ∈ Set.Ico σ σ₁,
      ‖deriv riemannZeta ((u : ℂ) + Complex.I * (t : ℂ))‖ ≤ D159 Cd2 t := by
    intro u hu
    rw [Set.mem_Ico] at hu
    have h := hderiv ((u : ℂ) + Complex.I * (t : ℂ))
      (by simp; linarith [hu.1, hσlo, hwle])
      (by simp; linarith [hu.2.le, hσhi, hwle, hwdef.le])
      (by simp; linarith [ht])
    simpa [D159] using h
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hf hbound σ₁
    (Set.right_mem_Icc.mpr hσhi)
  have htri := norm_le_norm_sub_add
    (riemannZeta (((σ₁ : ℝ) : ℂ) + Complex.I * (t : ℂ)))
    (riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ)))
  simp only [hσ₁def] at htri ⊢
  rw [hσ₁def] at h
  linarith [htri, h]

/-- **Unified strip lower bound in fourth-power form:** for `Cd2 ≥ 1`,
`|t| ≥ 2`, `w = width159 Cd2 t`, `ℓ = log(|t|+2)` and
`σ ∈ [1-w, 2]`, `w³/(196608·ℓ) ≤ ‖ζ(σ+it)‖⁴`. For `σ ≤ 1+w` this is
the derivative transfer (b) (the error fourth power `w³/(96ℓ)` is
half the 3-4-1 lower bound `w³/(48ℓ)`); for `σ ≥ 1+w` it is (a)
directly. -/
theorem width159_pow_three_div_le_norm_pow_four_strip {Cd2 t σ : ℝ}
    (hCd2 : 1 ≤ Cd2) (ht : 2 ≤ |t|)
    (hderiv : ∀ w : ℂ, (3 : ℝ) / 4 ≤ w.re → w.re ≤ (5 : ℝ) / 4 → 2 ≤ |w.im| →
      ‖deriv riemannZeta w‖
        ≤ Cd2 * (((|w.im| + 3) ^ ((5 : ℝ) / 32))
          * (4 + Real.log (|w.im| + 3))))
    (hσlo : 1 - width159 Cd2 t ≤ σ) (hσhi : σ ≤ 2) :
    (width159 Cd2 t) ^ 3 / (196608 * Real.log (|t| + 2))
      ≤ ‖riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 := by
  have hCd2pos : 0 < Cd2 := lt_of_lt_of_le zero_lt_one hCd2
  set w : ℝ := width159 Cd2 t with hwdef
  set ℓ : ℝ := Real.log (|t| + 2) with hℓdef
  have hwpos : 0 < w := width159_pos hCd2pos
  have hwquarter : w ≤ 1 / 4 := width159_le_quarter hCd2 ht
  have hℓpos : 0 < ℓ := log_abs_add_two_pos t
  set D : ℝ := D159 Cd2 t with hDdef
  have hDnn : 0 ≤ D := D159_nonneg hCd2pos.le
  set σ₁ : ℝ := 1 + w with hσ₁def
  have hσ₁le2 : σ₁ ≤ 2 := by linarith [hwquarter]
  have hA4σ₁ : w ^ 3 / (48 * ℓ)
      ≤ ‖riemannZeta ((σ₁ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 :=
    width159_pow_three_div_le_norm_pow_four hCd2 ht le_rfl hσ₁le2
  by_cases hσhi2 : σ ≤ σ₁
  · -- Derivative transfer case `σ ∈ [1-w, 1+w]`.
    have htr := norm_riemannZeta_one_add_width_add_I_le hCd2 ht hderiv hσlo hσhi2
    rw [← hwdef] at htr
    have hdist : σ₁ - σ ≤ 2 * w := by
      rw [hσ₁def]; linarith [hσlo]
    have herr : (σ₁ - σ) * D ≤ 2 * w * D :=
      mul_le_mul_of_nonneg_right hdist hDnn
    have ha_le : ‖riemannZeta ((σ₁ : ℂ) + Complex.I * (t : ℂ))‖
        ≤ ‖riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))‖ + 2 * w * D := by
      have hσ₁eq : ((1 + w : ℝ) : ℂ) = (σ₁ : ℂ) := by rw [hσ₁def]
      rw [hσ₁eq] at htr
      have hσ₁sub : (1 + w : ℝ) - σ = σ₁ - σ := by rw [hσ₁def]
      rw [hσ₁sub] at htr
      linarith [htr, herr]
    have hwD4 : w * (D ^ 4) = 1 / (1536 * ℓ) := by
      rw [hwdef, hDdef, hℓdef, width159]
      have hDpos : (0 : ℝ) < D159 Cd2 t := D159_pos hCd2pos
      have hℓne : Real.log (|t| + 2) ≠ 0 := (log_abs_add_two_pos t).ne'
      field_simp [hDpos.ne', hℓne]
    have h2wD4 : (2 * w * D) ^ 4 = w ^ 3 / (96 * ℓ) := by
      calc (2 * w * D) ^ 4 = 16 * w ^ 3 * (w * D ^ 4) := by ring
        _ = 16 * w ^ 3 * (1 / (1536 * ℓ)) := by rw [hwD4]
        _ = w ^ 3 / (96 * ℓ) := by
            field_simp [hℓpos.ne']
            ring
    have hbase_nn : (0 : ℝ) ≤ w ^ 3 / (48 * ℓ) :=
      div_nonneg (pow_nonneg hwpos.le 3) (by positivity)
    have hle78 : 2 * w * D
        ≤ (7 / 8) * ‖riemannZeta ((σ₁ : ℂ) + Complex.I * (t : ℂ))‖ := by
      apply (pow_le_pow_iff_left₀ (by positivity : (0 : ℝ) ≤ 2 * w * D)
        (by positivity : (0 : ℝ) ≤ (7 / 8)
          * ‖riemannZeta ((σ₁ : ℂ) + Complex.I * (t : ℂ))‖)
        (by norm_num : (4 : ℕ) ≠ 0)).mp
      rw [h2wD4]
      have h78 : ((7 / 8) * ‖riemannZeta ((σ₁ : ℂ) + Complex.I * (t : ℂ))‖) ^ 4
          = (2401 / 4096)
            * ‖riemannZeta ((σ₁ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 := by ring
      rw [h78]
      calc w ^ 3 / (96 * ℓ) = (1 / 2) * (w ^ 3 / (48 * ℓ)) := by
            field_simp [hℓpos.ne']
            ring
        _ ≤ (2401 / 4096) * (w ^ 3 / (48 * ℓ)) :=
            mul_le_mul_of_nonneg_right (by norm_num) hbase_nn
        _ ≤ (2401 / 4096)
            * ‖riemannZeta ((σ₁ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 :=
            mul_le_mul_of_nonneg_left hA4σ₁ (by norm_num)
    have hya : ‖riemannZeta ((σ₁ : ℂ) + Complex.I * (t : ℂ))‖ / 8
        ≤ ‖riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))‖ := by linarith [ha_le, hle78]
    have hy4 : (‖riemannZeta ((σ₁ : ℂ) + Complex.I * (t : ℂ))‖ / 8) ^ 4
        ≤ ‖riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 :=
      pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (by norm_num)) hya 4
    calc w ^ 3 / (196608 * ℓ) = (w ^ 3 / (48 * ℓ)) / 4096 := by
          field_simp [hℓpos.ne']
          ring
      _ ≤ ‖riemannZeta ((σ₁ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 / 4096 :=
          (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 4096)).mpr hA4σ₁
      _ = (‖riemannZeta ((σ₁ : ℂ) + Complex.I * (t : ℂ))‖ / 8) ^ 4 := by ring
      _ ≤ ‖riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 := hy4
  · -- Direct 3-4-1 case `σ ≥ 1+w`.
    have hσge : σ₁ ≤ σ := le_of_not_ge hσhi2
    have h := width159_pow_three_div_le_norm_pow_four hCd2 ht hσge hσhi
    refine (div_le_div_of_nonneg_left (pow_nonneg hwpos.le 3)
      (by positivity : (0 : ℝ) < 48 * ℓ) ?_).trans h
    exact mul_le_mul_of_nonneg_right (by norm_num : (48 : ℝ) ≤ 196608) hℓpos.le

/-- **Absorbing the `+3/+2` shifts:** for `|t| ≥ 2`,
`Q160 t ≤ 16·(|t|+2)^{15/32}·(4+log(|t|+2))^{(4:ℝ)}`, since
`|t|+3 ≤ (3/2)(|t|+2)`, `4+log(|t|+3) ≤ 2(4+log(|t|+2))` and
`log(|t|+2) ≤ 4+log(|t|+2)`. -/
theorem Q160_le {t : ℝ} (ht : 2 ≤ |t|) :
    Q160 t ≤ 16 * ((|t| + 2) ^ ((15 : ℝ) / 32))
      * (4 + Real.log (|t| + 2)) ^ ((4 : ℝ)) := by
  set X : ℝ := |t| + 2 with hXdef
  set P : ℝ := |t| + 3 with hPdef
  set B : ℝ := 4 + Real.log X with hBdef
  set L3 : ℝ := 4 + Real.log P with hL3def
  have hXnn : (0 : ℝ) ≤ X := by rw [hXdef]; linarith [abs_nonneg t]
  have hX1 : (1 : ℝ) ≤ X := by rw [hXdef]; linarith [abs_nonneg t]
  have hPnn : (0 : ℝ) ≤ P := by rw [hPdef]; linarith [abs_nonneg t]
  have hlogXnn : (0 : ℝ) ≤ Real.log X := Real.log_nonneg hX1
  have hBnn : (0 : ℝ) ≤ B := by rw [hBdef]; linarith [hlogXnn]
  have hL3nn : (0 : ℝ) ≤ L3 := by
    rw [hL3def]
    have h := Real.log_nonneg (show (1 : ℝ) ≤ P by linarith [hPnn, ht, hPdef, abs_nonneg t])
    linarith
  have hPfactor : P ^ ((15 : ℝ) / 32) ≤ 2 * (X ^ ((15 : ℝ) / 32)) := by
    have hle : P ≤ (3 / 2) * X := by
      rw [hPdef, hXdef]; linarith [abs_nonneg t]
    have h32le2 : ((3 : ℝ) / 2) ^ ((15 : ℝ) / 32) ≤ 2 := by
      calc ((3 : ℝ) / 2) ^ ((15 : ℝ) / 32) ≤ ((3 : ℝ) / 2) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 3 / 2 := Real.rpow_one _
        _ ≤ 2 := by norm_num
    calc P ^ ((15 : ℝ) / 32) ≤ ((3 / 2) * X) ^ ((15 : ℝ) / 32) :=
          Real.rpow_le_rpow hPnn hle (by norm_num)
      _ = ((3 : ℝ) / 2) ^ ((15 : ℝ) / 32) * (X ^ ((15 : ℝ) / 32)) :=
          Real.mul_rpow (by norm_num) hXnn
      _ ≤ 2 * (X ^ ((15 : ℝ) / 32)) :=
          mul_le_mul_of_nonneg_right h32le2 (Real.rpow_nonneg hXnn _)
  have hL3le : L3 ≤ 2 * B := by
    have hle1 : P ≤ X ^ 2 := by
      rw [hPdef, hXdef]; nlinarith [ht, abs_nonneg t]
    have hlogle : Real.log P ≤ 2 * Real.log X := by
      calc Real.log P ≤ Real.log (X ^ 2) :=
            Real.log_le_log (by linarith [hPnn, ht, hPdef, abs_nonneg t]) hle1
        _ = 2 * Real.log X := by rw [Real.log_pow]; norm_num
    rw [hL3def, hBdef]; linarith [hlogle]
  have hL3pow : L3 ^ 3 ≤ 8 * B ^ 3 := by
    calc L3 ^ 3 ≤ (2 * B) ^ 3 := pow_le_pow_left₀ hL3nn hL3le 3
      _ = 8 * B ^ 3 := by ring
  have hlogle2 : Real.log X ≤ B := by rw [hBdef]; linarith
  have hB4 : B ^ ((4 : ℝ)) = B ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hQeq : Q160 t = P ^ ((15 : ℝ) / 32) * (L3 ^ 3) * Real.log X := by
    rw [Q160, hPdef, hXdef, hL3def]
  rw [hQeq, hB4]
  calc P ^ ((15 : ℝ) / 32) * (L3 ^ 3) * Real.log X
      ≤ (2 * (X ^ ((15 : ℝ) / 32))) * (8 * B ^ 3) * B :=
        mul_le_mul
          (mul_le_mul hPfactor hL3pow (pow_nonneg hL3nn 3)
            (mul_nonneg (by norm_num) (Real.rpow_nonneg hXnn _)))
          hlogle2 hlogXnn
          (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hXnn _))
            (mul_nonneg (by norm_num) (pow_nonneg hBnn 3)))
    _ = 16 * (X ^ ((15 : ℝ) / 32)) * B ^ 4 := by ring

/-- **`1/ζ` bound on the strip (per point):** for `Cd2 ≥ 1` with
Phase 158's derivative bound, `2 ≤ |Im s|` and
`1 - width159 Cd2 (Im s) ≤ Re s ≤ 2`, `ζ(s) ≠ 0` and
`‖invZeta s‖ ≤ (6000·Cd2³)·Q160 (Im s)`. The constant `6000` is a
rational majorant: `6000⁴ ≥ 196608·1536³` (`norm_num`), absorbing the
fourth root of `196608·1536³`. -/
theorem invZeta_norm_le_Q160 {Cd2 : ℝ} (hCd2 : 1 ≤ Cd2)
    (hderiv : ∀ w : ℂ, (3 : ℝ) / 4 ≤ w.re → w.re ≤ (5 : ℝ) / 4 → 2 ≤ |w.im| →
      ‖deriv riemannZeta w‖
        ≤ Cd2 * (((|w.im| + 3) ^ ((5 : ℝ) / 32))
          * (4 + Real.log (|w.im| + 3))))
    {s : ℂ} (hs : 2 ≤ |s.im|)
    (hlo : 1 - width159 Cd2 s.im ≤ s.re) (hhi : s.re ≤ 2) :
    riemannZeta s ≠ 0 ∧ ‖invZeta s‖ ≤ (6000 * Cd2 ^ 3) * Q160 s.im := by
  have hCd2pos : 0 < Cd2 := lt_of_lt_of_le zero_lt_one hCd2
  set σ : ℝ := s.re with hσdef
  set t : ℝ := s.im with htdef
  have hs_eq : s = (σ : ℂ) + Complex.I * (t : ℂ) := by
    rw [hσdef, htdef, mul_comm Complex.I (((s.im : ℝ)) : ℂ)]
    exact (Complex.re_add_im s).symm
  have hY4 : (width159 Cd2 t) ^ 3 / (196608 * Real.log (|t| + 2))
      ≤ ‖riemannZeta s‖ ^ 4 := by
    rw [hs_eq]
    exact width159_pow_three_div_le_norm_pow_four_strip hCd2 hs hderiv hlo hhi
  have hwpos : 0 < width159 Cd2 t := width159_pos hCd2pos
  have hℓpos : (0 : ℝ) < Real.log (|t| + 2) := log_abs_add_two_pos t
  have hdivpos : (0 : ℝ) < (width159 Cd2 t) ^ 3 / (196608 * Real.log (|t| + 2)) :=
    div_pos (pow_pos hwpos 3) (mul_pos (by norm_num) hℓpos)
  have hzne : riemannZeta s ≠ 0 := by
    intro hz
    rw [hz] at hY4
    simp at hY4
    linarith [hdivpos, hY4]
  have hsne1 : s ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    have ht0 : t = 0 := htdef.trans him
    rw [ht0] at hs; norm_num at hs
  have hinvnorm : ‖invZeta s‖ = ‖riemannZeta s‖⁻¹ := by
    rw [invZeta_of_ne hsne1, norm_inv]
  -- Powers of the `rpow` factors.
  have hPnn : (0 : ℝ) ≤ |t| + 3 := by linarith [abs_nonneg t]
  have hP4 : ((|t| + 3) ^ ((15 : ℝ) / 32)) ^ 4 = (|t| + 3) ^ ((15 : ℝ) / 8) := by
    rw [← Real.rpow_natCast ((|t| + 3) ^ ((15 : ℝ) / 32)) 4,
      ← Real.rpow_mul hPnn]
    congr 1
    push_cast
    norm_num
  have hP12 : ((|t| + 3) ^ ((5 : ℝ) / 32)) ^ 12 = (|t| + 3) ^ ((15 : ℝ) / 8) := by
    rw [← Real.rpow_natCast ((|t| + 3) ^ ((5 : ℝ) / 32)) 12,
      ← Real.rpow_mul hPnn]
    congr 1
    push_cast
    norm_num
  have hQ4 : (Q160 t) ^ 4
      = ((|t| + 3) ^ ((15 : ℝ) / 8)) * ((4 + Real.log (|t| + 3)) ^ 12)
        * (Real.log (|t| + 2)) ^ 4 := by
    calc (Q160 t) ^ 4
        = ((|t| + 3) ^ ((15 : ℝ) / 32)) ^ 4
          * ((4 + Real.log (|t| + 3)) ^ 3) ^ 4 * (Real.log (|t| + 2)) ^ 4 := by
          rw [Q160, mul_pow, mul_pow]
      _ = ((|t| + 3) ^ ((15 : ℝ) / 8)) * ((4 + Real.log (|t| + 3)) ^ 12)
          * (Real.log (|t| + 2)) ^ 4 := by
          rw [hP4, ← pow_mul]
  have hD12 : (D159 Cd2 t) ^ 12
      = Cd2 ^ 12 * ((|t| + 3) ^ ((15 : ℝ) / 8))
        * ((4 + Real.log (|t| + 3)) ^ 12) := by
    calc (D159 Cd2 t) ^ 12
        = Cd2 ^ 12 * (((|t| + 3) ^ ((5 : ℝ) / 32)) ^ 12)
          * ((4 + Real.log (|t| + 3)) ^ 12) := by
          rw [D159]; ring
      _ = Cd2 ^ 12 * ((|t| + 3) ^ ((15 : ℝ) / 8))
          * ((4 + Real.log (|t| + 3)) ^ 12) := by rw [hP12]
  have hw_inv : (width159 Cd2 t)⁻¹
      = 1536 * Real.log (|t| + 2) * (D159 Cd2 t) ^ 4 := by
    rw [width159, one_div, inv_inv]
  have hL3nn : (0 : ℝ) ≤ 4 + Real.log (|t| + 3) := by
    have h := Real.log_nonneg (show (1 : ℝ) ≤ |t| + 3 by linarith [abs_nonneg t])
    linarith
  have hcommon_nn : (0 : ℝ) ≤ Cd2 ^ 12 * ((|t| + 3) ^ ((15 : ℝ) / 8))
      * ((4 + Real.log (|t| + 3)) ^ 12) * (Real.log (|t| + 2)) ^ 4 :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hCd2pos.le 12)
      (Real.rpow_nonneg hPnn _)) (pow_nonneg hL3nn 12)) (pow_nonneg hℓpos.le 4)
  have hLHSle : (‖riemannZeta s‖⁻¹) ^ 4
      ≤ (196608 * 1536 ^ 3) * (Cd2 ^ 12 * ((|t| + 3) ^ ((15 : ℝ) / 8))
        * ((4 + Real.log (|t| + 3)) ^ 12) * (Real.log (|t| + 2)) ^ 4) := by
    calc (‖riemannZeta s‖⁻¹) ^ 4 = (‖riemannZeta s‖ ^ 4)⁻¹ := by rw [inv_pow]
      _ ≤ ((width159 Cd2 t) ^ 3 / (196608 * Real.log (|t| + 2)))⁻¹ :=
          inv_anti₀ hdivpos hY4
      _ = 196608 * Real.log (|t| + 2) / (width159 Cd2 t) ^ 3 := by rw [inv_div]
      _ = 196608 * Real.log (|t| + 2) * ((width159 Cd2 t)⁻¹) ^ 3 := by
          rw [inv_pow, div_eq_mul_inv]
      _ = 196608 * Real.log (|t| + 2)
          * (1536 * Real.log (|t| + 2) * (D159 Cd2 t) ^ 4) ^ 3 := by rw [hw_inv]
      _ = 196608 * 1536 ^ 3 * (Real.log (|t| + 2)) ^ 4 * (D159 Cd2 t) ^ 12 := by
          ring
      _ = (196608 * 1536 ^ 3) * (Cd2 ^ 12 * ((|t| + 3) ^ ((15 : ℝ) / 8))
          * ((4 + Real.log (|t| + 3)) ^ 12) * (Real.log (|t| + 2)) ^ 4) := by
          rw [hD12]; ring
  have hRHSge : (196608 * 1536 ^ 3) * (Cd2 ^ 12 * ((|t| + 3) ^ ((15 : ℝ) / 8))
        * ((4 + Real.log (|t| + 3)) ^ 12) * (Real.log (|t| + 2)) ^ 4)
      ≤ ((6000 * Cd2 ^ 3) * Q160 t) ^ 4 := by
    calc (196608 * 1536 ^ 3) * (Cd2 ^ 12 * ((|t| + 3) ^ ((15 : ℝ) / 8))
          * ((4 + Real.log (|t| + 3)) ^ 12) * (Real.log (|t| + 2)) ^ 4)
        ≤ 6000 ^ 4 * (Cd2 ^ 12 * ((|t| + 3) ^ ((15 : ℝ) / 8))
          * ((4 + Real.log (|t| + 3)) ^ 12) * (Real.log (|t| + 2)) ^ 4) :=
          mul_le_mul_of_nonneg_right (by norm_num) hcommon_nn
      _ = ((6000 * Cd2 ^ 3) * Q160 t) ^ 4 := by
          rw [mul_pow, mul_pow, ← pow_mul, hQ4]; ring
  have hQnn : (0 : ℝ) ≤ Q160 t := by
    rw [Q160]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hPnn _)
      (pow_nonneg hL3nn 3)) hℓpos.le
  have hinvle : ‖riemannZeta s‖⁻¹ ≤ (6000 * Cd2 ^ 3) * Q160 t :=
    (pow_le_pow_iff_left₀ (inv_nonneg.mpr (norm_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hCd2pos.le 3)) hQnn)
      (by norm_num : (4 : ℕ) ≠ 0)).mp (hLHSle.trans hRHSge)
  exact ⟨hzne, hinvnorm ▸ hinvle⟩

/-- **Named hypothesis (polynomial variant of
`ZetaInvBoundHyp159`, discharged below for `|Im s| ≥ 2`):** there
are `K > 0`, `A' ≥ 0` such that for every `s` with `2 ≤ |Im s|`,
`1 - width159 Cd2 (Im s) ≤ Re s ≤ 2`, `ζ(s) ≠ 0` and
`‖invZeta s‖ ≤ K·(|Im s|+2)^{15/32}·(4+log(|Im s|+2))^{A'}`.
Unlike Phase 159's hypothesis, the compact piece `|Im s| < 2` is
excluded (no input in this file controls it) and the bound is
polynomial in `|Im s|`, not polylogarithmic. -/
def ZetaInvBoundHyp160 (Cd2 K A' : ℝ) : Prop :=
  ∀ s : ℂ, 2 ≤ |s.im| → 1 - width159 Cd2 s.im ≤ s.re → s.re ≤ 2 →
    riemannZeta s ≠ 0 ∧ ‖invZeta s‖
      ≤ K * ((|s.im| + 2) ^ ((15 : ℝ) / 32))
        * (4 + Real.log (|s.im| + 2)) ^ A'

/-- **Headline strip lower bound (fourth-power form, direct):**
for Phase 158's derivative witness `Cd2 ≥ 1`, every `s` with
`2 ≤ |Im s|`, `1 - width159 Cd2 (Im s) ≤ Re s ≤ 2` satisfies
`ζ(s) ≠ 0` and
`(width159 Cd2 (Im s))³/(196608·log(|Im s|+2)) ≤ ‖ζ(s)‖⁴`. -/
theorem exists_riemannZeta_pow_four_ge_strip160 :
    ∃ Cd2 : ℝ, 1 ≤ Cd2 ∧ ∀ s : ℂ, 2 ≤ |s.im| →
      1 - width159 Cd2 s.im ≤ s.re → s.re ≤ 2 →
      riemannZeta s ≠ 0 ∧ (width159 Cd2 s.im) ^ 3
        / (196608 * Real.log (|s.im| + 2)) ≤ ‖riemannZeta s‖ ^ 4 := by
  obtain ⟨Cd2, hCd1, hderiv⟩ := exists_norm_deriv_riemannZeta_le_interp01_v2
  have hCd2pos : 0 < Cd2 := lt_of_lt_of_le zero_lt_one hCd1
  refine ⟨Cd2, hCd1, fun s hs hlo hhi => ?_⟩
  set σ : ℝ := s.re with hσdef
  set t : ℝ := s.im with htdef
  have hs_eq : s = (σ : ℂ) + Complex.I * (t : ℂ) := by
    rw [hσdef, htdef, mul_comm Complex.I (((s.im : ℝ)) : ℂ)]
    exact (Complex.re_add_im s).symm
  have hY4 : (width159 Cd2 t) ^ 3 / (196608 * Real.log (|t| + 2))
      ≤ ‖riemannZeta s‖ ^ 4 := by
    rw [hs_eq]
    exact width159_pow_three_div_le_norm_pow_four_strip hCd1 hs hderiv hlo hhi
  have hdivpos : (0 : ℝ)
      < (width159 Cd2 t) ^ 3 / (196608 * Real.log (|t| + 2)) :=
    div_pos (pow_pos (width159_pos hCd2pos) 3)
      (mul_pos (by norm_num) (log_abs_add_two_pos t))
  have hzne : riemannZeta s ≠ 0 := by
    intro hz
    rw [hz] at hY4
    simp at hY4
    linarith [hdivpos, hY4]
  exact ⟨hzne, hY4⟩

/-- **`ZetaInvBoundHyp160` discharged:** for Phase 158's derivative
witness `Cd2 ≥ 1`, with `K = 96000·Cd2³` and `A' = 4`,
`ZetaInvBoundHyp160 Cd2 K A'` holds unconditionally:
`‖invZeta s‖ ≤ K·(|Im s|+2)^{15/32}·(4+log(|Im s|+2))⁴` on
`2 ≤ |Im s|`, `1 - width159 Cd2 (Im s) ≤ Re s ≤ 2`. -/
theorem zetaInvBoundHyp160_proved :
    ∃ Cd2 K A' : ℝ, 1 ≤ Cd2 ∧ 0 < K ∧ ZetaInvBoundHyp160 Cd2 K A' := by
  obtain ⟨Cd2, hCd1, hderiv⟩ := exists_norm_deriv_riemannZeta_le_interp01_v2
  have hCd2pos : 0 < Cd2 := lt_of_lt_of_le zero_lt_one hCd1
  refine ⟨Cd2, 96000 * Cd2 ^ 3, 4, hCd1,
    mul_pos (by norm_num) (pow_pos hCd2pos 3), fun s hs hlo hhi => ?_⟩
  obtain ⟨hzne, hinv⟩ := invZeta_norm_le_Q160 hCd1 hderiv hs hlo hhi
  refine ⟨hzne, hinv.trans ?_⟩
  have hQle := Q160_le hs
  have hcoeffnn : (0 : ℝ) ≤ 6000 * Cd2 ^ 3 :=
    mul_nonneg (by norm_num) (pow_nonneg hCd2pos.le 3)
  calc (6000 * Cd2 ^ 3) * Q160 s.im
      ≤ (6000 * Cd2 ^ 3)
        * (16 * ((|s.im| + 2) ^ ((15 : ℝ) / 32))
          * (4 + Real.log (|s.im| + 2)) ^ ((4 : ℝ))) :=
        mul_le_mul_of_nonneg_left hQle hcoeffnn
    _ = 96000 * Cd2 ^ 3 * ((|s.im| + 2) ^ ((15 : ℝ) / 32))
        * (4 + Real.log (|s.im| + 2)) ^ ((4 : ℝ)) := by ring

end ProofGen.Erdos479
