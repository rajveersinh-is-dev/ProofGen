module

public import ProofGen.Erdos479.Phase226FourPart
public import ProofGen.Erdos479.Phase229DSq
public import ProofGen.Erdos479.Phase237FourRepL3

/-!
# Erdős 479: Phase 237 -- `D²` at the four-part scale

## Target

`research/wave4/DISC_G_kummer.md`, ranked target 9 ("`D²` at the
four-part scale"): the `D²` half of the `ℓ = 3` four-part defect.

## The exact `ℓ = 3` decomposition

Phase 226 proved the exact identity (`chiRepFour225_three_eq_adev_diff226`)

`chiRepFour225 X 3 k = (3/2)(N₁ − N/3)² + (1/2)D²`,  `D = N_ω − N_{ω²}`,

and Phase 229 identified `D = (2/√3)·Im S₁`
(`cubeDiff225_eq_two_div_sqrt3_mul_im229`).  Hence, with
`S₁ = kummerCharSum169 X 3 4 (E4' 3 k) 1`,

`chiRepFour225 X 3 k = (3/2)(N₁ − N/3)² + (2/3)(Im S₁)²`
(`chiRepFour225_three_eq_adev_add_im237`), and `D² = (4/3)(Im S₁)²`
(`cubeDiff225_sq_eq_four_thirds_im_sq237`).

## What is proved here

1. **The named `D²` input** `DsqFourScale237 k`: the imaginary part of the
   cubic character sum is `O(X√X/(log X)⁶)` in square, i.e.
   `(Im S₁)² ≤ C·X√X/(log X)⁶` eventually.  It is exactly Phase 226's
   `CubicDiffFourScale226` (`dsqFourScale237_iff_cubicDiffFourScale226`),
   and it is the `D²` half of `FourRepChiSq225Three`
   (`fourRepChiSq225Three_iff_adevFourScale_and_Dsq237`).
2. **The exact reduction** `fourRepChiSq225_of_three_and_Dsq237`: the
   `ℓ = 3` real-part input `CubicAdevFourScale226` together with
   `DsqFourScale237` gives `FourRepChiSq225Three`, and conversely
   `FourRepChiSq225Three` gives both or either
   (`dsqFourScale237_of_fourRepChiSq225Three`).  The `D²` component is the
   single analytic content *once the real part is granted*; the real part
   is a separate open input -- the proved qualitative bound is only
   `(N₁ − N/3)² = o(X²/(log X)²)` (Phase 228/229), weaker than the
   four-part scale by `√X(log X)⁴` (`xSq_logSq_gap229`).  So the sketch
   "`D²` bound alone → `FourRepChiSq225Three`" would be false: the
   `(3/2)(N₁ − N/3)²` summand is not controlled by `D`.
3. **The effective-error reduction** `dsqFourScale237_of_imError237`: if
   `|Im S₁| ≤ ε·e X` eventually for every `ε > 0`
   (`CubicTwoImError237`) and `(e X)²` is itself at the four-part scale,
   then `DsqFourScale237 k`.  This is the exact analytic shape of the
   memo's plan: a rate for the cubic Hecke character of `ℚ(ω)`.

## Correction to the memo

The memo's §9 proposes `e X = X·exp(−c√log X)` and asserts "whose square
is `≤ X√X/(logX)^6` eventually".  That assertion is **false**: the square
is `X²·exp(−2c√log X)` and the ratio to `X√X/(log X)⁶` is
`X^{1/2}·(log X)⁶·exp(−2c√log X)`, which tends to `∞`, not to `0`
(`exp(−2c√log X)` decays only in `√log` while `√X` grows in
`(log X)/2`).  The gap is exactly the Phase 229 factor
`√X·(log X)⁴` (`xSq_logSq_gap229`) times `(log X)²exp(−2c√log X)`.
What the `X`-amplitude error does give is `D² = O(X²/(log X)^A)` for
every `A` (`dsq_le_Xsq_div_logsq_of_naiveImError237`), which is the
`o(X²/(log X)²)` scale of Phase 229, not the four-part scale.

The corrected sufficient amplitude is `X^{3/4}/(log X)³` in absolute
value: we prove `(√(X√X)·exp(−c√log X))²` is at the four-part scale
(`imError_sqrt_sqrt_exp237`, using `pow_div_factorial_le_exp` for the
exponential domination), hence the corrected memo implication
`dsqFourScale237_of_expImError237`.

## What remains

Both `CubicAdevFourScale226` and `DsqFourScale237` are open; together
they are exactly `FourRepChiSq225Three`, one half of `FourRepChiSq225`
(`fourRepChiSq225_iff_adev_Dsq_rest237`).  Erdős 479 remains **OPEN**;
nothing here proves an infinitude.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter

/-! ## 1. The exact `ℓ = 3` readout in `Im S₁` form -/

/-- **`D²` is `(4/3)(Im S₁)²` (Phase 237):** from `D = (2/√3)·Im S₁`
(Phase 229, `cubeDiff225_eq_two_div_sqrt3_mul_im229`) and `(√3)² = 3`. -/
theorem cubeDiff225_sq_eq_four_thirds_im_sq237 (X : ℕ) (k : ℤ) :
    (cubeDiff225 X k) ^ 2 =
      (4 / 3) * ((kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im) ^ 2 := by
  rw [cubeDiff225_eq_two_div_sqrt3_mul_im229]
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [mul_pow, div_pow, h3]
  norm_num

/-- **The `ℓ = 3` four-part defect in `Im S₁` form (Phase 237):**
`chiRepFour225 X 3 k = (3/2)(N₁ − N/3)² + (2/3)(Im S₁)²` -- the exact
"rate part + `D²`/2" identity with the rate part the `N₁`-deviation and
`D² = (4/3)(Im S₁)²`. -/
theorem chiRepFour225_three_eq_adev_add_im237 (X : ℕ) (k : ℤ) :
    chiRepFour225 X 3 k =
      (3 / 2) * ((cubeCount225 X k 1 : ℝ) -
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3) ^ 2 +
        (2 / 3) * ((kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im) ^ 2 := by
  rw [chiRepFour225_three_eq_adev_diff226, cubeDiff225_sq_eq_four_thirds_im_sq237]
  ring

/-! ## 2. The named `D²` input at the four-part scale, and the exact
reduction of `FourRepChiSq225Three` -/

/-- **The `D²` input at the four-part scale (Phase 237; OPEN, named):**
`(Im S₁)² ≤ C·X√X/(log X)⁶` eventually, `S₁` the `j = 1` cubic character
sum at `ℓ = 3`, `a = 4`.  Equivalent to Phase 226's
`CubicDiffFourScale226` (`dsqFourScale237_iff_cubicDiffFourScale226`);
consumed by `fourRepChiSq225_of_three_and_Dsq237` and
`fourRepChiSq225Three_iff_adevFourScale_and_Dsq237`. -/
def DsqFourScale237 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    ((kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im) ^ 2 ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6

/-- **`DsqFourScale237` is `CubicDiffFourScale226` (Phase 237):** the two
statements differ only by the exact factor `D² = (4/3)(Im S₁)²`
(constants `4/3` and `3/4`). -/
theorem dsqFourScale237_iff_cubicDiffFourScale226 {k : ℤ} :
    DsqFourScale237 k ↔ CubicDiffFourScale226 k := by
  constructor
  · rintro ⟨C, hC, X₀, hb⟩
    refine ⟨(4 / 3) * C, by linarith, X₀, fun X hX => ?_⟩
    have h := hb X hX
    rw [cubeDiff225_sq_eq_four_thirds_im_sq237]
    have heq : (4 / 3) * C * (X : ℝ) * Real.sqrt (X : ℝ) /
          (Real.log (X : ℝ)) ^ 6 =
        (4 / 3) * (C * (X : ℝ) * Real.sqrt (X : ℝ) /
          (Real.log (X : ℝ)) ^ 6) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  · rintro ⟨C, hC, X₀, hb⟩
    refine ⟨(3 / 4) * C, by linarith, X₀, fun X hX => ?_⟩
    have h := hb X hX
    rw [cubeDiff225_sq_eq_four_thirds_im_sq237] at h
    have heq : (3 / 4) * C * (X : ℝ) * Real.sqrt (X : ℝ) /
          (Real.log (X : ℝ)) ^ 6 =
        (3 / 4) * (C * (X : ℝ) * Real.sqrt (X : ℝ) /
          (Real.log (X : ℝ)) ^ 6) := by ring
    rw [heq]
    linarith [h]

/-- **Exact reduction of the `ℓ = 3` four-part proposition (Phase 237):**
`FourRepChiSq225Three k` is exactly the pair (real-part input at the
four-part scale) ∧ (the named `D²` input). -/
theorem fourRepChiSq225Three_iff_adevFourScale_and_Dsq237 {k : ℤ} :
    FourRepChiSq225Three k ↔ CubicAdevFourScale226 k ∧ DsqFourScale237 k := by
  rw [fourRepChiSq225Three_iff_cubicAdevDiff226_237,
    dsqFourScale237_iff_cubicDiffFourScale226]

/-- **The `D²` bound yields the `ℓ = 3` four-part proposition given the
real part (Phase 237):** `CubicAdevFourScale226 k → DsqFourScale237 k →
FourRepChiSq225Three k`.  Note the real-part hypothesis is essential --
`D²` alone does not control `(3/2)(N₁ − N/3)²`. -/
theorem fourRepChiSq225_of_three_and_Dsq237 {k : ℤ}
    (hThree : CubicAdevFourScale226 k) (hDsq : DsqFourScale237 k) :
    FourRepChiSq225Three k :=
  fourRepChiSq225Three_iff_adevFourScale_and_Dsq237.mpr ⟨hThree, hDsq⟩

/-- **`FourRepChiSq225Three` gives the named `D²` input (Phase 237):** the
projection consumed by `fourRepChiSq225Three_iff_adevFourScale_and_Dsq237`. -/
theorem dsqFourScale237_of_fourRepChiSq225Three {k : ℤ}
    (h : FourRepChiSq225Three k) : DsqFourScale237 k :=
  (fourRepChiSq225Three_iff_adevFourScale_and_Dsq237.mp h).2

/-- **Master form (Phase 237):** `FourRepChiSq225` is exactly the triple
(real part at the four-part scale) ∧ (`D²` at the four-part scale) ∧
(general-`ℓ` aggregate). -/
theorem fourRepChiSq225_iff_adev_Dsq_rest237 {k : ℤ} :
    FourRepChiSq225 k ↔
      CubicAdevFourScale226 k ∧ DsqFourScale237 k ∧ FourRepChiSq225Rest k := by
  rw [fourRepChiSq225_iff_three_and_rest237,
    fourRepChiSq225Three_iff_adevFourScale_and_Dsq237]
  tauto

/-- **The weak-scale `D²` input implies the four-part one (Phase 237):**
Phase 229's `CubicDiffWeak229` bounds `D²` by `X·log X`; since
`X·log X ≤ X√X/(log X)⁶` eventually (`scale228_le_master_eventually228`),
it bounds `(Im S₁)²` at the four-part scale.  So `DsqFourScale237` is
strictly weaker than the named weak-scale input. -/
theorem dsqFourScale237_of_cubicDiffWeak229 {k : ℤ}
    (h : CubicDiffWeak229 k) : DsqFourScale237 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  obtain ⟨X₁, hX₁⟩ := scale228_le_master_eventually228
  refine ⟨(3 / 4) * C, by linarith, max X₀ X₁, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left _ _).trans hX
  have hX₁' : X₁ ≤ X := (le_max_right _ _).trans hX
  have hD := hb X hX₀
  have hS := hX₁ X hX₁'
  rw [cubeDiff225_sq_eq_four_thirds_im_sq237] at hD
  have h2 : (4 / 3) * ((kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im) ^ 2 ≤
      C * ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) :=
    le_trans hD (mul_le_mul_of_nonneg_left hS hC.le)
  have heq : (3 / 4) * C * (X : ℝ) * Real.sqrt (X : ℝ) /
        (Real.log (X : ℝ)) ^ 6 =
      (3 / 4) * (C * ((X : ℝ) * Real.sqrt (X : ℝ) /
        (Real.log (X : ℝ)) ^ 6)) := by ring
  rw [heq]
  linarith

/-! ## 3. An effective imaginary-part error sufficient for `D²` -/

/-- **Imaginary-part error hypothesis for the cubic Hecke sum (Phase 237;
named):** for every `ε > 0`, eventually
`|Im S₁| ≤ ε·e X`.  This is the memo's §9 `CubicTwoImError238` shape: a
relative equidistribution/rate statement for the cubic character of
`ℚ(ω)` at the prime `ℓ = 3`. -/
def CubicTwoImError237 (k : ℤ) (e : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in Filter.atTop,
    |(kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im| ≤ ε * e X

/-- **Error amplitude at the four-part scale gives `DsqFourScale237`
(Phase 237):** if `(e X)²` is `O(X√X/(log X)⁶)` and `|Im S₁| ≤ ε·e X`
eventually for every `ε`, then `(Im S₁)²` is at the four-part scale (take
`ε = 1`). -/
theorem dsqFourScale237_of_imError237 {k : ℤ} {e : ℝ → ℝ}
    (he : ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (e X) ^ 2 ≤ C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6)
    (h : CubicTwoImError237 k e) : DsqFourScale237 k := by
  obtain ⟨C, hC, X₁, hX₁⟩ := he
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp (h 1 one_pos)
  refine ⟨C, hC, max X₁ X₂, fun X hX => ?_⟩
  have hX1 : X₁ ≤ X := (le_max_left _ _).trans hX
  have hX2 : X₂ ≤ X := (le_max_right _ _).trans hX
  have hb := hX₁ X hX1
  have hi : |(kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im| ≤ e X := by
    simpa using hX₂ X hX2
  have hsq : ((kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im) ^ 2 ≤ (e X) ^ 2 := by
    have h1 : (kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im ≤ e X := (abs_le.mp hi).2
    have h2 : -(e X) ≤ (kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im := (abs_le.mp hi).1
    have habs : |(kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im| ≤ e X :=
      abs_le.mpr ⟨h2, h1⟩
    rw [← sq_abs ((kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  exact hsq.trans hb

/-- **Exponential domination of powers (Phase 237):** for `a > 0` and every
`n`, `y ^ n ≤ C * exp (a * y)` for all `y ≥ 1`, from
`Real.pow_div_factorial_le_exp` at order `n + 1`. -/
theorem pow_le_const_mul_exp237 {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 1 ≤ y → y ^ n ≤ C * Real.exp (a * y) := by
  refine ⟨((Nat.factorial (n + 1) : ℕ) : ℝ) / a ^ (n + 1), by positivity, fun y hy => ?_⟩
  have hy0 : (0 : ℝ) ≤ y := by linarith
  have hx : 0 ≤ a * y := mul_nonneg ha.le hy0
  have h := Real.pow_div_factorial_le_exp (a * y) hx (n + 1)
  have hfacpos : (0 : ℝ) < ((Nat.factorial (n + 1) : ℕ) : ℝ) := by positivity
  have hapos : (0 : ℝ) < a ^ (n + 1) := pow_pos ha _
  have h1 : (a * y) ^ (n + 1) ≤
      ((Nat.factorial (n + 1) : ℕ) : ℝ) * Real.exp (a * y) := by
    have hfac : ((Nat.factorial (n + 1) : ℕ) : ℝ) ≠ 0 := hfacpos.ne'
    calc (a * y) ^ (n + 1) =
          ((a * y) ^ (n + 1) / ((Nat.factorial (n + 1) : ℕ) : ℝ)) *
            ((Nat.factorial (n + 1) : ℕ) : ℝ) := (div_mul_cancel₀ _ hfac).symm
      _ ≤ Real.exp (a * y) * ((Nat.factorial (n + 1) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right h hfacpos.le
      _ = ((Nat.factorial (n + 1) : ℕ) : ℝ) * Real.exp (a * y) := by ring
  have h2 : (a * y) ^ (n + 1) / a ^ (n + 1) ≤
      (((Nat.factorial (n + 1) : ℕ) : ℝ) / a ^ (n + 1)) * Real.exp (a * y) := by
    rw [div_le_iff₀ hapos]
    calc (a * y) ^ (n + 1)
        ≤ ((Nat.factorial (n + 1) : ℕ) : ℝ) * Real.exp (a * y) := h1
      _ = (((Nat.factorial (n + 1) : ℕ) : ℝ) / a ^ (n + 1) *
            Real.exp (a * y)) * a ^ (n + 1) := by
          rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hapos.ne']
  have hkey : y ^ n ≤ (a * y) ^ (n + 1) / a ^ (n + 1) := by
    have hyn : (a * y) ^ (n + 1) / a ^ (n + 1) = y ^ (n + 1) := by
      rw [mul_pow]
      exact mul_div_cancel_left₀ _ (pow_ne_zero _ ha.ne')
    rw [hyn]
    exact pow_le_pow_right₀ hy (Nat.le_succ n)
  exact hkey.trans h2

/-- **The corrected memo amplitude (Phase 237):** for `c > 0`,
`(√(X√X)·exp(−c√log X))² ≤ C·X√X/(log X)⁶` eventually -- i.e.
`|Im S₁| ≤ ε·X^{3/4}·exp(−c√log X)` is a sufficient effective error, since
`(log X)⁶ ≤ C·exp(2c√log X)` (`pow_le_const_mul_exp237` at `y = √log X`,
`n = 12`). -/
theorem imError_sqrt_sqrt_exp237 {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (Real.sqrt ((X : ℝ) * Real.sqrt (X : ℝ)) *
        Real.exp (-c * Real.sqrt (Real.log (X : ℝ)))) ^ 2 ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
  obtain ⟨C, hC, hCb⟩ := pow_le_const_mul_exp237 (a := 2 * c) (by linarith) 12
  refine ⟨C, hC, 16, fun X hX => ?_⟩
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX
  have hy1 : (1 : ℝ) ≤ Real.sqrt (Real.log (X : ℝ)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hlog1
  have hb := hCb _ hy1
  have hy12 : (Real.sqrt (Real.log (X : ℝ))) ^ 12 = (Real.log (X : ℝ)) ^ 6 := by
    rw [show (12 : ℕ) = 2 * 6 by norm_num, pow_mul, Real.sq_sqrt (by linarith)]
  have hexp_sq : (Real.exp (-c * Real.sqrt (Real.log (X : ℝ)))) ^ 2 =
      (Real.exp (2 * c * Real.sqrt (Real.log (X : ℝ))))⁻¹ := by
    have h1 : Real.exp (-c * Real.sqrt (Real.log (X : ℝ))) =
        (Real.exp (c * Real.sqrt (Real.log (X : ℝ))))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    rw [h1, inv_pow, ← Real.exp_nat_mul]
    congr 1
    ring_nf
  have hL6pos : (0 : ℝ) < (Real.log (X : ℝ)) ^ 6 := by
    have hLpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
    positivity
  have hmain : (Real.log (X : ℝ)) ^ 6 ≤
      C * Real.exp (2 * c * Real.sqrt (Real.log (X : ℝ))) := by
    rw [← hy12]
    exact hb
  have hle : (Real.exp (2 * c * Real.sqrt (Real.log (X : ℝ))))⁻¹ ≤
      C / (Real.log (X : ℝ)) ^ 6 := by
    rw [show (Real.exp (2 * c * Real.sqrt (Real.log (X : ℝ))))⁻¹ =
          1 / Real.exp (2 * c * Real.sqrt (Real.log (X : ℝ))) by rw [one_div],
      div_le_div_iff₀ (Real.exp_pos _) hL6pos]
    simpa using hmain
  rw [mul_pow, Real.sq_sqrt (by positivity), hexp_sq]
  calc (X : ℝ) * Real.sqrt (X : ℝ) *
        (Real.exp (2 * c * Real.sqrt (Real.log (X : ℝ))))⁻¹
      ≤ (X : ℝ) * Real.sqrt (X : ℝ) * (C / (Real.log (X : ℝ)) ^ 6) :=
        mul_le_mul_of_nonneg_left hle
          (mul_nonneg (Nat.cast_nonneg X) (Real.sqrt_nonneg _))
    _ = C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by ring

/-- **The sharp amplitude threshold (Phase 237):** if
`|Im S₁| ≤ ε·X^{3/4}/(log X)³` eventually for every `ε > 0`
(`X^{3/4} = √(X√X)`), then `DsqFourScale237 k`.  This is the exact amplitude
at which the effective error reaches the four-part scale: the square is
`(X√X)/(log X)⁶` up to the constant, so no smaller threshold can be
guaranteed (cf. `dsq_le_Xsq_div_logsq_of_naiveImError237` for the
`X`-amplitude memo error). -/
theorem dsqFourScale237_of_imError_poly237 {k : ℤ}
    (h : CubicTwoImError237 k
      (fun x => Real.sqrt (x * Real.sqrt x) / (Real.log x) ^ 3)) :
    DsqFourScale237 k := by
  refine dsqFourScale237_of_imError237 ⟨1, one_pos, 16, fun X hX => ?_⟩ h
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hsq : Real.sqrt ((X : ℝ) * Real.sqrt (X : ℝ)) ^ 2 =
      (X : ℝ) * Real.sqrt (X : ℝ) := Real.sq_sqrt (by positivity)
  have hL6 : ((Real.log (X : ℝ)) ^ 3) ^ 2 = (Real.log (X : ℝ)) ^ 6 := by
    rw [← pow_mul]
  rw [div_pow, hsq, hL6, one_mul]

/-- **Corrected memo implication (Phase 237):** with the `X^{3/4}·exp(−c√log X)`
error, `DsqFourScale237` follows (`dsqFourScale237_of_imError237` at
`imError_sqrt_sqrt_exp237`). -/
theorem dsqFourScale237_of_expImError237 {k : ℤ} {c : ℝ} (hc : 0 < c)
    (h : CubicTwoImError237 k (fun x => Real.sqrt (x * Real.sqrt x) *
      Real.exp (-c * Real.sqrt (Real.log x)))) :
    DsqFourScale237 k :=
  dsqFourScale237_of_imError237 (imError_sqrt_sqrt_exp237 hc) h

/-! ## 4. What the memo's `X`-amplitude error does reach -/

/-- **The naive `X·exp(−c√log X)` error gives `D² = O(X²/(log X)^A)` for
every `A` (Phase 237):** `L^A ≤ C·exp(2c√L)` (`pow_le_const_mul_exp237` at
`y = √L`, `n = 2A`), so `exp(−2c√L) ≤ C/(log X)^A`.  This is the
`o(X²/(log X)²)` scale of Phase 229, short of the four-part scale
`X√X/(log X)⁶` by `√X(log X)⁴` (`xSq_logSq_gap229`) times
`(log X)^{A−6}exp(−2c√log X)`. -/
theorem dsq_le_Xsq_div_logsq_of_naiveImError237 {k : ℤ} {c : ℝ} (hc : 0 < c)
    (A : ℕ)
    (h : CubicTwoImError237 k (fun x => x * Real.exp (-c * Real.sqrt (Real.log x)))) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (cubeDiff225 X k) ^ 2 ≤ C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨C, hC, hCb⟩ := pow_le_const_mul_exp237 (a := 2 * c) (by linarith) (2 * A)
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (h 1 one_pos)
  refine ⟨(4 / 3) * C, by linarith, max X₁ 16, fun X hX => ?_⟩
  have hX1 : X₁ ≤ X := (le_max_left _ _).trans hX
  have hX16 : 16 ≤ X := (le_max_right _ _).trans hX
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hy1 : (1 : ℝ) ≤ Real.sqrt (Real.log (X : ℝ)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hlog1
  have hb := hCb _ hy1
  have hy2A : (Real.sqrt (Real.log (X : ℝ))) ^ (2 * A) =
      (Real.log (X : ℝ)) ^ A := by
    rw [pow_mul, Real.sq_sqrt (by linarith)]
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hLApos : (0 : ℝ) < (Real.log (X : ℝ)) ^ A := pow_pos hLpos A
  have hmain : (Real.log (X : ℝ)) ^ A ≤
      C * Real.exp (2 * c * Real.sqrt (Real.log (X : ℝ))) := by
    rw [← hy2A]
    exact hb
  have hi : |(kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im| ≤
      (X : ℝ) * Real.exp (-c * Real.sqrt (Real.log (X : ℝ))) := by
    simpa using hX₁ X hX1
  have him2 : ((kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im) ^ 2 ≤
      ((X : ℝ) * Real.exp (-c * Real.sqrt (Real.log (X : ℝ)))) ^ 2 := by
    have h1 : (kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im ≤
        (X : ℝ) * Real.exp (-c * Real.sqrt (Real.log (X : ℝ))) := (abs_le.mp hi).2
    have h2 : -((X : ℝ) * Real.exp (-c * Real.sqrt (Real.log (X : ℝ)))) ≤
        (kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im := (abs_le.mp hi).1
    have habs : |(kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im| ≤
        (X : ℝ) * Real.exp (-c * Real.sqrt (Real.log (X : ℝ))) := abs_le.mpr ⟨h2, h1⟩
    rw [← sq_abs ((kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [cubeDiff225_sq_eq_four_thirds_im_sq237]
  have hexp_sq : ((X : ℝ) * Real.exp (-c * Real.sqrt (Real.log (X : ℝ)))) ^ 2 =
      (X : ℝ) ^ 2 *
        (Real.exp (2 * c * Real.sqrt (Real.log (X : ℝ))))⁻¹ := by
    rw [mul_pow]
    have h1 : Real.exp (-c * Real.sqrt (Real.log (X : ℝ))) =
        (Real.exp (c * Real.sqrt (Real.log (X : ℝ))))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    rw [h1, inv_pow, ← Real.exp_nat_mul]
    congr 2
    ring_nf
  have hle : (Real.exp (2 * c * Real.sqrt (Real.log (X : ℝ))))⁻¹ ≤
      C / (Real.log (X : ℝ)) ^ A := by
    rw [show (Real.exp (2 * c * Real.sqrt (Real.log (X : ℝ))))⁻¹ =
          1 / Real.exp (2 * c * Real.sqrt (Real.log (X : ℝ))) by rw [one_div],
      div_le_div_iff₀ (Real.exp_pos _) hLApos]
    simpa using hmain
  have hX2nn : (0 : ℝ) ≤ (X : ℝ) ^ 2 := by positivity
  calc (4 / 3) * ((kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im) ^ 2
      ≤ (4 / 3) * ((X : ℝ) * Real.exp (-c * Real.sqrt (Real.log (X : ℝ)))) ^ 2 :=
        mul_le_mul_of_nonneg_left him2 (by norm_num)
    _ = (4 / 3) * ((X : ℝ) ^ 2 *
          (Real.exp (2 * c * Real.sqrt (Real.log (X : ℝ))))⁻¹) := by
        rw [hexp_sq]
    _ ≤ (4 / 3) * ((X : ℝ) ^ 2 * (C / (Real.log (X : ℝ)) ^ A)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hle hX2nn) (by norm_num)
    _ = (4 / 3) * C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ A := by ring

end ProofGen.Erdos479
