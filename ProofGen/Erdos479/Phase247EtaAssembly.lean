module

public import ProofGen.Erdos479.Phase232PartialReHalf
public import ProofGen.Erdos479.Phase238CompactStrip
public import ProofGen.Erdos479.Phase244SigmaCore
public import ProofGen.Erdos479.Phase246DsumPoly

/-!
# Erdős Problem 479: Phase 247 — the σ-generic assembly and the max-modulus step

## Scope

This file is the assembly subtarget S3 of `research/wave6/ETA_SIGMA_EXTENSION.md`
(§2, §4.4), with the second-difference input supplied by Phase 246
(`DsumSigmaCore_lower246`):

1. **σ-generic assembly** (`re_eta_ge_segment247`): the port of Phase 232's
   assembly (`Phase232PartialReHalf.lean`) from `σ = 1/2` to `σ ∈ [1/2, 1]`,
   specialised to the top segment `t = 2`:
   `1/100 ≤ (η(σ + 2i)).re`.
2. **Max-modulus step** (`etaRemaining238_of_frontier247`): a real-part lower
   bound on the frontier of the rectangle `(1/2, 3/2) × (3/4, 2)` implies
   `EtaRemaining238`, hence `SmallStripZeroFree200 (1/2)`
   (`etaRemaining238_iff238`, Phase 238).

## The σ-generic chain

For `s = σ + it`, `F_σ(x) = x^{-σ} cos(t log x)` and
`g_σ(x) = x^{-σ-1}(σ cos(t log x) + t sin(t log x)) = -F_σ'(x)`, with second
difference `D_a = F(a) - 2F(a+1) + F(a+2)`.  The pair identity
`2∑_{k<N} (F(2k+1) - F(2k+2)) = (F(1) - F(2N+1)) + ∑_{k<N} D_{2k+1}` is purely
algebraic; the tail `∑_{k<2046} D_{2k+5}` is bounded by the mean-value bound
`|D_a| ≤ C(σ) a^{-σ-2}` (`C(σ)² = σ⁴+2σ³+9σ²+8σ+20`) and the telescoping
comparison `2(σ+1) a^{-σ-2} ≤ (a-2)^{-σ-1} - a^{-σ-1}`.  The initial terms
`D_1 + D_3` are handled by `DsumSigmaCore_lower246` (Phase 246), at `t = 2`
inside the proved range `t ∈ [3/4, 2]`.

## Honest scope

`EtaRemaining238` is a genuine zero-free statement about `η`; this file reduces
it to named frontier real-part bounds (`FrontierRe247` below).  Erdős 479 stays
**OPEN**: nothing here proves infinitude.

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Finset MeasureTheory
open scoped Topology Interval

noncomputable section

/-! ## 1. The σ-generic real functions `F_σ`, `g_σ` and their derivatives -/

/-- `F_σ(t,x) = x^{-σ} cos(t log x)`, the real-part antiderivative of
`x^{-σ-1} e^{it log x}` (σ-generic version of `fHalf232`). -/
def fSigma247 (σ t x : ℝ) : ℝ :=
  x ^ (-σ) * Real.cos (t * Real.log x)

/-- `g_σ(t,x) = x^{-σ-1} (σ cos(t log x) + t sin(t log x)) = -F_σ'(x)`
(σ-generic version of `gHalf232`). -/
def gSigma247 (σ t x : ℝ) : ℝ :=
  x ^ (-σ - 1) * (σ * Real.cos (t * Real.log x) +
    t * Real.sin (t * Real.log x))

/-- The derivative of `g_σ`:
`x^{-σ-2} ((t²-σ(σ+1)) cos(t log x) - t(2σ+1) sin(t log x))`
(σ-generic version of `gDeriv232`). -/
def gDeriv247 (σ t x : ℝ) : ℝ :=
  x ^ (-σ - 2) * ((t ^ 2 - σ * (σ + 1)) * Real.cos (t * Real.log x) -
    t * (2 * σ + 1) * Real.sin (t * Real.log x))

/-- `F_σ` at a natural argument. -/
def Fnat247 (σ t : ℝ) (n : ℕ) : ℝ := fSigma247 σ t (n : ℝ)

/-- The second difference `F(a) - 2F(a+1) + F(a+2)` at a natural `a`. -/
def Dnat247 (σ t : ℝ) (n : ℕ) : ℝ :=
  Fnat247 σ t n - 2 * Fnat247 σ t (n + 1) + Fnat247 σ t (n + 2)

/-- The two initial second differences `D_1 + D_3`. -/
def Dsum247 (σ t : ℝ) : ℝ := Dnat247 σ t 1 + Dnat247 σ t 3

/-- The σ-dependent mean-value constant `C(σ) = √(σ⁴+2σ³+9σ²+8σ+20)`, the
supremum over `|t| ≤ 2` of `|(t²-σ(σ+1)) cos - t(2σ+1) sin|` (see
`abs_gDeriv247_le`). -/
def CSigma247 (σ : ℝ) : ℝ :=
  Real.sqrt (σ ^ 4 + 2 * σ ^ 3 + 9 * σ ^ 2 + 8 * σ + 20)

/-- The quartic under the root in `CSigma247` is positive:
`σ⁴+2σ³+9σ²+8σ+20 = (σ²+σ+4)² + 4`. -/
theorem quartic247_pos (σ : ℝ) :
    (0 : ℝ) < σ ^ 4 + 2 * σ ^ 3 + 9 * σ ^ 2 + 8 * σ + 20 := by
  have h : σ ^ 4 + 2 * σ ^ 3 + 9 * σ ^ 2 + 8 * σ + 20 = (σ ^ 2 + σ + 4) ^ 2 + 4 := by
    ring
  rw [h]
  positivity

/-- Relation `x^{-σ} = x^{-σ-1} · x` for `x > 0`. -/
theorem rpow_sigma_eq247 {x σ : ℝ} (hx : 0 < x) :
    x ^ (-σ) = x ^ (-σ - 1) * x := by
  calc x ^ (-σ) = x ^ (-σ - 1 + 1) := by
        congr 1
        ring
    _ = x ^ (-σ - 1) * x ^ (1 : ℝ) := Real.rpow_add hx _ _
    _ = x ^ (-σ - 1) * x := by rw [Real.rpow_one]

/-- Relation `x^{-σ-1} = x^{-σ-2} · x` for `x > 0`. -/
theorem rpow_sigma1_eq247 {x σ : ℝ} (hx : 0 < x) :
    x ^ (-σ - 1) = x ^ (-σ - 2) * x := by
  calc x ^ (-σ - 1) = x ^ (-σ - 2 + 1) := by
        congr 1
        ring
    _ = x ^ (-σ - 2) * x ^ (1 : ℝ) := Real.rpow_add hx _ _
    _ = x ^ (-σ - 2) * x := by rw [Real.rpow_one]

/-- **Derivative of `F_σ`:** `F_σ'(x) = -g_σ(x)` for `x > 0`. -/
theorem hasDerivAt_fSigma247 {σ t x : ℝ} (hx : 0 < x) :
    HasDerivAt (fSigma247 σ t) (-(gSigma247 σ t x)) x := by
  have hxne : x ≠ 0 := hx.ne'
  have hr : HasDerivAt (fun y : ℝ => y ^ (-σ))
      ((-σ) * x ^ (-σ - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hxne)
  have hlog : HasDerivAt (fun y : ℝ => t * Real.log y) (t / x) x := by
    have h := (Real.hasDerivAt_log hxne).const_mul t
    simpa [div_eq_mul_inv] using h
  have hcos : HasDerivAt (fun y : ℝ => Real.cos (t * Real.log y))
      (-Real.sin (t * Real.log x) * (t / x)) x := by
    have h := (Real.hasDerivAt_cos (t * Real.log x)).comp x hlog
    convert h using 1
    ext y
    simp
  have hmul := hr.mul hcos
  unfold fSigma247
  convert hmul using 1
  rw [rpow_sigma_eq247 hx]
  simp only [gSigma247]
  field_simp
  ring

/-- **Derivative of `g_σ`:**
`g_σ'(x) = x^{-σ-2} ((t²-σ(σ+1)) cos(t log x) - t(2σ+1) sin(t log x))`. -/
theorem hasDerivAt_gSigma247 {σ t x : ℝ} (hx : 0 < x) :
    HasDerivAt (gSigma247 σ t) (gDeriv247 σ t x) x := by
  have hxne : x ≠ 0 := hx.ne'
  have hr : HasDerivAt (fun y : ℝ => y ^ (-σ - 1))
      ((-σ - 1) * x ^ (-σ - 1 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hxne)
  have hlog : HasDerivAt (fun y : ℝ => t * Real.log y) (t / x) x := by
    have h := (Real.hasDerivAt_log hxne).const_mul t
    simpa [div_eq_mul_inv] using h
  have hcos : HasDerivAt (fun y : ℝ => Real.cos (t * Real.log y))
      (-Real.sin (t * Real.log x) * (t / x)) x := by
    have h := (Real.hasDerivAt_cos (t * Real.log x)).comp x hlog
    convert h using 1
    ext y
    simp
  have hsin : HasDerivAt (fun y : ℝ => Real.sin (t * Real.log y))
      (Real.cos (t * Real.log x) * (t / x)) x := by
    have h := (Real.hasDerivAt_sin (t * Real.log x)).comp x hlog
    convert h using 1
    ext y
    simp
  have hphi : HasDerivAt
      (fun y : ℝ => σ * Real.cos (t * Real.log y) +
        t * Real.sin (t * Real.log y))
      (σ * (-Real.sin (t * Real.log x) * (t / x)) +
        t * (Real.cos (t * Real.log x) * (t / x))) x :=
    (hcos.const_mul σ).add (hsin.const_mul t)
  have hmul := hr.mul hphi
  unfold gSigma247
  convert hmul using 1
  rw [rpow_sigma1_eq247 hx]
  simp only [gDeriv247]
  have he : (-σ - 1) - 1 = -σ - 2 := by ring
  rw [he]
  field_simp
  ring

/-! ## 2. The mean-value constant: `|g_σ'| ≤ C(σ) x^{-σ-2}` for `|t| ≤ 2` -/

/-- **Bound on `g_σ'`:** `|g_σ'(x)| ≤ C(σ) x^{-σ-2}` for `|t| ≤ 2`, `x > 0`,
since `|(t²-σ(σ+1))cos θ - t(2σ+1) sin θ|² ≤ (t²-σ(σ+1))² + t²(2σ+1)² ≤ C(σ)²`,
the last inequality because `u ↦ (u-σ(σ+1))² + u(2σ+1)²` is increasing on
`[0, 4]` with `t² ≤ 4`. -/
theorem abs_gDeriv247_le {σ t x : ℝ} (ht : |t| ≤ 2) (hx : 0 < x) :
    |gDeriv247 σ t x| ≤ CSigma247 σ * x ^ (-σ - 2) := by
  have ht2 : t ^ 2 ≤ 4 := by
    have h := abs_le.mp ht
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 - t by linarith)
      (show (0 : ℝ) ≤ 2 + t by linarith)]
  set θ : ℝ := t * Real.log x with hθ
  have hid : ((t ^ 2 - σ * (σ + 1)) * Real.cos θ + (-(t * (2 * σ + 1))) * Real.sin θ) ^ 2 +
        ((t ^ 2 - σ * (σ + 1)) * Real.sin θ - (-(t * (2 * σ + 1))) * Real.cos θ) ^ 2 =
      ((t ^ 2 - σ * (σ + 1)) ^ 2 + (t * (2 * σ + 1)) ^ 2) *
        (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
  rw [Real.cos_sq_add_sin_sq, mul_one] at hid
  have hAB : (t ^ 2 - σ * (σ + 1)) ^ 2 + (-(t * (2 * σ + 1))) ^ 2 ≤
      σ ^ 4 + 2 * σ ^ 3 + 9 * σ ^ 2 + 8 * σ + 20 := by
    have h4 : (0 : ℝ) ≤ 4 - t ^ 2 := by linarith
    have h5 : (0 : ℝ) ≤ 5 + t ^ 2 + 2 * σ ^ 2 + 2 * σ := by
      nlinarith [sq_nonneg t, sq_nonneg (σ + 1 / 2)]
    nlinarith [mul_nonneg h4 h5]
  have hCsq : CSigma247 σ ^ 2 = σ ^ 4 + 2 * σ ^ 3 + 9 * σ ^ 2 + 8 * σ + 20 := by
    rw [CSigma247]
    exact Real.sq_sqrt (quartic247_pos σ).le
  have hsq : ((t ^ 2 - σ * (σ + 1)) * Real.cos θ +
      (-(t * (2 * σ + 1))) * Real.sin θ) ^ 2 ≤ CSigma247 σ ^ 2 := by
    rw [hCsq]
    nlinarith [
      sq_nonneg ((t ^ 2 - σ * (σ + 1)) * Real.sin θ - (-(t * (2 * σ + 1))) * Real.cos θ),
      hid, hAB]
  have hbr : |(t ^ 2 - σ * (σ + 1)) * Real.cos θ +
      (-(t * (2 * σ + 1))) * Real.sin θ| ≤ CSigma247 σ :=
    abs_le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
  have hpos : (0 : ℝ) < x ^ (-σ - 2) := Real.rpow_pos_of_pos hx _
  calc |gDeriv247 σ t x|
      = x ^ (-σ - 2) *
          |(t ^ 2 - σ * (σ + 1)) * Real.cos θ + (-(t * (2 * σ + 1))) * Real.sin θ| := by
        rw [gDeriv247, abs_mul, abs_of_pos hpos]
        congr 2
        rw [← hθ]
        ring_nf
    _ ≤ x ^ (-σ - 2) * CSigma247 σ :=
        mul_le_mul_of_nonneg_left hbr hpos.le
    _ = CSigma247 σ * x ^ (-σ - 2) := by ring

/-! ## 3. Lipschitz bound for `g_σ` and second-difference bound for `D_a` -/

/-- `g_σ` is interval-integrable on `[a, b]` for `0 < a ≤ b`. -/
theorem intervalIntegrable_gSigma247 {σ t a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (gSigma247 σ t) volume a b := by
  have hcont : ContinuousOn (gSigma247 σ t) (Set.Icc a b) := by
    intro x hx
    exact (hasDerivAt_gSigma247
      (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
  exact hcont.intervalIntegrable_of_Icc hab

/-- **Lipschitz bound for `g_σ`** on `[a, a+2]` from the bound on `g_σ'`. -/
theorem abs_gSigma_sub_le247 {σ t a x y : ℝ} (hσ : 0 ≤ σ) (ht : |t| ≤ 2) (ha : 0 < a)
    (hx : x ∈ Set.Icc a (a + 2)) (hy : y ∈ Set.Icc a (a + 2)) :
    |gSigma247 σ t y - gSigma247 σ t x| ≤ CSigma247 σ * a ^ (-σ - 2) * |y - x| := by
  have hσ0 : (0 : ℝ) ≤ CSigma247 σ := Real.sqrt_nonneg _
  have hbound : ∀ z ∈ Set.Icc a (a + 2), ‖gDeriv247 σ t z‖ ≤
      CSigma247 σ * a ^ (-σ - 2) := by
    intro z hz
    rw [Real.norm_eq_abs]
    refine (abs_gDeriv247_le ht (lt_of_lt_of_le ha hz.1)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ha hz.1 (by linarith : -σ - 2 ≤ 0)) hσ0
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.Icc a (a + 2)) (f := gSigma247 σ t) (f' := gDeriv247 σ t)
    (C := CSigma247 σ * a ^ (-σ - 2))
    (fun z hz => (hasDerivAt_gSigma247 (lt_of_lt_of_le ha hz.1)).hasDerivWithinAt)
    hbound (convex_Icc a (a + 2)) hx hy
  simpa only [Real.norm_eq_abs] using h

/-- **Second-difference bound:** `|D_a| ≤ C(σ) a^{-σ-2}`, from
`D_a = ∫₀¹ (g(a+u) - g(a+1+u)) du` and the Lipschitz bound for `g`. -/
theorem abs_Dnat247_le {σ t : ℝ} (hσ : 0 ≤ σ) (ht : |t| ≤ 2) {a : ℕ} (ha : 1 ≤ a) :
    |Dnat247 σ t a| ≤ CSigma247 σ * ((a : ℝ)) ^ (-σ - 2) := by
  set A : ℝ := (a : ℝ) with hA
  have hApos : 0 < A := by
    rw [hA]
    exact_mod_cast (by omega : 0 < a)
  have hFTC : ∀ u v : ℝ, 0 < u → u ≤ v →
      (∫ x in u..v, gSigma247 σ t x) = fSigma247 σ t u - fSigma247 σ t v := by
    intro u v hu huv
    have hderiv : ∀ x ∈ Set.uIcc u v,
        HasDerivAt (fSigma247 σ t) (-(gSigma247 σ t x)) x := by
      intro x hx
      rw [Set.uIcc_of_le huv] at hx
      exact hasDerivAt_fSigma247 (lt_of_lt_of_le hu hx.1)
    have hint : IntervalIntegrable (fun x : ℝ => -(gSigma247 σ t x)) volume u v :=
      (intervalIntegrable_gSigma247 hu huv).neg
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [intervalIntegral.integral_neg] at h
    linarith
  have hD : Dnat247 σ t a = (∫ x in A..A + 1, gSigma247 σ t x) -
      (∫ x in (A + 1)..(A + 2), gSigma247 σ t x) := by
    rw [hFTC A (A + 1) hApos (by linarith),
      hFTC (A + 1) (A + 2) (by linarith) (by linarith)]
    unfold Dnat247 Fnat247
    rw [hA]
    push_cast
    ring
  have e1 : (∫ u in (0 : ℝ)..1, gSigma247 σ t (A + u)) =
      ∫ x in A..A + 1, gSigma247 σ t x := by
    have h := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := (1 : ℝ))
      (f := gSigma247 σ t) A
    simpa only [add_zero] using h
  have e2 : (∫ u in (0 : ℝ)..1, gSigma247 σ t (A + 1 + u)) =
      ∫ x in (A + 1)..(A + 2), gSigma247 σ t x := by
    have h := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := (1 : ℝ))
      (f := gSigma247 σ t) (A + 1)
    simpa only [add_zero, show A + 1 + 1 = A + 2 by ring] using h
  have hci1 : IntervalIntegrable (fun u : ℝ => gSigma247 σ t (A + u)) volume 0 1 := by
    have h := (intervalIntegrable_gSigma247 (σ := σ) (t := t) hApos
      (show A ≤ A + 1 by linarith)).comp_add_left A
    simpa using h
  have hci2 : IntervalIntegrable (fun u : ℝ => gSigma247 σ t (A + 1 + u)) volume 0 1 := by
    have h := (intervalIntegrable_gSigma247 (σ := σ) (t := t)
      (show (0 : ℝ) < A + 1 by linarith)
      (show A + 1 ≤ A + 2 by linarith)).comp_add_left (A + 1)
    simpa only [show A + 1 - (A + 1) = (0 : ℝ) by ring,
      show A + 2 - (A + 1) = (1 : ℝ) by ring] using h
  have hDint : Dnat247 σ t a =
      ∫ u in (0 : ℝ)..1, (gSigma247 σ t (A + u) - gSigma247 σ t (A + 1 + u)) := by
    rw [hD, ← e1, ← e2, intervalIntegral.integral_sub hci1 hci2]
  rw [hDint]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := (1 : ℝ))
    (f := fun u : ℝ => gSigma247 σ t (A + u) - gSigma247 σ t (A + 1 + u))
    (C := CSigma247 σ * A ^ (-σ - 2)) (by
      intro u hu
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      have hmem1 : A + u ∈ Set.Icc A (A + 2) :=
        ⟨by linarith [hu.1.le], by linarith [hu.2]⟩
      have hmem2 : A + 1 + u ∈ Set.Icc A (A + 2) :=
        ⟨by linarith [hu.1.le], by linarith [hu.2]⟩
      have hle := abs_gSigma_sub_le247 (σ := σ) hσ ht hApos hmem1 hmem2
      rw [Real.norm_eq_abs, abs_sub_comm]
      refine hle.trans ?_
      have he : |(A + 1 + u) - (A + u)| = (1 : ℝ) := by
        rw [show (A + 1 + u) - (A + u) = (1 : ℝ) by ring]
        norm_num
      rw [he, mul_one])
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hnorm

/-! ## 4. Telescoping comparison and the tail sum bound -/

/-- **Comparison:** `2(σ+1) a^{-σ-2} ≤ (a-2)^{-σ-1} - a^{-σ-1}` for `a > 2`,
`σ ≥ 0`, from `∫_{a-2}^a x^{-σ-2} dx ≥ 2a^{-σ-2}`. -/
theorem rpow_diff_ge247 {σ a : ℝ} (hσ : 0 ≤ σ) (ha : 2 < a) :
    2 * (σ + 1) * a ^ (-σ - 2) ≤ (a - 2) ^ (-σ - 1) - a ^ (-σ - 1) := by
  have ha2 : (0 : ℝ) < a - 2 := by linarith
  have hσ1 : (0 : ℝ) < σ + 1 := by linarith
  have hcont : IntervalIntegrable (fun x : ℝ => x ^ (-σ - 2)) volume (a - 2) a :=
    intervalIntegrable_rpow232 ha2 (by linarith)
  have hderiv : ∀ x ∈ Set.uIcc (a - 2) a,
      HasDerivAt (fun y : ℝ => (-(1 / (σ + 1))) * y ^ (-σ - 1))
        (x ^ (-σ - 2)) x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith : a - 2 ≤ a)] at hx
    have hxpos : 0 < x := lt_of_lt_of_le ha2 hx.1
    have h := (Real.hasDerivAt_rpow_const (p := (-σ - 1))
      (Or.inl hxpos.ne')).const_mul (-(1 / (σ + 1)))
    rw [show (-σ - 1) - 1 = -σ - 2 by ring] at h
    have heq : (-(1 / (σ + 1))) * ((-σ - 1) * x ^ (-σ - 2)) = x ^ (-σ - 2) := by
      field_simp
      ring
    rw [heq] at h
    exact h
  have hIntEq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont
  have hge : 2 * a ^ (-σ - 2) ≤ ∫ x in (a - 2)..a, x ^ (-σ - 2) := by
    have hconst : (∫ x in (a - 2)..a, a ^ (-σ - 2)) = 2 * a ^ (-σ - 2) := by
      rw [intervalIntegral.integral_const]
      simp
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      hcont ?_
    intro x hx
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le ha2 hx.1) hx.2 (by linarith)
  have hIntEq' : (∫ x in (a - 2)..a, x ^ (-σ - 2)) =
      (1 / (σ + 1)) * ((a - 2) ^ (-σ - 1) - a ^ (-σ - 1)) := by
    rw [hIntEq]
    ring
  have hcancel : (σ + 1) * (1 / (σ + 1)) = 1 := by
    field_simp
  have hmul : (σ + 1) * (2 * a ^ (-σ - 2)) ≤
      (σ + 1) * ∫ x in (a - 2)..a, x ^ (-σ - 2) :=
    mul_le_mul_of_nonneg_left hge hσ1.le
  rw [hIntEq'] at hmul
  have hmul' : (σ + 1) * (2 * a ^ (-σ - 2)) ≤
      (a - 2) ^ (-σ - 1) - a ^ (-σ - 1) := by
    refine hmul.trans_eq ?_
    rw [← mul_assoc, hcancel, one_mul]
  linarith [hmul']

/-- The quartic comparison behind the tail constant:
`100(σ⁴+2σ³+9σ²+8σ+20) ≤ 1323(σ+1)²` for `σ ∈ [1/2,1]`. -/
theorem quartic_le247 {σ : ℝ} (hσ : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) :
    100 * (σ ^ 4 + 2 * σ ^ 3 + 9 * σ ^ 2 + 8 * σ + 20) ≤ 1323 * (σ + 1) ^ 2 := by
  nlinarith [hσ, hσ1, sq_nonneg (σ - 1 / 2), sq_nonneg (σ - 1),
    mul_nonneg (show (0 : ℝ) ≤ σ - 1 / 2 by linarith)
      (show (0 : ℝ) ≤ 1 - σ by linarith)]

/-- **Tail constant:** `C(σ)/(2(σ+1)) · 3^{-σ-1} ≤ 7/20` for `σ ∈ [1/2,1]`. -/
theorem CSigma_tail_le247 {σ : ℝ} (hσ : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) :
    CSigma247 σ / (2 * (σ + 1)) * (3 : ℝ) ^ (-σ - 1) ≤ 7 / 20 := by
  have hσ0 : (0 : ℝ) ≤ σ := by linarith
  have hσ1pos : (0 : ℝ) < σ + 1 := by linarith
  have hC0 : (0 : ℝ) ≤ CSigma247 σ := Real.sqrt_nonneg _
  have h30 : (0 : ℝ) < (3 : ℝ) ^ (-σ - 1) := Real.rpow_pos_of_pos (by norm_num) _
  have hCsq : CSigma247 σ ^ 2 = σ ^ 4 + 2 * σ ^ 3 + 9 * σ ^ 2 + 8 * σ + 20 := by
    rw [CSigma247]
    exact Real.sq_sqrt (quartic247_pos σ).le
  have h3sq : ((3 : ℝ) ^ (-σ - 1)) ^ 2 = (3 : ℝ) ^ (-2 * σ - 2) := by
    rw [← Real.rpow_natCast ((3 : ℝ) ^ (-σ - 1)) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    push_cast
    ring
  have h3le : (3 : ℝ) ^ (-2 * σ - 2) ≤ 1 / 27 := by
    have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 3 by norm_num)
      (show -2 * σ - 2 ≤ (-3 : ℝ) by linarith)
    have h27 : (3 : ℝ) ^ (-3 : ℝ) = 1 / 27 := by
      rw [show (-3 : ℝ) = -(3 : ℝ) by ring, Real.rpow_neg (by norm_num)]
      norm_num
    rwa [h27] at h
  have hquartic := quartic_le247 hσ hσ1
  have hmain : (CSigma247 σ * (3 : ℝ) ^ (-σ - 1)) ^ 2 ≤
      ((7 / 10) * (σ + 1)) ^ 2 := by
    have e : (CSigma247 σ * (3 : ℝ) ^ (-σ - 1)) ^ 2 =
        CSigma247 σ ^ 2 * ((3 : ℝ) ^ (-σ - 1)) ^ 2 := by ring
    rw [e, hCsq, h3sq]
    have h27 : (0 : ℝ) < (27 : ℝ) := by norm_num
    have h1 : (3 : ℝ) ^ (-2 * σ - 2) ≤ 1 / 27 := h3le
    nlinarith [hquartic, h1,
      mul_nonneg (show (0 : ℝ) ≤ σ ^ 4 + 2 * σ ^ 3 + 9 * σ ^ 2 + 8 * σ + 20 by positivity)
        (show (0 : ℝ) ≤ 1 / 27 - (3 : ℝ) ^ (-2 * σ - 2) by linarith)]
  have hmain'' : |CSigma247 σ * (3 : ℝ) ^ (-σ - 1)| ≤ (7 / 10) * (σ + 1) :=
    abs_le_of_sq_le_sq hmain (by linarith)
  have hmain' : CSigma247 σ * (3 : ℝ) ^ (-σ - 1) ≤ (7 / 10) * (σ + 1) :=
    (abs_le.mp hmain'').2
  have h2 : (0 : ℝ) < 2 * (σ + 1) := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ h2]
  nlinarith [hmain']

/-- **Tail bound:** `|∑_{k<2046} D_{2k+5}| ≤ 7/20` for `σ ∈ [1/2,1]`, `|t| ≤ 2`,
by the bound `|D_a| ≤ C(σ)a^{-σ-2}`, the telescoping comparison, and
`C(σ)/(2(σ+1))·3^{-σ-1} ≤ 7/20` (`CSigma_tail_le247`). -/
theorem tail_D_abs_sum_le247 {σ t : ℝ} (hσ : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1)
    (ht : |t| ≤ 2) :
    |∑ k ∈ Finset.range 2046, Dnat247 σ t (2 * k + 5)| ≤ 7 / 20 := by
  have hσ0 : (0 : ℝ) ≤ σ := by linarith
  have hσ1pos : (0 : ℝ) < σ + 1 := by linarith
  have hstep : ∀ k : ℕ, |Dnat247 σ t (2 * k + 5)| ≤
      (CSigma247 σ * (1 / (2 * (σ + 1)))) *
        ((((2 * k + 3 : ℕ) : ℝ) ^ (-σ - 1)) -
          (((2 * (k + 1) + 3 : ℕ) : ℝ) ^ (-σ - 1))) := by
    intro k
    have h1 := abs_Dnat247_le (σ := σ) hσ0 ht (a := 2 * k + 5) (by omega)
    have hcast : ((2 * (k + 1) + 3 : ℕ) : ℝ) = ((2 * k + 5 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * (k + 1) + 3 = 2 * k + 5 by ring)
    have hcast2 : ((2 * k + 5 : ℕ) : ℝ) - 2 = ((2 * k + 3 : ℕ) : ℝ) := by
      push_cast
      ring
    have h2 := rpow_diff_ge247 (σ := σ) hσ0 (a := ((2 * k + 5 : ℕ) : ℝ))
      (by exact_mod_cast (show 2 < 2 * k + 5 by omega))
    rw [hcast2] at h2
    have hX : ((2 * k + 5 : ℕ) : ℝ) ^ (-σ - 2) ≤
        (1 / (2 * (σ + 1))) * ((((2 * k + 3 : ℕ) : ℝ) ^ (-σ - 1)) -
          (((2 * k + 5 : ℕ) : ℝ) ^ (-σ - 1))) := by
      have h2' : ((2 * k + 5 : ℕ) : ℝ) ^ (-σ - 2) ≤
          ((((2 * k + 3 : ℕ) : ℝ) ^ (-σ - 1)) -
            (((2 * k + 5 : ℕ) : ℝ) ^ (-σ - 1))) / (2 * (σ + 1)) := by
        rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (σ + 1))]
        linarith [h2]
      refine h2'.trans_eq ?_
      ring
    rw [hcast]
    refine h1.trans ?_
    calc CSigma247 σ * ((2 * k + 5 : ℕ) : ℝ) ^ (-σ - 2)
        ≤ CSigma247 σ * ((1 / (2 * (σ + 1))) *
            ((((2 * k + 3 : ℕ) : ℝ) ^ (-σ - 1)) -
              (((2 * k + 5 : ℕ) : ℝ) ^ (-σ - 1)))) :=
          mul_le_mul_of_nonneg_left hX (Real.sqrt_nonneg _)
      _ = (CSigma247 σ * (1 / (2 * (σ + 1)))) *
            ((((2 * k + 3 : ℕ) : ℝ) ^ (-σ - 1)) -
              (((2 * k + 5 : ℕ) : ℝ) ^ (-σ - 1))) := by ring
  have hcoef0 : (0 : ℝ) ≤ CSigma247 σ * (1 / (2 * (σ + 1))) :=
    mul_nonneg (Real.sqrt_nonneg _) (le_of_lt (one_div_pos.mpr (by linarith)))
  calc |∑ k ∈ Finset.range 2046, Dnat247 σ t (2 * k + 5)|
      ≤ ∑ k ∈ Finset.range 2046, |Dnat247 σ t (2 * k + 5)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range 2046, (CSigma247 σ * (1 / (2 * (σ + 1)))) *
          ((((2 * k + 3 : ℕ) : ℝ) ^ (-σ - 1)) -
            (((2 * (k + 1) + 3 : ℕ) : ℝ) ^ (-σ - 1))) :=
        Finset.sum_le_sum fun k _ => hstep k
    _ = (CSigma247 σ * (1 / (2 * (σ + 1)))) * ((3 : ℝ) ^ (-σ - 1) -
          ((4095 : ℕ) : ℝ) ^ (-σ - 1)) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub']
        norm_num
    _ ≤ (CSigma247 σ * (1 / (2 * (σ + 1)))) * (3 : ℝ) ^ (-σ - 1) := by
        refine mul_le_mul_of_nonneg_left ?_ hcoef0
        have hnn : (0 : ℝ) ≤ ((4095 : ℕ) : ℝ) ^ (-σ - 1) :=
          le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
        linarith
    _ = CSigma247 σ / (2 * (σ + 1)) * (3 : ℝ) ^ (-σ - 1) := by ring
    _ ≤ 7 / 20 := CSigma_tail_le247 hσ hσ1

/-! ## 5. FTC for `g_σ` and the pair-sum real part -/

/-- **FTC for `g_σ = -F_σ'`:** `∫_u^v g_σ = F_σ(u) - F_σ(v)` for `0 < u ≤ v`. -/
theorem integral_gSigma_eq_sub247 {σ t : ℝ} {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    ∫ x in u..v, gSigma247 σ t x = fSigma247 σ t u - fSigma247 σ t v := by
  have hderiv : ∀ x ∈ Set.uIcc u v, HasDerivAt (fSigma247 σ t) (-(gSigma247 σ t x)) x := by
    intro x hx
    rw [Set.uIcc_of_le huv] at hx
    exact hasDerivAt_fSigma247 (lt_of_lt_of_le hu hx.1)
  have hint : IntervalIntegrable (fun x : ℝ => -(gSigma247 σ t x)) volume u v :=
    (intervalIntegrable_gSigma247 hu huv).neg
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_neg] at h
  linarith

/-- **Each pair is a difference of `F_σ`:** `Re P_k = F_σ(2k+1) - F_σ(2k+2)`
(Phase 208's integral form plus the FTC). -/
theorem re_etaPair_eq247 (σ t : ℝ) (hσ : 0 < σ) (k : ℕ) :
    (etaPair203 ((σ : ℂ) + (t : ℂ) * Complex.I) k).re =
      Fnat247 σ t (2 * k + 1) - Fnat247 σ t (2 * k + 2) := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hs_def
  have hsre : s.re = σ := by simp [hs_def]
  have hsim : s.im = t := by simp [hs_def]
  have hspos : 0 < s.re := by rw [hsre]; linarith
  set a : ℝ := ((2 * k + 1 : ℕ) : ℝ) with ha_def
  set b : ℝ := ((2 * k + 2 : ℕ) : ℝ) with hb_def
  have ha1 : (1 : ℝ) ≤ a := by
    rw [ha_def]
    exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
  have hab : a ≤ b := by
    rw [ha_def, hb_def]
    exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2)
  have hb_eq : b = a + 1 := by
    rw [ha_def, hb_def]
    push_cast
    ring
  have hcont : ContinuousOn (fun x : ℝ => ((x : ℂ)) ^ (-s - 1)) (Set.Icc a b) := by
    have h := continuousOn_cpow208 (s := s) (a := a) (by linarith)
    rw [hb_eq]
    exact h
  have hIntSF : IntervalIntegrable (fun x : ℝ => s * ((x : ℂ)) ^ (-s - 1)) volume a b :=
    (hcont.const_mul s).intervalIntegrable_of_Icc hab
  have hform := etaPair_eq_s_mul_integral208 s hspos k
  have hre_eq : (etaPair203 s k).re =
      ∫ x in a..b, (s * ((x : ℂ)) ^ (-s - 1)).re := by
    calc (etaPair203 s k).re
        = (s * ∫ x in a..b, ((x : ℂ)) ^ (-s - 1)).re := by
          rw [hform]
      _ = (∫ x in a..b, s * ((x : ℂ)) ^ (-s - 1)).re := by
          rw [intervalIntegral.integral_const_mul]
      _ = ∫ x in a..b, (s * ((x : ℂ)) ^ (-s - 1)).re := by
          simpa using (intervalIntegral.intervalIntegral_re hIntSF).symm
  rw [hre_eq, hb_eq]
  have hcongr : (∫ x in a..a + 1, (s * ((x : ℂ)) ^ (-s - 1)).re) =
      ∫ x in a..a + 1, gSigma247 σ t x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith : a ≤ a + 1)] at hx
    have hxpos : 0 < x := by linarith [hx.1, ha1]
    show (s * ((x : ℂ)) ^ (-s - 1)).re = gSigma247 σ t x
    rw [mul_cpow_re208 hxpos s, hsre, hsim]
    rfl
  rw [hcongr, integral_gSigma_eq_sub247 (by linarith : (0 : ℝ) < a)
    (by linarith : a ≤ a + 1)]
  have harg : ((2 * k + 1 : ℕ) : ℝ) + 1 = ((2 * k + 2 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [harg]
  rfl

/-- **The partial sum is a sum of pair differences:**
`Re ∑_{k<2048} P_k = ∑_{k<2048} (F_σ(2k+1) - F_σ(2k+2))`. -/
theorem sum_re_eq247 (σ t : ℝ) (hσ : 0 < σ) :
    (∑ k ∈ Finset.range 2048, etaPair203 ((σ : ℂ) + (t : ℂ) * Complex.I) k).re =
      ∑ k ∈ Finset.range 2048,
        (Fnat247 σ t (2 * k + 1) - Fnat247 σ t (2 * k + 2)) := by
  rw [re_sum206]
  exact Finset.sum_congr rfl fun k _ => re_etaPair_eq247 σ t hσ k

/-- **Second-difference identity:** for every `N`,
`2 ∑_{k<N} (F(2k+1) - F(2k+2)) = (F(1) - F(2N+1)) + ∑_{k<N} D_{2k+1}`, where
`D_a = F(a) - 2F(a+1) + F(a+2)`. -/
theorem pair_identity247 (σ t : ℝ) (N : ℕ) :
    2 * ∑ k ∈ Finset.range N,
        (Fnat247 σ t (2 * k + 1) - Fnat247 σ t (2 * k + 2)) =
      (Fnat247 σ t 1 - Fnat247 σ t (2 * N + 1)) +
        ∑ k ∈ Finset.range N, Dnat247 σ t (2 * k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
      unfold Dnat247
      ring_nf

/-- `F_σ(1) = 1` (since `log 1 = 0`, `cos 0 = 1`, `1^{-σ} = 1`). -/
theorem Fnat247_one (σ t : ℝ) : Fnat247 σ t 1 = 1 := by
  simp only [Fnat247, fSigma247, Nat.cast_one, Real.log_one, mul_zero, Real.cos_zero,
    mul_one, Real.one_rpow]

/-- `|F_σ(4097)| ≤ 1/64` for `σ ≥ 1/2`, since `4097 ≥ 64²` and `|cos| ≤ 1`. -/
theorem abs_Fnat247_4097_le {σ : ℝ} (hσ : 1 / 2 ≤ σ) (t : ℝ) :
    |Fnat247 σ t 4097| ≤ 1 / 64 := by
  have hpow : (((4097 : ℕ)) : ℝ) ^ (-σ) ≤ 1 / 64 := by
    have h1 : (((4097 : ℕ)) : ℝ) ^ (-σ) ≤ ((4096 : ℕ) : ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by norm_num) (by linarith)
    have h2 : ((4096 : ℕ) : ℝ) ^ (-σ) ≤ ((4096 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h3 : ((4096 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 64 := by
      rw [show (-(1 / 2 : ℝ)) = -(1 / 2) by ring, Real.rpow_neg (by norm_num),
        ← Real.sqrt_eq_rpow, show ((4096 : ℕ) : ℝ) = 64 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num
    exact h1.trans (h2.trans h3.le)
  have hcos : |Real.cos (t * Real.log (((4097 : ℕ)) : ℝ))| ≤ 1 := Real.abs_cos_le_one _
  have habs : |Fnat247 σ t 4097| =
      (((4097 : ℕ)) : ℝ) ^ (-σ) * |Real.cos (t * Real.log (((4097 : ℕ)) : ℝ))| := by
    rw [Fnat247, fSigma247, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
  rw [habs]
  calc (((4097 : ℕ)) : ℝ) ^ (-σ) *
        |Real.cos (t * Real.log (((4097 : ℕ)) : ℝ))|
      ≤ (1 / 64) * 1 :=
        mul_le_mul hpow hcos (abs_nonneg _) (by norm_num)
    _ = 1 / 64 := by ring

/-- **Split of the second-difference sum:** `∑_{k<2048} D_{2k+1}
= (D_1 + D_3) + ∑_{k<2046} D_{2k+5}`. -/
theorem sum_D_split247 (σ t : ℝ) :
    ∑ k ∈ Finset.range 2048, Dnat247 σ t (2 * k + 1) =
      (Dnat247 σ t 1 + Dnat247 σ t 3) +
        ∑ k ∈ Finset.range 2046, Dnat247 σ t (2 * k + 5) := by
  have h2 : (∑ x ∈ Finset.range 2046, Dnat247 σ t (2 * (2 + x) + 1)) =
      ∑ k ∈ Finset.range 2046, Dnat247 σ t (2 * k + 5) :=
    Finset.sum_congr rfl fun k _ => by
      rw [show 2 * (2 + k) + 1 = 2 * k + 5 by ring]
  have h1 : (∑ x ∈ Finset.range 2, Dnat247 σ t (2 * x + 1)) =
      Dnat247 σ t 1 + Dnat247 σ t 3 := by
    simp [Finset.sum_range_succ]
  rw [show 2048 = 2 + 2046 by norm_num, Finset.sum_range_add, h2, h1]

/-- **`Dsum247` is the Phase 244 core:** `D_1 + D_3 = DsumSigmaCore σ t`
(the exact expansion, using `4^{-σ} = (2^{-σ})²` and `log 4 = 2 log 2`). -/
theorem Dsum247_eq_DsumSigmaCore (σ t : ℝ) : Dsum247 σ t = DsumSigmaCore σ t := by
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have h22 : t * Real.log 4 = 2 * (t * Real.log 2) := by rw [hlog4]; ring
  simp only [Dsum247, Dnat247, Fnat247, fSigma247, DsumSigmaCore, theta244, y3_244, y5_244]
  push_cast
  rw [Real.log_one, mul_zero, Real.cos_zero, Real.one_rpow, h22, four_rpow_eq_A_sq]
  ring

/-! ## 6. Assembly: the `2048`-pair real part from the second-difference bound -/

/-- **Assembly at general `σ`:** if `D_1 + D_3 ≥ -15/64` (and `|t| ≤ 2`), then
`Re ∑_{k<2048} P_k ≥ 1/5`. Indeed
`2 Re ∑ = (F(1) - F(4097)) + (D_1 + D_3) + ∑_{k<2046} D_{2k+5}
≥ 63/64 - 15/64 - 7/20 = 2/5`. -/
theorem partialReSigma247_of_Dsum {σ t : ℝ} (hσ : σ ∈ Set.Icc (1 / 2 : ℝ) 1)
    (ht : |t| ≤ 2) (hD : -(15 / 64 : ℝ) ≤ Dsum247 σ t) :
    (1 / 5 : ℝ) ≤
      (∑ k ∈ Finset.range 2048, etaPair203 ((σ : ℂ) + (t : ℂ) * Complex.I) k).re := by
  obtain ⟨hσ1, hσ2⟩ := hσ
  have hσ0 : (0 : ℝ) < σ := by linarith
  have hS : (∑ k ∈ Finset.range 2048, etaPair203 ((σ : ℂ) + (t : ℂ) * Complex.I) k).re =
      ∑ k ∈ Finset.range 2048,
        (Fnat247 σ t (2 * k + 1) - Fnat247 σ t (2 * k + 2)) := by
    rw [sum_re_eq247 σ t hσ0]
  have htail : -(7 / 20 : ℝ) ≤ ∑ k ∈ Finset.range 2046, Dnat247 σ t (2 * k + 5) :=
    (abs_le.mp (tail_D_abs_sum_le247 hσ1 hσ2 ht)).1
  have hD' : -(15 / 64 : ℝ) ≤ Dnat247 σ t 1 + Dnat247 σ t 3 := hD
  have hf1 : Fnat247 σ t 1 = 1 := Fnat247_one σ t
  have hf4097 : |Fnat247 σ t 4097| ≤ 1 / 64 := abs_Fnat247_4097_le hσ1 t
  have h2S : (2 / 5 : ℝ) ≤
      2 * ∑ k ∈ Finset.range 2048,
        (Fnat247 σ t (2 * k + 1) - Fnat247 σ t (2 * k + 2)) := by
    rw [pair_identity247 σ t 2048, sum_D_split247 σ t]
    push_cast at hf1 hf4097 ⊢
    have h1 : (63 / 64 : ℝ) ≤ Fnat247 σ t 1 - Fnat247 σ t 4097 := by
      have h := abs_le.mp hf4097
      linarith [h.2, hf1]
    have h2 : (2 / 5 : ℝ) = 63 / 64 + (-(15 / 64) + -(7 / 20)) := by norm_num
    linarith [h1, hD', htail, h2]
  rw [hS]
  linarith [h2S]

/-! ## 7. The top segment `[1/2,1] × {2}`: `Re η ≥ 1/100` -/

/-- **Top segment real-part bound:** `1/100 ≤ (η(σ + 2i)).re` for `σ ∈ [1/2,1]`.

The partial sum is `≥ 1/5` (`partialReSigma247_of_Dsum` with the Phase 246 input
`DsumSigmaCore_lower246` at `t = 2`), the `2048`-pair tail is
`≤ ‖s‖·4096^{-σ}/σ ≤ √5/32`, and `1/5 - √5/32 ≥ 1/100`. -/
theorem re_eta_ge_segment247 (σ : ℝ) (hσ : σ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    (1 / 100 : ℝ) ≤ (dirichletEta ((σ : ℂ) + 2 * Complex.I)).re := by
  obtain ⟨hσ1, hσ2⟩ := hσ
  have hσ0 : (0 : ℝ) ≤ σ := by linarith
  have ht : |(2 : ℝ)| ≤ 2 := by norm_num
  have hDsum : -(15 / 64 : ℝ) ≤ Dsum247 σ 2 := by
    rw [Dsum247_eq_DsumSigmaCore]
    exact DsumSigmaCore_lower246 σ ⟨hσ1, hσ2⟩ 2 ⟨by norm_num, le_rfl⟩
  have hpart := partialReSigma247_of_Dsum ⟨hσ1, hσ2⟩ ht hDsum
  push_cast at hpart
  have htail := norm_dirichletEta_tail_le205' σ 2 hσ1 (K := 2048) (by norm_num)
  norm_num at htail
  have hnorm : ‖((σ : ℂ) + 2 * Complex.I)‖ ≤ Real.sqrt 5 := by
    have hsq : ‖((σ : ℂ) + 2 * Complex.I)‖ ^ 2 = σ ^ 2 + 4 := by
      rw [Complex.sq_norm]
      simp [Complex.normSq_apply]
      ring
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hσsq : σ ^ 2 ≤ 1 := by nlinarith [hσ2, hσ0]
    have hle : ‖((σ : ℂ) + 2 * Complex.I)‖ ^ 2 ≤ Real.sqrt 5 ^ 2 := by
      rw [hsq, h5]
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg 5)
      (by norm_num : (2 : ℕ) ≠ 0)).mp hle
  have hpow : (4096 : ℝ) ^ (-σ) ≤ 1 / 64 := by
    have h1 : (4096 : ℝ) ^ (-σ) ≤ (4096 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (4096 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 64 := by
      rw [show (-(1 / 2 : ℝ)) = -(1 / 2) by ring, Real.rpow_neg (by norm_num),
        ← Real.sqrt_eq_rpow, show (4096 : ℝ) = 64 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num
    linarith [h1, h2.le]
  have hinv : 1 / σ ≤ 2 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < σ)]
    linarith
  have htail2 : ‖dirichletEta ((σ : ℂ) + 2 * Complex.I) -
      ∑ k ∈ Finset.range 2048, etaPair203 ((σ : ℂ) + 2 * Complex.I) k‖ ≤
      Real.sqrt 5 / 32 := by
    refine htail.trans ?_
    have hspos : (0 : ℝ) < σ := by linarith
    calc ‖((σ : ℂ) + 2 * Complex.I)‖ * (4096 : ℝ) ^ (-σ) / σ
        = ‖((σ : ℂ) + 2 * Complex.I)‖ * ((4096 : ℝ) ^ (-σ) * (1 / σ)) := by ring
      _ ≤ Real.sqrt 5 * ((1 / 64) * 2) := by
          refine mul_le_mul hnorm ?_ (by positivity) (Real.sqrt_nonneg _)
          exact mul_le_mul hpow hinv (le_of_lt (one_div_pos.mpr hspos)) (by norm_num)
      _ = Real.sqrt 5 / 32 := by ring
  have hre : (dirichletEta ((σ : ℂ) + 2 * Complex.I)).re =
      (∑ k ∈ Finset.range 2048, etaPair203 ((σ : ℂ) + 2 * Complex.I) k).re +
        (dirichletEta ((σ : ℂ) + 2 * Complex.I) -
          ∑ k ∈ Finset.range 2048, etaPair203 ((σ : ℂ) + 2 * Complex.I) k).re := by
    rw [← Complex.add_re]
    ring
  have htail_re : -(Real.sqrt 5 / 32) ≤
      (dirichletEta ((σ : ℂ) + 2 * Complex.I) -
        ∑ k ∈ Finset.range 2048, etaPair203 ((σ : ℂ) + 2 * Complex.I) k).re := by
    have h1 := Complex.abs_re_le_norm (dirichletEta ((σ : ℂ) + 2 * Complex.I) -
      ∑ k ∈ Finset.range 2048, etaPair203 ((σ : ℂ) + 2 * Complex.I) k)
    have h2 := abs_le.mp (h1.trans htail2)
    exact h2.1
  have hsq5 : Real.sqrt 5 ≤ 5 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 5, h5]
  rw [hre]
  linarith [hpart, htail_re, hsq5]

/-! ## 8. The max-modulus step: frontier real-part bounds imply `EtaRemaining238` -/

/-- The rectangle `(1/2, 3/2) × (3/4, 2)` in the complex plane. -/
def rect247 : Set ℂ := Set.Ioo (1 / 2 : ℝ) (3 / 2) ×ℂ Set.Ioo (3 / 4 : ℝ) 2

/-- The frontier real-part lower bound for `η` on `rect247`. -/
def FrontierRe247 : Prop :=
  ∀ z ∈ frontier rect247, (1 / 100 : ℝ) ≤ (dirichletEta z).re

/-- The closure of `rect247` is the closed rectangle `[1/2, 3/2] × [3/4, 2]`. -/
theorem closure_rect247 :
    closure rect247 = Set.Icc (1 / 2 : ℝ) (3 / 2) ×ℂ Set.Icc (3 / 4 : ℝ) 2 := by
  rw [rect247, Complex.closure_reProdIm, closure_Ioo (by norm_num),
    closure_Ioo (by norm_num)]

/-- `rect247` is bounded. -/
theorem isBounded_rect247 : Bornology.IsBounded rect247 :=
  (Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _)

/-- Every point of `rect247` has positive real part. -/
theorem pos_re_of_mem_rect247 {z : ℂ} (hz : z ∈ rect247) : 0 < z.re := by
  rw [rect247, Complex.mem_reProdIm] at hz
  linarith [hz.1.1]

/-- **Positive-imaginary half of the max-modulus step:** for `1/2 ≤ Re ≤ 1`,
`0 < Im ≤ 2`, `Im > 3/4`, `η` is non-zero, provided `Re η ≥ 1/100` on the
frontier of `rect247`.

If `η z = 0` then `‖exp (-η z)‖ = 1`; but `w ↦ exp (-η w)` is differentiable on
`rect247` and continuous on its closure, and on the frontier
`‖exp (-η w)‖ = exp (-Re η w) ≤ exp (-1/100) < 1`, so the maximum modulus
principle bounds it by `exp (-1/100) < 1` on the closure. -/
theorem etaRemaining238_pos_im247 (hfront : FrontierRe247) :
    ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 1 → 0 < z.im → z.im ≤ 2 → 3 / 4 < z.im →
      dirichletEta z ≠ 0 := by
  intro z hz1 hz2 hzpos hzle hz34
  have hzmem : z ∈ closure rect247 := by
    rw [closure_rect247, Complex.mem_reProdIm]
    exact ⟨⟨hz1, by linarith⟩, ⟨hz34.le, hzle⟩⟩
  have hbound : ‖Complex.exp (-(dirichletEta z))‖ ≤ Real.exp (-(1 / 100)) := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun w : ℂ =>
      Complex.exp (-(dirichletEta w))) isBounded_rect247 ?_ ?_ hzmem
    · refine DifferentiableOn.diffContOnCl ?_
      have hsub : closure rect247 ⊆ {w : ℂ | 0 < w.re} := by
        intro w hw
        rw [closure_rect247, Complex.mem_reProdIm] at hw
        exact show 0 < w.re by linarith [hw.1.1]
      exact Complex.differentiable_exp.comp_differentiableOn
        (differentiableOn_dirichletEta.mono hsub).neg
    · intro w hw
      rw [Complex.norm_exp]
      simp only [Complex.neg_re]
      exact Real.exp_le_exp.mpr (by linarith [hfront w hw])
  intro h0
  have hone : ‖Complex.exp (-(dirichletEta z))‖ = 1 := by
    rw [h0, neg_zero, Complex.exp_zero, norm_one]
  rw [hone] at hbound
  have hlt : Real.exp (-(1 / 100)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-- **Max-modulus step:** if `Re η ≥ 1/100` on the frontier of
`(1/2, 3/2) × (3/4, 2)`, then `η` is non-zero on the remaining band
`[1/2, 1] × [3/4, 2]` (both signs of the imaginary part, by conjugation
symmetry `η(conj s) = conj (η s)`). -/
theorem etaRemaining238_of_frontierRe247 (hfront : FrontierRe247) :
    EtaRemaining238 := by
  intro s hs1 hs2 him him34 hsne
  have hsre : 0 < s.re := by linarith
  rcases le_or_gt 0 s.im with hpos | hneg
  · have him34' : 3 / 4 < s.im := by rwa [abs_of_nonneg hpos] at him34
    have him' : s.im ≤ 2 := by rwa [abs_of_nonneg hpos] at him
    exact etaRemaining238_pos_im247 hfront s hs1 hs2 (by linarith) him' him34'
  · have hconjpos : 0 < (star s).im := by
      rw [Complex.star_def]
      simp only [Complex.conj_im]
      linarith
    have hconj34 : 3 / 4 < (star s).im := by
      rw [Complex.star_def]
      simp only [Complex.conj_im]
      rwa [abs_of_neg hneg] at him34
    have hconjle : (star s).im ≤ 2 := by
      rw [Complex.star_def]
      simp only [Complex.conj_im]
      have h := abs_le.mp him
      linarith [h.1]
    have hne := etaRemaining238_pos_im247 hfront (star s) (by simpa using hs1)
      (by simpa using hs2) hconjpos hconjle hconj34
    intro h0
    exact hne (by rw [dirichletEta_conj237 hsre, h0, star_zero])

/-! ## 9. Frontier segment bounds -/

/-- **Segment real-part bound at general `t ∈ [3/4, 2]`:** `1/100 ≤ (η(σ+it)).re`
for `σ ∈ [1/2, 1]`.  This is `re_eta_ge_segment247` with the Phase 246 input
`DsumSigmaCore_lower246` used on its full range `t ∈ [3/4, 2]`. -/
theorem re_eta_ge_segment247' {σ t : ℝ} (hσ : σ ∈ Set.Icc (1 / 2 : ℝ) 1)
    (ht : t ∈ Set.Icc (3 / 4 : ℝ) 2) :
    (1 / 100 : ℝ) ≤ (dirichletEta ((σ : ℂ) + (t : ℂ) * Complex.I)).re := by
  obtain ⟨hσ1, hσ2⟩ := hσ
  obtain ⟨ht1, ht2⟩ := ht
  have hσ0 : (0 : ℝ) ≤ σ := by linarith
  have htabs : |t| ≤ 2 := abs_le.mpr ⟨by linarith, ht2⟩
  have hDsum : -(15 / 64 : ℝ) ≤ Dsum247 σ t := by
    rw [Dsum247_eq_DsumSigmaCore]
    exact DsumSigmaCore_lower246 σ ⟨hσ1, hσ2⟩ t ⟨ht1, ht2⟩
  have hpart := partialReSigma247_of_Dsum ⟨hσ1, hσ2⟩ htabs hDsum
  have htail := norm_dirichletEta_tail_le205' σ t hσ1 (K := 2048) (by norm_num)
  norm_num at htail
  have hnorm : ‖((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Real.sqrt 5 := by
    have hsq : ‖((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 = σ ^ 2 + t ^ 2 := by
      rw [Complex.sq_norm]
      simp [Complex.normSq_apply]
      ring
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hσsq : σ ^ 2 ≤ 1 := by nlinarith [hσ2, hσ0]
    have htsq : t ^ 2 ≤ 4 := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 - t by linarith)
        (show (0 : ℝ) ≤ 2 + t by linarith)]
    have hle : ‖((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤ Real.sqrt 5 ^ 2 := by
      rw [hsq, h5]
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg 5)
      (by norm_num : (2 : ℕ) ≠ 0)).mp hle
  have hpow : (4096 : ℝ) ^ (-σ) ≤ 1 / 64 := by
    have h1 : (4096 : ℝ) ^ (-σ) ≤ (4096 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (4096 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 64 := by
      rw [show (-(1 / 2 : ℝ)) = -(1 / 2) by ring, Real.rpow_neg (by norm_num),
        ← Real.sqrt_eq_rpow, show (4096 : ℝ) = 64 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num
    linarith [h1, h2.le]
  have hinv : 1 / σ ≤ 2 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < σ)]
    linarith
  have htail2 : ‖dirichletEta ((σ : ℂ) + (t : ℂ) * Complex.I) -
      ∑ k ∈ Finset.range 2048, etaPair203 ((σ : ℂ) + (t : ℂ) * Complex.I) k‖ ≤
      Real.sqrt 5 / 32 := by
    refine htail.trans ?_
    have hspos : (0 : ℝ) < σ := by linarith
    calc ‖((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (4096 : ℝ) ^ (-σ) / σ
        = ‖((σ : ℂ) + (t : ℂ) * Complex.I)‖ * ((4096 : ℝ) ^ (-σ) * (1 / σ)) := by
          ring
      _ ≤ Real.sqrt 5 * ((1 / 64) * 2) := by
          refine mul_le_mul hnorm ?_ (by positivity) (Real.sqrt_nonneg _)
          exact mul_le_mul hpow hinv (le_of_lt (one_div_pos.mpr hspos)) (by norm_num)
      _ = Real.sqrt 5 / 32 := by ring
  have hre : (dirichletEta ((σ : ℂ) + (t : ℂ) * Complex.I)).re =
      (∑ k ∈ Finset.range 2048, etaPair203 ((σ : ℂ) + (t : ℂ) * Complex.I) k).re +
        (dirichletEta ((σ : ℂ) + (t : ℂ) * Complex.I) -
          ∑ k ∈ Finset.range 2048,
            etaPair203 ((σ : ℂ) + (t : ℂ) * Complex.I) k).re := by
    rw [← Complex.add_re]
    ring
  have htail_re : -(Real.sqrt 5 / 32) ≤
      (dirichletEta ((σ : ℂ) + (t : ℂ) * Complex.I) -
        ∑ k ∈ Finset.range 2048,
          etaPair203 ((σ : ℂ) + (t : ℂ) * Complex.I) k).re := by
    have h1 := Complex.abs_re_le_norm (dirichletEta ((σ : ℂ) + (t : ℂ) * Complex.I) -
      ∑ k ∈ Finset.range 2048, etaPair203 ((σ : ℂ) + (t : ℂ) * Complex.I) k)
    have h2 := abs_le.mp (h1.trans htail2)
    exact h2.1
  have hsq5 : Real.sqrt 5 ≤ 5 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 5, h5]
  rw [hre]
  linarith [hpart, htail_re, hsq5]

/-! ### Real-part wraps of the Phase 208 strip certificates -/

/-- **Real-part bound on the lower `σ`-strip from a Phase 208 certificate:**
for `1 ≤ Re z ≤ 5/4`, `Im z ∈ T`, `‖z‖ ≤ B`, if the `K = 2` enclosure's real
lower endpoint on `[1, 5/4] × T` is at least `1/20`, then `Re η(z) ≥ 1/20`. -/
theorem re_eta_ge_S1_of_cert (T : RatInterval) (B : ℚ) (hB0 : 0 ≤ B)
    (hcert : (1 / 20 : ℚ) ≤
      (etaEnclosure208 boxS207 T (cpowExpBox208_fst_bounds_S1 T) (B / 4)
        (by linarith)).1.lo)
    {z : ℂ} (hσ1 : (1 : ℝ) ≤ z.re) (hσ2 : z.re ≤ 5 / 4) (ht : T.Mem z.im)
    (hB : ‖z‖ ≤ (B : ℝ)) : (1 / 20 : ℝ) ≤ (dirichletEta z).re := by
  have hτ : (0 : ℚ) ≤ B / 4 := by linarith
  have htail : ‖dirichletEta z - ∑ k ∈ Finset.range 2, etaPair203 z k‖ ≤
      ((B / 4 : ℚ) : ℝ) := by
    have h := tail_le208_lo hσ1 hB (by exact_mod_cast hB0)
    push_cast
    exact h
  have hmem := (mem_etaEnclosure208 boxS207 T (cpowExpBox208_fst_bounds_S1 T) (B / 4) hτ z
    (by
      constructor
      · rw [boxS207_lo]; exact hσ1
      · rw [boxS207_hi]; exact hσ2) ht htail).1
  have hlo : (1 / 20 : ℝ) ≤
      ((etaEnclosure208 boxS207 T (cpowExpBox208_fst_bounds_S1 T) (B / 4) hτ).1.lo : ℝ) := by
    have h1 : ((1 / 20 : ℚ) : ℝ) ≤
        ((etaEnclosure208 boxS207 T (cpowExpBox208_fst_bounds_S1 T) (B / 4) hτ).1.lo : ℝ) :=
      Rat.cast_le.mpr hcert
    norm_num at h1
    exact h1
  linarith [hmem.1, hlo]

/-- **Real-part bound on the upper `σ`-strip from a Phase 208 certificate:**
for `5/4 ≤ Re z ≤ 3/2`, `Im z ∈ T`, `‖z‖ ≤ B`, if the `K = 2` enclosure's real
lower endpoint on `[5/4, 3/2] × T` is at least `1/20`, then `Re η(z) ≥ 1/20`. -/
theorem re_eta_ge_S2_of_cert (T : RatInterval) (B : ℚ) (hB0 : 0 ≤ B)
    (hcert : (1 / 20 : ℚ) ≤
      (etaEnclosure208 boxS208hi T (cpowExpBox208_fst_bounds_S2 T) (4 * B / 25)
        (by linarith)).1.lo)
    {z : ℂ} (hσ1 : (5 / 4 : ℝ) ≤ z.re) (hσ2 : z.re ≤ 3 / 2) (ht : T.Mem z.im)
    (hB : ‖z‖ ≤ (B : ℝ)) : (1 / 20 : ℝ) ≤ (dirichletEta z).re := by
  have hτ : (0 : ℚ) ≤ 4 * B / 25 := by linarith
  have htail : ‖dirichletEta z - ∑ k ∈ Finset.range 2, etaPair203 z k‖ ≤
      ((4 * B / 25 : ℚ) : ℝ) := by
    have h := tail_le208_hi hσ1 hB (by exact_mod_cast hB0)
    push_cast
    linarith
  have hmem := (mem_etaEnclosure208 boxS208hi T (cpowExpBox208_fst_bounds_S2 T) (4 * B / 25) hτ z
    (by
      constructor
      · rw [boxS208hi_lo]; exact hσ1
      · rw [boxS208hi_hi]; exact hσ2) ht htail).1
  have hlo : (1 / 20 : ℝ) ≤
      ((etaEnclosure208 boxS208hi T (cpowExpBox208_fst_bounds_S2 T) (4 * B / 25) hτ).1.lo : ℝ) := by
    have h1 : ((1 / 20 : ℚ) : ℝ) ≤
        ((etaEnclosure208 boxS208hi T (cpowExpBox208_fst_bounds_S2 T) (4 * B / 25) hτ).1.lo : ℝ) :=
      Rat.cast_le.mpr hcert
    norm_num at h1
    exact h1
  linarith [hmem.1, hlo]

/-! ### The six frontier segments -/

/-- **Left edge** `{1/2} × [3/4, 2]`: `Re η ≥ 1/100`, from the critical-line
partial sum bound (`partialReHalf232`) and the `K = 2048` tail
(`tail_half_2048_231`): `1/5 - 3/32 = 17/160 ≥ 1/100`. -/
theorem re_eta_leftEdge247 {z : ℂ} (hz : z.re = 1 / 2)
    (ht : z.im ∈ Set.Icc (3 / 4 : ℝ) 2) :
    (1 / 100 : ℝ) ≤ (dirichletEta z).re := by
  have htabs : |z.im| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  have hz' : z = ((z.re : ℝ) : ℂ) + ((z.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have hz'' : z = halfLine231 z.im := by
    rw [hz', hz]
    simp [halfLine231]
  rw [hz'']
  have hpart := partialReHalf232 z.im htabs
  have htail := tail_half_2048_231 htabs
  have hre : (dirichletEta (halfLine231 z.im)).re =
      (∑ k ∈ Finset.range 2048, etaPair203 (halfLine231 z.im) k).re +
        (dirichletEta (halfLine231 z.im) -
          ∑ k ∈ Finset.range 2048, etaPair203 (halfLine231 z.im) k).re := by
    rw [← Complex.add_re]
    ring
  have htail_re : -(3 / 32 : ℝ) ≤
      (dirichletEta (halfLine231 z.im) -
        ∑ k ∈ Finset.range 2048, etaPair203 (halfLine231 z.im) k).re := by
    have h1 := Complex.abs_re_le_norm (dirichletEta (halfLine231 z.im) -
      ∑ k ∈ Finset.range 2048, etaPair203 (halfLine231 z.im) k)
    have h2 := abs_le.mp (h1.trans htail)
    exact h2.1
  rw [hre]
  linarith [hpart, htail_re]

/-- **Bottom edge, lower half** `[1/2, 1] × {3/4}`: the general-`t` segment
bound `re_eta_ge_segment247'` at `t = 3/4`. -/
theorem re_eta_bottom_lo247 {z : ℂ} (hz : z.im = 3 / 4)
    (hσ : z.re ∈ Set.Icc (1 / 2 : ℝ) 1) :
    (1 / 100 : ℝ) ≤ (dirichletEta z).re := by
  have hz' : z = ((z.re : ℝ) : ℂ) + ((3 / 4 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hz]
  rw [hz']
  exact re_eta_ge_segment247' hσ ⟨by norm_num, by norm_num⟩

/-- **Top edge, lower half** `[1/2, 1] × {2}`: the σ-generic segment bound
`re_eta_ge_segment247`. -/
theorem re_eta_top_lo247 {z : ℂ} (hz : z.im = 2)
    (hσ : z.re ∈ Set.Icc (1 / 2 : ℝ) 1) :
    (1 / 100 : ℝ) ≤ (dirichletEta z).re := by
  have hz' : z = ((z.re : ℝ) : ℂ) + (2 : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hz]
  rw [hz']
  exact re_eta_ge_segment247 z.re hσ

/-- **Bottom edge, upper half** `[1, 3/2] × {3/4}`: Phase 208 certificates
`S1` strip `j = 3` (for `σ ≤ 5/4`) and `S2` strip `j = 1` (for `σ ≥ 5/4`). -/
theorem re_eta_bottom_hi247 {z : ℂ} (hz : z.im = 3 / 4)
    (hσ : z.re ∈ Set.Icc (1 : ℝ) (3 / 2)) :
    (1 / 100 : ℝ) ≤ (dirichletEta z).re := by
  rcases le_or_gt z.re (5 / 4) with h | h
  · have h1 : (1 / 20 : ℝ) ≤ (dirichletEta z).re :=
      re_eta_ge_S1_of_cert (z := z) (T := stripT208 3) (B := 13 / 8) (by norm_num)
        etaEnclosure208_lo_S1_j3 (by linarith [hσ.1]) h
        (stripT208_mem (j := 3) (t := z.im) (by push_cast; rw [hz])
          (by push_cast; rw [hz]; norm_num))
        (by
          have hb := norm_le208_S1 (s := z) 1 (13 / 8 : ℝ) (by linarith [hσ.1]) h
            (by rw [hz]; norm_num) (by norm_num) (by norm_num)
          simpa using hb)
    linarith
  · have h1 : (1 / 20 : ℝ) ≤ (dirichletEta z).re :=
      re_eta_ge_S2_of_cert (z := z) (T := stripT207 1) (B := 15 / 8) (by norm_num)
        etaEnclosure208_lo_S2_j1 (by linarith) (by linarith [hσ.2])
        (stripT207_mem (j := 1) (t := z.im) (by push_cast; rw [hz]; norm_num)
          (by push_cast; rw [hz]; norm_num))
        (by
          have hb := norm_le208_S2 (s := z) 1 (15 / 8 : ℝ) (by linarith) (by linarith [hσ.2])
            (by rw [hz]; norm_num) (by norm_num) (by norm_num)
          simpa using hb)
    linarith

/-- **Top edge, upper half** `[1, 3/2] × {2}`: Phase 208 certificates
`S1` strip `j = 7` (for `σ ≤ 5/4`) and `S2` strip `j = 3` (for `σ ≥ 5/4`). -/
theorem re_eta_top_hi247 {z : ℂ} (hz : z.im = 2)
    (hσ : z.re ∈ Set.Icc (1 : ℝ) (3 / 2)) :
    (1 / 100 : ℝ) ≤ (dirichletEta z).re := by
  rcases le_or_gt z.re (5 / 4) with h | h
  · have h1 : (1 / 20 : ℝ) ≤ (dirichletEta z).re :=
      re_eta_ge_S1_of_cert (z := z) (T := stripT208 7) (B := 19 / 8) (by norm_num)
        etaEnclosure208_lo_S1_j7 (by linarith [hσ.1]) h
        (stripT208_mem (j := 7) (t := z.im) (by push_cast; rw [hz]; norm_num)
          (by push_cast; rw [hz]; norm_num))
        (by
          have hb := norm_le208_S1 (s := z) 2 (19 / 8 : ℝ) (by linarith [hσ.1]) h
            (by rw [hz]; norm_num) (by norm_num) (by norm_num)
          simpa using hb)
    linarith
  · have h1 : (1 / 20 : ℝ) ≤ (dirichletEta z).re :=
      re_eta_ge_S2_of_cert (z := z) (T := stripT207 3) (B := 5 / 2) (by norm_num)
        etaEnclosure208_lo_S2_j3 (by linarith) (by linarith [hσ.2])
        (stripT207_mem (j := 3) (t := z.im) (by push_cast; rw [hz]; norm_num)
          (by push_cast; rw [hz]; norm_num))
        (by
          have hb := norm_le208_S2 (s := z) 2 (5 / 2 : ℝ) (by linarith) (by linarith [hσ.2])
            (by rw [hz]; norm_num) (by norm_num) (by norm_num)
          simpa using hb)
    linarith

/-- **Right edge** `{3/2} × [3/4, 2]`: Phase 208 certificates `S2` strips
`j = 1, 2, 3`. -/
theorem re_eta_rightEdge247 {z : ℂ} (hz : z.re = 3 / 2)
    (ht : z.im ∈ Set.Icc (3 / 4 : ℝ) 2) :
    (1 / 100 : ℝ) ≤ (dirichletEta z).re := by
  rcases le_or_gt z.im 1 with h | h
  · have h1 : (1 / 20 : ℝ) ≤ (dirichletEta z).re :=
      re_eta_ge_S2_of_cert (z := z) (T := stripT207 1) (B := 15 / 8) (by norm_num)
        etaEnclosure208_lo_S2_j1 (by linarith) (by linarith)
        (stripT207_mem (j := 1) (t := z.im) (by push_cast; linarith [ht.1])
          (by push_cast; linarith))
        (by
          have hb := norm_le208_S2 (s := z) 1 (15 / 8 : ℝ) (by linarith) (by linarith)
            (abs_le.mpr ⟨by linarith [ht.1], by linarith⟩) (by norm_num) (by norm_num)
          simpa using hb)
    linarith
  · rcases le_or_gt z.im (3 / 2) with h2 | h2
    · have h1 : (1 / 20 : ℝ) ≤ (dirichletEta z).re :=
        re_eta_ge_S2_of_cert (z := z) (T := stripT207 2) (B := 17 / 8) (by norm_num)
          etaEnclosure208_lo_S2_j2 (by linarith) (by linarith)
          (stripT207_mem (j := 2) (t := z.im) (by push_cast; linarith)
            (by push_cast; linarith))
          (by
            have hb := norm_le208_S2 (s := z) (3 / 2) (17 / 8 : ℝ) (by linarith)
              (by linarith) (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num)
              (by norm_num)
            simpa using hb)
      linarith
    · have h1 : (1 / 20 : ℝ) ≤ (dirichletEta z).re :=
        re_eta_ge_S2_of_cert (z := z) (T := stripT207 3) (B := 5 / 2) (by norm_num)
          etaEnclosure208_lo_S2_j3 (by linarith) (by linarith)
          (stripT207_mem (j := 3) (t := z.im) (by push_cast; linarith)
            (by push_cast; linarith [ht.2]))
          (by
            have hb := norm_le208_S2 (s := z) 2 (5 / 2 : ℝ) (by linarith) (by linarith)
              (abs_le.mpr ⟨by linarith, by linarith [ht.2]⟩) (by norm_num) (by norm_num)
            simpa using hb)
      linarith

/-! ## 10. Assembly of the frontier bound and the main theorem -/

/-- The six frontier segment bounds, bundled: on every edge of the rectangle
`[1/2, 3/2] × [3/4, 2]` the real part of `η` is at least `1/100`. -/
def FrontierSegments247 : Prop :=
  (∀ z : ℂ, z.re = 1 / 2 → z.im ∈ Set.Icc (3 / 4 : ℝ) 2 →
    (1 / 100 : ℝ) ≤ (dirichletEta z).re) ∧
  (∀ z : ℂ, z.im = 3 / 4 → z.re ∈ Set.Icc (1 / 2 : ℝ) 1 →
    (1 / 100 : ℝ) ≤ (dirichletEta z).re) ∧
  (∀ z : ℂ, z.im = 2 → z.re ∈ Set.Icc (1 / 2 : ℝ) 1 →
    (1 / 100 : ℝ) ≤ (dirichletEta z).re) ∧
  (∀ z : ℂ, z.im = 3 / 4 → z.re ∈ Set.Icc (1 : ℝ) (3 / 2) →
    (1 / 100 : ℝ) ≤ (dirichletEta z).re) ∧
  (∀ z : ℂ, z.im = 2 → z.re ∈ Set.Icc (1 : ℝ) (3 / 2) →
    (1 / 100 : ℝ) ≤ (dirichletEta z).re) ∧
  (∀ z : ℂ, z.re = 3 / 2 → z.im ∈ Set.Icc (3 / 4 : ℝ) 2 →
    (1 / 100 : ℝ) ≤ (dirichletEta z).re)

/-- The six frontier segment theorems, bundled. -/
theorem frontierSegments247 : FrontierSegments247 :=
  ⟨fun _ hz ht => re_eta_leftEdge247 hz ht,
    fun _ hz hσ => re_eta_bottom_lo247 hz hσ,
    fun _ hz hσ => re_eta_top_lo247 hz hσ,
    fun _ hz hσ => re_eta_bottom_hi247 hz hσ,
    fun _ hz hσ => re_eta_top_hi247 hz hσ,
    fun _ hz ht => re_eta_rightEdge247 hz ht⟩

/-- **The six segments cover the frontier.**  By
`Complex.frontier_reProdIm`,
`frontier ((1/2,3/2) ×ℂ (3/4,2)) = [1/2,3/2] ×ℂ {3/4,2} ∪ {1/2,3/2} ×ℂ [3/4,2]`;
each edge is one of the six bundled segments (the horizontal edges split at
`Re = 1`). -/
theorem frontierRe247_of_segments (h : FrontierSegments247) : FrontierRe247 := by
  obtain ⟨hleft, hbotLo, htopLo, hbotHi, htopHi, hright⟩ := h
  intro z hz
  rw [rect247, Complex.frontier_reProdIm, closure_Ioo (by norm_num),
    closure_Ioo (by norm_num), frontier_Ioo (by norm_num), frontier_Ioo (by norm_num),
    Set.mem_union, Complex.mem_reProdIm, Complex.mem_reProdIm, Set.mem_Icc, Set.mem_Icc,
    Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hz
  rcases hz with ⟨hre, him | him⟩ | ⟨hre | hre, him⟩
  · rcases le_or_gt z.re 1 with h1 | h1
    · exact hbotLo z him ⟨hre.1, h1⟩
    · exact hbotHi z him ⟨h1.le, hre.2⟩
  · rcases le_or_gt z.re 1 with h1 | h1
    · exact htopLo z him ⟨hre.1, h1⟩
    · exact htopHi z him ⟨h1.le, hre.2⟩
  · exact hleft z hre him
  · exact hright z hre him

/-- **The frontier real-part bound is proved:**
`Re η ≥ 1/100` on `frontier ((1/2,3/2) ×ℂ (3/4,2))`. -/
theorem frontierRe247 : FrontierRe247 := frontierRe247_of_segments frontierSegments247

/-- **The remaining eta gap is closed:** `EtaRemaining238` by the max-modulus
step applied to the frontier bound. -/
theorem etaRemaining238_proved247 : EtaRemaining238 :=
  etaRemaining238_of_frontierRe247 frontierRe247

/-- **Corollary:** the compact strip `|Im s| ≤ 2`, `Re s ≥ 1/2` is zero-free
for `ζ` away from `s = 1` (`etaRemaining238_iff238`). -/
theorem smallStripZeroFree200_half247 : SmallStripZeroFree200 (1 / 2) :=
  etaRemaining238_iff238.mp etaRemaining238_proved247

/-- **Corollary:** the Phase 178 log-derivative input
`∃ Cpp Bs, SmallLogDerivHyp178 Cpp Bs`. -/
theorem exists_smallLogDerivHyp178_247 : ∃ Cpp Bs : ℝ, SmallLogDerivHyp178 Cpp Bs :=
  exists_smallLogDerivHyp178_of_etaRemaining238 etaRemaining238_proved247

end

end ProofGen.Erdos479
