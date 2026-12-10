module

public import ProofGen.Erdos479.Phase78Nonvanishing
public import Mathlib.NumberTheory.LSeries.SumCoeff
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Erdős Problem 479: Phase 79 — continuation of `ζ_K` from ideal-counting error

Phase 44 roadmap (ii): discharge `ZetaKContinuationHyp K` (Phase 77)
from a quantitative ideal-counting estimate with error exponent
`θ < 1`, by partial summation.  The counting estimate itself remains
a **named hypothesis** (`IdealCountingHyp K θ`, below); no theorem in
Mathlib supplies it:

*SCOUT REPORT (Mathlib, this phase).*  Mathlib has main-term-only
ideal counting: `NumberField.Ideal.tendsto_norm_le_div_atTop`
(`Mathlib/NumberTheory/NumberField/Ideal/Asymptotics.lean:151`) says
the number of integral ideals of norm `≤ s`, divided by `s`, tends to
the residue constant — an `o(x)` error, i.e. exponent `θ = 1`, which
does **not** suffice below.  There is no `countIdeals`/`idealCount`
counting-with-error-term API (grep over the Mathlib tree: no matches),
and `NumberField.dedekindZeta` has only the real-axis residue
(`tendsto_sub_one_mul_dedekindZeta_nhdsGT`).  So `IdealCountingHyp`
with `θ < 1` is **not** discharged here; it is the single remaining
named hypothesis (per field `K` and exponent `θ`).

*Route.*  Put `A(x) = Σ_{n ≤ x} a_n` (`a_n = idealCount K n`, the
ℂ-valued count of Phase 46) and `E(x) = A(x) − κx`.  Mathlib's
partial-summation identity `LSeries_eq_mul_integral`
(`Mathlib/NumberTheory/LSeries/SumCoeff.lean:137`) gives, for
`Re s > 1`, `ζ_K(s) = s ∫_1^∞ A(x) x^{−s−1} dx`.  Splitting
`A = κ·id + E` and using `∫_1^∞ x^{−s} dx = 1/(s−1)` gives
`ζ_K(s) = sκ/(s−1) + R̃(s)` with
`R̃(s) := s ∫_1^∞ E(x) x^{−s−1} dx`; note the factor `s` in `sκ/(s−1)`
(careless formulations drop it).  The hypothesis `|E(x)| ≤ C x^θ`
makes the `E`-integral absolutely convergent and holomorphic
(differentiation under the integral sign,
`hasDerivAt_integral_of_dominated_loc_of_deriv_le`, following the
pattern of Mathlib's Mellin-transform differentiability) on the open
half-plane `{Re s > θ} ⊇ {Re s ≥ 1}`.  Hence
`H(s) := sκ + (s−1) R̃(s)` is holomorphic on `{Re s > θ}`, agrees
with `(s−1)ζ_K(s)` for `Re s > 1`, and `H(1) = κ`: this is exactly
`IsZetaKRightExtension K H κ`.  Phase 78 then gives the PIT from
`IdealCountingHyp` alone.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology
open Filter
open MeasureTheory

variable (K : Type*) [Field K] [NumberField K]

/-- Real ideal-counting function: `idealCountReal K n = #{I : absNorm I = n}`
(as a real number; `idealCount K n` is its complex cast). -/
noncomputable def idealCountReal (n : ℕ) : ℝ :=
  (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ)

theorem idealCount_eq_ofReal (n : ℕ) :
    idealCount K n = ((idealCountReal K n : ℝ) : ℂ) := by
  unfold idealCount idealCountReal
  norm_cast

/-- Real summatory ideal-counting function
`A(x) = Σ_{1 ≤ n ≤ x} #{ideals of norm n}`. -/
noncomputable def idealSummatory (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, idealCountReal K n

/-- **Ideal-counting hypothesis with error exponent `θ`** (Phase 44,
OPEN): the summatory ideal count is `κx + O(x^θ)`.  This is the
single remaining named hypothesis of this phase; Mathlib's
main-term asymptotics give only `θ = 1` (see module header). -/
def IdealCountingHyp (θ : ℝ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
    |(idealSummatory K x) - κ * x| ≤ C * x ^ θ

/-- Complex summatory function `Σ_{1 ≤ n ≤ x} idealCount K n`, in the
exact shape consumed by Mathlib's `LSeries_eq_mul_integral`. -/
noncomputable def idealPartialSum (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, idealCount K n

theorem idealPartialSum_eq_ofReal (x : ℝ) :
    idealPartialSum K x = ((idealSummatory K x : ℝ) : ℂ) := by
  unfold idealPartialSum idealSummatory
  rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun n _ => idealCount_eq_ofReal K n

theorem idealSummatory_nonneg (x : ℝ) : 0 ≤ idealSummatory K x := by
  unfold idealSummatory idealCountReal
  exact Finset.sum_nonneg fun n _ => by positivity

/-- The counting error `E(x) = A(x) − κx`, complex-valued to match the
partial-summation integrand. -/
noncomputable def idealError (κ : ℝ) (x : ℝ) : ℂ :=
  idealPartialSum K x - (κ : ℂ) * (x : ℂ)

theorem idealError_eq_ofReal (κ : ℝ) (x : ℝ) :
    idealError K κ x = (((idealSummatory K x) - κ * x : ℝ) : ℂ) := by
  unfold idealError
  rw [idealPartialSum_eq_ofReal]
  push_cast
  ring

theorem norm_idealError (κ : ℝ) (x : ℝ) :
    ‖idealError K κ x‖ = |(idealSummatory K x) - κ * x| := by
  rw [idealError_eq_ofReal, Complex.norm_real, Real.norm_eq_abs]

/-- Local integrability of the summatory function on `Ici 1`, via
Mathlib's Abel-summation lemma `locallyIntegrableOn_mul_sum_Icc`. -/
theorem locallyIntegrableOn_idealPartialSum :
    LocallyIntegrableOn (idealPartialSum K) (Set.Ici 1) := by
  have h : LocallyIntegrableOn
      (fun t : ℝ => (1 : ℂ) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, idealCount K k) (Set.Ici 1) :=
    locallyIntegrableOn_mul_sum_Icc (idealCount K) zero_le_one
      (locallyIntegrableOn_const (1 : ℂ))
  have h' : LocallyIntegrableOn
      (fun t : ℝ => ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, idealCount K k) (Set.Ici 1) := by
    simpa using h
  exact h'

/-- Local integrability of the counting error on `Ici 1`. -/
theorem locallyIntegrableOn_idealError (κ : ℝ) :
    LocallyIntegrableOn (idealError K κ) (Set.Ici 1) := by
  have hsub : LocallyIntegrableOn
      (fun x : ℝ => idealPartialSum K x - (κ : ℂ) * (x : ℂ)) (Set.Ici 1) :=
    (locallyIntegrableOn_idealPartialSum K).sub
      (ContinuousOn.locallyIntegrableOn (by fun_prop) measurableSet_Ici)
  exact hsub

theorem aestronglyMeasurable_idealError (κ : ℝ) :
    AEStronglyMeasurable (idealError K κ) (MeasureTheory.volume.restrict (Set.Ioi 1)) :=
  ((locallyIntegrableOn_idealError K κ).mono_set Set.Ioi_subset_Ici_self).aestronglyMeasurable

/-- AEStronglyMeasurability of the complex power factor on `Ioi 1`. -/
theorem aestronglyMeasurable_cpow_Ioi (s : ℂ) :
    AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (-(s + 1)))
      (MeasureTheory.volume.restrict (Set.Ioi 1)) := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
  intro x hx
  exact (Complex.continuousAt_ofReal_cpow_const _ _
    (Or.inr (ne_of_gt (zero_lt_one.trans hx)))).continuousWithinAt

/-- For `x ≥ 1` and `ε > 0`, `log x ≤ x^ε / ε` (from `log y ≤ y`). -/
theorem log_le_rpow_div {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    Real.log x ≤ x ^ ε / ε := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have h1 : Real.log (x ^ ε) ≤ x ^ ε :=
    le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos ε)) (by
      linarith [(Real.rpow_pos_of_pos hxpos ε).le])
  rw [Real.log_rpow hxpos] at h1
  exact (le_div_iff₀ hε).mpr (by linarith)

/-- Absolute convergence of the error integrand for `Re s > θ`:
`‖E(x) x^{−s−1}‖ ≤ C x^{θ − Re s − 1}` on `Ioi 1`, integrable since
`θ − Re s − 1 < −1`. -/
theorem integrableOn_idealError_mul_cpow {κ θ C : ℝ} (_hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → ‖idealError K κ x‖ ≤ C * x ^ θ)
    {s : ℂ} (hs : θ < s.re) :
    IntegrableOn (fun x : ℝ => idealError K κ x * (x : ℂ) ^ (-(s + 1))) (Set.Ioi 1) := by
  have hg : IntegrableOn (fun x : ℝ => C * x ^ (θ - s.re - 1)) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul C
  refine Integrable.mono' hg
    ((aestronglyMeasurable_idealError K κ).mul (aestronglyMeasurable_cpow_Ioi s)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : (1 : ℝ) ≤ x := hx.le
  have hxpos : (0 : ℝ) < x := zero_lt_one.trans hx
  calc ‖idealError K κ x * (x : ℂ) ^ (-(s + 1))‖
      = ‖idealError K κ x‖ * x ^ (-(s.re + 1)) := by
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
        simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
    _ ≤ (C * x ^ θ) * x ^ (-(s.re + 1)) :=
        mul_le_mul_of_nonneg_right (hbound x hx1) (Real.rpow_nonneg hxpos.le _)
    _ = C * x ^ (θ - s.re - 1) := by
        rw [mul_assoc, ← Real.rpow_add hxpos]
        ring_nf

/-- **Differentiation under the integral sign for the error term**:
the integral `∫_1^∞ E(x) x^{−s−1} dx` is holomorphic at every `s`
with `Re s > θ` (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`
on `volume.restrict (Ioi 1)`, with dominating bound
`C' x^{−1−δ/2}` on the ball of radius `δ = (Re s₀ − θ)/2`). -/
theorem hasDerivAt_idealErrorIntegral {κ θ C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → ‖idealError K κ x‖ ≤ C * x ^ θ)
    {s₀ : ℂ} (hs₀ : θ < s₀.re) :
    HasDerivAt (fun s : ℂ => ∫ x in Set.Ioi 1, idealError K κ x * (x : ℂ) ^ (-(s + 1)))
      (∫ x in Set.Ioi 1,
        idealError K κ x * ((x : ℂ) ^ (-(s₀ + 1)) * (-((Real.log x : ℝ) : ℂ)))) s₀ := by
  set δ : ℝ := (s₀.re - θ) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hδeq : s₀.re - θ = 2 * δ := by rw [hδdef]; ring
  have hlog_ae : AEStronglyMeasurable (fun x : ℝ => -((Real.log x : ℝ) : ℂ))
      (volume.restrict (Set.Ioi 1)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply ContinuousOn.neg
    exact Complex.continuous_ofReal.comp_continuousOn
      (Real.continuousOn_log.mono fun x hx =>
        Set.mem_compl_singleton_iff.mpr (ne_of_gt (zero_lt_one.trans hx)))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi 1))
    (F := fun (s : ℂ) (x : ℝ) => idealError K κ x * (x : ℂ) ^ (-(s + 1)))
    (F' := fun (s : ℂ) (x : ℝ) =>
      idealError K κ x * ((x : ℂ) ^ (-(s + 1)) * (-((Real.log x : ℝ) : ℂ))))
    (bound := fun x : ℝ => (C * (2 / δ)) * x ^ (-1 - δ / 2))
    (Metric.ball_mem_nhds s₀ hδ) ?_ ?_ ?_ ?_ ?_ ?_).2
  · -- measurability of the integrand for `s` near `s₀`
    exact Eventually.of_forall fun s =>
      (aestronglyMeasurable_idealError K κ).mul (aestronglyMeasurable_cpow_Ioi s)
  · -- integrability at `s₀`
    exact integrableOn_idealError_mul_cpow K hC hbound hs₀
  · -- measurability of the derivative integrand at `s₀`
    exact (aestronglyMeasurable_idealError K κ).mul
      ((aestronglyMeasurable_cpow_Ioi s₀).mul hlog_ae)
  · -- locally uniform bound on the derivative integrand
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hsball
    have hx1 : (1 : ℝ) ≤ x := hx.le
    have hxpos : (0 : ℝ) < x := zero_lt_one.trans hx
    have hσ : s₀.re - δ ≤ s.re := by
      have hnorm : ‖s - s₀‖ < δ := by
        rw [Metric.mem_ball, dist_eq_norm] at hsball
        exact hsball
      have hre : (s₀ - s).re ≤ ‖s₀ - s‖ := Complex.re_le_norm _
      rw [Complex.sub_re, norm_sub_rev] at hre
      linarith
    have hlognn : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hnormF' : ‖idealError K κ x *
        ((x : ℂ) ^ (-(s + 1)) * (-((Real.log x : ℝ) : ℂ)))‖
        = ‖idealError K κ x‖ * (x ^ (-(s.re + 1)) * Real.log x) := by
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hxpos, norm_neg,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlognn]
      simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
    rw [hnormF']
    have hstep1 : ‖idealError K κ x‖ * (x ^ (-(s.re + 1)) * Real.log x)
        ≤ (C * x ^ θ) * (x ^ (-(s₀.re - δ + 1)) * Real.log x) := by
      have h1 : ‖idealError K κ x‖ * (x ^ (-(s.re + 1)) * Real.log x)
          ≤ (C * x ^ θ) * (x ^ (-(s.re + 1)) * Real.log x) :=
        mul_le_mul_of_nonneg_right (hbound x hx1)
          (mul_nonneg (Real.rpow_nonneg hxpos.le _) hlognn)
      refine h1.trans ?_
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC (Real.rpow_nonneg hxpos.le θ))
      apply mul_le_mul_of_nonneg_right _ hlognn
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hlog := log_le_rpow_div hx1 (show 0 < δ / 2 by linarith)
    have hstep2 : (C * x ^ θ) * (x ^ (-(s₀.re - δ + 1)) * Real.log x)
        ≤ (C * x ^ θ) * (x ^ (-(s₀.re - δ + 1)) * (x ^ (δ / 2) / (δ / 2))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hxpos.le _))
        (mul_nonneg hC (Real.rpow_nonneg hxpos.le θ))
    refine (hstep1.trans hstep2).trans (le_of_eq ?_)
    show (C * x ^ θ) * (x ^ (-(s₀.re - δ + 1)) * (x ^ (δ / 2) / (δ / 2)))
      = (C * (2 / δ)) * x ^ (-1 - δ / 2)
    have hexp : (-1 - δ / 2) = θ + (-(s₀.re - δ + 1)) + δ / 2 := by linarith
    rw [hexp, Real.rpow_add hxpos, Real.rpow_add hxpos]
    field_simp
  · -- integrability of the dominating bound
    exact (integrableOn_Ioi_rpow_of_lt (show (-1 - δ / 2 : ℝ) < -1 by linarith)
      zero_lt_one).const_mul _
  · -- pointwise derivative of the integrand
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s _
    have hxpos : (0 : ℝ) < x := zero_lt_one.trans hx
    have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hxpos.ne'
    have hpow : HasDerivAt (fun s : ℂ => (x : ℂ) ^ (-(s + 1)))
        ((x : ℂ) ^ (-(s + 1)) * (-((Real.log x : ℝ) : ℂ))) s := by
      have hexp : HasDerivAt (fun s : ℂ => -(s + 1)) (-1) s := by
        have h := ((hasDerivAt_id' s).add_const (1 : ℂ)).neg
        refine h.congr_of_eventuallyEq ?_
        exact Eventually.of_forall fun t => by simp
      have h := hexp.const_cpow (Or.inl hxne)
      convert h using 1
      rw [Complex.ofReal_log hxpos.le]
      ring
    exact hpow.const_mul _

open Asymptotics in
/-- The partial sums of `idealCount` are `O(n)` (in fact `O(n)` from
`A(n) ≤ κn + Cn^θ`), the hypothesis of Mathlib's
`LSeries_eq_mul_integral` at `r = 1`. -/
theorem isBigO_ideal_count_partialSum {κ θ C : ℝ} (hθ : θ ≤ 1) (_hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → |(idealSummatory K x) - κ * x| ≤ C * x ^ θ) :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, idealCount K k) =O[atTop]
      (fun n : ℕ => ((n : ℝ)) ^ (1 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨κ + C, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsum : (∑ k ∈ Finset.Icc 1 n, idealCount K k)
      = ((idealSummatory K (n : ℝ) : ℝ) : ℂ) := by
    have h := idealPartialSum_eq_ofReal K (n : ℝ)
    simpa [idealPartialSum] using h
  have hnorm : ‖∑ k ∈ Finset.Icc 1 n, idealCount K k‖ = idealSummatory K (n : ℝ) := by
    rw [hsum, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (idealSummatory_nonneg K _)]
  have hθle : ((n : ℝ)) ^ θ ≤ (n : ℝ) := by
    calc ((n : ℝ)) ^ θ ≤ ((n : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 hθ
      _ = (n : ℝ) := Real.rpow_one _
  have hAle : idealSummatory K (n : ℝ) ≤ κ * (n : ℝ) + C * ((n : ℝ)) ^ θ := by
    have h := hbound (n : ℝ) hn1
    have hle := le_trans (le_abs_self _) h
    linarith
  have hCθ : C * ((n : ℝ)) ^ θ ≤ C * (n : ℝ) := mul_le_mul_of_nonneg_left hθle hC
  rw [hnorm, Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg n)]
  linarith

/-- The remainder integral `R̃(s) = s ∫_1^∞ E(x) x^{−s−1} dx`. -/
noncomputable def zetaRemainder (κ : ℝ) (s : ℂ) : ℂ :=
  s * ∫ x in Set.Ioi 1, idealError K κ x * (x : ℂ) ^ (-(s + 1))

/-- The extension `H(s) = sκ + (s−1) R̃(s)` of `(s−1)ζ_K(s)`
(the factor `s` in `sκ` is essential: `ζ_K = sκ/(s−1) + R̃` on
`Re s > 1`).  The integral formula is meaningful for `Re s > θ`
under `IdealCountingHyp`; elsewhere junk, but all extension
properties only concern `{Re s ≥ 1}`. -/
noncomputable def zetaExtension (κ : ℝ) (s : ℂ) : ℂ :=
  s * (κ : ℂ) + (s - 1) * zetaRemainder K κ s

theorem cpow_mul_cpow {x : ℝ} (hx : 1 < x) (s : ℂ) :
    (x : ℂ) * (x : ℂ) ^ (-(s + 1)) = (x : ℂ) ^ (-s) := by
  have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hx).ne'
  calc (x : ℂ) * (x : ℂ) ^ (-(s + 1)) = (x : ℂ) ^ (1 : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
        rw [Complex.cpow_one]
    _ = (x : ℂ) ^ (-s) := by
        rw [← Complex.cpow_add _ _ hxne]
        congr 1
        ring

/-- **Partial summation identity**: for `Re s > 1`,
`ζ_K(s) = sκ/(s−1) + R̃(s)` (Mathlib's `LSeries_eq_mul_integral`
applied to `idealCount`, with the integral split as
`A = κ·id + E`). -/
theorem dedekindZeta_eq_add_zetaRemainder {κ θ C : ℝ} (hθ : θ < 1) (hκ : 0 ≤ κ)
    (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → |(idealSummatory K x) - κ * x| ≤ C * x ^ θ)
    {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta K s = s * (κ : ℂ) / (s - 1) + zetaRemainder K κ s := by
  have hboundNorm : ∀ x : ℝ, 1 ≤ x → ‖idealError K κ x‖ ≤ C * x ^ θ := by
    intro x hx
    rw [norm_idealError]
    exact hbound x hx
  have hs1ne : s - 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  have hζeq : NumberField.dedekindZeta K s = LSeries (idealCount K) s := rfl
  have hint := LSeries_eq_mul_integral (idealCount K) (r := 1) zero_le_one hs
    (lseriesSummable_idealCount K hs)
    (isBigO_ideal_count_partialSum K hθ.le hκ hC hbound)
  have hEint : IntegrableOn (fun x : ℝ => idealError K κ x * (x : ℂ) ^ (-(s + 1)))
      (Set.Ioi 1) :=
    integrableOn_idealError_mul_cpow K hC hboundNorm (hθ.trans hs)
  have hκint0 : IntegrableOn (fun x : ℝ => (κ : ℂ) * (x : ℂ) ^ (-s)) (Set.Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt (a := -s) (by rw [Complex.neg_re]; linarith)
      zero_lt_one).const_mul _
  have hκint : IntegrableOn (fun x : ℝ => ((κ : ℂ) * (x : ℂ)) * (x : ℂ) ^ (-(s + 1)))
      (Set.Ioi 1) := by
    refine hκint0.congr_fun (fun x hx => ?_) measurableSet_Ioi
    show (κ : ℂ) * (x : ℂ) ^ (-s) = ((κ : ℂ) * (x : ℂ)) * (x : ℂ) ^ (-(s + 1))
    rw [mul_assoc, cpow_mul_cpow (Set.mem_Ioi.mp hx)]
  have hIntκ : (∫ x : ℝ in Set.Ioi 1, ((κ : ℂ) * (x : ℂ)) * (x : ℂ) ^ (-(s + 1)))
      = (κ : ℂ) / (s - 1) := by
    have h1 : (∫ x : ℝ in Set.Ioi 1, ((κ : ℂ) * (x : ℂ)) * (x : ℂ) ^ (-(s + 1)))
        = ∫ x : ℝ in Set.Ioi 1, (κ : ℂ) * (x : ℂ) ^ (-s) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      show ((κ : ℂ) * (x : ℂ)) * (x : ℂ) ^ (-(s + 1)) = (κ : ℂ) * (x : ℂ) ^ (-s)
      rw [mul_assoc, cpow_mul_cpow (Set.mem_Ioi.mp hx)]
    rw [h1, integral_const_mul,
      integral_Ioi_cpow_of_lt (a := -s) (by rw [Complex.neg_re]; linarith) zero_lt_one]
    simp only [Complex.ofReal_one, Complex.one_cpow]
    rw [show (-s + 1 : ℂ) = -(s - 1) by ring, neg_div_neg_eq, mul_one_div]
  have hIntSplit : (∫ x in Set.Ioi 1, idealPartialSum K x * (x : ℂ) ^ (-(s + 1)))
      = (κ : ℂ) / (s - 1)
        + ∫ x in Set.Ioi 1, idealError K κ x * (x : ℂ) ^ (-(s + 1)) := by
    rw [← hIntκ, ← integral_add hκint hEint]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    unfold idealError
    ring
  rw [hζeq, hint]
  show s * (∫ x : ℝ in Set.Ioi 1, idealPartialSum K x * (x : ℂ) ^ (-(s + 1))) = _
  rw [hIntSplit]
  unfold zetaRemainder
  rw [mul_add]
  congr 1
  ring

/-- The extension agrees with `(s−1)ζ_K(s)` for `Re s > 1`. -/
theorem zetaExtension_eq {κ θ C : ℝ} (hθ : θ < 1) (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → |(idealSummatory K x) - κ * x| ≤ C * x ^ θ)
    {s : ℂ} (hs : 1 < s.re) :
    zetaExtension K κ s = (s - 1) * NumberField.dedekindZeta K s := by
  have hs1ne : s - 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  rw [dedekindZeta_eq_add_zetaRemainder K hθ hκ hC hbound hs]
  unfold zetaExtension
  field_simp

/-- `R̃` is differentiable at every `s` with `Re s > θ`. -/
theorem differentiableAt_zetaRemainder {κ θ C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → |(idealSummatory K x) - κ * x| ≤ C * x ^ θ)
    {s : ℂ} (hs : θ < s.re) :
    DifferentiableAt ℂ (zetaRemainder K κ) s := by
  have hboundNorm : ∀ x : ℝ, 1 ≤ x → ‖idealError K κ x‖ ≤ C * x ^ θ := by
    intro x hx
    rw [norm_idealError]
    exact hbound x hx
  have hI := (hasDerivAt_idealErrorIntegral K hC hboundNorm hs).differentiableAt
  show DifferentiableAt ℂ
    (fun s : ℂ => s * ∫ x in Set.Ioi 1, idealError K κ x * (x : ℂ) ^ (-(s + 1))) s
  exact differentiableAt_id.mul hI

/-- `H` is differentiable at every `s` with `Re s > θ`. -/
theorem differentiableAt_zetaExtension {κ θ C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → |(idealSummatory K x) - κ * x| ≤ C * x ^ θ)
    {s : ℂ} (hs : θ < s.re) :
    DifferentiableAt ℂ (zetaExtension K κ) s := by
  have hR := differentiableAt_zetaRemainder K hC hbound hs
  show DifferentiableAt ℂ
    (fun s : ℂ => s * (κ : ℂ) + (s - 1) * zetaRemainder K κ s) s
  exact ((differentiableAt_id.mul_const (κ : ℂ)).add
    ((differentiableAt_id.sub_const (1 : ℂ)).mul hR))

/-- **Extension from counting error**: under `|A(x) − κx| ≤ C x^θ`
with `θ < 1`, `κ > 0`, the function `H(s) = sκ + (s−1)R̃(s)` is an
`IsZetaKRightExtension` for `ζ_K` (Phase 77).  Holomorphicity on
the open half-plane `{Re s > θ}` gives continuity of `H` and of
`deriv H` on `{Re s ≥ 1}` via `DifferentiableOn.deriv`. -/
theorem isZetaKRightExtension_of_bound {κ θ C : ℝ} (hθ : θ < 1) (hκ : 0 < κ)
    (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → |(idealSummatory K x) - κ * x| ≤ C * x ^ θ) :
    IsZetaKRightExtension K (zetaExtension K κ) κ := by
  have hdiffU : DifferentiableOn ℂ (zetaExtension K κ) {s : ℂ | θ < s.re} :=
    fun s hs => (differentiableAt_zetaExtension K hC hbound hs).differentiableWithinAt
  have hopen : IsOpen {s : ℂ | θ < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hsub : {s : ℂ | 1 ≤ s.re} ⊆ {s : ℂ | θ < s.re} :=
    fun _ hs => hθ.trans_le hs
  refine ⟨fun s hs => zetaExtension_eq K hθ hκ.le hC hbound hs, ?_, ?_, ?_, ?_, hκ⟩
  · exact (hdiffU.mono hsub).continuousOn
  · exact fun s hs => differentiableAt_zetaExtension K hC hbound (hθ.trans_le hs)
  · exact ((hdiffU.deriv hopen).mono hsub).continuousOn
  · simp [zetaExtension]

/-- **Continuation from ideal-counting error** (headline, Phase 44
(ii)): `IdealCountingHyp K θ` with `θ < 1` implies
`ZetaKContinuationHyp K`.  `IdealCountingHyp` itself is the single
remaining named hypothesis (Mathlib has only the `θ = 1` main term). -/
theorem ZetaKContinuationHyp_of_idealCountingHyp {θ : ℝ} (hθ : θ < 1)
    (h : IdealCountingHyp K θ) : ZetaKContinuationHyp K := by
  obtain ⟨κ, hκ, C, hC, hbound⟩ := h
  exact ⟨zetaExtension K κ, κ, isZetaKRightExtension_of_bound K hθ hκ hC hbound⟩

/-- Continuation form with the error exponent existentially
quantified: `(∃ θ < 1, IdealCountingHyp K θ) → ZetaKContinuationHyp K`. -/
theorem ZetaKContinuationHyp_of_exists_idealCountingHyp
    (h : ∃ θ : ℝ, θ < 1 ∧ IdealCountingHyp K θ) : ZetaKContinuationHyp K := by
  obtain ⟨θ, hθ, hθhyp⟩ := h
  exact ZetaKContinuationHyp_of_idealCountingHyp K hθ hθhyp

/-- **PIT from ideal-counting error alone** (headline): chaining
Phase 79 continuation with Phase 78 nonvanishing (3-4-1),
`IdealCountingHyp K θ` (`θ < 1`) implies `PrimeIdealTheoremHyp K`. -/
theorem primeIdealTheoremHyp_of_idealCountingHyp {θ : ℝ} (hθ : θ < 1)
    (h : IdealCountingHyp K θ) : PrimeIdealTheoremHyp K :=
  primeIdealTheoremHyp_of_continuation K
    (ZetaKContinuationHyp_of_idealCountingHyp K hθ h)

/-- KMN specialization of PIT from ideal-counting error, in the exact
`@PrimeIdealTheoremHyp` binder form consumed by Phases 74–76. -/
theorem primeIdealTheoremHyp_KMN_of_idealCountingHyp
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} (hk : k ≠ 0) {θ : ℝ} (hθ : θ < 1)
    (h : @IdealCountingHyp (KMN m n k) _ (numberField_KMN hm hn hk) θ) :
    @PrimeIdealTheoremHyp (KMN m n k) _ (numberField_KMN hm hn hk) :=
  @primeIdealTheoremHyp_of_idealCountingHyp (KMN m n k) _
    (numberField_KMN hm hn hk) θ hθ h

end ProofGen.Erdos479
