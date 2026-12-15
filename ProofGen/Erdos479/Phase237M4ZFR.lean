module

public import ProofGen.Erdos479.Phase237EffectivePNT
public import ProofGen.Erdos479.Phase95SubfieldBridge
public import ProofGen.Erdos479.Phase232StitchZetaOmega
public import ProofGen.Erdos479.Phase237DedekindZFRThree
public import ProofGen.Erdos479.Phase230PsiKPerron

/-!
# Erdős Problem 479: Phase 237 (M4 ZFR) — the zero-free region for `M4` from the
# Artin factorization over `Fcyc = ℚ(ζ_{2ℓ})`

## Goal

`Phase237EffectivePNT.ZKRectM4Hyp237 ℓ k κ` is the named zero-free rectangle for
the `M4 ℓ k = ℚ(ζ_{2ℓ}, 4^{1/(2ℓ)})` continuation `H = zetaExtension (M4 ℓ k) κ`
(`ZKRectM4_237_of_zkRect_edge` then yields the prime-ideal theorem with
`li`-error at `M4`, conditional on it and on the Perron edge bound).  The plan
memo's recommendation is to discharge it by factoring `ζ_{M4}` over
`Fcyc = ℚ(ζ_{2ℓ})` into Hecke `L`-functions and assembling zero-free regions,
with `ℚ(ω)` (`Phase237DedekindPsiRate`, `Phase237DedekindZFRThree`) as the
template.  This file executes that plan as far as the tree allows.

## 1. The exact Artin factorization (named `Prop`, `M4ArtinFactorization237`)

`M4 ℓ k / Fcyc` is the Kummer extension `Fcyc(2^{1/ℓ})` (`4^{1/(2ℓ)} = 2^{1/ℓ}`),
cyclic of degree dividing the prime `ℓ`.  For a cyclic extension the Dedekind
zeta factors over the characters of the Galois group:

`ζ_{M4} = ζ_{Fcyc} · ∏_{χ ≠ 1} L(s, χ)`,  `ζ_{Fcyc} = ∏_{ψ mod 2ℓ} L(s, ψ)`,

where `χ` runs over the nontrivial Hecke characters of `Fcyc` (Dirichlet
characters composed with the norm, when the extension is abelian over `ℚ`), and
the second product is over the Dirichlet characters of `ℚ(ζ_{2ℓ})/ℚ`.  The tree
has the `HeckeCharacter` *type* and its `LSeries` but no continuation, no
Hadamard product and no Artin factorization, so the exact statement is recorded
as the named `Prop` `M4ArtinFactorization237` (with the factors defined as the
Hecke `LSeries` of `ℓ − 1` distinct nontrivial Hecke characters of `Fcyc`), and
its *continued* form as `M4ContinuedFactorPackage237`.

## 2. The zero-free region (what is proved here, and what remains)

* **Proved unconditionally at `M4`:** the `Re s ≥ 1` half of the rectangle
  (`zkRect230_of_one_le237`, for any number field), and the compact strip
  `|Im s| ≤ 2`, `Re s ≥ 1 − δ` (`exists_smallStripM4237`) by the Phase 237
  Lipschitz/compactness template `smallStripZeroFree200_of_lipschitz237`
  (the anchor `Re ≥ 1` nonvanishing is `ne_zero_of_isZetaKRightExtension`).
* **Reduction to the named Phase 228 inputs:** `zkRect230_M4_of_width_strip237`
  turns a `1/log` zero-free width for `H` plus the compact strip into a
  rectangle.  `zkRectM4Band237_of_principal_third237` obtains the width from
  Phase 228's general sharp assembly
  (`exists_sharpWidth_dedekind228_of_principal_third`), i.e. from the two named
  `Prop`s `ZeroPrincipalPart228 (M4 ℓ k) κ Kc` (K5) and `ThirdSlot228 (M4 ℓ k) B`
  (K6) --- the Hadamard/partial-fractions inputs for a completed `Ξ_{M4}`.
* **Reduction to the Artin package:** `zkRectM4Band237_of_factorPackage237`
  derives the same band from `M4ContinuedFactorPackage237` (the factorization
  with a `1/log` region for every factor), and
  `M4ArtinFactorization237_of_factorPackage237` shows the Euler-product
  factorization follows from the continued package.

**Statement-integrity finding.** `ZKRectM4Hyp237` quantifies over *all*
`0 < σ₀ < 1`, but `zetaExtension K κ` is only a continuation of `(s−1)ζ_K` for
`Re s > θ = 1 − 1/[K:ℚ]` (below `θ` the defining integral diverges and the
value is junk), and every zero-free region in the tree is a band
`σ₀ ≥ 1 − c/log(T+2)`.  Even at `K = ℚ(ω)`, where the phase template is
unconditional, `Phase237ZKRect.exists_zKRect230_three237_uncond_zkr237` proves
`ZKRect230` only for `σ₀ > 1/2 = θ` and `σ₀ ≥ 1 − c₀/log(T+2)`.  Accordingly
this file splits the target into the **band** `ZKRectM4Band237` (proved, from
the named inputs above) and the **remainder** `ZKRectM4Remainder237` (named:
the sub-`θ`/deep-strip rectangle), with `ZKRectM4Hyp237_of_band_remainder237`
reassembling the literal target.  `PrimeIdealTheoremErrorLi237` at `M4` then
follows from the named inputs plus the Perron edge bound `M4EdgeBound237`
(`primeIdealTheoremErrorLi237_M4_of_named237`).

Erdős 479 remains open.  No infinitude is claimed.  No `sorry`/`admit`/`axiom`/
`native_decide` is used; every unavailable input is a named `Prop`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.style.openClassical false

namespace ProofGen.Erdos479

open Classical Filter Finset
open scoped Topology ArithmeticFunction NumberField

noncomputable section

/-! ## 1. Nonvanishing on `Re s ≥ 1` and the `σ₀ ≥ 1` half of the rectangle -/

/-- **Nonvanishing of the continuation on `Re s ≥ 1`** (any number field with a
counting package): `zetaExtension K κ s ≠ 0` for `1 ≤ Re s`.  For `Re s > 1`
this is `(s−1)ζ_K(s)` with `s ≠ 1` and `ζ_K ≠ 0` (`zetaExtension_eq`,
`dedekindZeta_ne_zero_of_one_lt_re`); on the line `Re s = 1` it is the Phase 78
prime-ideal-theorem nonvanishing `ne_zero_of_isZetaKRightExtension`, and at
`s = 1` it is `H 1 = κ ≠ 0`. -/
theorem zetaExtension_ne_zero_of_one_le_re237 {K : Type*} [Field K] [NumberField K]
    {κ θ C : ℝ} (hθ : θ < 1) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → |(idealSummatory K x) - κ * x| ≤ C * x ^ θ)
    {s : ℂ} (hs : 1 ≤ s.re) :
    zetaExtension K κ s ≠ 0 := by
  rcases lt_or_eq_of_le hs with hlt | heq
  · rw [zetaExtension_eq K hθ hκ.le hC hbound hlt]
    refine mul_ne_zero ?_ (dedekindZeta_ne_zero_of_one_lt_re K hlt)
    intro h0
    have h1 : s = 1 := sub_eq_zero.mp h0
    rw [h1] at hlt
    simp at hlt
  · have hsform : s = 1 + (s.im : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [heq]
      · simp
    rcases eq_or_ne s.im 0 with him | him
    · have h1 : s = 1 := by rw [hsform, him]; simp
      rw [h1]
      have h : zetaExtension K κ (1 : ℂ) = (κ : ℂ) := by simp [zetaExtension]
      rw [h]
      exact_mod_cast hκ.ne'
    · rw [hsform]
      exact ne_zero_of_isZetaKRightExtension K
        (isZetaKRightExtension_of_bound K hθ hκ hC hbound) him

/-- **`ZKRect230` for `σ₀ ≥ 1`** (any number field): the rectangle lies in
`Re s ≥ 1`, where the continuation does not vanish
(`zetaExtension_ne_zero_of_one_le_re237`). -/
theorem zkRect230_of_one_le237 {K : Type*} [Field K] [NumberField K] {κ θ C : ℝ}
    (hθ : θ < 1) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → |(idealSummatory K x) - κ * x| ≤ C * x ^ θ)
    {σ₀ c T : ℝ} (hσ₀ : 1 ≤ σ₀) : ZKRect230 K κ σ₀ c T := by
  intro s hs1 _hs2 _hsim
  exact zetaExtension_ne_zero_of_one_le_re237 hθ hκ hC hbound (le_trans hσ₀ hs1)

/-! ## 2. A finite-product rectangle lemma

If the continuation is a finite product of functions on a rectangle and every
factor is nonzero there, neither is the continuation.  This is the generic
step consuming an Artin factorization. -/

/-- **Product form of `ZKRect230`.** -/
theorem zkRect230_of_prod_ne_zero237 {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] {F : ι → ℂ → ℂ} {κ σ₀ c T : ℝ}
    (hfac : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → |s.im| ≤ T →
      zetaExtension K κ s = ∏ i, F i s)
    (hne : ∀ (i : ι) (s : ℂ), σ₀ ≤ s.re → s.re ≤ c → |s.im| ≤ T → F i s ≠ 0) :
    ZKRect230 K κ σ₀ c T := by
  intro s hs1 hs2 hsim
  rw [hfac s hs1 hs2 hsim]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => hne i s hs1 hs2 hsim)

/-! ## 3. The compact strip `|Im s| ≤ 2` at `M4` (proved unconditionally)

The Phase 237 template `smallStripZeroFree200_of_lipschitz237` replayed for the
`M4` continuation: the anchor box `[1, 3/2] × [−2, 2]` is zero-free
(`Re ≥ 1` plus `s = 1`), so `‖H‖` has a positive minimum `m` there, and `H` is
`K`-Lipschitz on a convex box around the strip; a zero at distance `≤ 2δ` from
the anchor then contradicts `m ≤ K·2δ < m`. -/

/-- **Compact-strip zero-free statement for the `M4` continuation**: `H` does
not vanish for `|Im s| ≤ 2` and `Re s ≥ 1 − δ`. -/
def SmallStripM4237 (ℓ : ℕ) (k : ℤ) (κ δ : ℝ) : Prop :=
  ∀ s : ℂ, |s.im| ≤ 2 → 1 - δ ≤ s.re → zetaExtension (M4 ℓ k) κ s ≠ 0

/-- **The strip from a Lipschitz constant and an anchor lower bound**
(Phase 237 template `smallStripZeroFree200_of_lipschitz237` at `H`):
if `H` is `K`-Lipschitz on `[1 − δ, 3/2] × [−5/2, 5/2]`, `‖H‖ ≥ m` on
`[1, 3/2] × [−2, 2]`, `δ ≤ 1/2` and `δ ≤ m/(4K+2)`, then
`SmallStripM4237 ℓ k κ δ`. -/
theorem smallStripM4237_of_lipschitz237 {ℓ : ℕ} {k : ℤ} {κ θ C K m δ : ℝ}
    (hθ : θ < 1) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x →
      |(idealSummatory (M4 ℓ k) x) - κ * x| ≤ C * x ^ θ)
    (hK0 : 0 ≤ K) (hm0 : 0 < m)
    (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2) (hδm : δ ≤ m / (4 * K + 2))
    (hlip : ∀ x ∈ box237 (1 - δ) (3 / 2) (5 / 2),
      ∀ y ∈ box237 (1 - δ) (3 / 2) (5 / 2),
      ‖zetaExtension (M4 ℓ k) κ x - zetaExtension (M4 ℓ k) κ y‖ ≤ K * ‖x - y‖)
    (hmin : ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 3 / 2 → |z.im| ≤ 2 →
      m ≤ ‖zetaExtension (M4 ℓ k) κ z‖) :
    SmallStripM4237 ℓ k κ δ := by
  intro s him hre
  by_cases h1 : 1 ≤ s.re
  · exact zetaExtension_ne_zero_of_one_le_re237 hθ hκ hC hbound h1
  intro hζ
  have h1' : s.re < 1 := lt_of_not_ge h1
  have hs_mem : s ∈ box237 (1 - δ) (3 / 2) (5 / 2) :=
    ⟨hre, by linarith, by linarith⟩
  -- anchor at the same imaginary part, on the line `Re = 1 + δ`
  set a : ℂ := s + ((1 + δ - s.re : ℝ) : ℂ) with ha
  have ha_re : a.re = 1 + δ := by simp [ha]
  have ha_im : a.im = s.im := by simp [ha]
  have ha_mem : a ∈ box237 (1 - δ) (3 / 2) (5 / 2) :=
    ⟨by rw [ha_re]; linarith, by rw [ha_re]; linarith, by rw [ha_im]; linarith⟩
  have hm_a : m ≤ ‖zetaExtension (M4 ℓ k) κ a‖ :=
    hmin a (by rw [ha_re]; linarith) (by rw [ha_re]; linarith)
      (by rw [ha_im]; exact him)
  have hlip' : ‖zetaExtension (M4 ℓ k) κ s - zetaExtension (M4 ℓ k) κ a‖
      ≤ K * ‖s - a‖ := hlip s hs_mem a ha_mem
  have hdist : ‖s - a‖ ≤ 2 * δ := by
    have hsa : s - a = -(((1 + δ - s.re : ℝ)) : ℂ) := by
      rw [ha]
      ring
    rw [hsa, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hbound' : m ≤ ‖zetaExtension (M4 ℓ k) κ s‖ + K * (2 * δ) := by
    calc m ≤ ‖zetaExtension (M4 ℓ k) κ a‖ := hm_a
      _ ≤ ‖zetaExtension (M4 ℓ k) κ s‖
          + ‖zetaExtension (M4 ℓ k) κ s - zetaExtension (M4 ℓ k) κ a‖ := by
          have h := norm_add_le (zetaExtension (M4 ℓ k) κ a - zetaExtension (M4 ℓ k) κ s)
            (zetaExtension (M4 ℓ k) κ s)
          rw [sub_add_cancel, norm_sub_rev] at h
          linarith
      _ ≤ ‖zetaExtension (M4 ℓ k) κ s‖ + K * ‖s - a‖ := by
          have h := mul_le_mul_of_nonneg_left hlip' hK0
          linarith
      _ ≤ ‖zetaExtension (M4 ℓ k) κ s‖ + K * (2 * δ) := by
          have h := mul_le_mul_of_nonneg_left hdist hK0
          linarith
  have h2Kδ : K * (2 * δ) < m := by
    have hden : (0 : ℝ) < 4 * K + 2 := by linarith
    have hA : K * (2 * δ) ≤ K * (2 * (m / (4 * K + 2))) := by
      refine mul_le_mul_of_nonneg_left ?_ hK0
      linarith
    have hB : K * (2 * (m / (4 * K + 2))) < m := by
      have heq : K * (2 * (m / (4 * K + 2))) = m * (2 * K / (4 * K + 2)) := by ring
      rw [heq]
      have h3 : 2 * K / (4 * K + 2) < 1 := by
        rw [div_lt_one hden]
        linarith
      calc m * (2 * K / (4 * K + 2)) < m * 1 := mul_lt_mul_of_pos_left h3 hm0
        _ = m := mul_one m
    linarith
  rw [hζ, norm_zero] at hbound'
  linarith

/-- **The compact strip holds at some `δ > 0`** (unconditional for the `M4`
continuation): with `δ₀ = (1−θ)/2`, `K` a Lipschitz constant of `H` on
`[1 − δ₀, 3/2] × [−5/2, 5/2]` and `m` the minimum of `‖H‖` on the anchor box
`[1, 3/2] × [−2, 2]`, the width is `δ = min (1/2) (m/(4K+2)) δ₀` (so `δ` is
chosen after `K`, avoiding a circular dependency). -/
theorem exists_smallStripM4237 {ℓ : ℕ} {k : ℤ} {κ θ C : ℝ}
    (hθ : θ < 1) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x →
      |(idealSummatory (M4 ℓ k) x) - κ * x| ≤ C * x ^ θ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ θ < 1 - δ ∧ SmallStripM4237 ℓ k κ δ := by
  -- `H` is differentiable on `Re s > θ`
  have hdiffU : DifferentiableOn ℂ (zetaExtension (M4 ℓ k) κ) {s : ℂ | θ < s.re} :=
    fun s hs => (differentiableAt_zetaExtension (M4 ℓ k) hC hbound hs).differentiableWithinAt
  have hopen : IsOpen {s : ℂ | θ < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  -- preliminary strip width `δ₀ = (1 - θ)/2`, chosen before the Lipschitz
  -- constant so that the box for `K` does not depend on `K`
  have hθ1 : 0 < 1 - θ := by linarith
  set δ₀ : ℝ := (1 - θ) / 2 with hδ₀def
  have hδ₀pos : 0 < δ₀ := by rw [hδ₀def]; linarith
  have hθδ₀ : θ < 1 - δ₀ := by rw [hδ₀def]; linarith
  -- `H` is `C¹` on the preliminary Lipschitz box
  have hsub₀ : box237 (1 - δ₀) (3 / 2) (5 / 2) ⊆ {s : ℂ | θ < s.re} := fun z hz =>
    lt_of_lt_of_le hθδ₀ hz.1
  have hCDℂ : ContDiffOn ℂ 1 (zetaExtension (M4 ℓ k) κ)
      (box237 (1 - δ₀) (3 / 2) (5 / 2)) :=
    (hdiffU.contDiffOn hopen).mono hsub₀
  have hCD : ContDiffOn ℝ 1 (zetaExtension (M4 ℓ k) κ)
      (box237 (1 - δ₀) (3 / 2) (5 / 2)) :=
    hCDℂ.restrict_scalars (𝕜 := ℝ)
  obtain ⟨K, hK⟩ :=
    ContDiffOn.exists_lipschitzOnWith hCD one_ne_zero convex_box237 isCompact_box237
  -- the anchor minimum
  have hcontH : ContinuousOn (zetaExtension (M4 ℓ k) κ) (box237 1 (3 / 2) 2) :=
    (hdiffU.mono (fun z hz => by
      simp only [box237, Set.mem_ofPred_eq] at hz
      exact hθ.trans_le hz.1)).continuousOn
  have hne : (box237 1 (3 / 2) 2).Nonempty :=
    ⟨1, by simp only [box237, Set.mem_ofPred_eq]; norm_num⟩
  obtain ⟨x₀, hx₀, hmin₀⟩ :=
    (isCompact_box237 (a := 1) (b := 3 / 2) (c := 2)).exists_isMinOn hne hcontH.norm
  have hmem : 1 ≤ x₀.re ∧ x₀.re ≤ 3 / 2 ∧ |x₀.im| ≤ 2 := hx₀
  have hx₀ne : zetaExtension (M4 ℓ k) κ x₀ ≠ 0 := by
    rcases lt_or_eq_of_le hmem.1 with h1 | h1
    · rw [zetaExtension_eq (M4 ℓ k) hθ hκ.le hC hbound h1]
      refine mul_ne_zero ?_ (dedekindZeta_ne_zero_of_one_lt_re (M4 ℓ k) h1)
      intro h0
      have h2 : x₀ = 1 := sub_eq_zero.mp h0
      rw [h2] at h1
      simp at h1
    · have hform : x₀ = 1 + (x₀.im : ℂ) * Complex.I := by
        apply Complex.ext
        · simp [h1]
        · simp
      rcases eq_or_ne x₀.im 0 with him | him
      · have h2 : x₀ = 1 := by rw [hform, him]; simp
        rw [h2]
        have h : zetaExtension (M4 ℓ k) κ (1 : ℂ) = (κ : ℂ) := by simp [zetaExtension]
        rw [h]
        exact_mod_cast hκ.ne'
      · rw [hform]
        exact ne_zero_of_isZetaKRightExtension (M4 ℓ k)
          (isZetaKRightExtension_of_bound (M4 ℓ k) hθ hκ hC hbound) him
  have hm0 : 0 < ‖zetaExtension (M4 ℓ k) κ x₀‖ := norm_pos_iff.mpr hx₀ne
  have hmin : ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 3 / 2 → |z.im| ≤ 2 →
      ‖zetaExtension (M4 ℓ k) κ x₀‖ ≤ ‖zetaExtension (M4 ℓ k) κ z‖ :=
    fun z h1 h2 h3 => hmin₀ ⟨h1, h2, h3⟩
  -- the strip width, now depending on `K` and the anchor minimum
  have hden : (0 : ℝ) < 4 * (K : ℝ) + 2 := by linarith [K.coe_nonneg]
  set δ : ℝ :=
    min (min (1 / 2) (‖zetaExtension (M4 ℓ k) κ x₀‖ / (4 * (K : ℝ) + 2))) δ₀ with hδdef
  have hδpos : 0 < δ :=
    lt_min (lt_min (by norm_num) (div_pos hm0 hden)) hδ₀pos
  have hδhalf : δ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδm : δ ≤ ‖zetaExtension (M4 ℓ k) κ x₀‖ / (4 * (K : ℝ) + 2) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hδδ₀ : δ ≤ δ₀ := min_le_right _ _
  have hθδ : θ < 1 - δ := by
    have h : 1 - δ₀ ≤ 1 - δ := by linarith
    linarith
  -- the Lipschitz form of `hK` on the smaller box
  have hlip : ∀ x ∈ box237 (1 - δ) (3 / 2) (5 / 2),
      ∀ y ∈ box237 (1 - δ) (3 / 2) (5 / 2),
      ‖zetaExtension (M4 ℓ k) κ x - zetaExtension (M4 ℓ k) κ y‖ ≤ (K : ℝ) * ‖x - y‖ := by
    intro x hx y hy
    have hx' : x ∈ box237 (1 - δ₀) (3 / 2) (5 / 2) :=
      ⟨by linarith [hx.1], hx.2.1, hx.2.2⟩
    have hy' : y ∈ box237 (1 - δ₀) (3 / 2) (5 / 2) :=
      ⟨by linarith [hy.1], hy.2.1, hy.2.2⟩
    have h := hK hx' hy'
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal (p := K)] at h
    rw [← ENNReal.ofReal_mul K.coe_nonneg] at h
    have h2 :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg K.coe_nonneg dist_nonneg)).mp h
    simpa [dist_eq_norm] using h2
  exact ⟨δ, hδpos, hδhalf, hθδ,
    smallStripM4237_of_lipschitz237 hθ hκ hC hbound K.coe_nonneg hm0 hδpos hδhalf hδm
      hlip hmin⟩

/-! ## 4. From a `1/log` width plus the compact strip to a rectangle -/

/-- **Rectangle from a zero-free width and the compact strip.**  If `H` is
nonzero for `|Im s| ≥ 2`, `Re s ≥ 1 − cR/log(|Im s|+2)`, and on the compact
strip `|Im s| ≤ 2`, `Re s ≥ 1 − δ`, then `ZKRect230` holds for
`σ₀ ≥ 1 − min cR δ/log(T+2)`. -/
theorem zkRect230_M4_of_width_strip237 {ℓ : ℕ} {k : ℤ} {κ cR δ : ℝ}
    (hcR : 0 < cR) (hδ : 0 < δ)
    (hwidth : ∀ s : ℂ, 2 ≤ |s.im| →
      1 - cR / Real.log (|s.im| + 2) ≤ s.re → zetaExtension (M4 ℓ k) κ s ≠ 0)
    (hstrip : SmallStripM4237 ℓ k κ δ)
    {σ₀ c T : ℝ} (hT : 2 ≤ T)
    (hσ₀ : 1 - min cR δ / Real.log (T + 2) ≤ σ₀) :
    ZKRect230 (M4 ℓ k) κ σ₀ c T := by
  have hlogT1 : 1 ≤ Real.log (T + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < T + 2)]
    have h := Real.exp_one_lt_d9
    linarith
  have hlogTpos : (0 : ℝ) < Real.log (T + 2) := by linarith
  have hminpos : 0 < min cR δ := lt_min hcR hδ
  intro s hs1 hs2 hsim
  by_cases him : |s.im| ≤ 2
  · apply hstrip s him
    have hdiv : min cR δ / Real.log (T + 2) ≤ δ := by
      have h1 : min cR δ ≤ δ := min_le_right _ _
      have h2 : min cR δ / Real.log (T + 2) ≤ min cR δ := by
        rw [div_le_iff₀ hlogTpos]
        nlinarith [hminpos.le, hlogT1]
      linarith
    linarith
  · have h2 : 2 ≤ |s.im| := le_of_lt (not_le.mp him)
    apply hwidth s h2
    have hlogpos : (0 : ℝ) < Real.log (|s.im| + 2) :=
      Real.log_pos (by linarith [abs_nonneg s.im])
    have hlog_le : Real.log (|s.im| + 2) ≤ Real.log (T + 2) := by
      apply Real.log_le_log (by positivity)
      have h := abs_le.mp hsim
      linarith [h.2]
    have h1 : min cR δ / Real.log (T + 2) ≤ cR / Real.log (T + 2) :=
      div_le_div_of_nonneg_right (min_le_left _ _) hlogTpos.le
    have h2' : cR / Real.log (T + 2) ≤ cR / Real.log (|s.im| + 2) :=
      div_le_div_of_nonneg_left hcR.le hlogpos hlog_le
    linarith

/-! ## 5. The band and the remainder of `ZKRectM4Hyp237` -/

/-- **The zero-free band for `M4`**: the rectangle for `σ₀` in the zero-free
region `σ₀ ≥ 1 − cR/log(T+2)` and above the continuation abscissa `θ`.  This is
the part of `ZKRectM4Hyp237` that a zero-free-region proof can reach. -/
def ZKRectM4Band237 (ℓ : ℕ) (k : ℤ) (κ θ : ℝ) : Prop :=
  ∃ cR : ℝ, 0 < cR ∧
    ∀ {σ₀ c T : ℝ}, 0 < σ₀ → θ < σ₀ → 1 - cR / Real.log (T + 2) ≤ σ₀ →
      σ₀ < 1 → 1 ≤ c → 2 ≤ T → ZKRect230 (M4 ℓ k) κ σ₀ c T

/-- **The remainder of `ZKRectM4Hyp237`**: the rectangle outside the zero-free
band (below `θ`, or deeper than `1 − cR/log(T+2)`).  No zero-free-region
argument in the tree reaches it: below `θ` the continuation is not defined by
its integral at all. -/
def ZKRectM4Remainder237 (ℓ : ℕ) (k : ℤ) (κ θ : ℝ) : Prop :=
  ∀ cR : ℝ, 0 < cR →
    ∀ {σ₀ c T : ℝ}, 0 < σ₀ → σ₀ < 1 → 1 ≤ c → 2 ≤ T →
      (σ₀ ≤ θ ∨ σ₀ < 1 - cR / Real.log (T + 2)) → ZKRect230 (M4 ℓ k) κ σ₀ c T

/-- **`ZKRectM4Hyp237` from the band and the remainder**: case split on whether
`σ₀` lies in the zero-free band of `cR`. -/
theorem ZKRectM4Hyp237_of_band_remainder237 {ℓ : ℕ} {k : ℤ} {κ θ : ℝ}
    (hBand : ZKRectM4Band237 ℓ k κ θ) (hRem : ZKRectM4Remainder237 ℓ k κ θ) :
    ZKRectM4Hyp237 ℓ k κ := by
  obtain ⟨cR, hcR, hBand'⟩ := hBand
  intro σ₀ c T hσ0 hσ1 hc hT
  by_cases h : σ₀ < 1 - cR / Real.log (T + 2)
  · exact hRem cR hcR hσ0 hσ1 hc hT (Or.inr h)
  · by_cases h2 : σ₀ ≤ θ
    · exact hRem cR hcR hσ0 hσ1 hc hT (Or.inl h2)
    · exact hBand' hσ0 (lt_of_not_ge h2) (le_of_not_gt h) hσ1 hc hT

/-! ## 6. The band from the Phase 228 sharp assembly (K5 + K6)

`exists_sharpWidth_dedekind228_of_principal_third` gives a `1/log` zero-free
width for the `M4` continuation from the two named inputs
`ZeroPrincipalPart228 (M4 ℓ k) κ Kc` (K5) and `ThirdSlot228 (M4 ℓ k) B` (K6);
combined with the compact strip (§3) this is the band. -/

/-- **The `M4` band from K5 and K6.** -/
theorem zkRectM4Band237_of_principal_third237 {ℓ : ℕ} {k : ℤ} {κ θ C Kc B : ℝ}
    (hθ : θ < 1) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x →
      |(idealSummatory (M4 ℓ k) x) - κ * x| ≤ C * x ^ θ)
    (hB : 0 ≤ B) (hKc : 0 ≤ Kc)
    (hK5 : ZeroPrincipalPart228 (M4 ℓ k) κ Kc)
    (hK6 : ThirdSlot228 (M4 ℓ k) B) :
    ZKRectM4Band237 ℓ k κ θ := by
  obtain ⟨cR, hcR, hwidth⟩ :=
    exists_sharpWidth_dedekind228_of_principal_third (K := M4 ℓ k)
      hθ hκ hC hbound hB hKc hK5 hK6
  obtain ⟨δ, hδ, _hδhalf, _hθδ, hstrip⟩ := exists_smallStripM4237 hθ hκ hC hbound
  refine ⟨min cR δ, lt_min hcR hδ, ?_⟩
  intro σ₀ c T _hσ0 _hσθ hσ₀ hσ1 hc hT
  exact zkRect230_M4_of_width_strip237 (ℓ := ℓ) (k := k) (κ := κ)
    hcR hδ (fun s h2 hre => hwidth (s := s) h2 hre) hstrip hT hσ₀

/-! ## 7. The exact Artin factorization of `ζ_{M4}` over `Fcyc = ℚ(ζ_{2ℓ})`

For `M4/Fcyc` cyclic (Kummer, `4^{1/(2ℓ)} = 2^{1/ℓ}`) the Dedekind zeta
factors over the characters of the Galois group:
`ζ_{M4} = ζ_{Fcyc} · ∏_{χ ≠ 1} L(s, χ)`, with `χ` ranging over
`[M4:Fcyc] − 1` nontrivial Hecke characters of `Fcyc`.  The tree has the
`HeckeCharacter` type and its `LSeries` but neither a continuation nor a
Hadamard product nor the Artin factorization, so the exact statement is a named
`Prop` here (with every factor defined), together with its continued form
`M4ContinuedFactorPackage237`, from which both the Euler-product
factorization and the zero-free band are *derived* by the theorems below. -/

/-- **The Kummer character family** of `M4/Fcyc`: `ℓ − 1` distinct nontrivial
Hecke characters of `Fcyc` (the nontrivial characters of the cyclic group
`Gal(M4/Fcyc)`, of order `ℓ` when `2` is not an `ℓ`-th power in `Fcyc`). -/
def M4KummerChars237 (ℓ : ℕ) (k : ℤ)
    (χ : Fin (ℓ - 1) → NumberField.HeckeCharacter (𝓞 (Fcyc ℓ 1 k)) (Fcyc ℓ 1 k)) :
    Prop :=
  Function.Injective χ ∧ ∀ i, χ i ≠ 1

/-- **The exact Artin factorization of `ζ_{M4}` over `Fcyc = ℚ(ζ_{2ℓ})`**
(named `Prop`, not an axiom): there are `ℓ − 1` distinct nontrivial Hecke
characters `χ` of `Fcyc` with

`ζ_{M4}(s) = ζ_{Fcyc}(s) · ∏ i, L(s, χ i)`  for `Re s > 1`.

The cyclotomic factor `ζ_{Fcyc}` itself is `∏_{ψ mod 2ℓ} L(s, ψ)` (Dirichlet);
the Kummer factors are the Hecke `L`-functions of the characters of
`Gal(M4/Fcyc) ≅ ℤ/ℓ`.  Neither the characters nor the factorization exist in
the tree (Mathlib has the `HeckeCharacter` type only). -/
def M4ArtinFactorization237 (ℓ : ℕ) (k : ℤ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = ℓ - 1 ∧
    ∃ χ : ι → NumberField.HeckeCharacter (𝓞 (Fcyc ℓ 1 k)) (Fcyc ℓ 1 k),
      Function.Injective χ ∧ (∀ i, χ i ≠ 1) ∧
      ∀ s : ℂ, 1 < s.re →
        NumberField.dedekindZeta (M4 ℓ k) s =
          NumberField.dedekindZeta (Fcyc ℓ 1 k) s *
            ∏ i, NumberField.HeckeCharacter.LSeries (χ i) s

/-- **The continued Artin package for `ζ_{M4}`** (named `Prop`, not an axiom):
continuations `Fc` of `(s−1)ζ_{Fcyc}` and `F i` of the Hecke `L`-series of `χ i`,
the continued factorization of `H = zetaExtension (M4 ℓ k) κ` on `Re s > θ`, and
a common `1/log` zero-free region for every factor.  This is exactly the
analytic content that the Artin route needs beyond the tree: continuations,
Hadamard products/principal parts and zero-free regions for Hecke
`L`-functions over `Fcyc`. -/
def M4ContinuedFactorPackage237 (ℓ : ℕ) (k : ℤ) (κ θ : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (Fc : ℂ → ℂ) (F : ι → ℂ → ℂ) (κc c₀ : ℝ),
    Fintype.card ι = ℓ - 1 ∧ 0 < c₀ ∧
    (∀ s : ℂ, 1 < s.re → Fc s = (s - 1) * NumberField.dedekindZeta (Fcyc ℓ 1 k) s) ∧
    (∃ χ : ι → NumberField.HeckeCharacter (𝓞 (Fcyc ℓ 1 k)) (Fcyc ℓ 1 k),
      Function.Injective χ ∧ (∀ i, χ i ≠ 1) ∧
      ∀ (i : ι) (s : ℂ), 1 < s.re →
        F i s = NumberField.HeckeCharacter.LSeries (χ i) s) ∧
    (∀ s : ℂ, θ < s.re → zetaExtension (M4 ℓ k) κ s = Fc s * ∏ i, F i s) ∧
    (∀ s : ℂ, 2 ≤ |s.im| → 1 - c₀ / Real.log (|s.im| + 2) ≤ s.re → Fc s ≠ 0) ∧
    (∀ (i : ι) (s : ℂ), 2 ≤ |s.im| →
      1 - c₀ / Real.log (|s.im| + 2) ≤ s.re → F i s ≠ 0)

/-- **The Euler-product factorization follows from the continued package**
(proved): on `Re s > 1` the continued identity is
`(s−1)ζ_{M4} = Fc · ∏ F i`, and `Fc = (s−1)ζ_{Fcyc}`, `F i = L(s, χ i)`; cancel
`s − 1 ≠ 0`. -/
theorem M4ArtinFactorization237_of_factorPackage237 {ℓ : ℕ} {k : ℤ} {κ θ C : ℝ}
    (hθ : θ < 1) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x →
      |(idealSummatory (M4 ℓ k) x) - κ * x| ≤ C * x ^ θ)
    (h : M4ContinuedFactorPackage237 ℓ k κ θ) :
    M4ArtinFactorization237 ℓ k := by
  obtain ⟨ι, hι, Fc, F, _κc, c₀, hcard, _hc₀, hFc1, hFdata, hfac, _hFcZFR, _hFZFR⟩ := h
  -- `letI` (not `haveI`): the instance must stay transparent to `rw` on the
  -- `Finset` product below.
  letI := hι
  obtain ⟨χ, hχinj, hχne, hχagree⟩ := hFdata
  refine ⟨ι, hι, hcard, χ, hχinj, hχne, ?_⟩
  intro s hs
  have hH := hfac s (by linarith : θ < s.re)
  rw [zetaExtension_eq (M4 ℓ k) hθ hκ.le hC hbound hs] at hH
  have hFcs : Fc s = (s - 1) * NumberField.dedekindZeta (Fcyc ℓ 1 k) s := hFc1 s hs
  have hprods : (∏ i, F i s) =
      ∏ i, NumberField.HeckeCharacter.LSeries (χ i) s := by
    apply Finset.prod_congr rfl
    intro i _
    exact hχagree i s hs
  rw [hFcs, hprods] at hH
  have hs1 : (s - 1) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  have hH2 : (s - 1) * NumberField.dedekindZeta (M4 ℓ k) s =
      (s - 1) * (NumberField.dedekindZeta (Fcyc ℓ 1 k) s *
        ∏ i, NumberField.HeckeCharacter.LSeries (χ i) s) := by
    calc (s - 1) * NumberField.dedekindZeta (M4 ℓ k) s
        = ((s - 1) * NumberField.dedekindZeta (Fcyc ℓ 1 k) s) *
            ∏ i, NumberField.HeckeCharacter.LSeries (χ i) s := hH
      _ = (s - 1) * (NumberField.dedekindZeta (Fcyc ℓ 1 k) s *
            ∏ i, NumberField.HeckeCharacter.LSeries (χ i) s) := by ring
  exact mul_left_cancel₀ hs1 hH2

/-- **The band from the continued Artin package**: on the rectangle, `H` is the
product of the factor continuations, each nonzero in the common `1/log` region;
the compact strip covers `|Im s| ≤ 2`. -/
theorem zkRectM4Band237_of_factorPackage237 {ℓ : ℕ} {k : ℤ} {κ θ C : ℝ}
    (hθ : θ < 1) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x →
      |(idealSummatory (M4 ℓ k) x) - κ * x| ≤ C * x ^ θ)
    (h : M4ContinuedFactorPackage237 ℓ k κ θ) :
    ZKRectM4Band237 ℓ k κ θ := by
  obtain ⟨ι, hι, Fc, F, κc, c₀, _hcard, hc₀, _hFc1, _hFdata, hfac, hFcZFR, hFZFR⟩ := h
  haveI := hι
  obtain ⟨δ, hδ, _hδhalf, _hθδ, hstrip⟩ := exists_smallStripM4237 hθ hκ hC hbound
  refine ⟨min c₀ δ, lt_min hc₀ hδ, ?_⟩
  intro σ₀ c T _hσ0 hσθ hσ₀ _hσ1 _hc hT
  have hlogT1 : 1 ≤ Real.log (T + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < T + 2)]
    have h := Real.exp_one_lt_d9
    linarith
  have hlogTpos : (0 : ℝ) < Real.log (T + 2) := by linarith
  have hminpos : 0 < min c₀ δ := lt_min hc₀ hδ
  intro s hs1 _hs2 hsim
  by_cases him : |s.im| ≤ 2
  · apply hstrip s him
    have hdiv : min c₀ δ / Real.log (T + 2) ≤ δ := by
      have h1 : min c₀ δ ≤ δ := min_le_right _ _
      have h2 : min c₀ δ / Real.log (T + 2) ≤ min c₀ δ := by
        rw [div_le_iff₀ hlogTpos]
        nlinarith [hminpos.le, hlogT1]
      linarith
    linarith
  · have h2 : 2 ≤ |s.im| := le_of_lt (not_le.mp him)
    have hlogpos : (0 : ℝ) < Real.log (|s.im| + 2) :=
      Real.log_pos (by linarith [abs_nonneg s.im])
    have hlog_le : Real.log (|s.im| + 2) ≤ Real.log (T + 2) := by
      apply Real.log_le_log (by positivity)
      have h := abs_le.mp hsim
      linarith [h.2]
    have h1 : min c₀ δ / Real.log (T + 2) ≤ c₀ / Real.log (T + 2) :=
      div_le_div_of_nonneg_right (min_le_left _ _) hlogTpos.le
    have h2' : c₀ / Real.log (T + 2) ≤ c₀ / Real.log (|s.im| + 2) :=
      div_le_div_of_nonneg_left hc₀.le hlogpos hlog_le
    have hreg : 1 - c₀ / Real.log (|s.im| + 2) ≤ s.re := by linarith
    rw [hfac s (lt_of_lt_of_le hσθ hs1)]
    exact mul_ne_zero (hFcZFR s h2 hreg) (Finset.prod_ne_zero_iff.mpr (fun i _ => hFZFR i s h2 hreg))

/-! ## 8. The prime-ideal theorem with `li`-error at `M4` from named inputs -/

/-- **Prime-ideal theorem with `li` error at `M4 ℓ k`** from the Phase 228
inputs K5/K6, the named rectangle remainder and the Perron edge bound.  This is
`primeIdealTheoremErrorLi237_M4_237_of_zkRect_edge` fed with
`ZKRectM4Hyp237_of_band_remainder237` and the band of §6. -/
theorem primeIdealTheoremErrorLi237_M4_of_named237
    {ℓ : ℕ} {k : ℤ} {κ θ C Kc B : ℝ}
    (hθ : θ < 1) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x →
      |(idealSummatory (M4 ℓ k) x) - κ * x| ≤ C * x ^ θ)
    (hB : 0 ≤ B) (hKc : 0 ≤ Kc)
    (hK5 : ZeroPrincipalPart228 (M4 ℓ k) κ Kc)
    (hK6 : ThirdSlot228 (M4 ℓ k) B)
    (hRem : ZKRectM4Remainder237 ℓ k κ θ)
    (hedge : M4EdgeBound237 ℓ k κ) :
    PrimeIdealTheoremErrorLi237 (M4 ℓ k) (fun x => x / (Real.log x) ^ 2) :=
  primeIdealTheoremErrorLi237_M4_237_of_zkRect_edge hθ hκ hC hbound
    (ZKRectM4Hyp237_of_band_remainder237
      (zkRectM4Band237_of_principal_third237 hθ hκ hC hbound hB hKc hK5 hK6) hRem)
    hedge

/-- **Prime-ideal theorem with `li` error at `M4 ℓ k` from the Artin package**:
same headline with the factorization package of §7 in place of K5/K6. -/
theorem primeIdealTheoremErrorLi237_M4_of_factorPackage237
    {ℓ : ℕ} {k : ℤ} {κ θ C : ℝ}
    (hθ : θ < 1) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x →
      |(idealSummatory (M4 ℓ k) x) - κ * x| ≤ C * x ^ θ)
    (hPkg : M4ContinuedFactorPackage237 ℓ k κ θ)
    (hRem : ZKRectM4Remainder237 ℓ k κ θ)
    (hedge : M4EdgeBound237 ℓ k κ) :
    PrimeIdealTheoremErrorLi237 (M4 ℓ k) (fun x => x / (Real.log x) ^ 2) :=
  primeIdealTheoremErrorLi237_M4_237_of_zkRect_edge hθ hκ hC hbound
    (ZKRectM4Hyp237_of_band_remainder237
      (zkRectM4Band237_of_factorPackage237 hθ hκ hC hbound hPkg) hRem)
    hedge

end

end ProofGen.Erdos479
