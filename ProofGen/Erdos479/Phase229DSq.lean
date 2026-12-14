module

public import ProofGen.Erdos479.Phase228Discover3
public import ProofGen.Erdos479.Phase227FourCubic
public import ProofGen.Erdos479.Phase226Reciprocity

/-!
# Erdős Problem 479: Phase 229 — the cube difference `D²` at `ℓ = 3`

## Audit correction (read first)

The task premise — "extend the `v = 1` PIT density (Phase 227
`tendsto_dev_one227`) to all three fibres by the Galois action, each
coset of density `1/3`, hence `D = o(N)` proved" — is **false as stated
for the fibres of `powResidueVal169`**, for two independent reasons
proved in the tree:

* **Choice.** `powResidueVal169` is `Classical.choose` of
  `exists_powResidueVal169` (Phase169AvgCheb:163,279); its only proved
  spec (`powResidueVal169_spec`:282) is `z^(2ℓ) = 1`, `z = 1 ↔` residue,
  `a = 4 → z^ℓ = 1`.  At `ℓ = 3`, `a = 4` a non-residue value may be
  `ω` or `ω²` per prime; twists by per-prime units preserve the spec
  and move `‖S₁‖` (Phase220Canonical `admissible220_twist`), and the
  always-`ω` admissible family violates every `o(X/logX)` bound
  (Phase220Cubic `exists_admissible_not_cubic_bound220`, Phase227
  `advFourChi227_lower_eventually227`).  §3 below re-proves this
  obstruction in `D`-language: an admissible-at-`(3,4)` family has
  scaled difference `→ 1/3`, not `0`.
* **Galois group over `ℚ`.** `L₃ = ℚ(ω, ∛2) = M4 3 k` (degree `6`,
  Phase220 `finrank_M4_three220CU`) is Galois over `ℚ` with group
  `S₃`; PIT/Chebotarev over `ℚ` (Phase 45 isolation) sees only
  conjugacy classes, and the two nontrivial classes' worth of
  3-cycles `(123)`, `(132)` are conjugate in `S₃`.  Hence density over
  `ℚ` gives only the *lumped* nonprincipal count `→ 1/3`
  (`tendsto_cubeNonprincipal225`, already proved).  Separating them
  is relative Chebotarev over `ℚ(ω)` — a prime-ideal (Hecke)
  statement, with a chosen place `𝔭` above each rational prime
  (Phase224 `IsRecipChoice224`) — and Mathlib/the tree have no Hecke
  PIT (audit in Phase227CubicPsiRate).  The Eisenstein reciprocity
  route (Phase226Reciprocity: `CubicReciprocityHyp226`,
  `SplitPrimaryHyp226`, `CubicSymbolTwoResidueHyp226`, all open)
  identifies only the `z = 1` fibre (`p = x²+27y²`,
  `CubicReciprocityHyp224`); it does not separate `ω` from `ω²`.

## What is proved here

* **Tier A (§1):** `D` as an indicator difference sum, the complex
  form `D = (i√3)⁻¹(S₁−S₂)` i.e. `D = (2/√3)·Im S₁`, and the trivial
  bound `|D| ≤ N` — extending Phase225 (`im_kummerCharSum169_three225`)
  and Phase226 (`chiRep = (3/2)(N₁−N/3)² + D²/2`).
* **Tier B (§2, from tree PIT over `ℚ`):** the two *proved* densities
  `N₁·logX/X → 1/6`, `(N−N₁)·logX/X → 1/3` (Phase225), restated, plus
  the linear deviation form `(N₁−N/3)·logX/X → 0`.
* **Tier A obstruction (§3):** for the adversarial family
  `advFourVal227` at `ℓ = 3`, the `ω`-fibre swallows all
  non-residues and the `ω²`-fibre is empty, so its scaled difference
  `→ 1/3` (`tendsto_advCubeDiff_scaled229`): no spec-only/PIT-over-`ℚ`
  argument proves `D = o(N)` for `powResidueVal169` fibres.
* **Tier B conditional (§4):** the named hypothesis
  `CubeFibreDensityHyp229 k` (the two nonprincipal fibres each
  `→ 1/6`; relative equidistribution over `ℚ(ω)`, OPEN) is **iff**
  the single scalar limit `D·logX/X → 0`, because the lumped sum is
  already proved `→ 1/3` — so the missing input is one limit, not
  two.  Under it: `D = o(N)` (ratio and `IsLittleO` forms),
  `D² = o(X²/(logX)²)`, and `chiRep₃ = o(X²/(logX)²)` (the real part
  is already unconditional, Phase228).
* **Tier A gap (§5):** the master scale for the `D²/2` part of
  `chiRep` is `O(X√X/(logX)⁶)` (`CubicDiffFourScale226`); the proved
  conditional scale `o(X²/(logX)²)` exceeds it by exactly the factor
  `√X·(logX)⁴` (`xSq_logSq_gap229`, Phase228).  No rate (hence no
  master-scale bound) is claimed.

Erdős 479 remains open; no infinitude is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter
open scoped NumberField Topology ComplexConjugate

/-! ## 1. `D` as an indicator difference, `Im S₁` forms, trivial bound -/

/-- **Indicator form of the cube difference (Phase 229, Tier A):**
`D = ∑_{p∈AP₃} ([z_p = ω] − [z_p = ω²])`, the difference of the two
conjugate-class prime counts written termwise. -/
theorem cubeDiff225_eq_sum_indicator229 {X : ℕ} {k : ℤ} :
    cubeDiff225 X k =
      ∑ p ∈ apFinset169 X 3 (E4' 3 k),
        ((if powResidueVal169 p 3 (4 : ℤ) = omega220 then (1 : ℝ) else 0) -
          (if powResidueVal169 p 3 (4 : ℤ) = omega220 ^ 2 then (1 : ℝ) else 0)) := by
  unfold cubeDiff225 cubeCount225
  rw [← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_sub_distrib]

/-- **Real form in `S₁` (Phase 229, Tier A):** `D = (2/√3)·Im S₁`,
inverting Phase225's `Im S₁ = (√3/2)·D`. -/
theorem cubeDiff225_eq_two_div_sqrt3_mul_im229 {X : ℕ} {k : ℤ} :
    cubeDiff225 X k =
      (2 / Real.sqrt 3) *
        (kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im := by
  rw [im_kummerCharSum169_three225]
  have h3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp

/-- **Complex form (Phase 229, Tier A):**
`(D : ℂ) = (I·√3)⁻¹·(S₁ − S₂)`, since `S₂ = conj S₁`
(Phase220) and `S₁ − conj S₁ = 2i·Im S₁ = i√3·D`. -/
theorem cubeDiff225_cast_eq_inv_mul_sub229 {X : ℕ} {k : ℤ} :
    ((cubeDiff225 X k : ℝ) : ℂ) =
      ((Complex.I * (Real.sqrt 3 : ℂ)))⁻¹ *
        (kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1 -
          kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 2) := by
  have hconj : kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 2 =
      (starRingEnd ℂ) (kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1) :=
    kummerCharSum169_four_three_two_conj220
  have him : (kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im =
      (Real.sqrt 3 / 2) * cubeDiff225 X k := im_kummerCharSum169_three225
  have h3 : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  rw [hconj, Complex.sub_conj, him]
  field_simp
  push_cast
  ring

/-- **Trivial bound (Phase 229, Tier A):** `|D| ≤ N`, since
`D = N_ω − N_{ω²}` with both counts nonnegative and summing to at
most `N` (they are two fibres of the AP finset; in fact
`N_ω + N_{ω²} = N − N₁ ≤ N` by `apFinset169_three_card_cast225`). -/
theorem abs_cubeDiff225_le_card229 {X : ℕ} {k : ℤ} :
    |cubeDiff225 X k| ≤ ((apFinset169 X 3 (E4' 3 k)).card : ℝ) := by
  have hN := apFinset169_three_card_cast225 (X := X) (k := k)
  have h1 : (0 : ℝ) ≤ (cubeCount225 X k 1 : ℝ) := Nat.cast_nonneg _
  have hω : (0 : ℝ) ≤ (cubeCount225 X k omega220 : ℝ) := Nat.cast_nonneg _
  have hω2 : (0 : ℝ) ≤ (cubeCount225 X k (omega220 ^ 2) : ℝ) := Nat.cast_nonneg _
  unfold cubeDiff225
  rw [abs_le]
  constructor <;> linarith

/-- **Generic fibre counts for an arbitrary family `z` (Phase 229):**
`N_v(z) = #{p ∈ AP₃(X) : z p 3 4 = v}`.  For
`z = powResidueVal169` this is `cubeCount225`. -/
noncomputable def cubeCountZ229 (z : ℕ → ℕ → ℤ → ℂ) (X : ℕ) (k : ℤ) (v : ℂ) : ℕ :=
  ((apFinset169 X 3 (E4' 3 k)).filter (fun p => z p 3 (4 : ℤ) = v)).card

/-- **Generic cube difference for a family `z` (Phase 229):**
`D(z) = N_ω(z) − N_{ω²}(z)` as a real. -/
noncomputable def cubeDiffZ229 (z : ℕ → ℕ → ℤ → ℂ) (X : ℕ) (k : ℤ) : ℝ :=
  (cubeCountZ229 z X k omega220 : ℝ) - (cubeCountZ229 z X k (omega220 ^ 2) : ℝ)

/-- `D(powResidueVal169)` is Phase225's `cubeDiff225` (Phase 229). -/
theorem cubeDiffZ229_powResidueVal169229 (X : ℕ) (k : ℤ) :
    cubeDiffZ229 powResidueVal169 X k = cubeDiff225 X k := rfl

/-! ## 2. The two densities PIT over `ℚ` actually proves (Tier B) -/

/-- **Proved `z = 1` density (Phase 229 restatement of Phase225):**
`N₁·logX/X → 1/6`, from fixed-field PIT at `M4 3 k = ℚ(ω,∛2)`
(Phase220 `tendsto_cubicResidueAP220`).  This is the identity
Frobenius class in `S₃`, density `1/6`. -/
theorem tendsto_cubeCount_one229 {k : ℤ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ => (cubeCount225 X k 1 : ℝ) * Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 (1 / 6)) :=
  tendsto_cubeCount_one225 hk

/-- **Proved lumped nonprincipal density (Phase 229 restatement of
Phase225):** `(N − N₁)·logX/X → 1/3`, i.e. `(N_ω + N_{ω²})·logX/X → 1/3`.
Over `ℚ` the two 3-cycles are conjugate in `S₃`, so this lumped
density is all PIT over `ℚ` gives; the split `N_ω` vs `N_{ω²}` is
exactly `D`. -/
theorem tendsto_cubeNonprincipal229 {k : ℤ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ => (((apFinset169 X 3 (E4' 3 k)).card : ℝ) -
          (cubeCount225 X k 1 : ℝ)) * Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 (1 / 3)) :=
  tendsto_cubeNonprincipal225 hk

/-- **Linear `v = 1` deviation is `o(X/logX)` (Phase 229):**
`(N₁ − N/3)·logX/X → 0`, from `N₁`-density `1/6` minus AP-density
`1/2` over `3` (Phase227 `tendsto_dev_one227` at `ℓ = 3`, in cubeCount
form).  This is the choice-insensitive (real-part) half. -/
theorem tendsto_cubeDev_scaled229 {k : ℤ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ => (((cubeCount225 X k 1 : ℝ) -
            ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3)) *
          Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 0) := by
  have hlim := (tendsto_cubeCount_one225 hk).sub
    ((tendsto_apFinset169_three170 hk).div_const 3)
  rw [show (1 / 6 : ℝ) - (1 / 2) / 3 = 0 by norm_num] at hlim
  refine hlim.congr (fun X => ?_)
  ring

/-- **Scaled limit implies ratio limit (Phase 229, generic helper):**
if `f(X)·logX/X → L` then `f(X)/N(X) → L/(1/2) = 2L`, using the AP
density `N·logX/X → 1/2` (`tendsto_apFinset169_three170`).  This is
the bridge between the `logX/X`-scaled statements and `o(N)`. -/
theorem tendsto_div_apCard_of_scaled229 {f : ℕ → ℝ} {k : ℤ} (hk : k ≠ 0)
    {L : ℝ}
    (hf : Filter.Tendsto (fun X : ℕ => f X * Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 L)) :
    Filter.Tendsto
      (fun X : ℕ => f X / ((apFinset169 X 3 (E4' 3 k)).card : ℝ))
      Filter.atTop (𝓝 (L / (1 / 2))) := by
  have hAP := tendsto_apFinset169_three170 hk
  have hevAP0 : ∀ᶠ X : ℕ in Filter.atTop,
      (0 : ℝ) < ((apFinset169 X 3 (E4' 3 k)).card : ℝ) := by
    have hgt : ∀ᶠ X : ℕ in Filter.atTop,
        (1 / 4 : ℝ) < ((apFinset169 X 3 (E4' 3 k)).card : ℝ) *
          Real.log (X : ℝ) / (X : ℝ) :=
      hAP.eventually (Ioi_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2))
    filter_upwards [hgt] with X hX
    by_contra hcon
    push Not at hcon
    have h0 : ((apFinset169 X 3 (E4' 3 k)).card : ℝ) = 0 :=
      le_antisymm hcon (Nat.cast_nonneg _)
    rw [h0] at hX
    simp at hX
    linarith
  have heq : (fun X : ℕ => f X /
        (((apFinset169 X 3 (E4' 3 k)).card : ℝ))) =ᶠ[Filter.atTop]
      (fun X : ℕ => ((f X * Real.log (X : ℝ) / (X : ℝ)) /
          (((apFinset169 X 3 (E4' 3 k)).card : ℝ) *
            Real.log (X : ℝ) / (X : ℝ)))) := by
    filter_upwards [hevAP0, Filter.eventually_ge_atTop 2] with X hXpos hX2
    have hxne : (X : ℝ) ≠ 0 := by exact_mod_cast (by omega : X ≠ 0)
    have hlogne : Real.log (X : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < X))).ne'
    have hane : ((apFinset169 X 3 (E4' 3 k)).card : ℝ) ≠ 0 := hXpos.ne'
    field_simp
  have hdiv := hf.div hAP (by norm_num : (1 / 2 : ℝ) ≠ 0)
  exact Filter.Tendsto.congr' heq.symm hdiv

/-! ## 3. Adversarial obstruction in `D`-language (Tier A) -/

/-- **Adversarial `ω²`-fibre is empty (Phase 229, Tier A):** for
Phase227's adversarial family at `ℓ = 3`, every value is `1` or
`primRoot221 3 = ω220` (`primRoot221_three_eq_omega220226`), never
`ω220²`. -/
theorem cubeCountZ229_advFourVal227_omegaSq_eq_zero229 {X : ℕ} {k : ℤ} :
    cubeCountZ229 advFourVal227 X k (omega220 ^ 2) = 0 := by
  unfold cubeCountZ229
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  by_cases hcond : (((4 : ℤ)) : ZMod p) ^ ((p - 1) / (2 * 3)) = 1
  · unfold advFourVal227
    rw [ite_eq_left hcond]
    exact fun h => omega220_sq_ne_one225 h.symm
  · unfold advFourVal227
    rw [ite_eq_right hcond, primRoot221_three_eq_omega220226]
    exact fun h => omega220_sq_ne_omega220225 h.symm

/-- **Adversarial `ω`-fibre swallows all non-residues (Phase 229,
Tier A):** `N_ω(adv) = N − N₁`, via Phase227's
`residueCount221_advFourVal227_prim227` at `ℓ = 3` (where
`primRoot221 3 = ω220` and the `v = 1` residue count is
`cubeCount225 X k 1`). -/
theorem cubeCountZ229_advFourVal227_omega229 {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    (cubeCountZ229 advFourVal227 X k omega220 : ℝ) =
      ((apFinset169 X 3 (E4' 3 k)).card : ℝ) - (cubeCount225 X k 1 : ℝ) := by
  have h := residueCount221_advFourVal227_prim227 (ℓ := 3) (by norm_num) hk X
  rw [primRoot221_three_eq_omega220226,
    residueCount221_three_eq_cubeCount226] at h
  exact h

/-- **Adversarial scaled difference is `1/3`, not `0` (Phase 229,
Tier A obstruction):** for the adversarial family, `D(adv) = N − N₁`
exactly (empty `ω²`-fibre), so `D(adv)·logX/X → 1/3` by the proved
lumped density (§2).  Hence `D = o(N)` does not follow from the
`powResidueVal169` spec, nor from PIT over `ℚ`: any proof must use
more than the spec (a canonical Frobenius/Hecke identification,
which is the open reciprocity content). -/
theorem tendsto_advCubeDiff_scaled229 {k : ℤ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ => cubeDiffZ229 advFourVal227 X k *
          Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 (1 / 3)) := by
  have heq : (fun X : ℕ => cubeDiffZ229 advFourVal227 X k *
        Real.log (X : ℝ) / (X : ℝ)) =
      (fun X : ℕ => (((apFinset169 X 3 (E4' 3 k)).card : ℝ) -
          (cubeCount225 X k 1 : ℝ)) * Real.log (X : ℝ) / (X : ℝ)) := by
    funext X
    unfold cubeDiffZ229
    rw [cubeCountZ229_advFourVal227_omega229 hk X,
      cubeCountZ229_advFourVal227_omegaSq_eq_zero229]
    simp
  rw [heq]
  exact tendsto_cubeNonprincipal229 hk

/-- **Adversarial difference is not `o(X/logX)` (Phase 229, Tier A):**
its scaled limit is `1/3 ≠ 0`. -/
theorem advCubeDiff_scaled_not_tendsto_zero229 {k : ℤ} (hk : k ≠ 0) :
    ¬ Filter.Tendsto
      (fun X : ℕ => cubeDiffZ229 advFourVal227 X k *
          Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 0) := by
  intro h
  have huniq := tendsto_nhds_unique (tendsto_advCubeDiff_scaled229 hk) h
  norm_num at huniq

/-- **Adversarial difference is not `o(N)` (Phase 229, Tier A):**
`D(adv)/N → (1/3)/(1/2) = 2/3` by the generic ratio lemma (§2), via
the scaled limit `1/3`. -/
theorem tendsto_advCubeDiff_div_card229 {k : ℤ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ => cubeDiffZ229 advFourVal227 X k /
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ))
      Filter.atTop (𝓝 ((1 / 3 : ℝ) / (1 / 2))) :=
  tendsto_div_apCard_of_scaled229 hk (tendsto_advCubeDiff_scaled229 hk)

/-- **Adversarial ratio is not `0` (Phase 229, Tier A):** immediate
from its limit `2/3`. -/
theorem advCubeDiff_div_card_not_tendsto_zero229 {k : ℤ} (hk : k ≠ 0) :
    ¬ Filter.Tendsto
      (fun X : ℕ => cubeDiffZ229 advFourVal227 X k /
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ))
      Filter.atTop (𝓝 0) := by
  intro h
  have huniq := tendsto_nhds_unique (tendsto_advCubeDiff_div_card229 hk) h
  norm_num at huniq

/-! ## 4. The conditional fibre-density input and its consequences (Tier B) -/

/-- **Nonprincipal fibre densities at `ℓ = 3` (Phase 229; OPEN,
named):** each of `N_ω·logX/X → 1/6` and `N_{ω²}·logX/X → 1/6` for the
`powResidueVal169` fibres.  For a canonical Frobenius/Hecke symbol
this is relative equidistribution over `ℚ(ω)` (prime ideals of
`ℚ(ω)`, Phase224 reciprocity choice `IsRecipChoice224`); for the
opaque `powResidueVal169` it is an assumption on the chosen values.
Neither PIT over `ℚ` (§§2–3) nor Eisenstein reciprocity for the
`z = 1` fibre (§5) implies it in the tree. -/
def CubeFibreDensityHyp229 (k : ℤ) : Prop :=
  Filter.Tendsto
      (fun X : ℕ => (cubeCount225 X k omega220 : ℝ) *
        Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 (1 / 6)) ∧
    Filter.Tendsto
      (fun X : ℕ => (cubeCount225 X k (omega220 ^ 2) : ℝ) *
        Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 (1 / 6))

/-- **Fibre densities imply `D = o(X/logX)` (Phase 229, Tier B
conditional):** `D·logX/X → 1/6 − 1/6 = 0`. -/
theorem tendsto_cubeDiff_scaled_of_density229 {k : ℤ}
    (h : CubeFibreDensityHyp229 k) :
    Filter.Tendsto
      (fun X : ℕ => cubeDiff225 X k * Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 0) := by
  have hlim := h.1.sub h.2
  rw [show (1 / 6 : ℝ) - 1 / 6 = 0 by norm_num] at hlim
  refine hlim.congr (fun X => ?_)
  unfold cubeDiff225
  ring

/-- **Exact reduction (Phase 229, Tier A):** for `k ≠ 0`,
`CubeFibreDensityHyp229 k` is *iff* the single scalar limit
`D·logX/X → 0`.  Forward is the previous theorem; backward uses the
already-proved lumped density `(N_ω+N_{ω²})·logX/X → 1/3` (§2) via
`N_ω = ((N_ω+N_{ω²}) + D)/2`, `N_{ω²} = ((N_ω+N_{ω²}) − D)/2`.  So
the missing relative-equidistribution content at `ℓ = 3` is one
limit, not two independent densities. -/
theorem cubeFibreDensityHyp229_iff {k : ℤ} (hk : k ≠ 0) :
    CubeFibreDensityHyp229 k ↔
      Filter.Tendsto
        (fun X : ℕ => cubeDiff225 X k * Real.log (X : ℝ) / (X : ℝ))
        Filter.atTop (𝓝 0) := by
  constructor
  · exact tendsto_cubeDiff_scaled_of_density229
  · intro hD
    have hsum : Filter.Tendsto
        (fun X : ℕ => ((cubeCount225 X k omega220 : ℝ) +
            (cubeCount225 X k (omega220 ^ 2) : ℝ)) *
          Real.log (X : ℝ) / (X : ℝ))
        Filter.atTop (𝓝 (1 / 3)) := by
      refine (tendsto_cubeNonprincipal229 hk).congr (fun X => ?_)
      have hN := apFinset169_three_card_cast225 (X := X) (k := k)
      have hsum_eq : (cubeCount225 X k omega220 : ℝ) +
            (cubeCount225 X k (omega220 ^ 2) : ℝ) =
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ) -
            (cubeCount225 X k 1 : ℝ) := by linarith [hN]
      rw [hsum_eq]
    constructor
    · have hlim := (hsum.add hD).div_const 2
      rw [show ((1 / 3 : ℝ) + 0) / 2 = 1 / 6 by norm_num] at hlim
      refine hlim.congr (fun X => ?_)
      unfold cubeDiff225
      ring
    · have hlim := (hsum.sub hD).div_const 2
      rw [show ((1 / 3 : ℝ) - 0) / 2 = 1 / 6 by norm_num] at hlim
      refine hlim.congr (fun X => ?_)
      unfold cubeDiff225
      ring

/-- **`D = o(N)`, ratio form (Phase 229, Tier B conditional):**
under `CubeFibreDensityHyp229`, `D(X)/N(X) → 0` (`k ≠ 0`), by the
generic ratio lemma (§2) from `D·logX/X → 0`. -/
theorem tendsto_cubeDiff_div_card_of_density229 {k : ℤ} (hk : k ≠ 0)
    (h : CubeFibreDensityHyp229 k) :
    Filter.Tendsto
      (fun X : ℕ => cubeDiff225 X k /
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ))
      Filter.atTop (𝓝 0) := by
  have hlim := tendsto_div_apCard_of_scaled229 hk
    (tendsto_cubeDiff_scaled_of_density229 h)
  simpa using hlim

/-- **`D = o(N)`, `IsLittleO` form (Phase 229, Tier B conditional):**
`cubeDiff225 =o[atTop] (fun X => #(AP₃(X)) : ℝ)` under the fibre
density hypothesis.  The side condition (`N = 0 → D = 0`) holds
since both fibres are sub-filters of the AP finset. -/
theorem cubeDiff_isLittleO_card_of_density229 {k : ℤ} (hk : k ≠ 0)
    (h : CubeFibreDensityHyp229 k) :
    Asymptotics.IsLittleO Filter.atTop
      (fun X : ℕ => cubeDiff225 X k)
      (fun X : ℕ => ((apFinset169 X 3 (E4' 3 k)).card : ℝ)) := by
  have hgf : ∀ᶠ X : ℕ in Filter.atTop,
      ((apFinset169 X 3 (E4' 3 k)).card : ℝ) = 0 → cubeDiff225 X k = 0 := by
    filter_upwards with X hX0
    have hcard0 : (apFinset169 X 3 (E4' 3 k)).card = 0 := by
      exact_mod_cast hX0
    have hle1 : cubeCount225 X k omega220 ≤
        (apFinset169 X 3 (E4' 3 k)).card := Finset.card_filter_le _ _
    have hle2 : cubeCount225 X k (omega220 ^ 2) ≤
        (apFinset169 X 3 (E4' 3 k)).card := Finset.card_filter_le _ _
    have hc1 : cubeCount225 X k omega220 = 0 :=
      Nat.eq_zero_of_le_zero (by rw [hcard0] at hle1; exact hle1)
    have hc2 : cubeCount225 X k (omega220 ^ 2) = 0 :=
      Nat.eq_zero_of_le_zero (by rw [hcard0] at hle2; exact hle2)
    unfold cubeDiff225
    rw [hc1, hc2]
    simp
  rw [Asymptotics.isLittleO_iff_tendsto' hgf]
  exact tendsto_cubeDiff_div_card_of_density229 hk h

/-- **`D² = o(X²/(logX)²)` (Phase 229, Tier B conditional):**
`D²·(logX)²/X² → 0`, the square of `D·logX/X → 0`.  With
`N ~ X/(2·logX)` (AP density `1/2`) this is the `D = o(N)` conclusion
at squared scale; cf. §5 for why it is still short of the master
scale by `√X·(logX)⁴`. -/
theorem tendsto_cubeDiffSq_scaled_of_density229 {k : ℤ}
    (h : CubeFibreDensityHyp229 k) :
    Filter.Tendsto
      (fun X : ℕ => (cubeDiff225 X k) ^ 2 * (Real.log (X : ℝ)) ^ 2 /
          (X : ℝ) ^ 2)
      Filter.atTop (𝓝 0) := by
  have hlim := (tendsto_cubeDiff_scaled_of_density229 h).pow 2
  have hev : (fun X : ℕ => (cubeDiff225 X k) ^ 2 * (Real.log (X : ℝ)) ^ 2 /
        (X : ℝ) ^ 2) =ᶠ[Filter.atTop]
      (fun X : ℕ => (cubeDiff225 X k * Real.log (X : ℝ) / (X : ℝ)) ^ 2) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with X hX1
    have hXne : (X : ℝ) ≠ 0 := by exact_mod_cast (by omega : X ≠ 0)
    field_simp
  exact Filter.Tendsto.congr' hev.symm (by simpa using hlim)

/-- **`chiRep₃ = o(X²/(logX)²)` (Phase 229, Tier B conditional):**
under the fibre-density hypothesis, the full `ℓ = 3` defect
`chiRepFour225 X 3 k ·(logX)²/X² → 0`, by Phase226's exact split
`chiRep = (3/2)(N₁−N/3)² + D²/2` with the real part already
unconditional (Phase228 `tendsto_cubeAdevSq_scaled228`) and the
`D²/2` part from the previous theorem. -/
theorem tendsto_chiRepThree_scaled_zero_of_density229 {k : ℤ} (hk : k ≠ 0)
    (h : CubeFibreDensityHyp229 k) :
    Filter.Tendsto
      (fun X : ℕ => chiRepFour225 X 3 k * (Real.log (X : ℝ)) ^ 2 /
          (X : ℝ) ^ 2)
      Filter.atTop (𝓝 0) := by
  have hlim := (((tendsto_cubeAdevSq_scaled228 hk).const_mul (3 / 2)).add
    ((tendsto_cubeDiffSq_scaled_of_density229 h).div_const 2))
  have hev : (fun X : ℕ => chiRepFour225 X 3 k * (Real.log (X : ℝ)) ^ 2 /
        (X : ℝ) ^ 2) =ᶠ[Filter.atTop]
      (fun X : ℕ => (3 / 2) * (((cubeCount225 X k 1 : ℝ) -
            ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3) ^ 2 *
          (Real.log (X : ℝ)) ^ 2 / (X : ℝ) ^ 2) +
        ((cubeDiff225 X k) ^ 2 * (Real.log (X : ℝ)) ^ 2 / (X : ℝ) ^ 2) / 2) := by
    filter_upwards with X
    rw [chiRepFour225_three_eq_adev_diff226]
    ring
  exact Filter.Tendsto.congr' hev.symm (by simpa using hlim)

/-! ## 5. Eisenstein `z = 1` fibre (named) and the scale gap (Tier A) -/

/-- **`z = 1` fibre = `x²+27y²` primes (Phase 229; conditional on
`CubicReciprocityHyp224`, Phase224 — the Eisenstein `ℤ[ω]` route):**
`N₁(X) = #{p ∈ AP₃(X) : p = x²+27y²}`.  This identifies only the
`z = 1` fibre (real part); the `ω` vs `ω²` split of §4 is not
touched by it. -/
theorem cubeCount_one_eq_form27_of_recip229 {k : ℤ}
    (hrec : CubicReciprocityHyp224) (X : ℕ) :
    cubeCount225 X k 1 =
      ((apFinset169 X 3 (E4' 3 k)).filter
        (fun p => representedByCubicForm223 p)).card := by
  rw [cubeCount225_one_eq_card225]
  unfold cubicResidueAPFinset220
  congr 1
  apply Finset.filter_congr
  intro p hp
  obtain ⟨-, -, hpprime, -, hdvd⟩ := mem_apFinset169.mp hp
  have h6 : 6 ∣ p - 1 := by
    obtain ⟨c, hc⟩ := hdvd
    exact ⟨c, by omega⟩
  exact eisensteinCubicFormInput223_of_cubicReciprocity224 hrec p hpprime h6

/-- **Phase226 Eisenstein inputs imply `CubicReciprocityHyp224`
(Phase 229 restatement):** cubic reciprocity at `2` in `ℤ[ω]`,
splitting with primary associate, and the symbol/residue
identification (`CubicReciprocityHyp226`, `SplitPrimaryHyp226`,
`CubicSymbolTwoResidueHyp226` — all open, Phase226Reciprocity) give
the previous theorem's hypothesis, via Phase226's proved bridge
`cubicReciprocityHyp224_of_226`. -/
theorem cubicReciprocityHyp224_of_226inputs229
    (hrec : CubicReciprocityHyp226) (hsplit : SplitPrimaryHyp226)
    (hres : CubicSymbolTwoResidueHyp226) :
    CubicReciprocityHyp224 :=
  cubicReciprocityHyp224_of_226 hrec hsplit hres

/-- **Principal-scale gap (Phase 229 restatement of Phase228 Tier A
arithmetic):** `X²/(logX)² = (√X·(logX)⁴)·(X√X/(logX)⁶)`.  Hence the
conditional `D² = o(X²/(logX)²)` (§4) and the master-scale target
`D² = O(X√X/(logX)⁶)` (`CubicDiffFourScale226`, Phase226) differ by
exactly the factor `√X·(logX)⁴`: closing the master at `ℓ = 3`
needs a *rate*, not only the qualitative `o(N)`. -/
theorem xSq_logSq_gap229 {X : ℕ} (hL : Real.log (X : ℝ) ≠ 0) :
    (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 =
      (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 4) *
        ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) :=
  xSq_logSq_gap228 hL

end ProofGen.Erdos479
