module

public import ProofGen.Erdos479.Phase95SubfieldBridge
public import ProofGen.Erdos479.Phase232StitchZetaOmega
public import ProofGen.Erdos479.Phase237DedekindPsiRate
public import ProofGen.Erdos479.Phase237FourRepL3

/-!
# Erdős Problem 479: Phase 237 (sub-file)
## Relative Chebotarev `M4/ℚ(ω)`: the `D`-limit

## Source

`research/wave4/DISC_G_kummer.md`, ranked target 8: "Relative Chebotarev
`M4/ℚ(ω)`: the `D`-limit" (class 2, difficulty 4).  The memo's plan is to
prove relative Chebotarev for the cyclic cubic `M4/ℚ(ω)` by Möbius inversion
over the subfields `{ℚ, ℚ(ω), ℚ(∛2), M4}` from PIT for every number field,
"then identify `z_p` with the cubic Kummer symbol".  The memo also records
the obstruction: PIT over `ℚ` sees only conjugacy classes
(`Phase229DSq.lean:29–43, 268–290`), so the `ℚ(ω)` refinement is the missing
ingredient.

## The `D` statistic and the exact reduction

At `ℓ = 3`, `D = cubeDiff225 X k = N_ω − N_{ω²}` is the difference of the
two nonprincipal fibre counts of the chosen Kummer values
`powResidueVal169 p 3 4` (`Phase225EqualPair.lean:231,323`).  The `D`-limit
is `D·log X / X → 0` (`DLimit237`).

`RelativeSplitDensityM4Hyp237 k` is the same statement in *relative split*
language: the two nonprincipal Frobenius classes of the cyclic cubic
`M4/ℚ(ω)` each have density `1/6` among rational primes, i.e. relative
density `1/3` among the primes split in `ℚ(ω)`.  The tree already proves
the two lumped densities over `ℚ` (`N₁ ↦ 1/6`, `N − N₁ ↦ 1/3`,
`tendsto_cubeCount_one225`, `tendsto_cubeNonprincipal225`).

This file re-states and sharpens the reduction in the `M4` vocabulary
(the Phase 229 reduction `cubeFibreDensityHyp229_iff` is re-proved here,
since `Phase229DSq` is not in this file's import closure):

* `dLimit_iff_relativeSplit237` : `DLimit237 k ↔ RelativeSplitDensityM4Hyp237 k`
  (`k ≠ 0`);
* `principalClassFraction237` : **the principal class is unconditional**,
  `N₁/N → 1/3`;
* `splitCountM4_fraction237` : the same in the subfield-bridge form
  `#{p ≤ X split in M4} / #AP₃(X) → 1/3`, which is exactly
  `1/[M4:ℚ(ω)] = 1/3`: the relative split density of `M4` over `ℚ(ω)` at the
  principal class is proved.  (This is the Möbius-inversion step the memo
  proposes, at the class where it can be done unconditionally.)
* `dLimit_iff_relativeSplitFraction237` : the three-class relative
  equidistribution form is equivalent to the `D`-limit, because the
  principal class is already known.

## The Chebotarev input (`RelativeChebotarevM4Hyp237`)

The genuinely relative statement over `ℚ(ω)` is about prime ideals of
`𝓞(ℚ(ω))` and the cubic Hecke character `ψ` of `ℚ(ω)` (the Frobenius
character of `Gal(M4/ℚ(ω)) ≅ μ₃`).  It is stated as a `Prop`
(`RelativeChebotarevM4Hyp237`): the character sums over prime ideals are
`o(#prime ideals)` for `ψ` and `ψ²`.  §4 proves the orthogonality
equivalence with equidistribution of the three Hecke classes
(`heckeFiber_equidistribution237`), and the abstract conjugation-pair lemma
`classPair_eq237` showing that the *ideal-level* classes of `ψ` and `ψ²`
always come in conjugate pairs.

The tree's `ψ_K` machinery at `ℚ(ω)` (`exists_psiK_rect230_three237`,
`Phase237DedekindPsiRate`) and the factorization
`ζ_{ℚ(ω)} = ζ·L(χ₃)` (`zetaExtension_three_factor232`, Phase 232) control
the trivial and the quadratic Dirichlet character only: `ζ_{ℚ(ω)}` cannot
separate `ω` from `ω²` (Phase 232 header §2), which is exactly why the
cubic Hecke input is not in the tree.

## What is open

`RelativeChebotarevM4Hyp237` (Hecke PIT for the cubic character `ψ`) is
**open** in this file: it is a `Prop`, not an axiom, and nothing here proves
it.  Moreover the prime-ideal statement alone does **not** give the
`D`-limit: the two nonprincipal classes over all prime ideals are conjugate
pairs (`classPair_eq237`), so a fixed-place selection (the opaque
`powResidueVal169` choice) is still needed; that selection is the open
`CubicSymbolMatch237` content of `IsRecipChoice224` (Phase 224) and is
documented, not assumed.
`DLimit237`, `RelativeSplitDensityM4Hyp237`, `RelativeSplitFractionM4Hyp237`
are all open (`RelativeSplitFractionM4Hyp237 k ↔ DLimit237 k` is proved).
Erdős 479 remains **OPEN**; no infinitude is claimed.

No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter
open scoped NumberField Topology

/-! ## 1. The `D`-limit and its absolute-value form -/

/-- **The `D`-limit (Phase 237; OPEN, named):** the cube difference
`D = N_ω − N_{ω²}` at `ℓ = 3` is `o(X/log X)`, i.e. `D·log X / X → 0`.
By `dLimit_iff_relativeSplit237` this is exactly the relative
equidistribution of the two nonprincipal Frobenius classes of `M4/ℚ(ω)`. -/
def DLimit237 (k : ℤ) : Prop :=
  Filter.Tendsto (fun X : ℕ => cubeDiff225 X k * Real.log (X : ℝ) / (X : ℝ))
    Filter.atTop (𝓝 0)

/-- The absolute-value form of the `D`-limit (independent of the `ω`/`ω²`
labelling convention). -/
def AbsDLimit237 (k : ℤ) : Prop :=
  Filter.Tendsto (fun X : ℕ => |cubeDiff225 X k| * Real.log (X : ℝ) / (X : ℝ))
    Filter.atTop (𝓝 0)

/-- `|f|·c → 0 ↔ f·c → 0` for `c ≥ 0` eventually. -/
theorem abs_mul_iff_mul237 {f c : ℕ → ℝ} (hc : ∀ᶠ X : ℕ in Filter.atTop, 0 ≤ c X) :
    Filter.Tendsto (fun X => |f X| * c X) Filter.atTop (𝓝 0) ↔
      Filter.Tendsto (fun X => f X * c X) Filter.atTop (𝓝 0) := by
  have h₁ : (fun X => ‖f X * c X‖) =ᶠ[Filter.atTop] (fun X => |f X| * c X) := by
    filter_upwards [hc] with X hX
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hX]
  constructor
  · intro h
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (Filter.Tendsto.congr' h₁.symm h)
  · intro h
    exact Filter.Tendsto.congr' h₁ (tendsto_zero_iff_norm_tendsto_zero.mp h)

/-- **The `D`-limit is labelling-independent:** `|D|·log X/X → 0` iff
`D·log X/X → 0` (the `ω ↔ ω²` swap negates `D`). -/
theorem absDLimit237_iff_dLimit237 (k : ℤ) : AbsDLimit237 k ↔ DLimit237 k := by
  have h := abs_mul_iff_mul237 (f := fun X => cubeDiff225 X k)
    (c := fun X => Real.log (X : ℝ) / (X : ℝ)) (by
      filter_upwards [Filter.eventually_ge_atTop 1] with X hX
      have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      exact div_nonneg (Real.log_nonneg hX1) (by linarith))
  have h2 : (fun X : ℕ => cubeDiff225 X k * (Real.log (X : ℝ) / (X : ℝ))) =
      (fun X : ℕ => cubeDiff225 X k * Real.log (X : ℝ) / (X : ℝ)) := by
    funext X; ring
  have h3 : (fun X : ℕ => |cubeDiff225 X k| * (Real.log (X : ℝ) / (X : ℝ))) =
      (fun X : ℕ => |cubeDiff225 X k| * Real.log (X : ℝ) / (X : ℝ)) := by
    funext X; ring
  rw [h3, h2] at h
  exact h

/-! ## 2. Relative split density at `ℚ(ω)` and the exact reduction -/

/-- **Relative split density of `M4` over `ℚ(ω)` (Phase 237; OPEN, named):**
the two nonprincipal Frobenius classes of the cyclic cubic `M4/ℚ(ω)` each
have density `1/6` among rational primes (relative density `1/3` among the
primes split in `ℚ(ω)`).  This is Phase 229's `CubeFibreDensityHyp229`
under the Phase 237 relative-Chebotarev name. -/
def RelativeSplitDensityM4Hyp237 (k : ℤ) : Prop :=
  Filter.Tendsto
      (fun X : ℕ => (cubeCount225 X k omega220 : ℝ) *
        Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 (1 / 6)) ∧
    Filter.Tendsto
      (fun X : ℕ => (cubeCount225 X k (omega220 ^ 2) : ℝ) *
        Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 (1 / 6))

/-- **The exact reduction (Phase 237):** for `k ≠ 0`, the `D`-limit is
exactly the relative split density of `M4` over `ℚ(ω)`; this is Phase 229's
`cubeFibreDensityHyp229_iff` re-proved inside this import closure.
Forward: difference of the two fibre limits.  Backward: the lumped density
`(N_ω + N_{ω²})·log X/X → 1/3` (`tendsto_cubeNonprincipal225`) split by
`N_ω = ((N_ω+N_{ω²}) + D)/2`, `N_{ω²} = ((N_ω+N_{ω²}) − D)/2`. -/
theorem dLimit_iff_relativeSplit237 {k : ℤ} (hk : k ≠ 0) :
    DLimit237 k ↔ RelativeSplitDensityM4Hyp237 k := by
  have hsum : Filter.Tendsto
      (fun X : ℕ => ((cubeCount225 X k omega220 : ℝ) +
          (cubeCount225 X k (omega220 ^ 2) : ℝ)) *
        Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 (1 / 3)) := by
    refine (tendsto_cubeNonprincipal225 hk).congr (fun X => ?_)
    have hN := apFinset169_three_card_cast225 (X := X) (k := k)
    congr 2
    linarith
  constructor
  · intro hD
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
  · rintro ⟨hω, hω2⟩
    have hlim := hω.sub hω2
    rw [show (1 / 6 : ℝ) - 1 / 6 = 0 by norm_num] at hlim
    refine hlim.congr (fun X => ?_)
    unfold cubeDiff225
    ring

/-- **The three-class relative equidistribution (Phase 237; OPEN, named):**
the principal and the two nonprincipal Frobenius classes of `M4/ℚ(ω)` each
have relative density `1/3` among the primes of `ℚ(ω)` (the AP primes
`p ≡ 1 (mod 6)`).  This is the relative Chebotarev statement in the concrete
count language. -/
def RelativeSplitFractionM4Hyp237 (k : ℤ) : Prop :=
  Filter.Tendsto
      (fun X : ℕ => (cubeCount225 X k 1 : ℝ) /
        ((apFinset169 X 3 (E4' 3 k)).card : ℝ))
      Filter.atTop (𝓝 (1 / 3)) ∧
    Filter.Tendsto
      (fun X : ℕ => (cubeCount225 X k omega220 : ℝ) /
        ((apFinset169 X 3 (E4' 3 k)).card : ℝ))
      Filter.atTop (𝓝 (1 / 3)) ∧
    Filter.Tendsto
      (fun X : ℕ => (cubeCount225 X k (omega220 ^ 2) : ℝ) /
        ((apFinset169 X 3 (E4' 3 k)).card : ℝ))
      Filter.atTop (𝓝 (1 / 3))

/-- **Ratio from scaled limit (Phase 237):** if `f·log X/X → L` then
`f/N → L/(1/2)`, using the AP density `N·log X/X → 1/2`
(`tendsto_apFinset169_three170`).  This is Phase 229's
`tendsto_div_apCard_of_scaled229`. -/
theorem tendsto_div_apCard_of_scaled237 {f : ℕ → ℝ} {k : ℤ} (hk : k ≠ 0) {L : ℝ}
    (hf : Filter.Tendsto (fun X : ℕ => f X * Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 L)) :
    Filter.Tendsto
      (fun X : ℕ => f X / ((apFinset169 X 3 (E4' 3 k)).card : ℝ))
      Filter.atTop (𝓝 (L / (1 / 2))) := by
  have hAP := tendsto_apFinset169_three170 hk
  have hAP0 : ∀ᶠ X : ℕ in Filter.atTop,
      ((apFinset169 X 3 (E4' 3 k)).card : ℝ) ≠ 0 := by
    filter_upwards [hAP.eventually (IsOpen.mem_nhds isOpen_ne
      (by norm_num : (1 / 2 : ℝ) ≠ 0))] with X hX
    intro h0
    exact hX (by rw [h0]; ring)
  have heq : (fun X : ℕ => f X /
        ((apFinset169 X 3 (E4' 3 k)).card : ℝ)) =ᶠ[Filter.atTop]
      (fun X : ℕ => ((f X * Real.log (X : ℝ) / (X : ℝ)) /
          (((apFinset169 X 3 (E4' 3 k)).card : ℝ) *
            Real.log (X : ℝ) / (X : ℝ)))) := by
    filter_upwards [hAP0, Filter.eventually_ge_atTop 2] with X hXpos hX2
    have hxne : (X : ℝ) ≠ 0 := by exact_mod_cast (by omega : X ≠ 0)
    have hlogne : Real.log (X : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < X))).ne'
    field_simp
  have hdiv := hf.div hAP (by norm_num : (1 / 2 : ℝ) ≠ 0)
  exact Filter.Tendsto.congr' heq.symm hdiv

/-- **The principal class is unconditional (Phase 237):** the fraction of AP
primes with `z_p = 1` tends to `1/3`, from the proved densities
`N₁·log X/X → 1/6` and `N·log X/X → 1/2`
(`tendsto_cubeCount_one225`, `tendsto_apFinset169_three170`). -/
theorem principalClassFraction237 {k : ℤ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ => (cubeCount225 X k 1 : ℝ) /
        ((apFinset169 X 3 (E4' 3 k)).card : ℝ))
      Filter.atTop (𝓝 (1 / 3)) := by
  have h := tendsto_div_apCard_of_scaled237 hk (tendsto_cubeCount_one225 hk)
  rw [show (1 / 6 : ℝ) / (1 / 2) = 1 / 3 by norm_num] at h
  exact h

/-- Multiplication back (Phase 237): a fibre fraction limit `f/N → a` plus
the AP scaled limit `N·log X/X → b` (`b ≠ 0`) gives `f·log X/X → a·b`. -/
theorem tendsto_fibreDensity_of_fraction237 {N f : ℕ → ℕ} {a b : ℝ}
    (hN : Filter.Tendsto (fun X : ℕ => (N X : ℝ) * Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 b))
    (hb : b ≠ 0)
    (h : Filter.Tendsto (fun X : ℕ => (f X : ℝ) / (N X : ℝ))
      Filter.atTop (𝓝 a)) :
    Filter.Tendsto (fun X : ℕ => (f X : ℝ) * Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 (a * b)) := by
  have hN0 : ∀ᶠ X : ℕ in Filter.atTop, (N X : ℝ) ≠ 0 := by
    filter_upwards [hN.eventually (IsOpen.mem_nhds isOpen_ne hb)] with X hX
    intro h0
    exact hX (by rw [h0]; ring)
  have hmul := h.mul hN
  refine hmul.congr' ?_
  filter_upwards [hN0, Filter.eventually_ge_atTop 2] with X hX hX2
  have hxne : (X : ℝ) ≠ 0 := by exact_mod_cast (by omega : X ≠ 0)
  field_simp

/-- **Relative fractions are equivalent to the fibre densities**
(Phase 237): the three-class relative equidistribution is equivalent to the
two nonprincipal densities `1/6` (the principal class is unconditional,
`principalClassFraction237`), using `N·log X/X → 1/2`. -/
theorem relativeSplitFraction_iff_density237 {k : ℤ} (hk : k ≠ 0) :
    RelativeSplitFractionM4Hyp237 k ↔ RelativeSplitDensityM4Hyp237 k := by
  have hN := tendsto_apFinset169_three170 hk
  constructor
  · rintro ⟨-, hω, hω2⟩
    constructor
    · have h := tendsto_fibreDensity_of_fraction237
        (N := fun X => (apFinset169 X 3 (E4' 3 k)).card)
        (f := fun X => cubeCount225 X k omega220) (a := 1 / 3) (b := 1 / 2)
        hN (by norm_num) hω
      simpa only [show (1 / 3 : ℝ) * (1 / 2) = 1 / 6 by norm_num] using h
    · have h := tendsto_fibreDensity_of_fraction237
        (N := fun X => (apFinset169 X 3 (E4' 3 k)).card)
        (f := fun X => cubeCount225 X k (omega220 ^ 2)) (a := 1 / 3) (b := 1 / 2)
        hN (by norm_num) hω2
      simpa only [show (1 / 3 : ℝ) * (1 / 2) = 1 / 6 by norm_num] using h
  · rintro ⟨hω, hω2⟩
    refine ⟨principalClassFraction237 hk, ?_, ?_⟩
    · simpa only [show (1 / 6 : ℝ) / (1 / 2) = 1 / 3 by norm_num] using
        tendsto_div_apCard_of_scaled237 hk hω
    · simpa only [show (1 / 6 : ℝ) / (1 / 2) = 1 / 3 by norm_num] using
        tendsto_div_apCard_of_scaled237 hk hω2

/-- **The `D`-limit is the three-class relative equidistribution**
(Phase 237): `DLimit237 k ↔ RelativeSplitFractionM4Hyp237 k` for `k ≠ 0`,
by the two equivalences above. -/
theorem dLimit_iff_relativeSplitFraction237 {k : ℤ} (hk : k ≠ 0) :
    DLimit237 k ↔ RelativeSplitFractionM4Hyp237 k :=
  (dLimit_iff_relativeSplit237 hk).trans (relativeSplitFraction_iff_density237 hk).symm

/-! ## 3. The principal class through the subfield bridge `M4/ℚ(ω)` -/

/-- The `z = 1` fibre count is Phase 221's residue count
(definitional). -/
theorem residueCount221_three_eq_cubeCount237 (X : ℕ) (k : ℤ) (v : ℂ) :
    residueCount221 powResidueVal169 X 3 (4 : ℤ) (E4' 3 k) v =
      (cubeCount225 X k v : ℝ) := rfl

/-- **Principal-class relative split density of `M4` over `ℚ(ω)`
(Phase 237, UNCONDITIONAL):** the fraction of AP primes that split
completely in `M4 3 k` tends to `1/3 = 1/[M4:ℚ(ω)]`.  The split count is the
`d = 1` class count (`residueCount221_powResidueVal169_one_four237`, the
subfield bridge of `Phase95SubfieldBridge`) and the fraction is
`principalClassFraction237`.  This is the Möbius-inversion step of the memo
at the class where it is unconditional. -/
theorem splitCountM4_fraction237 {k : ℤ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ => ((splitPrimesLe (M4 3 k) X \ E4' 3 k).card : ℝ) /
        ((apFinset169 X 3 (E4' 3 k)).card : ℝ))
      Filter.atTop (𝓝 (1 / 3)) := by
  refine (principalClassFraction237 hk).congr' ?_
  filter_upwards with X
  rw [← residueCount221_three_eq_cubeCount237 X k 1,
    residueCount221_powResidueVal169_one_four237 (by norm_num) hk X]

/-! ## 4. The cubic Hecke character of `ℚ(ω)` and the relative Chebotarev input

The statements below are the ideal-level (Hecke) side of the memo's plan: the
Frobenius character `ψ` of `Gal(M4/ℚ(ω)) ≅ μ₃` is a Hecke character of `ℚ(ω)`,
and relative Chebotarev for `M4/ℚ(ω)` is the assertion that the prime-ideal
sums of `ψ` and `ψ²` are `o(#prime ideals)`.  `ψ` is not constructed in the
tree (Mathlib has only the `HeckeCharacter` type), so the statements are
phrased for an arbitrary Hecke character `χ` of `ℚ(ω)` satisfying the defining
properties of `ψ` (cube-root values, nonprincipal), and the character-sum
input is a named `Prop` (`RelativeChebotarevM4Hyp237`). -/

/-- The Hecke phase of a character at a prime ideal of `ℚ(ω)` of norm `≤ X`:
`χ(𝔭)`, Mathlib's `localValue` (its only evaluation API). -/
noncomputable def heckePhase237 {X : ℕ}
    (χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField 3 ℚ)) (CyclotomicField 3 ℚ))
    (x : {𝔭 : Ideal (𝓞 (CyclotomicField 3 ℚ)) //
      𝔭 ∈ primeIdealsLe (CyclotomicField 3 ℚ) X}) : ℂ :=
  χ.localValue (heckePlace224 x)

/-- Number of prime ideals of `ℚ(ω)` of norm `≤ X` whose Hecke phase is `v`. -/
noncomputable def heckeClassCount237 (X : ℕ)
    (χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField 3 ℚ)) (CyclotomicField 3 ℚ))
    (v : ℂ) : ℕ :=
  ((primeIdealsLe (CyclotomicField 3 ℚ) X).attach.filter
    (fun x => heckePhase237 χ x = v)).card

/-- The `j`-th power Hecke character sum over the prime ideals of `ℚ(ω)` of
norm `≤ X`.  At `j = 2` this is the character sum of `ψ²` (the values are
`ψ(𝔭)²`), which for `ψ` of order `3` is `ψ⁻¹`. -/
noncomputable def heckeCharSum237 (X j : ℕ)
    (χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField 3 ℚ)) (CyclotomicField 3 ℚ)) : ℂ :=
  ∑ x ∈ (primeIdealsLe (CyclotomicField 3 ℚ) X).attach, (heckePhase237 χ x) ^ j

/-- `j = 1` is Phase 224's prime-ideal Hecke sum. -/
theorem heckeCharSum_one_eq_heckePrimeSum237 (X : ℕ)
    (χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField 3 ℚ)) (CyclotomicField 3 ℚ)) :
    heckeCharSum237 X 1 χ = heckePrimeSum224 (ℓ := 3) χ X := by
  unfold heckeCharSum237 heckePrimeSum224 heckePhase237
  simp

/-- The Hecke phase is cube-root valued at every prime ideal (the "cubic"
part of a character of order `3`). -/
def HeckePhaseCubic237
    (χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField 3 ℚ)) (CyclotomicField 3 ℚ)) : Prop :=
  ∀ (X : ℕ) (x : {𝔭 : Ideal (𝓞 (CyclotomicField 3 ℚ)) //
      𝔭 ∈ primeIdealsLe (CyclotomicField 3 ℚ) X}), heckePhase237 χ x ^ 3 = 1

/-- The character is nonprincipal: some unramified prime ideal has phase `≠ 1`. -/
def HeckePhaseNonprincipal237
    (χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField 3 ℚ)) (CyclotomicField 3 ℚ)) : Prop :=
  ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 (CyclotomicField 3 ℚ)),
    χ.IsUnramifiedAt v ∧ χ.localValue v ≠ 1

/-- A cube-root-valued Hecke phase lies in `{1, ω, ω²}`. -/
theorem heckePhase_mem_cube237 {X : ℕ} {χ : NumberField.HeckeCharacter
    (𝓞 (CyclotomicField 3 ℚ)) (CyclotomicField 3 ℚ)}
    (hval : ∀ x : {𝔭 : Ideal (𝓞 (CyclotomicField 3 ℚ)) //
      𝔭 ∈ primeIdealsLe (CyclotomicField 3 ℚ) X}, heckePhase237 χ x ^ 3 = 1)
    (x : {𝔭 : Ideal (𝓞 (CyclotomicField 3 ℚ)) //
      𝔭 ∈ primeIdealsLe (CyclotomicField 3 ℚ) X}) :
    heckePhase237 χ x ∈ ({1, omega220, omega220 ^ 2} : Finset ℂ) := by
  rcases cube_cases225 (hval x) with h | h | h <;> simp [h]

/-- **AP count split at the Hecke level (Phase 237, proved):**
`#prime ideals ≤ X = N₁ + N_ω + N_{ω²}` for a cubic Hecke character. -/
theorem heckeCard_eq_sum_classCount237 {X : ℕ} {χ : NumberField.HeckeCharacter
    (𝓞 (CyclotomicField 3 ℚ)) (CyclotomicField 3 ℚ)} (hval : HeckePhaseCubic237 χ) :
    (primeIdealsLe (CyclotomicField 3 ℚ) X).card =
      heckeClassCount237 X χ 1 + heckeClassCount237 X χ omega220 +
        heckeClassCount237 X χ (omega220 ^ 2) := by
  have hmaps : ∀ x ∈ (primeIdealsLe (CyclotomicField 3 ℚ) X).attach,
      heckePhase237 χ x ∈ ({1, omega220, omega220 ^ 2} : Finset ℂ) :=
    fun x _ => heckePhase_mem_cube237 (hval X) x
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (primeIdealsLe (CyclotomicField 3 ℚ) X).attach)
    (t := ({1, omega220, omega220 ^ 2} : Finset ℂ))
    (f := fun x => heckePhase237 χ x) hmaps
  rw [sum_cube_finset225] at h
  simpa only [heckeClassCount237, Finset.card_attach] using h

/-- **First character sum in class counts (Phase 237, proved):**
`S₁ = N₁ + ω·N_ω + ω²·N_{ω²}`. -/
theorem heckeCharSum_one_eq_classCount237 {X : ℕ} {χ : NumberField.HeckeCharacter
    (𝓞 (CyclotomicField 3 ℚ)) (CyclotomicField 3 ℚ)} (hval : HeckePhaseCubic237 χ) :
    heckeCharSum237 X 1 χ =
      (heckeClassCount237 X χ 1 : ℂ) +
        (heckeClassCount237 X χ omega220 : ℂ) * omega220 +
        (heckeClassCount237 X χ (omega220 ^ 2) : ℂ) * omega220 ^ 2 := by
  have hmaps : ∀ x ∈ (primeIdealsLe (CyclotomicField 3 ℚ) X).attach,
      heckePhase237 χ x ∈ ({1, omega220, omega220 ^ 2} : Finset ℂ) :=
    fun x _ => heckePhase_mem_cube237 (hval X) x
  calc heckeCharSum237 X 1 χ
      = ∑ x ∈ (primeIdealsLe (CyclotomicField 3 ℚ) X).attach, heckePhase237 χ x := by
        unfold heckeCharSum237
        simp
    _ = ∑ v ∈ ({1, omega220, omega220 ^ 2} : Finset ℂ),
          ∑ x ∈ (primeIdealsLe (CyclotomicField 3 ℚ) X).attach.filter
            (fun x => heckePhase237 χ x = v), v :=
        (Finset.sum_fiberwise_of_maps_to' hmaps (fun v => v)).symm
    _ = ∑ v ∈ ({1, omega220, omega220 ^ 2} : Finset ℂ),
          (heckeClassCount237 X χ v : ℂ) * v := by
        apply Finset.sum_congr rfl
        intro v _
        rw [Finset.sum_const, nsmul_eq_mul]
        simp [heckeClassCount237]
    _ = _ := by
        rw [sum_cube_finset225]
        norm_num

/-- **Second character sum in class counts (Phase 237, proved):**
`S₂ = N₁ + ω²·N_ω + ω·N_{ω²}` (the character sum of `ψ²`). -/
theorem heckeCharSum_two_eq_classCount237 {X : ℕ} {χ : NumberField.HeckeCharacter
    (𝓞 (CyclotomicField 3 ℚ)) (CyclotomicField 3 ℚ)} (hval : HeckePhaseCubic237 χ) :
    heckeCharSum237 X 2 χ =
      (heckeClassCount237 X χ 1 : ℂ) +
        (heckeClassCount237 X χ omega220 : ℂ) * omega220 ^ 2 +
        (heckeClassCount237 X χ (omega220 ^ 2) : ℂ) * omega220 := by
  have h4 : (omega220 ^ 2) ^ 2 = omega220 := by
    rw [← pow_mul, show 2 * 2 = 3 + 1 by norm_num, pow_add, omega220_pow_three220, one_mul,
      pow_one]
  have hmaps : ∀ x ∈ (primeIdealsLe (CyclotomicField 3 ℚ) X).attach,
      heckePhase237 χ x ∈ ({1, omega220, omega220 ^ 2} : Finset ℂ) :=
    fun x _ => heckePhase_mem_cube237 (hval X) x
  calc heckeCharSum237 X 2 χ
      = ∑ x ∈ (primeIdealsLe (CyclotomicField 3 ℚ) X).attach, (heckePhase237 χ x) ^ 2 := rfl
    _ = ∑ v ∈ ({1, omega220, omega220 ^ 2} : Finset ℂ),
          ∑ x ∈ (primeIdealsLe (CyclotomicField 3 ℚ) X).attach.filter
            (fun x => heckePhase237 χ x = v), v ^ 2 :=
        (Finset.sum_fiberwise_of_maps_to' hmaps (fun v => v ^ 2)).symm
    _ = ∑ v ∈ ({1, omega220, omega220 ^ 2} : Finset ℂ),
          (heckeClassCount237 X χ v : ℂ) * v ^ 2 := by
        apply Finset.sum_congr rfl
        intro v _
        rw [Finset.sum_const, nsmul_eq_mul]
        simp [heckeClassCount237]
    _ = _ := by
        rw [sum_cube_finset225, h4]
        norm_num

/-- **The three Hecke classes are equidistributed (Phase 237; OPEN, named):**
the principal and the two nonprincipal classes of a cubic Hecke character of
`ℚ(ω)` each have density `1/3` among the prime ideals. -/
def HeckeFiberEquidist237
    (χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField 3 ℚ)) (CyclotomicField 3 ℚ)) : Prop :=
  Tendsto (fun X : ℕ => (heckeClassCount237 X χ 1 : ℝ) /
      ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℝ)) atTop (𝓝 (1 / 3)) ∧
    Tendsto (fun X : ℕ => (heckeClassCount237 X χ omega220 : ℝ) /
      ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℝ)) atTop (𝓝 (1 / 3)) ∧
    Tendsto (fun X : ℕ => (heckeClassCount237 X χ (omega220 ^ 2) : ℝ) /
      ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℝ)) atTop (𝓝 (1 / 3))

/-- **Relative Chebotarev `M4/ℚ(ω)` (Phase 237; OPEN, named `Prop`, NOT an
axiom):** `χ` is a nontrivial cubic Hecke character of `ℚ(ω)` -- the Frobenius
character `ψ` of `Gal(M4/ℚ(ω)) ≅ μ₃`, whose values at prime ideals are cube
roots of unity -- and the prime-ideal character sums of `ψ` and `ψ²` are
`o(#prime ideals)`.

`ψ` itself is not constructed in the tree (Mathlib has only the
`HeckeCharacter` type, no Hecke PIT); this `Prop` names the missing input for
an arbitrary candidate `χ`.  By `heckeFiber_equidistribution237` it is
equivalent to `HeckeFiberEquidist237 χ` (`relativeChebotarev_iff_fiberEquidist237`). -/
def RelativeChebotarevM4Hyp237
    (χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField 3 ℚ)) (CyclotomicField 3 ℚ)) : Prop :=
  HeckePhaseCubic237 χ ∧ HeckePhaseNonprincipal237 χ ∧
    Tendsto (fun X : ℕ => heckeCharSum237 X 1 χ /
      ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ)) atTop (𝓝 0) ∧
    Tendsto (fun X : ℕ => heckeCharSum237 X 2 χ /
      ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ)) atTop (𝓝 0)

/-- `1 + ω + ω² = 0` for `ω = omega220` (Phase 237). -/
theorem one_add_omega_add_sq237 : (1 : ℂ) + omega220 + omega220 ^ 2 = 0 := by
  have h := add_sq_eq_neg_one_of_pow_three_ne_one227
    omega220_pow_three220 omega220_ne_one220
  linear_combination h

/-- **Fourier inversion, principal class (Phase 237, proved):**
`3·n₁ = (n₁+n_ω+n_ω²) + S₁ + S₂`. -/
theorem three_mul_eq_inversion_one237 (a b c : ℂ) :
    (3 : ℂ) * a = (a + b + c) + (a + omega220 * b + omega220 ^ 2 * c) +
      (a + omega220 ^ 2 * b + omega220 * c) := by
  linear_combination -(b + c) * one_add_omega_add_sq237

/-- **Fourier inversion, `ω`-class (Phase 237, proved):**
`3·n_ω = (n₁+n_ω+n_ω²) + ω²·S₁ + ω·S₂`. -/
theorem three_mul_eq_inversion_omega237 (a b c : ℂ) :
    (3 : ℂ) * b = (a + b + c) + omega220 ^ 2 * (a + omega220 * b + omega220 ^ 2 * c) +
      omega220 * (a + omega220 ^ 2 * b + omega220 * c) := by
  linear_combination -(a + c) * one_add_omega_add_sq237 -
    (2 * b + c * omega220) * omega220_pow_three220

/-- **Fourier inversion, `ω²`-class (Phase 237, proved):**
`3·n_ω² = (n₁+n_ω+n_ω²) + ω·S₁ + ω²·S₂`. -/
theorem three_mul_eq_inversion_omegaSq237 (a b c : ℂ) :
    (3 : ℂ) * c = (a + b + c) + omega220 * (a + omega220 * b + omega220 ^ 2 * c) +
      omega220 ^ 2 * (a + omega220 ^ 2 * b + omega220 * c) := by
  linear_combination -(a + b) * one_add_omega_add_sq237 -
    (2 * c + b * omega220) * omega220_pow_three220

/-- **Conjugate classes (Phase 237, abstract):** for a cube-root-valued phase
`φ`, `φ²` is the complex conjugate of `φ`, and the classes of `φ` and `φ²` are
paired by conjugation: the `ω`-class of `φ` is the `ω²`-class of `φ²` and
conversely.  This is the ideal-level pairing of the two nonprincipal Hecke
classes of `ψ` and `ψ²`. -/
theorem classPair_eq237 {ι : Type*} (φ : ι → ℂ) (hφ : ∀ i, φ i ^ 3 = 1) :
    (∀ i, φ i ^ 2 = (starRingEnd ℂ) (φ i)) ∧
      (∀ i, (φ i = omega220 ↔ φ i ^ 2 = omega220 ^ 2) ∧
        (φ i = omega220 ^ 2 ↔ φ i ^ 2 = omega220)) := by
  have h4 : (omega220 ^ 2) ^ 2 = omega220 := by
    rw [← pow_mul, show 2 * 2 = 3 + 1 by norm_num, pow_add, omega220_pow_three220, one_mul,
      pow_one]
  have hω' : omega220 ≠ omega220 ^ 2 := fun h => omega220_sq_ne_omega220225 h.symm
  have h1ω : (1 : ℂ) ≠ omega220 := fun h => omega220_ne_one220 h.symm
  have h1ω2 : (1 : ℂ) ≠ omega220 ^ 2 := fun h => omega220_sq_ne_one225 h.symm
  refine ⟨fun i => (conj_eq_sq_of_pow_three225 (hφ i)).symm, fun i => ?_⟩
  rcases cube_cases225 (hφ i) with h | h | h
  · rw [h]
    simp [h1ω, h1ω2]
  · rw [h]
    simp [omega220_sq_ne_omega220225, hω']
  · rw [h, h4]
    simp [omega220_sq_ne_omega220225, hω']

set_option linter.style.haveILetI false in
/-- **Eventual positivity of the prime-ideal count of `ℚ(ω)` (Phase 237):** a
prime over `2` has norm `4`, so `#prime ideals ≤ X ≥ 1` for `X ≥ 4`. -/
theorem eventually_primeIdealsLe_card_pos237 :
    ∀ᶠ X : ℕ in atTop, 0 < (primeIdealsLe (CyclotomicField 3 ℚ) X).card := by
  obtain ⟨hcard, -, hnorm⟩ :=
    inert_prime_data227 (p := 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨𝔭, h𝔭⟩ := Finset.card_eq_one.mp hcard
  have hmem : 𝔭 ∈ primesOverFinsetP (CyclotomicField 3 ℚ) 2 (by norm_num) := by
    rw [h𝔭]
    exact Finset.mem_singleton_self 𝔭
  obtain ⟨hprime, hlies⟩ :=
    (mem_primesOverFinsetP_iff (K := CyclotomicField 3 ℚ) (p := 2)
      (by norm_num : Nat.Prime 2) (𝔭 := 𝔭)).mp hmem
  haveI : 𝔭.IsPrime := hprime
  haveI : 𝔭.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}) := hlies
  have hspan : (Ideal.span {((2 : ℕ) : ℤ)}) ≠ ⊥ := by
    intro h
    have h2 : (((2 : ℕ) : ℤ)) = 0 := Ideal.span_singleton_eq_bot.mp h
    norm_num at h2
  have hne : 𝔭 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hspan 𝔭
  have hnorm𝔭 : Ideal.absNorm 𝔭 = 2 ^ 2 := hnorm 𝔭 hmem
  filter_upwards [eventually_ge_atTop 4] with X hX
  exact Finset.card_pos.mpr ⟨𝔭, (mem_primeIdealsLe (K := CyclotomicField 3 ℚ)).mpr
    ⟨hprime, hne, by rw [hnorm𝔭]; exact_mod_cast hX⟩⟩

/-- **Class equidistribution iff character sums (Phase 237, proved):**
for a cubic Hecke character of `ℚ(ω)` the three Hecke classes are
equidistributed iff the character sums of `ψ` and `ψ²` are `o(#prime ideals)`
(orthogonality, i.e. Fourier inversion on the class group `μ₃`). -/
theorem heckeFiber_equidistribution237 {χ : NumberField.HeckeCharacter
    (𝓞 (CyclotomicField 3 ℚ)) (CyclotomicField 3 ℚ)} (hval : HeckePhaseCubic237 χ) :
    HeckeFiberEquidist237 χ ↔
      Tendsto (fun X : ℕ => heckeCharSum237 X 1 χ /
        ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ)) atTop (𝓝 0) ∧
      Tendsto (fun X : ℕ => heckeCharSum237 X 2 χ /
        ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ)) atTop (𝓝 0) := by
  have hN0 : ∀ᶠ X : ℕ in atTop,
      ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ) ≠ 0 := by
    filter_upwards [eventually_primeIdealsLe_card_pos237] with X hX
    exact_mod_cast hX.ne'
  have hcard : ∀ X : ℕ, ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ) =
      (heckeClassCount237 X χ 1 : ℂ) + (heckeClassCount237 X χ omega220 : ℂ) +
        (heckeClassCount237 X χ (omega220 ^ 2) : ℂ) := by
    intro X
    rw [heckeCard_eq_sum_classCount237 hval]
    push_cast
    ring
  -- the inversion identities in divided form
  have hid1 : (fun X : ℕ => 3 * ((heckeClassCount237 X χ 1 : ℂ) /
        ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ))) =ᶠ[atTop]
      (fun X : ℕ => 1 + heckeCharSum237 X 1 χ /
          ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ) +
        heckeCharSum237 X 2 χ /
          ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ)) := by
    filter_upwards [hN0] with X hX
    have h1 := heckeCharSum_one_eq_classCount237 (X := X) hval
    have h2 := heckeCharSum_two_eq_classCount237 (X := X) hval
    have h1' : heckeCharSum237 X 1 χ = (heckeClassCount237 X χ 1 : ℂ) +
        omega220 * (heckeClassCount237 X χ omega220 : ℂ) +
        omega220 ^ 2 * (heckeClassCount237 X χ (omega220 ^ 2) : ℂ) := by
      rw [h1]; ring
    have h2' : heckeCharSum237 X 2 χ = (heckeClassCount237 X χ 1 : ℂ) +
        omega220 ^ 2 * (heckeClassCount237 X χ omega220 : ℂ) +
        omega220 * (heckeClassCount237 X χ (omega220 ^ 2) : ℂ) := by
      rw [h2]; ring
    have hinv := three_mul_eq_inversion_one237 (heckeClassCount237 X χ 1 : ℂ)
      (heckeClassCount237 X χ omega220 : ℂ) (heckeClassCount237 X χ (omega220 ^ 2) : ℂ)
    rw [← h1', ← h2', ← hcard] at hinv
    field_simp
    linear_combination hinv
  have hidω : (fun X : ℕ => 3 * ((heckeClassCount237 X χ omega220 : ℂ) /
        ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ))) =ᶠ[atTop]
      (fun X : ℕ => 1 + omega220 ^ 2 * (heckeCharSum237 X 1 χ /
          ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ)) +
        omega220 * (heckeCharSum237 X 2 χ /
          ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ))) := by
    filter_upwards [hN0] with X hX
    have h1 := heckeCharSum_one_eq_classCount237 (X := X) hval
    have h2 := heckeCharSum_two_eq_classCount237 (X := X) hval
    have h1' : heckeCharSum237 X 1 χ = (heckeClassCount237 X χ 1 : ℂ) +
        omega220 * (heckeClassCount237 X χ omega220 : ℂ) +
        omega220 ^ 2 * (heckeClassCount237 X χ (omega220 ^ 2) : ℂ) := by
      rw [h1]; ring
    have h2' : heckeCharSum237 X 2 χ = (heckeClassCount237 X χ 1 : ℂ) +
        omega220 ^ 2 * (heckeClassCount237 X χ omega220 : ℂ) +
        omega220 * (heckeClassCount237 X χ (omega220 ^ 2) : ℂ) := by
      rw [h2]; ring
    have hinv := three_mul_eq_inversion_omega237 (heckeClassCount237 X χ 1 : ℂ)
      (heckeClassCount237 X χ omega220 : ℂ) (heckeClassCount237 X χ (omega220 ^ 2) : ℂ)
    rw [← h1', ← h2', ← hcard] at hinv
    field_simp
    linear_combination hinv
  have hidω2 : (fun X : ℕ => 3 * ((heckeClassCount237 X χ (omega220 ^ 2) : ℂ) /
        ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ))) =ᶠ[atTop]
      (fun X : ℕ => 1 + omega220 * (heckeCharSum237 X 1 χ /
          ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ)) +
        omega220 ^ 2 * (heckeCharSum237 X 2 χ /
          ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ))) := by
    filter_upwards [hN0] with X hX
    have h1 := heckeCharSum_one_eq_classCount237 (X := X) hval
    have h2 := heckeCharSum_two_eq_classCount237 (X := X) hval
    have h1' : heckeCharSum237 X 1 χ = (heckeClassCount237 X χ 1 : ℂ) +
        omega220 * (heckeClassCount237 X χ omega220 : ℂ) +
        omega220 ^ 2 * (heckeClassCount237 X χ (omega220 ^ 2) : ℂ) := by
      rw [h1]; ring
    have h2' : heckeCharSum237 X 2 χ = (heckeClassCount237 X χ 1 : ℂ) +
        omega220 ^ 2 * (heckeClassCount237 X χ omega220 : ℂ) +
        omega220 * (heckeClassCount237 X χ (omega220 ^ 2) : ℂ) := by
      rw [h2]; ring
    have hinv := three_mul_eq_inversion_omegaSq237 (heckeClassCount237 X χ 1 : ℂ)
      (heckeClassCount237 X χ omega220 : ℂ) (heckeClassCount237 X χ (omega220 ^ 2) : ℂ)
    rw [← h1', ← h2', ← hcard] at hinv
    field_simp
    linear_combination hinv
  -- real limit of a class fraction from the complex-cast limit
  have hreal : ∀ (v : ℕ → ℕ) (a : ℝ), Tendsto (fun X : ℕ => (v X : ℂ) /
        ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ)) atTop (𝓝 (a : ℂ)) →
      Tendsto (fun X : ℕ => (v X : ℝ) /
        ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℝ)) atTop (𝓝 a) := by
    intro v a hv
    have hre := (Complex.continuous_re.tendsto (x := (a : ℂ))).comp hv
    change Tendsto (fun X : ℕ => (((v X : ℂ) /
      ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ))).re) atTop (𝓝 a) at hre
    simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re] using hre
  -- from a divided inversion identity and the sum limits, the class limit
  have hclass : ∀ (v : ℕ → ℕ) (F : ℕ → ℂ),
      (fun X : ℕ => 3 * ((v X : ℂ) /
        ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ))) =ᶠ[atTop] F →
      Tendsto F atTop (𝓝 1) →
      Tendsto (fun X : ℕ => (v X : ℝ) /
        ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℝ)) atTop (𝓝 (1 / 3)) := by
    intro v F hF hFt
    have h3 : Tendsto (fun X : ℕ => 3 * ((v X : ℂ) /
          ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ))) atTop (𝓝 1) :=
      hFt.congr' hF.symm
    have hdiv : Tendsto (fun X : ℕ => 3 * ((v X : ℂ) /
          ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ)) / 3) atTop
        (𝓝 ((1 / 3 : ℝ) : ℂ)) := by
      have h := h3.div_const 3
      rwa [show (1 : ℂ) / 3 = ((1 / 3 : ℝ) : ℂ) by norm_num] at h
    have heq : (fun X : ℕ => 3 * ((v X : ℂ) /
          ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ)) / 3) =
        (fun X : ℕ => (v X : ℂ) /
          ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ)) := by
      funext X
      rw [mul_div_cancel_left₀]
      norm_num
    rw [heq] at hdiv
    exact hreal v (1 / 3) hdiv
  constructor
  · rintro ⟨h1, hω, hω2⟩
    have hc1 : Tendsto (fun X : ℕ => (heckeClassCount237 X χ 1 : ℂ) /
        ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ)) atTop
        (𝓝 ((1 / 3 : ℝ) : ℂ)) := by
      have h := (Complex.continuous_ofReal.tendsto (x := (1 / 3 : ℝ))).comp h1
      change Tendsto (fun X : ℕ => ((((heckeClassCount237 X χ 1 : ℝ) /
        ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℝ)) : ℝ) : ℂ)) atTop
        (𝓝 (((1 / 3 : ℝ)) : ℂ)) at h
      simpa only [Complex.ofReal_natCast, Complex.ofReal_div] using h
    have hcω : Tendsto (fun X : ℕ => (heckeClassCount237 X χ omega220 : ℂ) /
        ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ)) atTop
        (𝓝 ((1 / 3 : ℝ) : ℂ)) := by
      have h := (Complex.continuous_ofReal.tendsto (x := (1 / 3 : ℝ))).comp hω
      change Tendsto (fun X : ℕ => ((((heckeClassCount237 X χ omega220 : ℝ) /
        ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℝ)) : ℝ) : ℂ)) atTop
        (𝓝 (((1 / 3 : ℝ)) : ℂ)) at h
      simpa only [Complex.ofReal_natCast, Complex.ofReal_div] using h
    have hcω2 : Tendsto (fun X : ℕ => (heckeClassCount237 X χ (omega220 ^ 2) : ℂ) /
        ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ)) atTop
        (𝓝 ((1 / 3 : ℝ) : ℂ)) := by
      have h := (Complex.continuous_ofReal.tendsto (x := (1 / 3 : ℝ))).comp hω2
      change Tendsto (fun X : ℕ => ((((heckeClassCount237 X χ (omega220 ^ 2) : ℝ) /
        ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℝ)) : ℝ) : ℂ)) atTop
        (𝓝 (((1 / 3 : ℝ)) : ℂ)) at h
      simpa only [Complex.ofReal_natCast, Complex.ofReal_div] using h
    have hzero : ((1 / 3 : ℝ) : ℂ) + omega220 * ((1 / 3 : ℝ) : ℂ) +
        omega220 ^ 2 * ((1 / 3 : ℝ) : ℂ) = 0 := by
      linear_combination ((1 / 3 : ℝ) : ℂ) * one_add_omega_add_sq237
    constructor
    · have hlim : Tendsto (fun X : ℕ => (heckeClassCount237 X χ 1 : ℂ) /
            ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ) +
          omega220 * ((heckeClassCount237 X χ omega220 : ℂ) /
            ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ)) +
          omega220 ^ 2 * ((heckeClassCount237 X χ (omega220 ^ 2) : ℂ) /
            ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ))) atTop
          (𝓝 (((1 / 3 : ℝ) : ℂ) + omega220 * ((1 / 3 : ℝ) : ℂ) +
            omega220 ^ 2 * ((1 / 3 : ℝ) : ℂ))) :=
        (hc1.add (hcω.const_mul omega220)).add (hcω2.const_mul (omega220 ^ 2))
      rw [hzero] at hlim
      refine hlim.congr' ?_
      filter_upwards [hN0] with X hX
      rw [heckeCharSum_one_eq_classCount237 (X := X) hval]
      field_simp
    · have hlim : Tendsto (fun X : ℕ => (heckeClassCount237 X χ 1 : ℂ) /
            ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ) +
          omega220 ^ 2 * ((heckeClassCount237 X χ omega220 : ℂ) /
            ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ)) +
          omega220 * ((heckeClassCount237 X χ (omega220 ^ 2) : ℂ) /
            ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ))) atTop
          (𝓝 (((1 / 3 : ℝ) : ℂ) + omega220 ^ 2 * ((1 / 3 : ℝ) : ℂ) +
            omega220 * ((1 / 3 : ℝ) : ℂ))) :=
        (hc1.add (hcω.const_mul (omega220 ^ 2))).add (hcω2.const_mul omega220)
      have hzero2 : ((1 / 3 : ℝ) : ℂ) + omega220 ^ 2 * ((1 / 3 : ℝ) : ℂ) +
          omega220 * ((1 / 3 : ℝ) : ℂ) = 0 := by
        linear_combination ((1 / 3 : ℝ) : ℂ) * one_add_omega_add_sq237
      rw [hzero2] at hlim
      refine hlim.congr' ?_
      filter_upwards [hN0] with X hX
      rw [heckeCharSum_two_eq_classCount237 (X := X) hval]
      field_simp
  · rintro ⟨hS1, hS2⟩
    have hlim1 : Tendsto (fun X : ℕ => 1 + heckeCharSum237 X 1 χ /
          ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ) +
        heckeCharSum237 X 2 χ /
          ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ)) atTop (𝓝 1) := by
      have h := ((tendsto_const_nhds (x := (1 : ℂ)) (f := atTop)).add hS1).add hS2
      simpa using h
    have hlimω : Tendsto (fun X : ℕ => 1 + omega220 ^ 2 * (heckeCharSum237 X 1 χ /
          ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ)) +
        omega220 * (heckeCharSum237 X 2 χ /
          ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ))) atTop (𝓝 1) := by
      have h := ((tendsto_const_nhds (x := (1 : ℂ)) (f := atTop)).add
        (hS1.const_mul (omega220 ^ 2))).add (hS2.const_mul omega220)
      simpa using h
    have hlimω2 : Tendsto (fun X : ℕ => 1 + omega220 * (heckeCharSum237 X 1 χ /
          ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ)) +
        omega220 ^ 2 * (heckeCharSum237 X 2 χ /
          ((primeIdealsLe (CyclotomicField 3 ℚ) X).card : ℂ))) atTop (𝓝 1) := by
      have h := ((tendsto_const_nhds (x := (1 : ℂ)) (f := atTop)).add
        (hS1.const_mul omega220)).add (hS2.const_mul (omega220 ^ 2))
      simpa using h
    exact ⟨hclass _ _ hid1 hlim1, hclass _ _ hidω hlimω, hclass _ _ hidω2 hlimω2⟩

/-- **Relative Chebotarev iff class equidistribution (Phase 237, proved):** for a
cubic Hecke character the named Chebotarev input is exactly equidistribution of
the three Hecke classes (`heckeFiber_equidistribution237`). -/
theorem relativeChebotarev_iff_fiberEquidist237
    (χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField 3 ℚ)) (CyclotomicField 3 ℚ)) :
    RelativeChebotarevM4Hyp237 χ ↔
      HeckePhaseCubic237 χ ∧ HeckePhaseNonprincipal237 χ ∧ HeckeFiberEquidist237 χ := by
  rw [RelativeChebotarevM4Hyp237]
  constructor
  · rintro ⟨hval, hnp, h1, h2⟩
    exact ⟨hval, hnp, (heckeFiber_equidistribution237 hval).mpr ⟨h1, h2⟩⟩
  · rintro ⟨hval, hnp, heq⟩
    exact ⟨hval, hnp, (heckeFiber_equidistribution237 hval).mp heq⟩

end ProofGen.Erdos479
