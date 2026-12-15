module

public import ProofGen.Erdos479.Phase229DSq
public import ProofGen.Erdos479.Phase237OrbitWithin
public import ProofGen.Erdos479.Phase237OrbitImplies
public import ProofGen.Erdos479.Phase230Consolidate

/-!
# Erdős Problem 479: Phase 237 (sub-file)
## Choice-dependence of the `a = 4` χ² input, and its choice-free orbit replacement

## What this file does

`FourRepChiSq225 k` (`Phase225SignedAssembly.lean:325`) is a bound on
the repaired `a = 4` Pearson statistic `chiRepFour225`, which is built
from `powResidueVal169` (`Phase169AvgCheb.lean:279`) — a
`Classical.choose`, hence an *opaque labelling*.  The only proved spec
is `Admissible220` (`Phase220Canonical.lean:100`), it is preserved by
per-prime unit twists (`admissible220_twist`, `Phase220Canonical.lean:137`),
and twists move `chiRepFour225`.

**The exact statement proved in the tree** (`tendsto_advCubeDiff_scaled229`,
`Phase229DSq.lean:275`): for the adversarial family
`advFourVal227` (`Phase227FourCubic.lean:647`, `1` on Kummer residues,
`primRoot221 ℓ` off them; its `a = 4` values satisfy the `a = 4` spec
clauses of `Admissible220` on the AP finset, cf.
`advFourVal227_eq_one_iff227` / `advFourVal227_eq_prim_iff227`) and
`k ≠ 0`,

```
D(adv)·log X / X → 1/3,     D(adv) = N_ω(adv) − N_{ω²}(adv).
```

This file *adapts* that statement to the χ² statistic (the literal
`¬ FourRepChiSq225 k` is a statement about the opaque chosen family and
is **not** claimed; only the generic family statement is refuted):

* `chiRepFourZ237 z X ℓ k` is the repaired statistic of an arbitrary
  family `z`; `chiRepFourZ237_powResidueVal169` identifies it with
  `chiRepFour225` at `z = powResidueVal169`;
* `FourRepChiSqZ237 z k` is the corresponding bound, and
  `fourRepChiSqZ237_powResidueVal169_iff` is `Iff.rfl` with
  `FourRepChiSq225`;
* `cubeDiffZ229_sq_le_four_mul_chiRepFourZ237`: at `ℓ = 3`, for any `z`
  with `z_p³ = 1` on the AP finset, `D(z)² ≤ 4·chiRep₃(z)`
  (`chiRep₃ = (1/3)∑_{j=1,2}‖S_j‖² ≥ (1/3)‖S₁‖² ≥ (1/3)(Im S₁)²`
  and `Im S₁ = (√3/2)·D`);
* `advFourVal227_pow_three237`: the adversarial family has cube-root
  values, so `not_fourRepChiSqZ237_advFourVal227` follows: the χ² bound
  fails for the adversarial family, because
  `chiRep₃ ≍ X²/(log X)²` against the master scale `X√X/(log X)⁶`.
  This is exactly the strategic guard of `research/wave4/DISC_G_kummer.md`
  (§3 target 10): the `χ²` route is a gamble on the choice.

## The choice-free form

`FourRepChiSq225CF k` is the **orbit-pair form**

```
OrbitKLogFive237 k ∧ OrbitFourLogFive237 k
```

(the summed orbit parts of the Pearson statistics, `Phase237OrbitWithin.lean:481,488`).
It is the robust half: the orbit aggregate is the unit-twist invariant
minimum of `χ²` over a twist class (`orbitWeighted237_twist_eq237'`
below records the invariance for the `a = k` aggregate from
`orbitCount235_twist_eq235`; the exact twist-class minimum is
`Phase237TwistNormalForm`'s `orbitWeighted237_twist_eq237` /
`withinOrbit_twist_eq_remainder237`).  Proved here:

* `fourRepChiSq225CF_iff_orbitPair237` (definitional);
* `kummerSignedRemainder220_of_fourRepChiSq225CF`: the choice-free pair
  implies `KummerSignedRemainder220 k` (`k ≠ 0`), the choice-free
  signed remainder, via `kummerSignedRemainder220_of_orbit`;
* `orbitFourLogFive237_of_fourRepChiSq225`: `FourRepChiSq225` implies
  the `a = 4` half of `FourRepChiSq225CF` (through
  `FourChiSqLogFive230_of_fourRepChiSq225` and
  `orbitFourLogFive237_of_fourChiSqLogFive230`); no converse is known;
* `fourRepChiSq225CF_of_mixedWeak229` and
  `fourRepChiSq225CF_of_chiSqPair237`: the old χ²-type inputs land in
  the choice-free form;
* `terminal_package230_CF`: the Phase 230 master with
  `FourRepChiSq225CF` in place of the `WeakK229 k ∧ FourRepChiSq225 k`
  pair.

## Which terminal masters depend on the choice-dependent form

* **Choice-dependent consumers** (they take `FourRepChiSq225`):
  `terminal_package230` (`Phase230Consolidate.lean:347`),
  `terminal_package230_signed` (`:383`),
  `terminal_package230_of_weak228` (`:397`),
  `A_six_infinite_terminal_package230` (`:414`) and
  `A_ten_infinite_terminal_package230` (`:428`).  **The choice-free form
  suffices for them**: `FourRepChiSq225CF` already implies
  `KummerSignedRemainder220`, which is all the master consumes downstream
  (`terminal_package230_CF` here; the other variants differ only in how
  they feed the same signed input).
* **No dependence**: `terminal_package230_geoConst`
  (`Phase230Consolidate.lean:372`) consumes only the downstream signed
  form `KummerSignedRemainderGeoConst229` (choice-free), and
  `terminal_package231` (`Phase231CanonicalChain.lean:335`) together
  with its `k = 6, 10` corollaries consumes `KummerSignedRemainderC231`,
  which is *equivalent* to the choice-free `KummerSignedRemainder220`
  (`KummerSignedRemainderC231_iff_220`, `Phase231CanonicalChain.lean:241`);
  `A_infinite_of_APDevSmall_KummerSignedC231_SignedEquid_abc231`
  (`Phase231CanonicalChain.lean:381`) likewise takes `C231` directly.

## Honesty notes

`not_fourRepChiSqZ237_advFourVal227` refutes the χ² bound only for the
adversarial *admissible* labelling, not for the opaque chosen one; it
proves that the bound is not a consequence of the proved spec.  The
`DISC_G` memo's proposals that `KummerSignedRemainder220` / `C231` are
false at square `k` are *not* formalized here.  `KummerSignedRemainder220`,
`OrbitKLogFive237`, `OrbitFourLogFive237`, `FourRepChiSq225`,
`MixedWeak229 = WeakK229 ∧ FourRepChiSq225` and every other named form
remain **open**; no infinitude is claimed.  Erdős 479 remains **OPEN**.

Every declaration below is fully proved: no incomplete proofs, no
custom axioms, no compiler-trust escapes.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter
open scoped NumberField Topology

/-! ## 1. The repaired `a = 4` statistic of an arbitrary labelling -/

/-- **Repaired `a = 4` χ² of an arbitrary family `z` (Phase 237):** the
Phase 225 statistic with `powResidueVal169` replaced by `z`,
`ℓ⁻¹∑_{0<j<ℓ}‖∑_p z_p^j‖²`.  At `z = powResidueVal169` this is
`chiRepFour225`. -/
noncomputable def chiRepFourZ237 (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (k : ℤ) : ℝ :=
  (ℓ : ℝ)⁻¹ * ∑ j ∈ (Finset.range ℓ).erase 0,
    ‖kummerCharSumZ220 z X ℓ (4 : ℤ) (E4' ℓ k) j‖ ^ 2

/-- The generic statistic at `powResidueVal169` is Phase 225's
`chiRepFour225` (definitionally). -/
theorem chiRepFourZ237_powResidueVal169 (X ℓ : ℕ) (k : ℤ) :
    chiRepFourZ237 powResidueVal169 X ℓ k = chiRepFour225 X ℓ k := rfl

/-- The generic statistic is nonnegative. -/
theorem chiRepFourZ237_nonneg (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (k : ℤ) :
    0 ≤ chiRepFourZ237 z X ℓ k :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- **The repaired `a = 4` χ² bound for an arbitrary family `z`
(Phase 237):** the Phase 225 named bound with `z` in place of the opaque
`powResidueVal169`. -/
def FourRepChiSqZ237 (z : ℕ → ℕ → ℤ → ℂ) (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X, chiRepFourZ237 z X ℓ k) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6

/-- The generic bound at `powResidueVal169` is exactly `FourRepChiSq225`
(definitionally). -/
theorem fourRepChiSqZ237_powResidueVal169_iff (k : ℤ) :
    FourRepChiSqZ237 powResidueVal169 k ↔ FourRepChiSq225 k := Iff.rfl

/-! ## 2. The `ℓ = 3` lower bound `D² ≤ 4·chiRep₃` for cube-root values -/

/-- Indicator sum = filtered cardinality (real cast). -/
theorem sum_ite_eq_card_filter237 {α : Type*} {s : Finset α} {f : α → ℂ} (v : ℂ) :
    (∑ p ∈ s, (if f p = v then (1 : ℝ) else 0)) =
      ((s.filter (fun p => f p = v)).card : ℝ) :=
  Finset.sum_boole _ _

/-- **`D² ≤ 4·chiRep₃` for any labelling with cube-root values
(Phase 237):** at `ℓ = 3`, `D(z) = N_ω − N_{ω²}` and
`chiRep₃ = (1/3)(‖S₁‖² + ‖S₂‖²) ≥ (1/3)‖S₁‖² ≥ (1/3)(Im S₁)²`, while
`Im S₁ = (√3/2)·D(z)`.  This is the generic form of
`cubeDiffSq_le_two_chiRepThree228` (which is the `powResidueVal169`
case with the sharper constant `2`). -/
theorem cubeDiffZ229_sq_le_four_mul_chiRepFourZ237 {z : ℕ → ℕ → ℤ → ℂ} {X : ℕ} {k : ℤ}
    (hz : ∀ p ∈ apFinset169 X 3 (E4' 3 k), (z p 3 (4 : ℤ)) ^ 3 = 1) :
    (cubeDiffZ229 z X k) ^ 2 ≤ 4 * chiRepFourZ237 z X 3 k := by
  set S : ℂ := kummerCharSumZ220 z X 3 (4 : ℤ) (E4' 3 k) 1 with hS
  -- Per-prime imaginary part in terms of the two nontrivial classes.
  have hpt : ∀ p ∈ apFinset169 X 3 (E4' 3 k),
      (z p 3 (4 : ℤ)).im = (Real.sqrt 3 / 2) *
        ((if z p 3 (4 : ℤ) = omega220 then (1 : ℝ) else 0) -
         (if z p 3 (4 : ℤ) = omega220 ^ 2 then (1 : ℝ) else 0)) := by
    intro p hp
    rcases cube_cases225 (hz p hp) with h | h | h
    · rw [h, ite_eq_right (Ne.symm omega220_ne_one220),
        ite_eq_right (Ne.symm omega220_sq_ne_one225)]
      simp
    · rw [h, ite_eq_left rfl, ite_eq_right (Ne.symm omega220_sq_ne_omega220225)]
      simp [omega220_im220]
    · rw [h, ite_eq_right omega220_sq_ne_omega220225, ite_eq_left rfl]
      simp [omega220_sq_im225]
  -- `D(z)` is the sum of the indicator differences.
  have hDsum : cubeDiffZ229 z X k =
      ∑ p ∈ apFinset169 X 3 (E4' 3 k),
        ((if z p 3 (4 : ℤ) = omega220 then (1 : ℝ) else 0) -
         (if z p 3 (4 : ℤ) = omega220 ^ 2 then (1 : ℝ) else 0)) := by
    unfold cubeDiffZ229 cubeCountZ229
    rw [Finset.sum_sub_distrib, sum_ite_eq_card_filter237, sum_ite_eq_card_filter237]
  -- `Im S₁ = (√3/2)·D(z)`.
  have him : S.im = (Real.sqrt 3 / 2) * cubeDiffZ229 z X k := by
    have hSsum : S.im =
        ∑ p ∈ apFinset169 X 3 (E4' 3 k), (z p 3 (4 : ℤ)).im := by
      rw [hS]
      unfold kummerCharSumZ220
      rw [Complex.im_sum]
      simp only [pow_one]
    calc S.im = ∑ p ∈ apFinset169 X 3 (E4' 3 k), (z p 3 (4 : ℤ)).im := hSsum
      _ = ∑ p ∈ apFinset169 X 3 (E4' 3 k), (Real.sqrt 3 / 2) *
            ((if z p 3 (4 : ℤ) = omega220 then (1 : ℝ) else 0) -
             (if z p 3 (4 : ℤ) = omega220 ^ 2 then (1 : ℝ) else 0)) :=
          Finset.sum_congr rfl hpt
      _ = (Real.sqrt 3 / 2) * ∑ p ∈ apFinset169 X 3 (E4' 3 k),
            ((if z p 3 (4 : ℤ) = omega220 then (1 : ℝ) else 0) -
             (if z p 3 (4 : ℤ) = omega220 ^ 2 then (1 : ℝ) else 0)) :=
          (Finset.mul_sum _ _ _).symm
      _ = (Real.sqrt 3 / 2) * cubeDiffZ229 z X k := by rw [hDsum]
  -- `(Im S₁)² ≤ ‖S₁‖²`.
  have hnorm : S.im ^ 2 ≤ ‖S‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [sq_nonneg S.re]
  -- The `j = 1` term is at most the full `j ≠ 0` norm sum.
  have hsingle : ‖S‖ ^ 2 ≤
      ∑ j ∈ (Finset.range 3).erase 0,
        ‖kummerCharSumZ220 z X 3 (4 : ℤ) (E4' 3 k) j‖ ^ 2 := by
    have hmem : 1 ∈ (Finset.range 3).erase 0 := by decide
    have := Finset.single_le_sum
      (f := fun j => ‖kummerCharSumZ220 z X 3 (4 : ℤ) (E4' 3 k) j‖ ^ 2)
      (fun j _ => sq_nonneg _) hmem
    simpa [hS] using this
  -- Hence `‖S₁‖² ≤ 3·chiRep₃`.
  have hchiBound : ‖S‖ ^ 2 ≤ 3 * chiRepFourZ237 z X 3 k := by
    have hsum := hsingle
    have hchi : chiRepFourZ237 z X 3 k =
        (3 : ℝ)⁻¹ * ∑ j ∈ (Finset.range 3).erase 0,
          ‖kummerCharSumZ220 z X 3 (4 : ℤ) (E4' 3 k) j‖ ^ 2 := rfl
    rw [hchi]
    calc ‖S‖ ^ 2
        ≤ ∑ j ∈ (Finset.range 3).erase 0,
            ‖kummerCharSumZ220 z X 3 (4 : ℤ) (E4' 3 k) j‖ ^ 2 := hsum
      _ = 3 * ((3 : ℝ)⁻¹ * ∑ j ∈ (Finset.range 3).erase 0,
            ‖kummerCharSumZ220 z X 3 (4 : ℤ) (E4' 3 k) j‖ ^ 2) := by
          rw [← mul_assoc, mul_inv_cancel₀ (by norm_num : (3 : ℝ) ≠ 0), one_mul]
  -- `D = (2/√3)·Im S₁`.
  have hDform : cubeDiffZ229 z X k = (2 / Real.sqrt 3) * S.im := by
    rw [him]
    have h3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp
  calc (cubeDiffZ229 z X k) ^ 2
      = (4 / 3) * S.im ^ 2 := by
        rw [hDform, mul_pow]
        have h3sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        rw [div_pow, h3sq]
        norm_num
    _ ≤ (4 / 3) * ‖S‖ ^ 2 := by
        have := hnorm
        nlinarith
    _ ≤ (4 / 3) * (3 * chiRepFourZ237 z X 3 k) := by
        have := hchiBound
        nlinarith
    _ = 4 * chiRepFourZ237 z X 3 k := by ring

/-! ## 3. The adversarial labelling refutes the χ² bound -/

/-- **The adversarial family has cube-root values on the
`ℓ = 3`, `a = 4` AP finset (Phase 237):** `1` or `primRoot221 3 = ω`,
both of cube `1`. -/
theorem advFourVal227_pow_three237 {X : ℕ} {k : ℤ} {p : ℕ}
    (_hp : p ∈ apFinset169 X 3 (E4' 3 k)) :
    (advFourVal227 p 3 (4 : ℤ)) ^ 3 = 1 := by
  unfold advFourVal227
  by_cases h : (((4 : ℤ)) : ZMod p) ^ ((p - 1) / (2 * 3)) = 1
  · rw [ite_eq_left h]
    norm_num
  · rw [ite_eq_right h]
    exact (primRoot221_isPrimitive (by norm_num : 3 ≠ 0)).pow_eq_one

/-- **Arithmetic helper (Phase 237):** from
`y²·y²/(144·log(y²)²) ≤ C·y²·y/log(y²)⁶` conclude
`y·log(y²)⁴ ≤ 144·C`.  Stated in `y = √X` form so that no square root
occurs in the algebra. -/
theorem mul_log_four_le_of_div_scale237 {y C : ℝ} (hy : 0 < y)
    (hL : 0 < Real.log (y ^ 2))
    (h : (y ^ 2) ^ 2 / (144 * (Real.log (y ^ 2)) ^ 2) ≤
      C * (y ^ 2) * y / (Real.log (y ^ 2)) ^ 6) :
    y * (Real.log (y ^ 2)) ^ 4 ≤ 144 * C := by
  have hcross : (y ^ 2) ^ 2 * (Real.log (y ^ 2)) ^ 6 ≤
      (C * (y ^ 2) * y) * (144 * (Real.log (y ^ 2)) ^ 2) :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mp h
  have hfac : (0 : ℝ) < y ^ 3 * (Real.log (y ^ 2)) ^ 2 := by positivity
  have hcross' : (y ^ 3 * (Real.log (y ^ 2)) ^ 2) *
        (y * (Real.log (y ^ 2)) ^ 4) ≤
      (y ^ 3 * (Real.log (y ^ 2)) ^ 2) * (144 * C) := by
    calc (y ^ 3 * (Real.log (y ^ 2)) ^ 2) * (y * (Real.log (y ^ 2)) ^ 4)
        = (y ^ 2) ^ 2 * (Real.log (y ^ 2)) ^ 6 := by ring
      _ ≤ (C * (y ^ 2) * y) * (144 * (Real.log (y ^ 2)) ^ 2) := hcross
      _ = (y ^ 3 * (Real.log (y ^ 2)) ^ 2) * (144 * C) := by ring
  exact (mul_le_mul_iff_of_pos_left hfac).mp hcross'

/-- **Arithmetic helper (Phase 237), `√X` form:** from
`X²/(144·log(X)²) ≤ C·X·√X/log(X)⁶` conclude
`√X·log(X)⁴ ≤ 144·C`. -/
theorem sqrt_log_four_le_of_div_scale237 {X C : ℝ} (hX : 0 < X)
    (hL : 0 < Real.log X)
    (h : X ^ 2 / (144 * (Real.log X) ^ 2) ≤
      C * X * Real.sqrt X / (Real.log X) ^ 6) :
    Real.sqrt X * (Real.log X) ^ 4 ≤ 144 * C := by
  have hy : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX
  have hy2 : (Real.sqrt X) ^ 2 = X := Real.sq_sqrt hX.le
  have hlog : Real.log ((Real.sqrt X) ^ 2) = Real.log X := by rw [hy2]
  have h' : ((Real.sqrt X) ^ 2) ^ 2 /
        (144 * (Real.log ((Real.sqrt X) ^ 2)) ^ 2) ≤
      C * ((Real.sqrt X) ^ 2) * Real.sqrt X /
        (Real.log ((Real.sqrt X) ^ 2)) ^ 6 := by
    rw [hy2]
    exact h
  have := mul_log_four_le_of_div_scale237 hy (by rw [hlog]; exact hL) h'
  rwa [hlog] at this

/-- **The χ² bound fails for the adversarial family
(Phase 237).**  Adapting `tendsto_advCubeDiff_scaled229`
(`Phase229DSq.lean:275`, the exact proved statement: `D(adv)·logX/X → 1/3`)
through `D² ≤ 4·chiRep₃`: any constant `C` must satisfy
`√X·(log X)⁴ ≤ 144·C` for arbitrarily large `X`, which is impossible.

The literal `¬ FourRepChiSq225 k` is *not* claimed: that is a statement
about the opaque `powResidueVal169`.  This theorem is the exact
spec-level statement: no labelling consistent with the spec is
determined to satisfy the bound, and the adversarial family (which
satisfies the `a = 4` spec clauses) violates it. -/
theorem not_fourRepChiSqZ237_advFourVal227 {k : ℤ} (hk : k ≠ 0) :
    ¬ FourRepChiSqZ237 advFourVal227 k := by
  rintro ⟨C, hC, X₀, hb⟩
  -- Exact tree statement: `D(adv)·logX/X → 1/3`.
  have hlim := tendsto_advCubeDiff_scaled229 (k := k) hk
  have hev : ∀ᶠ X : ℕ in Filter.atTop,
      (1 / 6 : ℝ) < cubeDiffZ229 advFourVal227 X k * Real.log (X : ℝ) / (X : ℝ) :=
    hlim.eventually (isOpen_Ioi.mem_nhds (by norm_num : (1 / 6 : ℝ) < 1 / 3))
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp hev
  -- Pick one large level `X`.
  set X : ℕ := max (max X₀ X₁) (max 16 ⌈(144 * C + 1) ^ 2⌉₊) with hXdef
  have hX₀ : X₀ ≤ X := le_trans (le_max_left _ _) (le_max_left _ _)
  have hX₁' : X₁ ≤ X := le_trans (le_max_right _ _) (le_max_left _ _)
  have hX16 : 16 ≤ X := le_trans (le_max_left _ _) (le_max_right _ _)
  have hXceil : ⌈(144 * C + 1) ^ 2⌉₊ ≤ X :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hXsq : (144 * C + 1) ^ 2 ≤ (X : ℝ) :=
    (Nat.le_ceil ((144 * C + 1) ^ 2)).trans (by exact_mod_cast hXceil)
  have hX3 : 3 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  -- `3` is a level of the range.
  have hmem3 : 3 ∈ levelRange169 X := by
    rw [mem_levelRange169]
    refine ⟨le_rfl, hX3, by norm_num, ?_⟩
    have h4 : (4 : ℝ) ≤ Real.sqrt (X : ℝ) := by
      have h16 : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX16
      have := Real.sqrt_le_sqrt h16
      rwa [show Real.sqrt (16 : ℝ) = 4 by norm_num] at this
    have hprod : (4 : ℝ) * 1 ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
      mul_le_mul h4 hlog1 (by norm_num) (by linarith)
    norm_num at hprod ⊢
    linarith
  -- `D²` is large at this `X`.
  have hDsq : (X : ℝ) ^ 2 / (36 * (Real.log (X : ℝ)) ^ 2) ≤
      (cubeDiffZ229 advFourVal227 X k) ^ 2 := by
    have h := hX₁ X hX₁'
    have hDL : (1 / 6 : ℝ) * (X : ℝ) <
        cubeDiffZ229 advFourVal227 X k * Real.log (X : ℝ) :=
      (lt_div_iff₀ hXpos).mp h
    have hDge : (X : ℝ) / (6 * Real.log (X : ℝ)) < cubeDiffZ229 advFourVal227 X k := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 6 * Real.log (X : ℝ))]
      nlinarith
    have hbase : (0 : ℝ) ≤ (X : ℝ) / (6 * Real.log (X : ℝ)) := by positivity
    have hsq := pow_le_pow_left₀ hbase (le_of_lt hDge) 2
    have heq : ((X : ℝ) / (6 * Real.log (X : ℝ))) ^ 2 =
        (X : ℝ) ^ 2 / (36 * (Real.log (X : ℝ)) ^ 2) := by
      field_simp
      ring
    rwa [heq] at hsq
  have hD4 : (cubeDiffZ229 advFourVal227 X k) ^ 2 ≤
      4 * chiRepFourZ237 advFourVal227 X 3 k :=
    cubeDiffZ229_sq_le_four_mul_chiRepFourZ237
      (fun p hp => advFourVal227_pow_three237 hp)
  have hsingle := Finset.single_le_sum
    (f := fun ℓ => chiRepFourZ237 advFourVal227 X ℓ k)
    (fun ℓ _ => chiRepFourZ237_nonneg _ _ _ _) hmem3
  have hmain : (X : ℝ) ^ 2 / (144 * (Real.log (X : ℝ)) ^ 2) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
    have h2 : (X : ℝ) ^ 2 / (144 * (Real.log (X : ℝ)) ^ 2) ≤
        chiRepFourZ237 advFourVal227 X 3 k := by
      have heq : (X : ℝ) ^ 2 / (144 * (Real.log (X : ℝ)) ^ 2) =
          ((X : ℝ) ^ 2 / (36 * (Real.log (X : ℝ)) ^ 2)) / 4 := by ring
      rw [heq]
      nlinarith [hDsq, hD4]
    exact h2.trans (hsingle.trans (hb X hX₀))
  -- The arithmetic helper gives `√X·(log X)⁴ ≤ 144·C`.
  have hfinal : Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 4 ≤ 144 * C :=
    sqrt_log_four_le_of_div_scale237 hXpos hlogpos hmain
  -- But `√X·(log X)⁴ ≥ √X ≥ 144·C + 1`.
  have hXsqrt : 144 * C + 1 ≤ Real.sqrt (X : ℝ) := by
    rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg X)]
    exact hXsq
  have hbig : 144 * C + 1 ≤ Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 4 := by
    have hp1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 4 := one_le_pow₀ hlog1
    have hsn : (0 : ℝ) ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
    calc 144 * C + 1 ≤ Real.sqrt (X : ℝ) := hXsqrt
      _ = Real.sqrt (X : ℝ) * 1 := (mul_one _).symm
      _ ≤ Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 4 :=
          mul_le_mul_of_nonneg_left hp1 hsn
  linarith

/-! ## 4. The choice-free orbit form and the terminal chain -/

/-- **Choice-free orbit form of the `a = 4` χ² input (Phase 237):** the
pair of orbit aggregates (`a = k` and `a = 4`) is bounded at the
`(log X)^5` scale.  This is the twist-invariant part of the Pearson
statistics (the orbit aggregate is the exact minimum over a twist class,
`Phase237TwistNormalForm`'s `orbitWeighted237_twist_eq237` /
`withinOrbit_twist_eq_remainder237`), and it is the sufficient input for
the choice-free signed remainder (`kummerSignedRemainder220_of_orbit`). -/
def FourRepChiSq225CF (k : ℤ) : Prop :=
  OrbitKLogFive237 k ∧ OrbitFourLogFive237 k

/-- Unfolding of `FourRepChiSq225CF` (definitional). -/
theorem fourRepChiSq225CF_iff_orbitPair237 (k : ℤ) :
    FourRepChiSq225CF k ↔ OrbitKLogFive237 k ∧ OrbitFourLogFive237 k := Iff.rfl

/-- **The `a = k` orbit aggregate is unit-twist invariant (Phase 237):**
a per-prime unit twist does not change the order-class counts
(`orbitCount235_twist_eq235`), hence not the weighted aggregate.  This is
the sense in which `OrbitKLogFive237` is a statement about a whole twist
class rather than about the opaque labelling. -/
theorem orbitWeighted237_twist_eq237' {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ}
    {E : Finset ℕ} {u : ℕ} (hℓ : 0 < ℓ) (hu : Nat.Coprime u (2 * ℓ))
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) :
    orbitWeighted237 (twistZ220 z (fun _ _ _ => u)) X ℓ a E =
      orbitWeighted237 z X ℓ a E := by
  unfold orbitWeighted237
  exact Finset.sum_congr rfl (fun d _ => by rw [orbitCount235_twist_eq235 hℓ hu hz d])

/-- **The choice-free orbit pair implies the canonical signed remainder
(Phase 237):** `kummerSignedRemainder220_of_orbit` applied to
`FourRepChiSq225CF`. -/
theorem kummerSignedRemainder220_of_fourRepChiSq225CF {k : ℤ} (hk : k ≠ 0)
    (h : FourRepChiSq225CF k) : KummerSignedRemainder220 k :=
  kummerSignedRemainder220_of_orbit hk h

/-- **`FourRepChiSq225` gives the `a = 4` half of the choice-free form
(Phase 237):** through `FourChiSqLogFive230_of_fourRepChiSq225` and
`orbitFourLogFive237_of_fourChiSqLogFive230`.  No converse is known (the
`a = k` half is independent). -/
theorem orbitFourLogFive237_of_fourRepChiSq225 {k : ℤ} (h : FourRepChiSq225 k) :
    OrbitFourLogFive237 k :=
  orbitFourLogFive237_of_fourChiSqLogFive230 (FourChiSqLogFive230_of_fourRepChiSq225 h)

/-- **`MixedWeak229` lands in the choice-free form (Phase 237):**
`WeakK229 → SummedChiSqK229 → OrbitKLogFive237` and
`FourRepChiSq225 → OrbitFourLogFive237`. -/
theorem fourRepChiSq225CF_of_mixedWeak229 {k : ℤ} (hk : k ≠ 0)
    (h : MixedWeak229 k) : FourRepChiSq225CF k :=
  ⟨orbitKLogFive237_of_weakK229 hk h.1, orbitFourLogFive237_of_fourRepChiSq225 h.2⟩

/-- **Old χ²-type inputs land in the choice-free form (Phase 237):**
the summed `a = k` χ² bound and the `a = 4` χ² bound at the `(log X)^5`
scale give the orbit pair. -/
theorem fourRepChiSq225CF_of_chiSqPair237 {k : ℤ} (hk : k ≠ 0)
    (hK : SummedChiSqK229 k) (h4 : FourChiSqLogFive230 k) : FourRepChiSq225CF k :=
  ⟨orbitKLogFive237_of_summedChiSqK229 hk hK, orbitFourLogFive237_of_fourChiSqLogFive230 h4⟩

/-- **Terminal master with the choice-free orbit pair (Phase 237):**
finite side + `FourRepChiSq225CF k` + `APDevSmallHyp172 k` +
`WeakSignedEquidFour168 k c` (`0 < c`) + `PPowHyp219 k` imply
`(A k).Infinite`.  Same downstream chain as `terminal_package230`
(`Phase230Consolidate.lean:347`), with the choice-dependent
`WeakK229 k ∧ FourRepChiSq225 k` pair replaced by the choice-free orbit
pair, which already yields `KummerSignedRemainder220 k`. -/
theorem terminal_package230_CF {k : ℤ} {c : ℝ} (hc : 0 < c)
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hkeven : Even k)
    (hHr : HrAll k) (hDelta : DeltaBasePosFour k)
    (hCF : FourRepChiSq225CF k)
    (hAP : APDevSmallHyp172 k) (hsigned : WeakSignedEquidFour168 k c)
    (hppow : PPowHyp219 k) :
    (A k).Infinite := by
  have h220 : KummerSignedRemainder220 k :=
    kummerSignedRemainder220_of_fourRepChiSq225CF hk0 hCF
  have hGeo : KummerSignedRemainderGeo228 k :=
    KummerSignedRemainderGeo228_of_KummerSignedRemainder220 h220
  exact A_infinite_of_KummerSignedGeo228_weakSigned_PPowHyp219 hc hk1 hkm1 hk0 hkeven
    hHr hDelta hAP hGeo hsigned hppow

end ProofGen.Erdos479
