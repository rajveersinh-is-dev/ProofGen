module

public import ProofGen.Erdos479.Phase223Orthogonality
public import ProofGen.Erdos479.Phase220SmallL
public import ProofGen.Erdos479.Phase221MediumL
public import ProofGen.Erdos479.Phase221DedekindRate
public import ProofGen.Erdos479.Phase39Density

/-!
# Erdős Problem 479: Phase 224 — shortcut hunt (Kummer round 6)

## Choice: Candidate C (principal-pair term), proved at `A = 0`

Of the three candidates, C is the one with a complete proof from tree
inputs.  The principal-pair input of Phase 223
(`PrincipalPairHyp223 A k`, `Phase223Orthogonality.lean:707`) asks for

`∑_{ℓ∈mediumRange221 X} (N_ℓ^{(4)2} + N_ℓ^{(k)2}) ≤ C·X²/(log X)^{A+1}`,

where `N_ℓ^{(a)} = #(apFinset169 X ℓ E_a)`.  This file proves the
`A = 0` case **unconditionally, for every `k`**:

* `principalPairSum224_le_sqrt` (Tier A): the summed principal term is
  `≤ 16·(X²/(log X)²)·(log X)^{1/2}` for `3 ≤ X` once
  `π(X) ≤ 2X/log X`.  Per level both AP counts are `≤ π(X)`
  (`apFinset169_card_le_primeCounting220`, `Phase220SmallL.lean:376`)
  and `π(X) ≤ 2X/log X` eventually (`primeCounting_bounds_eventually`,
  `Phase39Density.lean:38`, from the PNT equivalence), so each summand
  is `≤ 8X²/(log X)²`; the medium range has
  `#med ≤ (log X)^{1/2} + 1 ≤ 2(log X)^{1/2}`
  (`mediumRange221_card_le`, `Phase221MediumL.lean:218`).
* `principalPairSum224_le` (Tier A): hence the sum is
  `≤ 16·X²/log X` (using `(log X)^{1/2} ≤ log X`).
* `principalPairHyp223_zero224` (Tier A): **`PrincipalPairHyp223 0 k`
  for all `k`, with `C = 16`.**  This is a named input of
  `EqualValuePairHyp222_of_recip223` (`Phase223Orthogonality.lean:724`)
  strictly removed at `A = 0`:
* `EqualValuePairHyp222_zero224_of_recip` (Tier A implication):
  `KummerReciprocityHyp223 k + MediumFixedModulusBVHyp223 0 k ⟹
  EqualValuePairHyp222 0 k`, with no principal-pair hypothesis.

### Exact gap at `A ≥ 1` (Tier A identity)

`principal_scale_gap224`: the proved scale satisfies
`16X²/log X = (16·(log X)^A)·(X²/(log X)^{A+1})`, i.e. it exceeds the
unit-constant `A`-target by the factor `(log X)^A`
(`principal_gap_factor_ge224`: this factor is `≥ log X` for `A ≥ 1`).
So the tree inputs used here (`#AP ≤ π(X) ≪ X/log X` and
`#med ≪ (log X)^{1/2}`) cannot give `A ≥ 1`: closing `A = 1` needs a
per-level AP saving `N_ℓ ≪ X/(ℓ·log X)` uniform over the medium range
(Siegel–Walfisz strength in APs; absent in tree — see the audit at
`Phase222Shortcut.lean:54-62`, and the Brun–Titchmarsh attempt in
`Phase135BrunTitchmarsh.lean` carries a `√X` loss whose square still
loses to the `π(X)` bound at this scale).  Heuristic scale audit
(Tier C, already in `Phase223Orthogonality.lean:91-97`):
`N_ℓ ≍ X/(ℓ log X)` gives `∑_med N_ℓ²` at the `X²/(log X)^{9/4}`
scale, which is *above* the `A ≥ 2` target scale; no AP lower bound
is in tree, so the `A ≥ 2` principal input is recorded as
heuristically false, not disproved.  Downstream, the signed-remainder
route `KummerSignedRemainder220_of_EqualValuePairHyp222`
(`Phase222Shortcut.lean:704`) needs `4 ≤ A`; the `A = 0` closure here
does **not** feed that route.  Erdős 479 remains open.

## Candidate A (ℓ = 3 Dirichlet factorization): refuted as stated, lead recorded

The claim "the ℓ = 3 Hecke sum is a product of Dirichlet L-functions
mod 3/9, hence fixed-modulus BV closes ℓ = 3" is false in Dirichlet
form: cubic residuacity of `2` is not decided by `p mod 9`
(`p = 7` vs `p = 43`, both `≡ 7 (mod 9)`; proved in tree as
`not_exists_mod9_decides_cubic223`, `Phase223Reciprocity.lean:395-418`).
The Hecke character for `ℚ(ω)` exists as a *type* only
(`NumberField.HeckeCharacter`,
`Mathlib/NumberTheory/NumberField/HeckeLFunction.lean:39`); there is
no Eisenstein-integer/class-number-1 API and no cubic reciprocity in
Mathlib (`Phase223Reciprocity.lean:30-35`).  What survives at `ℓ = 3`
is exactly the conditional derivation
`kummerSum_three_eq_hecke223` (`Phase223Reciprocity.lean:279`) under
`KummerReciprocityHyp223RC 3 a`, plus the named form criterion
`EisensteinCubicFormInput223` (`:318`).  The remaining ℓ = 3 input is
therefore a *fixed-field* Hecke/BV bound over `ℚ(ω)` of conductor
dividing `3a` — a single fixed level, strictly weaker than the
uniform-in-ℓ reciprocity+BV package, but still named/open (Tier C
lead; the S₃/nonabelian-induction remark — `ℚ(ω,∛a)` has Galois
closure `S₃` for non-cube `a`, so induction to `ℚ` is a 2-dimensional
Artin representation, not a Dirichlet product — is analysis, not
formalized here).

## Candidate B (small tranche from medium χ²): lead recorded

Phase 222 already has the generic lemma
`sum_kummerSignedDev_le_of_chiSq222` (`Phase222Tranches.lean:319`)
for *any* `s ⊆ levelRange169 X`, and the medium/large mirrors
(`MediumChiSqHyp222` `:357`, `LargeChiSqHyp222` `:369`,
`DyadicChiSqHyp221 ⟹` each `:459,:475`).  The missing small mirror is
mechanical: define `SmallChiSqHyp224` (the `smallRange221` form of
`DyadicChiSqHyp221`), prove `DyadicChiSqHyp221 k ⟹ SmallChiSqHyp224 k`
by subset monotonicity (copy `:459-486`, using
`smallRange221_subset_levelRange169`), and
`SmallChiSqHyp224 k ⟹ SmallTranche221 k` by the generic lemma
(`#small ≤ 2(log X)^{1/4} ≤ 2√X·log X`).  That would remove
`DedekindNZ223` (`Phase223SmallTranche.lean:204`) from the small
tranche *given global dyadic χ²* — but global dyadic χ² already
implies `KummerSignedRemainder220`
(`KummerSignedRemainder220_of_dyadicChiSq221`,
`Phase221DyadicCS.lean:787`), so the mirror is redundant in the
global package.  Note `MediumChiSqHyp222` alone cannot imply the
small tranche: the ranges are disjoint and `χ²_ℓ` values at distinct
`ℓ` are unrelated (weight monotonicity in `1/ℓ` does not transfer
bounds between different levels).  Not chosen as the main brick.

## Tier summary

Tier A (unconditional): `principalPairSum224_le_sqrt`,
`principalPairSum224_le`, `principalPairHyp223_zero224`,
`principal_scale_gap224`, `principal_gap_factor_ge224`.
Tier A implication: `EqualValuePairHyp222_zero224_of_recip`.
Named input strictly reduced: `PrincipalPairHyp223 0 k` (removed).
Remaining for the equal-value route at general `A`:
`KummerReciprocityHyp223`, `MediumFixedModulusBVHyp223 A k`, and
`PrincipalPairHyp223 A k` for `A ≥ 1` (gap factor `(log X)^A` above).
Tier C leads: Candidates A and B as documented above.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-- **Principal-pair sum at the `(log X)^{1/2}`-scale (Phase 224,
Tier A):** for `3 ≤ X` with `π(X) ≤ 2X/log X`, the medium-range sum of
squared AP counts (both families) is
`≤ 16·(X²/(log X)²)·(log X)^{1/2}`.  Per level each count is
`≤ π(X) ≤ 2X/log X` (`apFinset169_card_le_primeCounting220` +
hypothesis), hence each summand is `≤ 8X²/(log X)²`; the medium
cardinality is `≤ 2(log X)^{1/2}` (`mediumRange221_card_le`). -/
theorem principalPairSum224_le_sqrt {k : ℤ} {X : ℕ} (hX3 : 3 ≤ X)
    (hπ : (Nat.primeCounting X : ℝ) ≤ 2 * (X : ℝ) / Real.log (X : ℝ)) :
    (∑ ℓ ∈ mediumRange221 X,
        (((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ^ 2 +
          ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) ^ 2)) ≤
      16 * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) *
        (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) := by
  have hlog : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_nat221 hX3
  have hLnn : (0 : ℝ) ≤ Real.log (X : ℝ) := by linarith
  have hper : ∀ ℓ ∈ mediumRange221 X,
      (((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ^ 2 +
        ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) ^ 2) ≤
        8 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 := by
    intro ℓ _
    have hN4 : ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ≤
        2 * (X : ℝ) / Real.log (X : ℝ) :=
      (apFinset169_card_le_primeCounting220 X ℓ (E4' ℓ k)).trans hπ
    have hNk : ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) ≤
        2 * (X : ℝ) / Real.log (X : ℝ) :=
      (apFinset169_card_le_primeCounting220 X ℓ (Ek' ℓ k)).trans hπ
    have hsq4 : (((apFinset169 X ℓ (E4' ℓ k)).card : ℝ)) ^ 2 ≤
        (2 * (X : ℝ) / Real.log (X : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hN4 2
    have hsqk : (((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ)) ^ 2 ≤
        (2 * (X : ℝ) / Real.log (X : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hNk 2
    have heq : (2 * (X : ℝ) / Real.log (X : ℝ)) ^ 2 +
          (2 * (X : ℝ) / Real.log (X : ℝ)) ^ 2 =
        8 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 := by ring
    linarith [hsq4, hsqk, heq]
  have hr1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) :=
    Real.one_le_rpow hlog (by norm_num)
  have hcard : ((mediumRange221 X).card : ℝ) ≤
      2 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) := by
    have h := mediumRange221_card_le hlog
    linarith
  have htermnn : (0 : ℝ) ≤ 8 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg X) 2))
      (pow_nonneg hLnn 2)
  calc (∑ ℓ ∈ mediumRange221 X,
          (((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ^ 2 +
            ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) ^ 2))
      ≤ ∑ _ℓ ∈ mediumRange221 X,
          8 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 :=
        Finset.sum_le_sum hper
    _ = ((mediumRange221 X).card : ℝ) *
          (8 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2)) *
          (8 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right hcard htermnn
    _ = 16 * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) *
          (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) := by ring

/-- **Principal-pair sum at the `A = 0` scale (Phase 224, Tier A):**
for `3 ≤ X` with `π(X) ≤ 2X/log X`, the medium-range sum of squared
AP counts (both families) is `≤ 16·X²/log X`, from
`principalPairSum224_le_sqrt` and `(log X)^{1/2} ≤ log X`. -/
theorem principalPairSum224_le {k : ℤ} {X : ℕ} (hX3 : 3 ≤ X)
    (hπ : (Nat.primeCounting X : ℝ) ≤ 2 * (X : ℝ) / Real.log (X : ℝ)) :
    (∑ ℓ ∈ mediumRange221 X,
        (((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ^ 2 +
          ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) ^ 2)) ≤
      16 * (X : ℝ) ^ 2 / Real.log (X : ℝ) := by
  have hlog : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_nat221 hX3
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hsqrtle : (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) ≤ Real.log (X : ℝ) := by
    have hh := Real.rpow_le_rpow_of_exponent_le hlog
      (show ((1 : ℝ) / 2) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at hh
  have hnn : (0 : ℝ) ≤ 16 * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) :=
    mul_nonneg (by norm_num)
      (div_nonneg (pow_nonneg (Nat.cast_nonneg X) 2) (pow_nonneg hLpos.le 2))
  calc (∑ ℓ ∈ mediumRange221 X,
          (((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ^ 2 +
            ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) ^ 2))
      ≤ 16 * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) *
          (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) :=
        principalPairSum224_le_sqrt hX3 hπ
    _ ≤ 16 * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) *
          Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_left hsqrtle hnn
    _ = 16 * (X : ℝ) ^ 2 / Real.log (X : ℝ) := by
        have hne : Real.log (X : ℝ) ≠ 0 := hLpos.ne'
        field_simp

/-- **Principal-pair input at `A = 0`, proved unconditionally
(Phase 224, Tier A):** `PrincipalPairHyp223 0 k` for every `k`, with
constant `16`.  Uses only `π(X) ≤ 2X/log X` eventually
(`primeCounting_bounds_eventually`) and
`principalPairSum224_le`.  This strictly removes the principal-pair
named input from the `A = 0` equal-value derivation; for `A ≥ 1` the
same method loses the factor `(log X)^A` (`principal_scale_gap224`). -/
theorem principalPairHyp223_zero224 (k : ℤ) : PrincipalPairHyp223 0 k := by
  obtain ⟨Xπ, hπ⟩ := primeCounting_bounds_eventually
  refine ⟨16, by norm_num, max Xπ 3, fun X hX => ?_⟩
  have hXπ : Xπ ≤ X := le_trans (le_max_left Xπ 3) hX
  have hX3 : 3 ≤ X := le_trans (le_max_right Xπ 3) hX
  have h := principalPairSum224_le (k := k) hX3 (hπ X hXπ).2
  simpa using h

/-- **Equal-value pairs at `A = 0` with the principal input removed
(Phase 224, Tier A implication):** reciprocity +
medium fixed-modulus BV at `A = 0` imply `EqualValuePairHyp222 0 k`,
via `EqualValuePairHyp222_of_recip223` with the proved
`PrincipalPairHyp223 0 k`.  Two named inputs remain at `A = 0`. -/
theorem EqualValuePairHyp222_zero224_of_recip {k : ℤ} (hk : k ≠ 0)
    (hrec : KummerReciprocityHyp223 k)
    (hbv : MediumFixedModulusBVHyp223 0 k) : EqualValuePairHyp222 0 k :=
  EqualValuePairHyp222_of_recip223 hk hrec hbv (principalPairHyp223_zero224 k)

/-- **Exact gap identity (Phase 224, Tier A):** the proved `A = 0`
scale `16X²/log X` equals `(16·(log X)^A)` times the unit-constant
`A`-target scale `X²/(log X)^{A+1}`, for every `A`. -/
theorem principal_scale_gap224 {X : ℕ} (hX3 : 3 ≤ X) (A : ℕ) :
    16 * (X : ℝ) ^ 2 / Real.log (X : ℝ) =
      (16 * (Real.log (X : ℝ)) ^ A) *
        ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1)) := by
  have hlog : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_nat221 hX3
  have hne : Real.log (X : ℝ) ≠ 0 := by linarith
  rw [pow_succ]
  field_simp
  ring

/-- **Gap factor at least `log X` for `A ≥ 1` (Phase 224, Tier A):**
`(log X)^A ≥ log X`, so the proved `A = 0` scale exceeds the
unit-constant `A`-target by a factor tending to infinity. -/
theorem principal_gap_factor_ge224 {X : ℕ} (hX3 : 3 ≤ X) {A : ℕ} (hA : 1 ≤ A) :
    Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ A := by
  have hlog : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_nat221 hX3
  have h := pow_le_pow_right₀ hlog hA
  rwa [pow_one] at h

end ProofGen.Erdos479
