module

public import ProofGen.Erdos479.Phase261SignedCharIdentity
public import ProofGen.Erdos479.Phase252SignedThreshold

/-!
# Erdős Problem 479: Phase 326 — interface lemmas for the signed budget

Two interface lemmas connecting existing hypotheses to the signed bad-set budget
of Phase 257.

* `exists_badSetBudget_of_tail252`: a `SignedFourTail252 P₀` (the main term is
  `< 1` on every admissible prime past `P₀`) makes the pointwise bad-set
  comparison true at `c = 1` (vacuously past `P₀`, since no prime there is bad),
  hence yields a bad-set budget at some `c ∈ (0, 1]`
  (`exists_badSetBudget_of_badSetPointwise257`).
* `weakSignedFour168_of_sq_le_slack259`: if the square-root of
  `#bad · weightedCharSecondMomentFour` is dominated by the good-set slack
  `#good − c · goodMass + (1 − c) · badMass`, then the wall
  `WeakSignedEquidFour168 4 c` holds.  The proof only uses the negative half of
  `|badNu − badMass| ≤ √(#bad · M₂)` (`abs_signedCharSum_le_sqrt261`), the Bang
  floor `#good ≤ goodNu` (`card_goodSet_le_goodNu259`), and the splitting of
  `mainFour`/`nuSumFour` into their bad and good parts.

The lemmas are interfaces only: they do not discharge any hypothesis and give no
infinitude.  Erdős 479 remains **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- A tail statement makes the bad-set pointwise comparison hold at `c = 1`, and
therefore produces a bad-set budget at some `c ∈ (0, 1]`.

Past `P₀` every admissible prime has main term `< 1`, so it is not bad; the
pointwise comparison is vacuous there.  Phase 257 then shrinks the constant to
absorb the finite bad prefix. -/
theorem exists_badSetBudget_of_tail252 {P₀ : ℕ} (h : SignedFourTail252 P₀) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ BadSetBudget257 c := by
  have hpt : BadSetPointwise257 1 := by
    unfold BadSetPointwise257
    filter_upwards [Filter.eventually_ge_atTop P₀] with p hp hpAdm hm
    exact absurd hm (not_le.mpr (h p hp hpAdm))
  exact exists_badSetBudget_of_badSetPointwise257 one_pos le_rfl hpt

/-- If `√(#bad · M₂)` is eventually dominated by the good-set slack, the wall at
`c` holds.

Write `S = badNu − badMass` for the bad-set character sum.  The second-moment
bound gives `|S| ≤ √(#bad · M₂)`, hence `S ≥ −√(#bad · M₂) ≥ −slack`.  Expanding
the right-hand side and adding the Bang floor `#good ≤ goodNu` gives
`c · main = c · badMass + c · goodMass ≤ badNu + goodNu = nuSum`. -/
theorem weakSignedFour168_of_sq_le_slack259 {c : ℝ} (hc : c ≤ 1)
    (h : ∃ X₀, ∀ X ≥ X₀,
      Real.sqrt (((badSetFour257 X).card : ℝ) *
        weightedCharSecondMomentFour (4 : ℤ) X) ≤
      ((goodSetFour257 X).card : ℝ) - c * goodMassFour257 X
        + (1 - c) * badMassFour257 X) :
    WeakSignedEquidFour168 (4 : ℤ) c := by
  obtain ⟨X₀, hX⟩ := h
  refine ⟨X₀, fun X hX0 => ?_⟩
  -- The second-moment bound, oriented through the bad-set character sum.
  have hSQ := hX X hX0
  have habs := abs_signedCharSum_le_sqrt261 X
  have hS := badNu_sub_badMass_eq_signedCharSum261 X
  rw [← hS] at habs
  -- Negative half of the absolute-value bound.
  have hlow : -Real.sqrt (((badSetFour257 X).card : ℝ) *
        weightedCharSecondMomentFour (4 : ℤ) X) ≤
      badNuFour257 X - badMassFour257 X :=
    (abs_le.mp habs).1
  have hlow' : -(((goodSetFour257 X).card : ℝ) - c * goodMassFour257 X
        + (1 - c) * badMassFour257 X) ≤ badNuFour257 X - badMassFour257 X :=
    le_trans (neg_le_neg hSQ) hlow
  -- Rearranged: `c · badMass + c · goodMass − #good ≤ badNu`.
  have hb : c * badMassFour257 X + c * goodMassFour257 X -
      ((goodSetFour257 X).card : ℝ) ≤ badNuFour257 X := by
    linarith
  -- Bang floor on the good set, and the final assembly.
  have hg := card_goodSet_le_goodNu259 X
  have hmain : c * (badMassFour257 X + goodMassFour257 X) ≤
      badNuFour257 X + goodNuFour257 X := by
    nlinarith
  calc c * mainFour (4 : ℤ) X
      = c * (badMassFour257 X + goodMassFour257 X) := by
        rw [mainFour_four_eq_badMass_add_good257]
    _ ≤ badNuFour257 X + goodNuFour257 X := hmain
    _ = nuSumFour (4 : ℤ) X := (nuSumFour_four_eq_badNu_add_goodNu257 X).symm

end ProofGen.Erdos479
