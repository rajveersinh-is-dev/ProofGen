module

public import ProofGen.Erdos479.Phase239BVTypeI

/-!
# Erdős Problem 479: Phase 314 — the ψ mean square at `A = 2` from the Type-II piece

## Motivation

The Bombieri–Vinogradov chain feeds `PsiMeanSqHyp166 K A`
(`Phase237BVLevelSum.lean:86`) into the Cauchy–Schwarz step
`primAbsSum166_sq_le166` (`Phase166BV.lean:239`).  At the consumed level
`A = 2` the three-piece Vaughan split `primMeanSq166_psi_le_three166`
(`Phase166BV.lean:407`) reads

`ψ ≤ 3·(I₁ + I₂ + II)`,

where the two Type-I pieces at `u = v = 1` are already completely known:

* `I₂ = 0`: `vaughanTypeI2 1 1 = 0` (`vaughanTypeI2_one239`,
  `Phase239BVTypeI.lean:87`);
* `I₁ ≤ 1024·vaughanScale238 X Q 2`: the first component of
  `typeIPieceL2AtOne239` (`Phase239BVTypeI.lean:726`).

Hence the whole remaining content of `PsiMeanSqHyp166 K 2` is the Type-II
piece: once `primMeanSq166 Q X (vaughanTypeII 1 1) ≤ K·vaughanScale238 X Q 2`
holds on the Bombieri–Vinogradov range, the ψ mean square follows with
`K' = 3·(1024 + K)`.

## What is proved here

`psiMeanSq166_two_of_typeII`: the reduction
`(∀ X Q, 1 ≤ Q → 2 ≤ X → Q ≤ √X/(log X)³ → primMeanSq166 Q X II(1,1) ≤ K·scale)`
`→ PsiMeanSqHyp166 (3·(1024 + K)) 2`.

`primMeanSq166_le_sum_inv_totient_ne_one`: the weighted primitive mean square of
`Λ` is dominated by `∑_{2≤q≤Q} φ(q)⁻¹ ∑_{χ ≠ 1 mod q} ‖ψ(X,χ)‖²` (the inclusion
`{χ primitive} ⊆ {χ ≠ 1}` for `q ≥ 2`), the starting point for conductor
regrouping.

This **isolates** the Type-II blocker.  It does **not** prove
`PsiMeanSqHyp166`, gives **no** infinitude statement, and proves nothing about
Erdős 479, which remains **OPEN**.  No `sorry`/`admit`/`axiom`/`native_decide`
is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- **ψ mean square at `A = 2` from the Type-II mean square.**

If the Type-II piece `vaughanTypeII 1 1` satisfies the weighted primitive mean
square bound `K·vaughanScale238 X Q 2` on the Bombieri–Vinogradov range
`Q ≤ √X/(log X)³`, then the full ψ mean square holds with constant
`3·(1024 + K)`.

Proof: the three-piece split `primMeanSq166_psi_le_three166 Q 1 1 X` gives
`ψ ≤ 3·(I₁ + I₂ + II)`; `I₂ = 0` (`vaughanTypeI2_one239`), `I₁ ≤ 1024·scale`
(`typeIPieceL2AtOne239`) and `II ≤ K·scale` by hypothesis, so the bracket is at
most `(1024 + K)·scale`. -/
theorem psiMeanSq166_two_of_typeII {K : ℝ}
    (hII : ∀ X Q : ℕ, 1 ≤ Q → 2 ≤ X →
      (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3 →
      primMeanSq166 Q X (fun n => vaughanTypeII 1 1 n) ≤ K * vaughanScale238 X Q 2) :
    PsiMeanSqHyp166 (3 * (1024 + K)) 2 := by
  intro X Q hQ hX hrange
  -- The three-piece split at `u = v = 1`.
  have hψ := primMeanSq166_psi_le_three166 Q 1 1 X
  -- Type-I₁ is `log`, bounded by `1024·scale` (Phase 239, `A = 2`).
  have hI1 := typeIPieceL2AtOne239.1 X Q hQ hX hrange
  -- Type-I₂ vanishes.
  have hI2 : primMeanSq166 Q X (fun n => vaughanTypeI2 1 1 n) = 0 := by
    rw [vaughanTypeI2_one239]
    unfold primMeanSq166
    simp [psiChiOf]
  -- Type-II is the hypothesis (`2 + 1 = 3` definitionally).
  have hII' := hII X Q hQ hX hrange
  -- Bracket bound: `I₁ + I₂ + II ≤ (1024 + K)·scale`.
  have hsum : primMeanSq166 Q X (fun n => vaughanTypeI1 1 n)
      + primMeanSq166 Q X (fun n => vaughanTypeI2 1 1 n)
      + primMeanSq166 Q X (fun n => vaughanTypeII 1 1 n)
      ≤ (1024 + K) * vaughanScale238 X Q 2 := by
    have hI1II : primMeanSq166 Q X (fun n => vaughanTypeI1 1 n)
        + primMeanSq166 Q X (fun n => vaughanTypeII 1 1 n)
        ≤ 1024 * vaughanScale238 X Q 2 + K * vaughanScale238 X Q 2 :=
      add_le_add hI1 hII'
    calc primMeanSq166 Q X (fun n => vaughanTypeI1 1 n)
          + primMeanSq166 Q X (fun n => vaughanTypeI2 1 1 n)
          + primMeanSq166 Q X (fun n => vaughanTypeII 1 1 n)
        = primMeanSq166 Q X (fun n => vaughanTypeI1 1 n)
          + primMeanSq166 Q X (fun n => vaughanTypeII 1 1 n) := by
          rw [hI2]; ring
      _ ≤ 1024 * vaughanScale238 X Q 2 + K * vaughanScale238 X Q 2 := hI1II
      _ = (1024 + K) * vaughanScale238 X Q 2 := by ring
  refine hψ.trans ?_
  have h3 : 3 * (primMeanSq166 Q X (fun n => vaughanTypeI1 1 n)
        + primMeanSq166 Q X (fun n => vaughanTypeI2 1 1 n)
        + primMeanSq166 Q X (fun n => vaughanTypeII 1 1 n))
      ≤ 3 * ((1024 + K) * vaughanScale238 X Q 2) :=
    mul_le_mul_of_nonneg_left hsum (by norm_num)
  refine h3.trans (le_of_eq ?_)
  rw [vaughanScale238]
  ring

/-- **The weighted primitive mean square is dominated by the non-principal
mean squares.**

For `q ≥ 2` every primitive character mod `q` is non-principal (the principal
character has conductor `1`, while primitivity forces conductor `q`), so the
per-modulus sum over primitive characters is at most the full sum over
`χ ≠ 1`, each term weighted by `φ(q)⁻¹ ≥ 0`.  Summing over `q ∈ [2, Q]` gives
the claim.  (No conductor-regrouping is needed: the inclusion
`{χ primitive} ⊆ {χ ≠ 1}` suffices.) -/
theorem primMeanSq166_le_sum_inv_totient_ne_one (Q X : ℕ) (hX : 1 ≤ X) :
    primMeanSq166 Q X (fun n => ArithmeticFunction.vonMangoldt n)
      ≤ ∑ q ∈ Finset.Icc 2 Q, ((q.totient : ℝ))⁻¹ *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
            ‖psiChi X χ‖ ^ 2 := by
  unfold primMeanSq166
  apply Finset.sum_le_sum
  intro q hq
  have hq2 : 2 ≤ q := (Finset.mem_Icc.mp hq).1
  have hqne : NeZero q := ⟨by omega⟩
  haveI := hqne
  -- Primitive characters mod `q ≥ 2` are non-principal.
  have hsub : Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
      ⊆ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1) := by
    intro χ hχ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢
    intro h1
    rw [h1, DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hχ
    omega
  -- Factor `φ(q)⁻¹` out of the primitive sum.
  have hperm : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
      ‖psiChiOf (fun n => ArithmeticFunction.vonMangoldt n) X χ‖ ^ 2 / (q.totient : ℝ)
      = ((q.totient : ℝ))⁻¹ *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖psiChi X χ‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    rw [psiChiOf_vonMangoldt_eq166 (X := X) χ, div_eq_mul_inv, mul_comm]
  rw [hperm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun χ _ _ => by positivity)

end ProofGen.Erdos479
