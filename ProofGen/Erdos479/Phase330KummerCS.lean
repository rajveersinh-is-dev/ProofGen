module

public import ProofGen.Erdos479.Phase172RemainderSplit
public import ProofGen.Erdos479.Phase220Canonical
public import ProofGen.Erdos479.Phase221DyadicCS
public import ProofGen.Erdos479.Phase225ChiSqRepair
public import ProofGen.Erdos479.Phase235OrbitKummer

/-!
# Erdős Problem 479: Phase 330 — Cauchy–Schwarz bound for `kummerDev172`

## Target

`kummerDev172` (`Phase172RemainderSplit.lean:133`) is the sum of the two
`(2ℓ)⁻¹`-weighted sums of norms of the nonprincipal Kummer character sums
appearing in `KMNCharRemainder169`:

```
kummerDev172 X ℓ k
  = (2ℓ)⁻¹ ∑_{j ≠ 0, ℓ} ‖S_j^{(4)}‖ + (2ℓ)⁻¹ ∑_{j ≠ 0} ‖S_j^{(k)}‖.
```

This file proves the per-level norm-sum bound

```
kummerDev172 X ℓ k ≤ √(chiSqFourRepaired225^{(4)}) + √(chiSq221^{(k)}),
```

for prime `ℓ ≥ 3` and `k ≠ 0`, where the two `χ²` statistics are taken for
`powResidueVal169` on the Phase 220 exception sets `E4' ℓ k` and `Ek' ℓ k`.

## Proof

For each half, Cauchy–Schwarz in the exponent index gives
`∑_{j∈rest} ‖S_j‖ ≤ √(#rest · ∑_{j∈rest} ‖S_j‖²)`, and `#rest ≤ 2ℓ`.  The
square sums are exactly `2ℓ` times the corresponding `χ²`:
`∑_{j≠0,ℓ} ‖S_j^{(4)}‖² = 2ℓ·chiSqFourRepaired225` (definition of the
repaired statistic, i.e. the repaired Parseval identity
`sum_norm_four_repaired_eq225` with `chiSqFourRepaired225_eq225`) and
`∑_{j≠0} ‖S_j^{(k)}‖² = 2ℓ·chiSq221^{(k)}`
(`sum_norm_sq_erase_eq_two_mul_chiSq235`).  Multiplying by `(2ℓ)⁻¹` yields
the two square roots.

## What this is and is not

This is a **norm-sum inequality** relating `kummerDev172` to two `χ²`
inputs; it is not a signedness statement.  It bounds nothing
unconditionally: both `χ²` statistics are themselves open inputs
(`OffDiagChiSqRepairedHyp225`, `SigmaChiSqHyp*`-type hypotheses), so the
bound is only as strong as those are.  In particular it gives no
infinitude result.  **Erdős 479 remains OPEN.**
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## Cauchy–Schwarz for a norm sum -/

/-- Cauchy–Schwarz over a finset of exponents, in the form needed here:
`∑_{j∈rest} ‖S j‖ ≤ √(#rest · ∑_{j∈rest} ‖S j‖²)`.  (Companion of
`norm_sum_le_sqrt_card_mul221`, which bounds `‖∑ S j‖` instead.) -/
theorem sum_norm_le_sqrt_card_mul330 {rest : Finset ℕ} {S : ℕ → ℂ} :
    ∑ j ∈ rest, ‖S j‖ ≤
      Real.sqrt ((rest.card : ℝ) * ∑ j ∈ rest, ‖S j‖ ^ 2) := by
  have hcs : (∑ j ∈ rest, ‖S j‖) ^ 2 ≤
      (rest.card : ℝ) * ∑ j ∈ rest, ‖S j‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq rest (fun _ => (1 : ℝ))
      (fun j => ‖S j‖)
    simpa using h
  have hnn : 0 ≤ ∑ j ∈ rest, ‖S j‖ :=
    Finset.sum_nonneg fun j _ => norm_nonneg _
  calc ∑ j ∈ rest, ‖S j‖ = Real.sqrt ((∑ j ∈ rest, ‖S j‖) ^ 2) :=
        (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt ((rest.card : ℝ) * ∑ j ∈ rest, ‖S j‖ ^ 2) :=
        Real.sqrt_le_sqrt hcs

/-- **Normalised norm sum vs. normalised square sum.**  For `rest` a subset
of the nonprincipal exponents `{j ≠ 0}` in `range (2ℓ)`,
`(2ℓ)⁻¹ ∑_{j∈rest} ‖S j‖ ≤ √((2ℓ)⁻¹ ∑_{j∈rest} ‖S j‖²)`.
Indeed `(∑‖S_j‖)² ≤ #rest·∑‖S_j‖² ≤ 2ℓ·∑‖S_j‖²`, and multiplying by the
nonnegative factor `(2ℓ)⁻²` and taking square roots gives the claim. -/
theorem inv_mul_sum_norm_le_sqrt330 {ℓ : ℕ} (hℓ : 0 < ℓ) {S : ℕ → ℂ}
    {rest : Finset ℕ} (hrest : rest ⊆ (Finset.range (2 * ℓ)).erase 0) :
    (2 * (ℓ : ℝ))⁻¹ * ∑ j ∈ rest, ‖S j‖ ≤
      Real.sqrt ((2 * (ℓ : ℝ))⁻¹ * ∑ j ∈ rest, ‖S j‖ ^ 2) := by
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have h2ℓR : (0 : ℝ) < 2 * (ℓ : ℝ) := by linarith
  have hcard : (rest.card : ℝ) ≤ 2 * (ℓ : ℝ) := by
    have h1 : rest.card ≤ 2 * ℓ := by
      calc rest.card ≤ ((Finset.range (2 * ℓ)).erase 0).card :=
            Finset.card_le_card hrest
        _ ≤ (Finset.range (2 * ℓ)).card :=
            Finset.card_le_card (Finset.erase_subset _ _)
        _ = 2 * ℓ := Finset.card_range _
    have h2 : ((rest.card : ℕ) : ℝ) ≤ (((2 * ℓ : ℕ)) : ℝ) := by
      exact_mod_cast h1
    push_cast at h2
    exact h2
  have hsum_nn : (0 : ℝ) ≤ ∑ j ∈ rest, ‖S j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hnn : 0 ≤ ∑ j ∈ rest, ‖S j‖ :=
    Finset.sum_nonneg fun j _ => norm_nonneg _
  -- `(∑‖S_j‖)² ≤ #rest·∑‖S_j‖² ≤ 2ℓ·∑‖S_j‖²`
  have hsum_sq_le : (∑ j ∈ rest, ‖S j‖) ^ 2 ≤
      2 * (ℓ : ℝ) * ∑ j ∈ rest, ‖S j‖ ^ 2 := by
    have hsqle : (∑ j ∈ rest, ‖S j‖) ^ 2 ≤
        (rest.card : ℝ) * ∑ j ∈ rest, ‖S j‖ ^ 2 := by
      have hpow := pow_le_pow_left₀ hnn (sum_norm_le_sqrt_card_mul330) 2
      rwa [Real.sq_sqrt (mul_nonneg (by positivity) hsum_nn)] at hpow
    exact hsqle.trans (mul_le_mul_of_nonneg_right hcard hsum_nn)
  have hsq : ((2 * (ℓ : ℝ))⁻¹ * ∑ j ∈ rest, ‖S j‖) ^ 2 ≤
      (2 * (ℓ : ℝ))⁻¹ * ∑ j ∈ rest, ‖S j‖ ^ 2 := by
    calc ((2 * (ℓ : ℝ))⁻¹ * ∑ j ∈ rest, ‖S j‖) ^ 2
        = (2 * (ℓ : ℝ))⁻¹ ^ 2 * (∑ j ∈ rest, ‖S j‖) ^ 2 := by ring
      _ ≤ (2 * (ℓ : ℝ))⁻¹ ^ 2 *
            (2 * (ℓ : ℝ) * ∑ j ∈ rest, ‖S j‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_sq_le (sq_nonneg _)
      _ = (2 * (ℓ : ℝ))⁻¹ * ∑ j ∈ rest, ‖S j‖ ^ 2 := by
          have hne : (2 * (ℓ : ℝ)) ≠ 0 := h2ℓR.ne'
          field_simp
  calc (2 * (ℓ : ℝ))⁻¹ * ∑ j ∈ rest, ‖S j‖
      = Real.sqrt (((2 * (ℓ : ℝ))⁻¹ * ∑ j ∈ rest, ‖S j‖) ^ 2) :=
        (Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr h2ℓR.le) hnn)).symm
    _ ≤ Real.sqrt ((2 * (ℓ : ℝ))⁻¹ * ∑ j ∈ rest, ‖S j‖ ^ 2) :=
        Real.sqrt_le_sqrt hsq

/-! ## The target bound -/

/-- **Norm-sum bound for `kummerDev172` (Phase 330):** for prime `ℓ ≥ 3`
and `k ≠ 0`, the Kummer deviation at level `ℓ` is at most the sum of the
square roots of the repaired `a = 4` `χ²` and the `a = k` `χ²`.  This is a
norm-sum inequality only: both `χ²` inputs are open, and no infinitude is
claimed (Erdős 479 remains open). -/
theorem kummerDev172_le_sqrt_chiSq_add {ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    kummerDev172 X ℓ k ≤
      Real.sqrt (chiSqFourRepaired225 powResidueVal169 X ℓ (E4' ℓ k)) +
        Real.sqrt (chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) := by
  have hℓpos : 0 < ℓ := by omega
  have hhalf1 : (2 * (ℓ : ℝ))⁻¹ *
        ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
          ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ ≤
      Real.sqrt (chiSqFourRepaired225 powResidueVal169 X ℓ (E4' ℓ k)) := by
    have h := inv_mul_sum_norm_le_sqrt330 hℓpos
      (S := fun j => kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j)
      (rest := ((Finset.range (2 * ℓ)).erase 0).erase ℓ) (Finset.erase_subset _ _)
    have heq : chiSqFourRepaired225 powResidueVal169 X ℓ (E4' ℓ k) =
        (2 * (ℓ : ℝ))⁻¹ *
          ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
            ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ ^ 2 := by
      unfold chiSqFourRepaired225
      simp only [kummerCharSumZ220_powResidueVal169]
    rwa [heq]
  have hhalf2 : (2 * (ℓ : ℝ))⁻¹ *
        ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
          ‖kummerCharSum169 X ℓ k (Ek' ℓ k) j‖ ≤
      Real.sqrt (chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) := by
    have h := inv_mul_sum_norm_le_sqrt330 hℓpos
      (S := fun j => kummerCharSum169 X ℓ k (Ek' ℓ k) j)
      (rest := (Finset.range (2 * ℓ)).erase 0) (Finset.Subset.refl _)
    have hparse : (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
          ‖kummerCharSum169 X ℓ k (Ek' ℓ k) j‖ ^ 2) =
        (2 * (ℓ : ℝ)) * chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) := by
      have h235 := sum_norm_sq_erase_eq_two_mul_chiSq235 (z := powResidueVal169)
        (X := X) (ℓ := ℓ) (a := k) (E := Ek' ℓ k) hℓpos
        (fun p hp => powResidueVal169_pow_mk221 hℓp hk hp)
      simpa only [kummerCharSumZ220_powResidueVal169] using h235
    rw [hparse] at h
    have hcancel : (2 * (ℓ : ℝ))⁻¹ *
          ((2 * (ℓ : ℝ)) * chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) =
        chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) := by
      rw [← mul_assoc,
        inv_mul_cancel₀ (by positivity : (2 * (ℓ : ℝ)) ≠ 0), one_mul]
    rwa [hcancel] at h
  unfold kummerDev172
  exact add_le_add hhalf1 hhalf2

end ProofGen.Erdos479
