module

public import ProofGen.Erdos479.Phase237BVLevelSum
public import ProofGen.Erdos479.Phase222BDH

/-!
# Erdős Problem 479: Phase 255 — weighted primitive ψ-mass and the sharp BV level sum

## Target (M1 of `research/wave14/WALL_BV3_ROUND2.md`)

`PrimMassWeightedHyp166 C` bounds the `ℓ`-weighted primitive ψ-square mass over the
consumed prime levels `apLevels183 X` by `C·X²/log⁴X`. It is

* implied with the same constant by `PsiMeanSqHyp166 K 2` (the sharpest named ψ
  mean-square input of the BV chain, Phase 237),
* implied by the unweighted wave-13 interface `PrimMassHyp`, and
* sufficient (by Cauchy–Schwarz per level and over levels, with the telescoping
  weight sum `∑ 1/(ℓ(ℓ−1)) ≤ 1/2`) for `BVLevelSum183 (√(C/2)) primT219`.

The sharp chain is `PsiMeanSqHyp166 K 2 → PrimMassWeightedHyp166 K →
BVLevelSum183 (√(K/2)) primT219`, improving the Phase-237 chain constant `√K`
by `√2`.

## What is proved here (no new analytic input)

1. `PrimMassWeightedHyp166`, `PrimMassHyp` (named interfaces).
2. `sum_Icc_inv_mul_pred_eq183` (exact telescoping identity
   `∑_{ℓ=3}^{N} 1/(ℓ(ℓ−1)) = 1/2 − 1/N`) and `sum_inv_mul_pred_le_half183`.
3. `primMeanSq166_eq_primPsiSq222_div183`: the inner term of `primMeanSq166` at a
   prime level equals `primPsiSq222/(ℓ−1)`.
4. `primCharSum219_sq_le183`: character Cauchy–Schwarz at a prime level,
   `(∑^*_ψ ‖ψ(X,ψ)‖)² ≤ (ℓ−1)·primPsiSq222 X ℓ`.
5. `inv_mul_primT219_le_sqrt_mass183`: per-level square-root bound
   `ℓ⁻¹·primT219 X ℓ ≤ √(primPsiSq222/ℓ)·√((ℓ(ℓ−1))⁻¹)`.
6. `primMassWeighted_of_psiMeanSq`: `PsiMeanSqHyp166 K 2 → PrimMassWeightedHyp166 K`
   (`K ≥ 0`).
7. `bvLevelSum183_of_primMassWeighted`: `PrimMassWeightedHyp166 C → BVLevelSum183 (√(C/2)) primT219`
   (`C ≥ 0`), and the composite
   `bvLevelSum183_primT219_of_psiMeanSq_sharp255`.
8. `primMassWeighted_of_primMass`: the strict weakening `PrimMassHyp C → PrimMassWeightedHyp166 C`.

## What remains open

The only unproved analytic input on the chain is the named hypothesis
`PsiMeanSqHyp166 K 2` (`Phase237BVLevelSum.lean:86`) / equivalently the new
`PrimMassWeightedHyp166 C`. Nothing here proves `BVLevelSum183` unconditionally.
Erdős 479 remains OPEN. No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. Named interfaces: weighted and unweighted primitive ψ-mass -/

/-- **Weighted primitive ψ-mass input (Phase 255; named, open).** Over the consumed
prime levels `apLevels183 X`, the `ℓ`-weighted primitive ψ-square mass is at most
`C·X²/log⁴X`.

This is weaker than the unweighted wave-13 `PrimMassHyp`: every level may carry up
to `ℓ` times more mass. It is implied by `PsiMeanSqHyp166 K 2` with `K = C`
(`primMassWeighted_of_psiMeanSq`) and implies `BVLevelSum183 (√(C/2)) primT219`
(`bvLevelSum183_of_primMassWeighted`). -/
def PrimMassWeightedHyp166 (C : ℝ) : Prop :=
  ∀ X : ℕ, 2 ≤ X →
    (∑ ℓ ∈ apLevels183 X, primPsiSq222 X ℓ / (ℓ : ℝ))
      ≤ C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4

/-- **Unweighted primitive ψ-mass interface (wave-13 N1 shape).** Same bound without
the `1/ℓ` weight; it implies `PrimMassWeightedHyp166 C` with the same constant
(`primMassWeighted_of_primMass`). -/
def PrimMassHyp (C : ℝ) : Prop :=
  ∀ X : ℕ, 2 ≤ X →
    (∑ ℓ ∈ apLevels183 X, primPsiSq222 X ℓ)
      ≤ C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4

/-! ## 2. The telescoping weight sum `∑ 1/(ℓ(ℓ−1)) ≤ 1/2` -/

/-- **Exact telescoping identity (Phase 255):** for `N ≥ 3`,
`∑_{ℓ=3}^{N} 1/(ℓ(ℓ−1)) = 1/2 − 1/N`, by induction using
`1/(ℓ(ℓ−1)) = 1/(ℓ−1) − 1/ℓ`. -/
theorem sum_Icc_inv_mul_pred_eq183 (N : ℕ) (hN : 3 ≤ N) :
    (∑ ℓ ∈ Finset.Icc 3 N, ((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹) = 1 / 2 - (N : ℝ)⁻¹ := by
  induction N, hN using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    norm_num
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hsplit : (((n : ℝ) + 1) * (n : ℝ))⁻¹ = (n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹ := by
      field_simp
      ring
    push_cast
    have harg : ((n : ℝ) + 1 - 1) = (n : ℝ) := by ring
    rw [harg, hsplit]
    ring

/-- **Telescoping bound (Phase 255):** `∑_{ℓ ∈ apLevels183 X} 1/(ℓ(ℓ−1)) ≤ 1/2`.

`apLevels183 X ⊆ Icc 3 (levelCut172 X)`; the terms are nonnegative on that range and
the `Icc` sum is `1/2 − 1/N ≤ 1/2` (or empty for `N < 3`). This is the sharp
Cauchy–Schwarz weight replacing the crude `≤ 2` of `sum_inv_mul_pred_one183`. -/
theorem sum_inv_mul_pred_le_half183 (X : ℕ) :
    (∑ ℓ ∈ apLevels183 X, ((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹) ≤ 1 / 2 := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (apLevels183_subset_Icc183 X) ?_).trans ?_
  · -- nonnegativity of the omitted terms on `Icc 3 N`
    intro ℓ hℓ _
    have h3 : (3 : ℝ) ≤ (ℓ : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp hℓ).1
    have h0 : (0 : ℝ) < (ℓ : ℝ) := by linarith
    have h1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
    exact inv_nonneg.mpr (by positivity)
  · -- bound on the full interval
    by_cases hN : 3 ≤ levelCut172 X
    · rw [sum_Icc_inv_mul_pred_eq183 (levelCut172 X) hN]
      have hnn : (0 : ℝ) ≤ ((levelCut172 X : ℕ) : ℝ)⁻¹ := by positivity
      linarith
    · have hempty : Finset.Icc 3 (levelCut172 X) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun ℓ hℓ => by
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hℓ
          omega
      rw [hempty, Finset.sum_empty]
      norm_num

/-! ## 3. Term identification at a prime level -/

/-- **Term identity (Phase 255):** at a prime level `ℓ ≥ 3`, the inner sum of
`primMeanSq166` (primitive characters, `1/φ(ℓ)` weight) equals
`primPsiSq222 X ℓ/(ℓ−1)`, since `φ(ℓ) = ℓ−1`. -/
theorem primMeanSq166_eq_primPsiSq222_div183 {X ℓ : ℕ}
    (hℓ : ℓ.Prime) (_hℓ3 : 3 ≤ ℓ) :
    (∑ χ ∈ Finset.univ.filter
        (fun χ : DirichletCharacter ℂ ℓ => χ.IsPrimitive),
        ‖psiChiOf (fun n => ArithmeticFunction.vonMangoldt n) X χ‖ ^ 2
          / (ℓ.totient : ℝ))
      = primPsiSq222 X ℓ / ((ℓ : ℝ) - 1) := by
  have hφ : (ℓ.totient : ℝ) = (ℓ : ℝ) - 1 := by
    rw [Nat.totient_prime hℓ, Nat.cast_sub hℓ.one_le]
    norm_num
  unfold primPsiSq222
  simp_rw [psiChiOf_vonMangoldt_eq166]
  rw [← hφ, ← Finset.sum_div]

/-! ## 4. Character Cauchy–Schwarz at a prime level -/

/-- **Character Cauchy–Schwarz (Phase 255):** at a prime level `ℓ ≥ 3`,
`(∑^*_ψ ‖ψ(X,ψ)‖)² ≤ (ℓ−1)·∑^*_ψ ‖ψ(X,ψ)‖²`, because `#{ψ*} = ℓ−2 ≤ ℓ−1`. -/
theorem primCharSum219_sq_le183 {X ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ3 : 3 ≤ ℓ) :
    (primCharSum219 X ℓ) ^ 2 ≤ ((ℓ : ℝ) - 1) * primPsiSq222 X ℓ := by
  have hcard : ((Finset.univ.filter
      (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive)).card : ℝ) ≤ (ℓ : ℝ) - 1 := by
    rw [card_primitive_prime219 hℓ, Nat.cast_sub hℓ.two_le]
    have h2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ.two_le
    have h3 : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
    push_cast
    linarith
  unfold primCharSum219 primPsiSq222
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive))
    (fun ψ => ‖psiChi X ψ‖) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hS : (0 : ℝ) ≤ ∑ ψ ∈ Finset.univ.filter
      (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive), ‖psiChi X ψ‖ ^ 2 :=
    Finset.sum_nonneg fun ψ _ => by positivity
  calc (∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
          ‖psiChi X ψ‖) ^ 2
      ≤ (∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
          ‖psiChi X ψ‖ ^ 2)
        * ((Finset.univ.filter
            (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive)).card : ℝ) := hcs
    _ ≤ (∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
          ‖psiChi X ψ‖ ^ 2) * ((ℓ : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hcard hS
    _ = ((ℓ : ℝ) - 1) * ∑ ψ ∈ Finset.univ.filter
          (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive), ‖psiChi X ψ‖ ^ 2 := by
        ring

/-! ## 5. Per-level square-root bound -/

/-- **Per-level bound (Phase 255):**
`ℓ⁻¹·primT219 X ℓ ≤ √(primPsiSq222 X ℓ/ℓ)·√((ℓ(ℓ−1))⁻¹)` for prime `ℓ ≥ 3`,
from `primCharSum219_sq_le183` and `T = A/(ℓ−1)`. -/
theorem inv_mul_primT219_le_sqrt_mass183 {X ℓ : ℕ}
    (hℓ : ℓ.Prime) (hℓ3 : 3 ≤ ℓ) :
    (ℓ : ℝ)⁻¹ * primT219 X ℓ
      ≤ Real.sqrt (primPsiSq222 X ℓ / (ℓ : ℝ)) *
          Real.sqrt (((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹) := by
  have hℓR : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have hℓ1pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
  have hT : (ℓ : ℝ)⁻¹ * primT219 X ℓ
      = primCharSum219 X ℓ / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) := by
    unfold primT219
    field_simp
  have hsq : ((ℓ : ℝ)⁻¹ * primT219 X ℓ) ^ 2
      ≤ (primPsiSq222 X ℓ / (ℓ : ℝ)) * ((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹ := by
    rw [hT, div_pow]
    refine (div_le_div_of_nonneg_right (primCharSum219_sq_le183 hℓ hℓ3)
      (by positivity : (0 : ℝ) ≤ ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) ^ 2)).trans_eq ?_
    field_simp
  have hTnn : (0 : ℝ) ≤ (ℓ : ℝ)⁻¹ * primT219 X ℓ :=
    mul_nonneg (by positivity) (primT219_nonneg_of_three_le hℓ3 X)
  have hle := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hTnn,
    Real.sqrt_mul (div_nonneg (primPsiSq222_nonneg X ℓ) hℓpos.le)] at hle

/-! ## 6. Weighted mass from the ψ mean square -/

/-- **Reduction (Phase 255):** `PsiMeanSqHyp166 K 2` (`K ≥ 0`) implies
`PrimMassWeightedHyp166 K` with the same constant.

On the BV range `Q = levelCut172 X` the weighted primitive mass is dominated by
`primMeanSq166 Q X Λ` (the filter `apLevels183 X` sits inside `Icc 2 Q`, the terms
are nonnegative, and `1/ℓ ≤ 1/(ℓ−1)`); the `1/Q` saving of the mean-square bound is
then dropped since `Q ≥ 3 ≥ 1`. For `Q < 3` the level set is empty. -/
theorem primMassWeighted_of_psiMeanSq {K : ℝ} (hK : 0 ≤ K)
    (h : PsiMeanSqHyp166 K 2) : PrimMassWeightedHyp166 K := by
  intro X hX
  by_cases hQ3 : 3 ≤ levelCut172 X
  · have hQ1 : 1 ≤ levelCut172 X := by omega
    have hlogpos : (0 : ℝ) < Real.log (X : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hrange : ((levelCut172 X : ℕ) : ℝ) ≤
        Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (2 + 1) := by
      have hnn : (0 : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3 :=
        div_nonneg (Real.sqrt_nonneg _) (by positivity)
      have hfloor : ((levelCut172 X : ℕ) : ℝ) ≤
          Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3 := by
        unfold levelCut172
        exact Nat.floor_le hnn
      simpa using hfloor
    have hmean := h X (levelCut172 X) hQ1 hX hrange
    -- `1/ℓ ≤ 1/(ℓ−1)` termwise
    have hweight : ∀ ℓ ∈ apLevels183 X,
        primPsiSq222 X ℓ / (ℓ : ℝ) ≤ primPsiSq222 X ℓ / ((ℓ : ℝ) - 1) := by
      intro ℓ hℓ
      have h3 : (3 : ℝ) ≤ (ℓ : ℝ) := by
        exact_mod_cast three_le_of_mem_apLevels183 hℓ
      exact div_le_div_of_nonneg_left (primPsiSq222_nonneg X ℓ)
        (by linarith) (by linarith)
    have hsum1 : (∑ ℓ ∈ apLevels183 X, primPsiSq222 X ℓ / (ℓ : ℝ))
        ≤ ∑ ℓ ∈ apLevels183 X, primPsiSq222 X ℓ / ((ℓ : ℝ) - 1) :=
      Finset.sum_le_sum hweight
    -- the `1/(ℓ−1)`-weighted sum is a sub-sum of `primMeanSq166`
    have hsum2 : (∑ ℓ ∈ apLevels183 X, primPsiSq222 X ℓ / ((ℓ : ℝ) - 1))
        ≤ primMeanSq166 (levelCut172 X) X
            (fun n => ArithmeticFunction.vonMangoldt n) := by
      have hsub : apLevels183 X ⊆ Finset.Icc 2 (levelCut172 X) := by
        intro ℓ hℓ
        obtain ⟨h3, -, -, -, hcut⟩ := mem_apLevels183.mp hℓ
        exact Finset.mem_Icc.mpr ⟨by omega, hcut⟩
      have hcongr : (∑ ℓ ∈ apLevels183 X, primPsiSq222 X ℓ / ((ℓ : ℝ) - 1))
          = ∑ ℓ ∈ apLevels183 X, (∑ χ ∈ Finset.univ.filter
              (fun χ : DirichletCharacter ℂ ℓ => χ.IsPrimitive),
              ‖psiChiOf (fun n => ArithmeticFunction.vonMangoldt n) X χ‖ ^ 2
                / (ℓ.totient : ℝ)) := by
        refine Finset.sum_congr rfl fun ℓ hℓ => ?_
        exact (primMeanSq166_eq_primPsiSq222_div183
          (prime_of_mem_apLevels183 hℓ) (three_le_of_mem_apLevels183 hℓ)).symm
      rw [hcongr]
      unfold primMeanSq166
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun q _ _ => Finset.sum_nonneg fun χ _ =>
          div_nonneg (pow_nonneg (norm_nonneg _) 2) (Nat.cast_nonneg _))
    -- drop the `1/Q` saving
    have hdrop : K * (X : ℝ) ^ 2 / (levelCut172 X : ℝ) / (Real.log (X : ℝ)) ^ (2 * 2)
        ≤ K * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4 := by
      have hQ1R : (1 : ℝ) ≤ (levelCut172 X : ℝ) := by exact_mod_cast hQ1
      have hKX : (0 : ℝ) ≤ K * (X : ℝ) ^ 2 := mul_nonneg hK (sq_nonneg _)
      have hlog4 : (0 : ℝ) ≤ (Real.log (X : ℝ)) ^ 4 := by positivity
      calc K * (X : ℝ) ^ 2 / (levelCut172 X : ℝ) / (Real.log (X : ℝ)) ^ (2 * 2)
          = K * (X : ℝ) ^ 2 / (levelCut172 X : ℝ) / (Real.log (X : ℝ)) ^ 4 := by
            norm_num
        _ ≤ K * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4 :=
            div_le_div_of_nonneg_right (div_le_self hKX hQ1R) hlog4
    exact hsum1.trans (hsum2.trans (hmean.trans hdrop))
  · -- `levelCut172 X < 3`: no levels are consumed
    have hempty : apLevels183 X = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ℓ hℓ
      obtain ⟨h3, -, -, -, hcut⟩ := mem_apLevels183.mp hℓ
      omega
    rw [hempty, Finset.sum_empty]
    have hlog : (0 : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    exact div_nonneg (mul_nonneg hK (sq_nonneg _)) (pow_nonneg hlog 4)

/-! ## 7. Weighted mass implies the BV level sum (sharp constant) -/

/-- **Sharp reduction (Phase 255):** `PrimMassWeightedHyp166 C` (`C ≥ 0`) implies
`BVLevelSum183 (√(C/2)) primT219`.

Per level `ℓ⁻¹·primT219 ≤ √(primPsiSq222/ℓ)·√((ℓ(ℓ−1))⁻¹)`; Cauchy–Schwarz over the
levels and `∑ 1/(ℓ(ℓ−1)) ≤ 1/2` give
`(∑ ℓ⁻¹·primT219)² ≤ (∑ primPsiSq222/ℓ)·(1/2) ≤ C X²/log⁴X·(1/2)
= (√(C/2)·X/log²X)²`. -/
theorem bvLevelSum183_of_primMassWeighted {C : ℝ} (hC : 0 ≤ C)
    (h : PrimMassWeightedHyp166 C) :
    BVLevelSum183 (Real.sqrt (C / 2)) primT219 := by
  intro X
  by_cases hX : 2 ≤ X
  · have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
    have hlogpos : (0 : ℝ) < Real.log (X : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    -- per-level bound
    have hper : ∀ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * primT219 X ℓ ≤
        Real.sqrt (primPsiSq222 X ℓ / (ℓ : ℝ)) *
          Real.sqrt (((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹) :=
      fun ℓ hℓ => inv_mul_primT219_le_sqrt_mass183
        (prime_of_mem_apLevels183 hℓ) (three_le_of_mem_apLevels183 hℓ)
    have hsum_le : (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * primT219 X ℓ) ≤
        ∑ ℓ ∈ apLevels183 X, Real.sqrt (primPsiSq222 X ℓ / (ℓ : ℝ)) *
          Real.sqrt (((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹) :=
      Finset.sum_le_sum hper
    -- Cauchy–Schwarz over the levels
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq (apLevels183 X)
      (fun ℓ => Real.sqrt (primPsiSq222 X ℓ / (ℓ : ℝ)))
      (fun ℓ => Real.sqrt (((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹))
    have hf2 : ∀ ℓ ∈ apLevels183 X,
        (Real.sqrt (primPsiSq222 X ℓ / (ℓ : ℝ))) ^ 2
          = primPsiSq222 X ℓ / (ℓ : ℝ) := by
      intro ℓ hℓ
      have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by
        exact_mod_cast (by have := three_le_of_mem_apLevels183 hℓ; omega : 0 < ℓ)
      exact Real.sq_sqrt (div_nonneg (primPsiSq222_nonneg X ℓ) hℓpos.le)
    have hg2 : ∀ ℓ ∈ apLevels183 X,
        (Real.sqrt (((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹)) ^ 2
          = ((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹ := by
      intro ℓ hℓ
      have h3 : (3 : ℝ) ≤ (ℓ : ℝ) := by
        exact_mod_cast three_le_of_mem_apLevels183 hℓ
      have hpos : (0 : ℝ) < (ℓ : ℝ) * ((ℓ : ℝ) - 1) :=
        mul_pos (by linarith) (by linarith)
      exact Real.sq_sqrt (le_of_lt (inv_pos.mpr hpos))
    have hsum_sq : (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * primT219 X ℓ) ^ 2 ≤
        (∑ ℓ ∈ apLevels183 X, primPsiSq222 X ℓ / (ℓ : ℝ)) *
          (∑ ℓ ∈ apLevels183 X, ((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹) := by
      have h0 : (0 : ℝ) ≤ ∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * primT219 X ℓ :=
        Finset.sum_nonneg fun ℓ _ => mul_nonneg (by positivity) (primT219_nonneg X ℓ)
      have h1 : (0 : ℝ) ≤ ∑ ℓ ∈ apLevels183 X,
          Real.sqrt (primPsiSq222 X ℓ / (ℓ : ℝ)) *
            Real.sqrt (((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹) :=
        Finset.sum_nonneg fun ℓ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      calc (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * primT219 X ℓ) ^ 2
          ≤ (∑ ℓ ∈ apLevels183 X, Real.sqrt (primPsiSq222 X ℓ / (ℓ : ℝ)) *
              Real.sqrt (((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹)) ^ 2 := by
            simpa only [sq] using mul_le_mul hsum_le hsum_le h0 h1
        _ ≤ (∑ ℓ ∈ apLevels183 X, (Real.sqrt (primPsiSq222 X ℓ / (ℓ : ℝ))) ^ 2) *
              (∑ ℓ ∈ apLevels183 X, (Real.sqrt (((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹)) ^ 2) := hCS
        _ = (∑ ℓ ∈ apLevels183 X, primPsiSq222 X ℓ / (ℓ : ℝ)) *
              (∑ ℓ ∈ apLevels183 X, ((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹) := by
            rw [Finset.sum_congr rfl hf2, Finset.sum_congr rfl hg2]
    -- combine with the named weighted mass and the telescoping bound
    have hS := h X hX
    have htel := sum_inv_mul_pred_le_half183 X
    have hw_nn : (0 : ℝ) ≤ ∑ ℓ ∈ apLevels183 X, ((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹ :=
      Finset.sum_nonneg fun ℓ hℓ => by
        have h3 : (3 : ℝ) ≤ (ℓ : ℝ) := by
          exact_mod_cast three_le_of_mem_apLevels183 hℓ
        exact inv_nonneg.mpr (mul_nonneg (by linarith) (by linarith))
    have hRHS_nn : (0 : ℝ) ≤ C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4 :=
      div_nonneg (mul_nonneg hC (sq_nonneg _)) (by positivity)
    have hprod : (∑ ℓ ∈ apLevels183 X, primPsiSq222 X ℓ / (ℓ : ℝ)) *
          (∑ ℓ ∈ apLevels183 X, ((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹)
        ≤ (C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4) * (1 / 2) :=
      mul_le_mul hS htel hw_nn hRHS_nn
    have halg : (C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4) * (1 / 2)
        = (Real.sqrt (C / 2) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) ^ 2 := by
      have hC2 : Real.sqrt (C / 2) ^ 2 = C / 2 := Real.sq_sqrt (by linarith)
      have hlog : Real.log (X : ℝ) ≠ 0 := hlogpos.ne'
      have hstep : (Real.sqrt (C / 2) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) ^ 2
          = (C / 2) * (X : ℝ) ^ 2 / ((Real.log (X : ℝ)) ^ 2) ^ 2 := by
        rw [div_pow, mul_pow, hC2]
      rw [hstep, ← pow_mul]
      norm_num
      field_simp
    have hmain : (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * primT219 X ℓ) ^ 2 ≤
        (Real.sqrt (C / 2) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) ^ 2 :=
      hsum_sq.trans (hprod.trans_eq halg)
    have hLnn : (0 : ℝ) ≤ Real.sqrt (C / 2) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
      div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hXnn) (by positivity)
    have hfin := Real.sqrt_le_sqrt hmain
    have hsum_nn : (0 : ℝ) ≤ ∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * primT219 X ℓ :=
      Finset.sum_nonneg fun ℓ _ => mul_nonneg (by positivity) (primT219_nonneg X ℓ)
    rwa [Real.sqrt_sq hsum_nn, Real.sqrt_sq hLnn] at hfin
  · -- `X < 2`: no levels are consumed
    have hempty : apLevels183 X = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ℓ hℓ
      obtain ⟨h3, hℓX, -, -, -⟩ := mem_apLevels183.mp hℓ
      omega
    rw [hempty, Finset.sum_empty]
    exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg X)) (by positivity)

/-! ## 8. Strict weakening: unweighted mass implies weighted mass -/

/-- **Strict weakening (Phase 255):** `PrimMassHyp C` implies
`PrimMassWeightedHyp166 C` with the same constant, since `1/ℓ ≤ 1` and
`primPsiSq222 X ℓ ≥ 0`. -/
theorem primMassWeighted_of_primMass {C : ℝ} (h : PrimMassHyp C) :
    PrimMassWeightedHyp166 C := by
  intro X hX
  have h1 : (∑ ℓ ∈ apLevels183 X, primPsiSq222 X ℓ / (ℓ : ℝ))
      ≤ ∑ ℓ ∈ apLevels183 X, primPsiSq222 X ℓ := by
    refine Finset.sum_le_sum fun ℓ hℓ => ?_
    have h1ℓ : (1 : ℝ) ≤ (ℓ : ℝ) := by
      exact_mod_cast (by have := three_le_of_mem_apLevels183 hℓ; omega : 1 ≤ ℓ)
    exact div_le_self (primPsiSq222_nonneg X ℓ) h1ℓ
  exact h1.trans (h X hX)

/-! ## 9. Composite sharp consumer -/

/-- **Composite sharp consumer (Phase 255):** `PsiMeanSqHyp166 K 2` (`K ≥ 0`)
implies `BVLevelSum183 (√(K/2)) primT219`, improving the Phase-237 chain
`bvLevelSum183_primT219_of_psiMeanSqHyp166` (constant `√K`) by `√2`. -/
theorem bvLevelSum183_primT219_of_psiMeanSq_sharp255 {K : ℝ} (hK : 0 ≤ K)
    (h : PsiMeanSqHyp166 K 2) :
    BVLevelSum183 (Real.sqrt (K / 2)) primT219 :=
  bvLevelSum183_of_primMassWeighted hK (primMassWeighted_of_psiMeanSq hK h)

end ProofGen.Erdos479
