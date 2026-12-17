module

public import ProofGen.Erdos479.Phase183APDevSmall
public import ProofGen.Erdos479.Phase166BV
public import ProofGen.Erdos479.Phase219APDevSmall

/-!
# Erdős Problem 479: Phase 237 — the BV level sum `BVLevelSum183`

## Target

`research/wave3/DISC_F_shortest_path.md`, ranked input 2: prove
`BVLevelSum183 CBV T` (`Phase183APDevSmall.lean:764`) for an explicit `CBV`,
or reduce it to the sharpest smaller named Prop. `BVLevelSum183` is the
`ℓ`-summed, `ℓ⁻¹`-weighted character term consumed by
`APDevSmallHyp172_of_graded183` (`Phase183APDevSmall.lean:786`).

## What was already in the tree

- `BVLevelSum183_of_BVChi166` (`Phase219APDevSmall.lean:279`):
  `BVChi166 2 C` (with `0 ≤ C`) implies `BVLevelSum183 C primT219`, where
  `primT219 X ℓ = (Σ_{ψ prim. mod ℓ} ‖ψ(X,ψ)‖)/(ℓ−1)` (`:233`).
- `bvChi166_of_uniformVaughanPieceMeanHyp166` (`Phase166BV.lean:605`):
  `UniformVaughanPieceMeanHyp166 K A` implies `BVChi166 A (3√K)`.

## What this file adds

1. `PsiMeanSqHyp166 K A`: the ψ mean-square bound
   `primMeanSq166 Q X Λ ≤ K·X²/Q/(log X)^{2A}` on the BV range. This is the
   *sharpest* named input of the BV chain: it is the exact hypothesis that
   the Cauchy–Schwarz step `primAbsSum166_sq_le166` consumes, with no
   Vaughan decomposition in between.
2. `psiMeanSqHyp166_of_uniformVaughanPieceMeanHyp166`:
   `UniformVaughanPieceMeanHyp166 K A → PsiMeanSqHyp166 (9K) A`
   (three-piece Vaughan split at `u = v = 1`, `K·P + K·P + K·P`).
3. `bvChi166_of_psiMeanSqHyp166`: `PsiMeanSqHyp166 K A` (`K ≥ 0`) implies
   `BVChi166 A (√K)`.
4. `bvLevelSum183_primT219_of_psiMeanSqHyp166` and
   `bvLevelSum183_primT219_of_uniformVaughanPieceMeanHyp166`: the chains
   `PsiMeanSqHyp166 K 2 → BVLevelSum183 (√K) primT219` and
   `UniformVaughanPieceMeanHyp166 K 2 → BVLevelSum183 (3√K) primT219`.
5. `primT219_nonneg`: `0 ≤ primT219 X ℓ` for all `X, ℓ` (the `hT` side
   condition of `APDevSmallHyp172_of_graded183`; at level `0` every
   `ψ(X,χ)` vanishes since `Λ` is supported on units of `ZMod 0` only at
   `n = 1`, where `Λ 1 = 0`).
6. Consumer instantiations `APDevSmallHyp172_of_graded_BVChi166`,
   `APDevSmallHyp172_of_graded_psiMeanSq183`,
   `APDevSmallHyp172_of_graded_uniformVaughanPieceMeanHyp166`, composing
   with `APDevSmallHyp172_of_graded183`.

## What remains open

`BVLevelSum183` is **not** proved unconditionally here (nor anywhere in the
tree). Its strongest proved reduction in this file is the chain

`UniformVaughanPieceMeanHyp166 K 2 → PsiMeanSqHyp166 (9K) 2 →`
`BVChi166 2 (3√K) → BVLevelSum183 (3√K) primT219`,

every named Prop fully stated and open. `UniformVaughanPieceMeanHyp166`
(`Phase166BV.lean:581`) is the BV-strength weighted Vaughan mean input;
`PsiMeanSqHyp166` is its mean-square core. The remaining analytic content of
`BVLevelSum183` is exactly Bombieri–Vinogradov strength for primitive
characters at prime levels (see the Phase 166 header for why the tree's
unconditional large sieve is `√(Q log X)` short).

Erdős 479 remains open. No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped ArithmeticFunction Topology

/-! ## 1. The sharpest mean-square input of the BV chain -/

/-- **ψ mean-square input (Phase 237; named, open).** On the BV range
`Q ≤ √X/(log X)^{A+1}`, the weighted primitive mean square of `Λ` is at most
`K·X²/Q/(log X)^{2A}`.

This is the exact statement consumed by the Cauchy–Schwarz step
`primAbsSum166_sq_le166`: it implies `BVChi166 A (√K)` without any Vaughan
decomposition. It is implied by `UniformVaughanPieceMeanHyp166 K A` with
`K` replaced by `9K` (`psiMeanSqHyp166_of_uniformVaughanPieceMeanHyp166`). -/
def PsiMeanSqHyp166 (K : ℝ) (A : ℕ) : Prop :=
  ∀ X Q : ℕ, 1 ≤ Q → 2 ≤ X →
    (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 1) →
    primMeanSq166 Q X (fun n => ArithmeticFunction.vonMangoldt n)
      ≤ K * (X : ℝ) ^ 2 / (Q : ℝ) / (Real.log (X : ℝ)) ^ (2 * A)

/-- **From the Vaughan pieces to the ψ mean square (Phase 237):**
`UniformVaughanPieceMeanHyp166 K A → PsiMeanSqHyp166 (9K) A`.

At `u = v = 1` the three-piece split `primMeanSq166_psi_le_three166` gives
`ψ ≤ 3(I1 + I2 + II) ≤ 3(3K·P) = 9K·P` with `P = X²/Q/(log X)^{2A}`. -/
theorem psiMeanSqHyp166_of_uniformVaughanPieceMeanHyp166 {K : ℝ} {A : ℕ}
    (h : UniformVaughanPieceMeanHyp166 K A) : PsiMeanSqHyp166 (9 * K) A := by
  intro X Q hQ hX hrange
  obtain ⟨hI1, hI2, hII⟩ := h X Q 1 1 hQ hX hrange
  set P : ℝ := K * (X : ℝ) ^ 2 / (Q : ℝ) / (Real.log (X : ℝ)) ^ (2 * A) with hP
  have hsum : primMeanSq166 Q X (fun n => vaughanTypeI1 1 n)
      + primMeanSq166 Q X (fun n => vaughanTypeI2 1 1 n)
      + primMeanSq166 Q X (fun n => vaughanTypeII 1 1 n) ≤ 3 * P := by
    have h3 : primMeanSq166 Q X (fun n => vaughanTypeI1 1 n)
        + primMeanSq166 Q X (fun n => vaughanTypeI2 1 1 n)
        + primMeanSq166 Q X (fun n => vaughanTypeII 1 1 n)
        ≤ P + P + P := add_le_add (add_le_add hI1 hI2) hII
    have hPP : P + P + P = 3 * P := by ring
    linarith [h3, hPP]
  calc primMeanSq166 Q X (fun n => ArithmeticFunction.vonMangoldt n)
      ≤ 3 * (primMeanSq166 Q X (fun n => vaughanTypeI1 1 n)
          + primMeanSq166 Q X (fun n => vaughanTypeI2 1 1 n)
          + primMeanSq166 Q X (fun n => vaughanTypeII 1 1 n)) :=
        primMeanSq166_psi_le_three166 Q 1 1 X
    _ ≤ 3 * (3 * P) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = 9 * K * (X : ℝ) ^ 2 / (Q : ℝ) / (Real.log (X : ℝ)) ^ (2 * A) := by
        rw [hP]; ring

/-- **BV from the ψ mean square (Phase 237):**
`PsiMeanSqHyp166 K A` with `K ≥ 0` implies `BVChi166 A (√K)`.

`primAbsSum166_sq_le166` gives `(primAbsSum)² ≤ Q·(K X²/Q/log^{2A})
= K X²/log^{2A}`, and `√(K X²/log^{2A}) = √K·X/log^A`. -/
theorem bvChi166_of_psiMeanSqHyp166 {K : ℝ} (hK : 0 ≤ K) {A : ℕ}
    (h : PsiMeanSqHyp166 K A) : BVChi166 A (Real.sqrt K) := by
  intro X Q hQ hX hrange
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hlogpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hW : primMeanSq166 Q X (fun n => ArithmeticFunction.vonMangoldt n)
      ≤ K * (X : ℝ) ^ 2 / (Q : ℝ) / (Real.log (X : ℝ)) ^ (2 * A) :=
    h X Q hQ hX hrange
  have hS2 : (primAbsSum166 Q X) ^ 2
      ≤ K * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (2 * A) := by
    refine (primAbsSum166_sq_le166 Q X).trans ?_
    refine (mul_le_mul_of_nonneg_left hW hQpos.le).trans_eq ?_
    field_simp [hQpos.ne']
  have hSnn : 0 ≤ primAbsSum166 Q X := by
    unfold primAbsSum166
    exact Finset.sum_nonneg fun q _ =>
      Finset.sum_nonneg fun χ _ =>
        div_nonneg (norm_nonneg _) (Nat.cast_nonneg q.totient)
  have hRnn : (0 : ℝ) ≤ Real.sqrt K * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg K) hXnn) (pow_nonneg hlogpos.le A)
  have hsq_eq : (Real.sqrt K * (X : ℝ) / (Real.log (X : ℝ)) ^ A) ^ 2
      = K * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (2 * A) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hK, ← pow_mul, Nat.mul_comm A 2]
  have hle := Real.sqrt_le_sqrt hS2
  rw [Real.sqrt_sq hSnn, ← hsq_eq, Real.sqrt_sq hRnn] at hle
  exact hle

/-- **`BVLevelSum183` from the ψ mean square (Phase 237):**
`PsiMeanSqHyp166 K 2` (`K ≥ 0`) implies `BVLevelSum183 (√K) primT219`. -/
theorem bvLevelSum183_primT219_of_psiMeanSqHyp166 {K : ℝ} (hK : 0 ≤ K)
    (h : PsiMeanSqHyp166 K 2) : BVLevelSum183 (Real.sqrt K) primT219 :=
  BVLevelSum183_of_BVChi166 (Real.sqrt_nonneg K) (bvChi166_of_psiMeanSqHyp166 hK h)

/-- **`BVLevelSum183` from the Vaughan pieces (Phase 237):**
`UniformVaughanPieceMeanHyp166 K 2` (`K ≥ 0`) implies
`BVLevelSum183 (3√K) primT219`. -/
theorem bvLevelSum183_primT219_of_uniformVaughanPieceMeanHyp166 {K : ℝ} (hK : 0 ≤ K)
    (h : UniformVaughanPieceMeanHyp166 K 2) :
    BVLevelSum183 (3 * Real.sqrt K) primT219 :=
  BVLevelSum183_of_BVChi166 (by positivity)
    (bvChi166_of_uniformVaughanPieceMeanHyp166 hK h)

/-- **Existential form (Phase 237):** if some `K ≥ 0` satisfies the Vaughan
piece means at `A = 2`, then `BVLevelSum183` holds for an explicit
nonnegative constant `CBV = 3√K`. -/
theorem exists_bvLevelSum183_primT219_of_uniformVaughanPieceMeanHyp166
    (h : ∃ K : ℝ, 0 ≤ K ∧ UniformVaughanPieceMeanHyp166 K 2) :
    ∃ CBV : ℝ, 0 ≤ CBV ∧ BVLevelSum183 CBV primT219 := by
  obtain ⟨K, hK, hKV⟩ := h
  exact ⟨3 * Real.sqrt K, by positivity,
    bvLevelSum183_primT219_of_uniformVaughanPieceMeanHyp166 hK hKV⟩

/-! ## 2. Nonnegativity of the primitive term `primT219` -/

/-- **`ψ(X,χ) = 0` for a character of level `0` (Phase 237):** in
`ZMod 0 = ℤ` the only unit among `1 ≤ n ≤ X` is `n = 1`, where
`Λ 1 = 0`; for `n ≥ 2`, `n` is not a unit and `MulChar.map_nonunit` kills
the term. -/
theorem psiChi_eq_zero_of_level_zero (X : ℕ) (ψ : DirichletCharacter ℂ 0) :
    psiChi X ψ = 0 := by
  unfold psiChi
  refine Finset.sum_eq_zero fun n hn => ?_
  obtain ⟨hn1, -⟩ := Finset.mem_Icc.mp hn
  rcases eq_or_lt_of_le hn1 with h1 | h2
  · rw [← h1, ArithmeticFunction.vonMangoldt_apply_one]
    simp
  · have hnu : ¬ IsUnit (n : ZMod 0) := by
      rw [ZMod.isUnit_iff_coprime, Nat.coprime_zero_right]
      omega
    rw [MulChar.map_nonunit ψ hnu, mul_zero]

/-- **The primitive character sum at level `0` vanishes (Phase 237).** -/
theorem primCharSum219_zero (X : ℕ) : primCharSum219 X 0 = 0 := by
  unfold primCharSum219
  exact Finset.sum_eq_zero fun ψ _ => by
    rw [psiChi_eq_zero_of_level_zero X ψ, norm_zero]

/-- **`primT219` is nonnegative (Phase 237),** all `X, ℓ`: at level `0` the
numerator vanishes; at level `ℓ + 1 ≥ 1` the denominator `ℓ` is
nonnegative and the character sum is nonnegative. This supplies the `hT`
side condition of `APDevSmallHyp172_of_graded183`. -/
theorem primT219_nonneg (X ℓ : ℕ) : 0 ≤ primT219 X ℓ := by
  match ℓ with
  | 0 =>
    unfold primT219
    rw [primCharSum219_zero]
    norm_num
  | ℓ + 1 =>
    have h1 : (0 : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) - 1 := by
      have : (1 : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le ℓ)
      linarith
    exact div_nonneg (primCharSum219_nonneg X (ℓ + 1)) h1

/-! ## 3. Consumers: the APDevSmall chain -/

/-- **Consumer from `BVChi166` (Phase 237):** `GradedPsiAPDevHyp183 Cψ primT219`
plus `BVChi166 2 C` (`Cψ, C ≥ 0`) give `APDevSmallHyp172 k` for `k ≠ 0`,
by `APDevSmallHyp172_of_graded183` and `BVLevelSum183_of_BVChi166`. -/
theorem APDevSmallHyp172_of_graded_BVChi166 {Cψ C : ℝ} (hCψ : 0 ≤ Cψ) (hC : 0 ≤ C)
    (hdev : GradedPsiAPDevHyp183 Cψ primT219) (hBV : BVChi166 2 C)
    {k : ℤ} (hk : k ≠ 0) : APDevSmallHyp172 k :=
  APDevSmallHyp172_of_graded183 hCψ primT219_nonneg hdev
    (BVLevelSum183_of_BVChi166 hC hBV) hk

/-- **Consumer from the ψ mean square (Phase 237):** the same assembly with
the sharper input `PsiMeanSqHyp166 K 2` instead of `BVChi166`. -/
theorem APDevSmallHyp172_of_graded_psiMeanSq183 {Cψ K : ℝ} (hCψ : 0 ≤ Cψ)
    (hK : 0 ≤ K) (hdev : GradedPsiAPDevHyp183 Cψ primT219)
    (hMS : PsiMeanSqHyp166 K 2) {k : ℤ} (hk : k ≠ 0) : APDevSmallHyp172 k :=
  APDevSmallHyp172_of_graded183 hCψ primT219_nonneg hdev
    (bvLevelSum183_primT219_of_psiMeanSqHyp166 hK hMS) hk

/-- **Consumer from the Vaughan pieces (Phase 237):** the same assembly from
`UniformVaughanPieceMeanHyp166 K 2`. -/
theorem APDevSmallHyp172_of_graded_uniformVaughanPieceMeanHyp166 {Cψ K : ℝ}
    (hCψ : 0 ≤ Cψ) (hK : 0 ≤ K) (hdev : GradedPsiAPDevHyp183 Cψ primT219)
    (hV : UniformVaughanPieceMeanHyp166 K 2) {k : ℤ} (hk : k ≠ 0) :
    APDevSmallHyp172 k :=
  APDevSmallHyp172_of_graded183 hCψ primT219_nonneg hdev
    (bvLevelSum183_primT219_of_uniformVaughanPieceMeanHyp166 hK hV) hk

end ProofGen.Erdos479
