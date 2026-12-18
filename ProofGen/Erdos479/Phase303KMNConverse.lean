module

public import ProofGen.Erdos479.Phase172RemainderSplit
public import ProofGen.Erdos479.Phase220SignedMaster
public import ProofGen.Erdos479.Phase220SmallL
public import ProofGen.Erdos479.Phase231CanonicalChain
public import ProofGen.Erdos479.Phase237RefuteFourPow

/-!
# Erdős Problem 479: the `KMNCharRemainder169` converse split and its `4^a` refutation

## Scope (interface/refutation lemmas only)

* `kmnCharRemainder169_implies_apDev_kummer172`: `KMNCharRemainder169 k`
  splits into its AP-deviation half `APDeviationHyp172 k` and its Kummer
  half `KummerCharRemainder172 k`.  This is the converse of
  `KMNCharRemainder169_of_APDev_Kummer172` (Phase 172): the level summand
  of `KMNCharRemainder169` is `apDev172 + kummerDev172`
  (`kmnSummand172_eq`), and both parts are nonnegative
  (`apDev172_nonneg220`, `kummerDev172_nonneg220`), so each sum is bounded
  by the total.  Hence `KMNCharRemainder169 k` is *equivalent* to the
  conjunction of the two named open hypotheses.
* `not_KMNCharRemainder169_four_pow`: `KMNCharRemainder169 (4^a)` is false
  for every `a ≥ 1`.  `KMNCharRemainder169` implies the signed remainder
  `KummerSignedRemainder220SM` (`KummerSignedRemainder220_of_KMNCharRemainder169`),
  which is equivalent (`k ≠ 0`) to the canonical `KummerSignedRemainder220`
  (Phase 231 chain), which is refuted at `k = 4^a` by
  `not_kummerSignedRemainder220_four_pow237`.

These are interface and refutation lemmas.  They do **not** prove
`KMNCharRemainder169` for any `k` and give no infinitude: Erdős 479
remains **OPEN**.

## Why this file exists

Phase 172 assembled the split in one direction only.  Recording the
converse makes the equivalence explicit (so neither half can be silently
dropped), and recording the `4^a` refutation marks a family of `k` at
which the whole `KMNCharRemainder169` hypothesis is unusable.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. The converse split -/

/-- **Converse split (Phase 303):** `KMNCharRemainder169 k` implies both
`APDeviationHyp172 k` and `KummerCharRemainder172 k`.  Since the summand
is the sum of the two nonnegative parts (`kmnSummand172_eq`,
`apDev172_nonneg220`, `kummerDev172_nonneg220`), each part's level sum is
bounded by the total.  Together with
`KMNCharRemainder169_of_APDev_Kummer172` this is an equivalence. -/
theorem kmnCharRemainder169_implies_apDev_kummer172 {k : ℤ}
    (h : KMNCharRemainder169 k) :
    APDeviationHyp172 k ∧ KummerCharRemainder172 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  have hAP : APDeviationHyp172 k := by
    refine ⟨C, hC, X₀, fun X hX => ?_⟩
    refine le_trans ?_ (hb X hX)
    apply Finset.sum_le_sum
    intro ℓ _
    rw [kmnSummand172_eq X ℓ k]
    exact le_add_of_nonneg_right (kummerDev172_nonneg220 X ℓ k)
  have hKum : KummerCharRemainder172 k := by
    refine ⟨C, hC, X₀, fun X hX => ?_⟩
    refine le_trans ?_ (hb X hX)
    apply Finset.sum_le_sum
    intro ℓ _
    rw [kmnSummand172_eq X ℓ k]
    exact le_add_of_nonneg_left (apDev172_nonneg220 X ℓ k)
  exact ⟨hAP, hKum⟩

/-! ## 2. Refutation at `k = 4^a` -/

/-- **`KMNCharRemainder169 (4^a)` is false for every `a ≥ 1`:** it implies
`KummerSignedRemainder220SM (4^a)` (Phase 220), which is equivalent to
`KummerSignedRemainder220 (4^a)` for `4^a ≠ 0` (Phase 231 chain), which
`not_kummerSignedRemainder220_four_pow237` refutes. -/
theorem not_KMNCharRemainder169_four_pow (a : ℕ) (ha : 1 ≤ a) :
    ¬ KMNCharRemainder169 ((4 : ℤ) ^ a) := by
  intro h
  have hk : ((4 : ℤ) ^ a) ≠ 0 := pow_ne_zero a (by norm_num)
  have hSM : KummerSignedRemainder220SM ((4 : ℤ) ^ a) :=
    KummerSignedRemainder220_of_KMNCharRemainder169 h
  have hC : KummerSignedRemainderC231 ((4 : ℤ) ^ a) :=
    (KummerSignedRemainderC231_iff_220SM hk).mpr hSM
  have h220 : KummerSignedRemainder220 ((4 : ℤ) ^ a) :=
    (KummerSignedRemainderC231_iff_220 hk).mp hC
  exact not_kummerSignedRemainder220_four_pow237 a ha h220

end ProofGen.Erdos479
