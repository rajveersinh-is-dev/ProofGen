module

public import ProofGen.Erdos479.Phase95SubfieldBridge
public import ProofGen.Erdos479.Phase97ExplicitConductor
public import ProofGen.Erdos479.Phase172RemainderSplit
public import ProofGen.Erdos479.Phase220Canonical
public import ProofGen.Erdos479.Phase220SmallL

/-!
# Erdős Problem 479: Phase 291 — the exception conjuncts of the per-level Kummer deviation

## What is proved

The named hypothesis `PerLevelKummerDevFour k`
(`Phase281UniformSplitBridge.lean:60`) is a bound on a sum of **six**
nonnegative terms:

1. the `M4` AP-count deviation,
2. the signed Kummer remainder for `E4'`,
3. the exceptional split count `#(split(M4 ℓ k) ∩ E4' ℓ k)`,
4. the `Mk` AP-count deviation,
5. the signed Kummer remainder for `Ek'`,
6. the exceptional split count `#(split(Mk ℓ k) ∩ Ek' ℓ k)`.

This phase proves the **two exception conjuncts** (terms 3 and 6):

- `card_splitPrimesLe_inter_E4'_le`:
  `#(split(M4 ℓ k) ∩ E4' ℓ k) ≤ (4 + ω(k)) · X / (ℓ² log X)`;
- `card_splitPrimesLe_inter_Ek'_le`:
  `#(split(Mk ℓ k) ∩ Ek' ℓ k) ≤ (4 + ω(k)) · X / (ℓ² log X)`,

for `k ≠ 0`, `X ≥ 3`, `ℓ` prime with `3 ≤ ℓ ≤ levelCut172 X`, where
`ω(k) = k.natAbs.primeFactors.card`.  Both follow from the unconditional
exception-set cardinal bound `card_E4'_add_card_Ek'_le`
(`Phase97ExplicitConductor.lean:939`) together with the elementary scale
fact `1 ≤ X / (ℓ² log X)` on the BV range (`one_le_scale291`): since
`ℓ ≤ levelCut172 X = ⌊√X/(log X)³⌋₊`, squaring gives
`ℓ² (log X)⁶ ≤ X`, hence `ℓ² log X ≤ X` as `log X ≥ 1` for `X ≥ 3`.

It also proves the **bounded-range signed Kummer lemma**
`perLevelKummer_half_bounded` (term 2 + term 5, restricted to
`ℓ ≤ L`): from `kummerSignedDev220_le_kummerDev172`
(`Phase220Canonical.lean:692`) and the unconditional per-level bound
`kummerDev172 ≤ 4X/log X` (`kummerDev172_eventually_le220`,
`Phase220SmallL.lean:396`), with constant `4·(max L 3)²`.

## What remains open

The **AP conjuncts** (terms 1 and 4) are not proved here: they are the
small-range hypothesis `APDevSmallHyp172 k`
(`Phase172RemainderSplit.lean:185`), which per Phase 283 is only
conditional on `APSecMomentHyp`.  The signed Kummer conjuncts in the
*unbounded* range are the named `KummerSignedRemainder220 k`
(`Phase220Canonical.lean:682`), also open.  Erdős 479 remains **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-! ## The elementary scale factor on the BV range -/

/-- **Scale factor on the BV range (Phase 291).**  For `X ≥ 3` and a prime
`3 ≤ ℓ ≤ levelCut172 X`, the per-level scale `X / (ℓ² log X)` is at least
`1`.

Indeed `levelCut172 X = ⌊√X/(log X)³⌋₊ ≤ √X/(log X)³`, so
`ℓ (log X)³ ≤ √X`; squaring, `ℓ² (log X)⁶ ≤ X`.  Since `log X ≥ 1`,
`log X ≤ (log X)⁶`, hence `ℓ² log X ≤ X`, and the quotient is `≥ 1`. -/
theorem one_le_scale291 {X ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) (hX : 3 ≤ X)
    (hℓX : ℓ ≤ levelCut172 X) :
    (1 : ℝ) ≤ (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) := by
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_three_le hX
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ.pos
  -- `ℓ ≤ levelCut172 X ≤ √X/(log X)³`.
  have hcut : ((levelCut172 X : ℕ) : ℝ) ≤
      Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3 := by
    rw [levelCut172]
    exact Nat.floor_le
      (div_nonneg (Real.sqrt_nonneg _) (pow_nonneg (by linarith) 3))
  have hℓ_le : (ℓ : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3 :=
    le_trans (by exact_mod_cast hℓX) hcut
  -- Clear the denominator.
  have hlog3pos : (0 : ℝ) < (Real.log (X : ℝ)) ^ 3 := by positivity
  have hmul : (ℓ : ℝ) * (Real.log (X : ℝ)) ^ 3 ≤ Real.sqrt (X : ℝ) :=
    (le_div_iff₀ hlog3pos).mp hℓ_le
  -- Square: `ℓ² (log X)⁶ ≤ X`.
  have hsq : ((ℓ : ℝ) * (Real.log (X : ℝ)) ^ 3) ^ 2 ≤ (X : ℝ) := by
    calc ((ℓ : ℝ) * (Real.log (X : ℝ)) ^ 3) ^ 2
        ≤ (Real.sqrt (X : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hmul 2
      _ = (X : ℝ) := Real.sq_sqrt hXpos.le
  have hsq' : (ℓ : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 6 ≤ (X : ℝ) := by
    calc (ℓ : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 6
        = ((ℓ : ℝ) * (Real.log (X : ℝ)) ^ 3) ^ 2 := by ring
      _ ≤ (X : ℝ) := hsq
  -- `log X ≤ (log X)⁶` as `log X ≥ 1`.
  have hlogpow : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 6 := by
    have h5 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 5 := by
      simpa using pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hlog1 5
    calc Real.log (X : ℝ) = Real.log (X : ℝ) * 1 := by ring
      _ ≤ Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ 5 :=
          mul_le_mul_of_nonneg_left h5 hlogpos.le
      _ = (Real.log (X : ℝ)) ^ 6 := by ring
  have hℓ2log : (ℓ : ℝ) ^ 2 * Real.log (X : ℝ) ≤ (X : ℝ) := by
    calc (ℓ : ℝ) ^ 2 * Real.log (X : ℝ)
        ≤ (ℓ : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 6 :=
          mul_le_mul_of_nonneg_left hlogpow (by positivity)
      _ ≤ (X : ℝ) := hsq'
  have hden : (0 : ℝ) < (ℓ : ℝ) ^ 2 * Real.log (X : ℝ) := by positivity
  exact (le_div_iff₀ hden).mpr (by simpa using hℓ2log)

/-! ## The two exception conjuncts -/

/-- **Exception conjunct for `M4` (Phase 291).**  The `M4` exceptional split
count is at most `(4 + ω(k)) · X / (ℓ² log X)` on the BV range, because it is
at most the cardinality of the exception set `E4'` (at most `4 + ω(k)` by
`card_E4'_add_card_Ek'_le`) and the scale factor is `≥ 1`
(`one_le_scale291`). -/
theorem card_splitPrimesLe_inter_E4'_le {X ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) (hX : 3 ≤ X) (hℓX : ℓ ≤ levelCut172 X) :
    ((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ) ≤
      ((4 + k.natAbs.primeFactors.card : ℕ) : ℝ) * (X : ℝ) /
        ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) := by
  have hscale := one_le_scale291 hℓ h3 hX hℓX
  have hcard_nat : (splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card ≤
      4 + k.natAbs.primeFactors.card := by
    have hle := Finset.card_le_card (Finset.inter_subset_right :
      splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k ⊆ E4' ℓ k)
    have htot := card_E4'_add_card_Ek'_le hℓ hk
    omega
  have hcard : ((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ) ≤
      ((4 + k.natAbs.primeFactors.card : ℕ) : ℝ) := by exact_mod_cast hcard_nat
  have hC : (0 : ℝ) ≤ ((4 + k.natAbs.primeFactors.card : ℕ) : ℝ) := by positivity
  calc ((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ)
      ≤ ((4 + k.natAbs.primeFactors.card : ℕ) : ℝ) := hcard
    _ = ((4 + k.natAbs.primeFactors.card : ℕ) : ℝ) * 1 := by ring
    _ ≤ ((4 + k.natAbs.primeFactors.card : ℕ) : ℝ) *
          ((X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))) :=
        mul_le_mul_of_nonneg_left hscale hC
    _ = ((4 + k.natAbs.primeFactors.card : ℕ) : ℝ) * (X : ℝ) /
          ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) := by ring

/-- **Exception conjunct for `Mk` (Phase 291).**  The `Mk` exceptional split
count is at most `(4 + ω(k)) · X / (ℓ² log X)` on the BV range, by the same
argument as `card_splitPrimesLe_inter_E4'_le`. -/
theorem card_splitPrimesLe_inter_Ek'_le {X ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) (hX : 3 ≤ X) (hℓX : ℓ ≤ levelCut172 X) :
    ((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ) ≤
      ((4 + k.natAbs.primeFactors.card : ℕ) : ℝ) * (X : ℝ) /
        ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) := by
  have hscale := one_le_scale291 hℓ h3 hX hℓX
  have hcard_nat : (splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card ≤
      4 + k.natAbs.primeFactors.card := by
    have hle := Finset.card_le_card (Finset.inter_subset_right :
      splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k ⊆ Ek' ℓ k)
    have htot := card_E4'_add_card_Ek'_le hℓ hk
    omega
  have hcard : ((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ) ≤
      ((4 + k.natAbs.primeFactors.card : ℕ) : ℝ) := by exact_mod_cast hcard_nat
  have hC : (0 : ℝ) ≤ ((4 + k.natAbs.primeFactors.card : ℕ) : ℝ) := by positivity
  calc ((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ)
      ≤ ((4 + k.natAbs.primeFactors.card : ℕ) : ℝ) := hcard
    _ = ((4 + k.natAbs.primeFactors.card : ℕ) : ℝ) * 1 := by ring
    _ ≤ ((4 + k.natAbs.primeFactors.card : ℕ) : ℝ) *
          ((X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))) :=
        mul_le_mul_of_nonneg_left hscale hC
    _ = ((4 + k.natAbs.primeFactors.card : ℕ) : ℝ) * (X : ℝ) /
          ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) := by ring

/-! ## Bounded-range signed Kummer lemma -/

/-- **Bounded-range signed Kummer bound (Phase 291).**  For fixed `k ≠ 0` and
any level bound `L`, the canonical signed Kummer deviation is
`O(X / (ℓ² log X))` uniformly for prime levels `3 ≤ ℓ ≤ L`, with constant
`4·(max L 3)²`.

Proof: `kummerSignedDev220 ≤ kummerDev172`
(`kummerSignedDev220_le_kummerDev172`) and `kummerDev172 ≤ 4X/log X`
eventually (`kummerDev172_eventually_le220`); for `ℓ ≤ L ≤ max L 3`,
`X/log X ≤ (max L 3)² · X/(ℓ² log X)`. -/
theorem perLevelKummer_half_bounded {k : ℤ} (hk : k ≠ 0) (L : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ → ℓ ≤ L →
      kummerSignedDev220 X ℓ k ≤
        C * (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) := by
  obtain ⟨Xπ, hπ⟩ := kummerDev172_eventually_le220 hk
  refine ⟨4 * (((max L 3 : ℕ) : ℝ)) ^ 2, by positivity, max Xπ 3, ?_⟩
  intro X hX ℓ hℓ h3 hℓL
  have hXπ : Xπ ≤ X := le_trans (le_max_left _ _) hX
  have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_three_le hX3
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ.pos
  -- Step 1: signed deviation ≤ norm deviation.
  have hstep1 : kummerSignedDev220 X ℓ k ≤ kummerDev172 X ℓ k :=
    kummerSignedDev220_le_kummerDev172 hℓ h3 hk
  -- Step 2: norm deviation ≤ 4X/log X.
  have hstep2 : kummerDev172 X ℓ k ≤ 4 * (X : ℝ) / Real.log (X : ℝ) :=
    hπ X hXπ ℓ hℓ h3
  -- `ℓ ≤ max L 3`, hence `ℓ² ≤ (max L 3)²`.
  have hM3 : (3 : ℝ) ≤ ((max L 3 : ℕ) : ℝ) := by
    exact_mod_cast (le_max_right L 3)
  have hMpos : (0 : ℝ) < ((max L 3 : ℕ) : ℝ) := by linarith
  have hℓM : (ℓ : ℝ) ≤ ((max L 3 : ℕ) : ℝ) := by
    exact_mod_cast (le_trans hℓL (le_max_left L 3))
  have hsq : (ℓ : ℝ) ^ 2 ≤ (((max L 3 : ℕ) : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hℓM 2
  have hratio : (1 : ℝ) ≤ (((max L 3 : ℕ) : ℝ)) ^ 2 / (ℓ : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    simpa using hsq
  -- `X/log X ≤ (max L 3)² · X/(ℓ² log X)`.
  have hkey : (X : ℝ) / Real.log (X : ℝ) ≤
      (((max L 3 : ℕ) : ℝ)) ^ 2 *
        ((X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))) := by
    calc (X : ℝ) / Real.log (X : ℝ)
        = 1 * ((X : ℝ) / Real.log (X : ℝ)) := (one_mul _).symm
      _ ≤ ((((max L 3 : ℕ) : ℝ)) ^ 2 / (ℓ : ℝ) ^ 2) *
            ((X : ℝ) / Real.log (X : ℝ)) :=
          mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = (((max L 3 : ℕ) : ℝ)) ^ 2 *
            ((X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))) := by
          field_simp
  calc kummerSignedDev220 X ℓ k
      ≤ kummerDev172 X ℓ k := hstep1
    _ ≤ 4 * (X : ℝ) / Real.log (X : ℝ) := hstep2
    _ = 4 * ((X : ℝ) / Real.log (X : ℝ)) := by ring
    _ ≤ 4 * ((((max L 3 : ℕ) : ℝ)) ^ 2 *
          ((X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)))) :=
        mul_le_mul_of_nonneg_left hkey (by norm_num)
    _ = (4 * (((max L 3 : ℕ) : ℝ)) ^ 2) * (X : ℝ) /
          ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) := by ring

end ProofGen.Erdos479
