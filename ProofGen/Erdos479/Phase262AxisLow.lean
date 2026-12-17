module

public import ProofGen.Erdos479.Phase255FullKummerTwo
public import ProofGen.Erdos479.Phase258Base2FirstMoment
public import ProofGen.Erdos479.Phase261OrbitTwoWeighted
public import ProofGen.Erdos479.Phase237SignedOrbitDev
public import ProofGen.Erdos479.Phase259AnovaTwoWay

/-!
# Erdős Problem 479: Phase 262 — the low-orbit axis interface

Implementation of `research/wave18/RES_AXIS.md` Move 1 (the low-orbit axis
interface) and the AP-mean half of Move 2.

## What this file does

* `AxisLowOrbitLogFive` (target 1): the named input of the memo §3.1 — the
  `d ∈ {1,2}` orbit squares at the `(log X)^5` scale, without any `ℓ`-weight.
* `sq_sub_mean_le_orbitWeighted237_two262`: the `d = 2` summand of the
  `a = k` orbit aggregate is `(O₂ − N/(2ℓ))² ≤ orbitWeighted237` (`φ(2) = 1`).
* `axisLowOrbitLogFive_of_orbitPair262` (target 3): the in-tree orbit pair
  `OrbitOnePairLogFive237 ∧ OrbitKLogFive237` implies `AxisLowOrbitLogFive`.
* `AxisAroundAPMean` (memo §4.1): the unweighted axis deviations around the
  AP mean.
* `axisRemainderTwo_of_axisAroundAPMean262`: `HrAll k` + `AxisAroundAPMean k`
  + `APLevelDevTwo k` imply `AxisRemainderTwo k` (the AP-centre conversion;
  memo §2.3 / §4.2).

## What is NOT reached here

The second half of memo Move 1 (`AxisLowOrbitLogFive k → AxisAroundAPMean k`)
is **not** proved.  It needs the per-level class identities of memo §2.1
relating the axis level counts to the Phase 237 orbit counts.  See the
"Documentation of the unreached step" section at the end of this file.

Erdős 479 remains **OPEN**: all inputs named here are open hypotheses.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. The named input (memo §3.1) -/

/-- **Low-order orbit pair at the `(log X)^5` scale** (memo §3.1; open, named):
the `d ∈ {1,2}` squares of the `a = 4` and `a = k` orbit aggregates, summed
over the level range without any `ℓ`-weight.  The first two squares are the
`d = 1` pair `orbitOnePair237`; the third is the `d = 2` orbit of the `a = k`
family over `μ_{2ℓ}`. -/
def AxisLowOrbitLogFive (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRangeTwo X,
      (orbitOnePair237 X ℓ k +
        (orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 2 -
          ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2)) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5

/-! ## 2. The `d = 2` summand of the `a = k` orbit aggregate -/

/-- **The `d = 2` summand is at most the orbit aggregate** (`φ(2) = 1`):
`(O₂ − N/(2ℓ))² ≤ orbitWeighted237` by `Finset.single_le_sum` at `d = 2`
(`2 ∈ (2ℓ).divisors` for `ℓ ≥ 1`). -/
theorem sq_sub_mean_le_orbitWeighted237_two262 {X ℓ : ℕ} (hℓp : ℓ.Prime) {k : ℤ} :
    (orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 2 -
        ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2 ≤
      orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k) := by
  have hm : 2 * ℓ ≠ 0 := Nat.mul_ne_zero (by norm_num) hℓp.pos.ne'
  have hmem : 2 ∈ (2 * ℓ).divisors := Nat.mem_divisors.mpr ⟨dvd_mul_right 2 ℓ, hm⟩
  have hsingle := Finset.single_le_sum
    (f := fun d => (1 / (Nat.totient d : ℝ)) *
      (orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) d -
        (Nat.totient d : ℝ) * ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) /
          (2 * (ℓ : ℝ))) ^ 2)
    (fun d _ => mul_nonneg (by positivity) (sq_nonneg _)) hmem
  rw [Nat.totient_two] at hsingle
  simpa only [orbitWeighted237, Nat.cast_one, one_div, inv_one, one_mul] using hsingle

/-! ## 3. The in-tree orbit pair implies the low-orbit interface -/

/-- **Target 3** (memo §3.2): `OrbitOnePairLogFive237 k` (the two `d = 1`
squares) together with `OrbitKLogFive237 k` (the full `a = k` aggregate)
implies `AxisLowOrbitLogFive k`, since the `d = 2` square is a summand of the
aggregate. -/
theorem axisLowOrbitLogFive_of_orbitPair262 {k : ℤ}
    (h1 : OrbitOnePairLogFive237 k) (h2 : OrbitKLogFive237 k) :
    AxisLowOrbitLogFive k := by
  obtain ⟨C1, hC1, X1, hb1⟩ := h1
  obtain ⟨C2, hC2, X2, hb2⟩ := h2
  refine ⟨C1 + C2, by linarith, max X1 X2, fun X hX => ?_⟩
  have hX1 : X1 ≤ X := le_trans (le_max_left _ _) hX
  have hX2 : X2 ≤ X := le_trans (le_max_right _ _) hX
  have hb1X := hb1 X hX1
  have hb2X := hb2 X hX2
  have hsum : (∑ ℓ ∈ levelRangeTwo X,
      (orbitOnePair237 X ℓ k +
        (orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 2 -
          ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2)) =
      (∑ ℓ ∈ levelRange169 X, orbitOnePair237 X ℓ k) +
      ∑ ℓ ∈ levelRange169 X,
        (orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 2 -
          ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2 := by
    rw [show levelRangeTwo X = levelRange169 X from rfl,
      ← Finset.sum_add_distrib]
  have hd2 : (∑ ℓ ∈ levelRange169 X,
        (orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 2 -
          ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2) ≤
      ∑ ℓ ∈ levelRange169 X, orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k) := by
    apply Finset.sum_le_sum
    intro ℓ hℓ
    exact sq_sub_mean_le_orbitWeighted237_two262 (mem_levelRange169.mp hℓ).2.2.1
  rw [hsum]
  calc (∑ ℓ ∈ levelRange169 X, orbitOnePair237 X ℓ k) +
        ∑ ℓ ∈ levelRange169 X,
          (orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 2 -
            ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2
      ≤ C1 * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 +
          C2 * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 :=
        add_le_add hb1X (le_trans hd2 hb2X)
    _ = (C1 + C2) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := by
        ring

/-! ## 4. The unweighted axis around the AP mean (memo §4.1) -/

/-- **Unweighted axis deviations around the AP mean** `N/ℓ` (memo §4.1; open,
named): `∑_ℓ (|u_ℓ| + |v_ℓ|) = O(X/log²X)`. -/
def AxisAroundAPMean (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRangeTwo X,
      (|axisDevTwoLeft k X ℓ| + |axisDevTwoRight k X ℓ|)) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- **The AP-mean axis plus the AP discrepancy imply the axis remainder**
(memo §2.3/§4.2, first direction): under `HrAll k` the two axis degrees are
`ℓ(ℓ−1)`, so per level
`|L − π/F| ≤ |L − N/ℓ| + |N/ℓ − π/F|`, and the second summand is the
axis centre gap controlled by `APCentreSum_of_APLevelDevTwo`. -/
theorem axisRemainderTwo_of_axisAroundAPMean262 {k : ℤ} (hHr : HrAll k)
    (hAx : AxisAroundAPMean k) (hAP : APLevelDevTwo k) : AxisRemainderTwo k := by
  obtain ⟨CAx, hCAx, XAx, hAxb⟩ := hAx
  obtain ⟨Cap, hCap, Xap, hGapb⟩ := APCentreSum_of_APLevelDevTwo hHr hAP
  refine ⟨CAx + Cap, by linarith, max XAx Xap, fun X hX => ?_⟩
  have hXAx : XAx ≤ X := le_trans (le_max_left _ _) hX
  have hXap : Xap ≤ X := le_trans (le_max_right _ _) hX
  have hAxX := hAxb X hXAx
  have hGX := hGapb X hXap
  -- Per level: triangle inequality around the AP mean.
  have hterm : ∀ ℓ ∈ levelRangeTwo X,
      (|(levelCountTwo k X ℓ 1 : ℝ) -
          (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
       |(levelCountTwo k X 1 ℓ : ℝ) -
          (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|) ≤
      (|axisDevTwoLeft k X ℓ| + |axisDevTwoRight k X ℓ|) +
      (|((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2 -
            (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)| +
         |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
            (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
         |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
            (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|) := by
    intro ℓ _
    have hu : |(levelCountTwo k X ℓ 1 : ℝ) -
          (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| ≤
        |axisDevTwoLeft k X ℓ| +
        |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
          (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| :=
      abs_sub_le _ _ _
    have hv : |(levelCountTwo k X 1 ℓ : ℝ) -
          (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)| ≤
        |axisDevTwoRight k X ℓ| +
        |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
          (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)| :=
      abs_sub_le _ _ _
    have hdiag : 0 ≤ |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2 -
        (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)| :=
      abs_nonneg _
    linarith
  have hsplit : (∑ ℓ ∈ levelRangeTwo X,
      (|(levelCountTwo k X ℓ 1 : ℝ) -
          (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
       |(levelCountTwo k X 1 ℓ : ℝ) -
          (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|)) ≤
      (∑ ℓ ∈ levelRangeTwo X,
        (|axisDevTwoLeft k X ℓ| + |axisDevTwoRight k X ℓ|)) +
      (∑ ℓ ∈ levelRangeTwo X,
        (|((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2 -
              (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)| +
           |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
              (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
           |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
              (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hterm
  calc (∑ ℓ ∈ levelRangeTwo X,
        (|(levelCountTwo k X ℓ 1 : ℝ) -
            (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
         |(levelCountTwo k X 1 ℓ : ℝ) -
            (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|))
      ≤ (∑ ℓ ∈ levelRangeTwo X,
          (|axisDevTwoLeft k X ℓ| + |axisDevTwoRight k X ℓ|)) +
        (∑ ℓ ∈ levelRangeTwo X,
          (|((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2 -
                (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)| +
             |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
                (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
             |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
                (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|)) :=
        hsplit
    _ ≤ CAx * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
          Cap * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
        add_le_add hAxX hGX
    _ = (CAx + Cap) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring

/-- **The equivalence modulo the AP input** (memo §4.2, both directions):
under `HrAll k` and `APLevelDevTwo k`, the axis remainder around the
Chebotarev mean is equivalent to the unweighted axis-around-AP-mean sum. -/
theorem axisRemainderTwo_iff_axisAroundAPMean262 {k : ℤ} (hHr : HrAll k)
    (hAP : APLevelDevTwo k) : AxisRemainderTwo k ↔ AxisAroundAPMean k := by
  constructor
  · intro hAx
    obtain ⟨CAx, hCAx, XAx, hAxb⟩ := hAx
    obtain ⟨Cap, hCap, Xap, hGapb⟩ := APCentreSum_of_APLevelDevTwo hHr hAP
    refine ⟨CAx + Cap, by linarith, max XAx Xap, fun X hX => ?_⟩
    have hXAx : XAx ≤ X := le_trans (le_max_left _ _) hX
    have hXap : Xap ≤ X := le_trans (le_max_right _ _) hX
    have hAxX := hAxb X hXAx
    have hGX := hGapb X hXap
    -- Per level: triangle inequality around the Chebotarev centre.
    have hterm : ∀ ℓ ∈ levelRangeTwo X,
        (|axisDevTwoLeft k X ℓ| + |axisDevTwoRight k X ℓ|) ≤
        (|(levelCountTwo k X ℓ 1 : ℝ) -
            (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
         |(levelCountTwo k X 1 ℓ : ℝ) -
            (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|) +
        (|((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2 -
              (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)| +
           |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
              (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
           |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
              (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|) := by
      intro ℓ _
      have hu := abs_sub_le (levelCountTwo k X ℓ 1 : ℝ)
        ((Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ))
        (((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ))
      rw [abs_sub_comm ((Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ))
        (((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ))] at hu
      have hv := abs_sub_le (levelCountTwo k X 1 ℓ : ℝ)
        ((Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ))
        (((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ))
      rw [abs_sub_comm ((Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ))
        (((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ))] at hv
      have hdiag : 0 ≤ |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2 -
          (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)| :=
        abs_nonneg _
      unfold axisDevTwoLeft axisDevTwoRight
      linarith
    have hsplit : (∑ ℓ ∈ levelRangeTwo X,
        (|axisDevTwoLeft k X ℓ| + |axisDevTwoRight k X ℓ|)) ≤
        (∑ ℓ ∈ levelRangeTwo X,
          (|(levelCountTwo k X ℓ 1 : ℝ) -
              (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
           |(levelCountTwo k X 1 ℓ : ℝ) -
              (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|)) +
        (∑ ℓ ∈ levelRangeTwo X,
          (|((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2 -
                (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)| +
             |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
                (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
             |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
                (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hterm
    calc (∑ ℓ ∈ levelRangeTwo X,
          (|axisDevTwoLeft k X ℓ| + |axisDevTwoRight k X ℓ|))
        ≤ _ := hsplit
      _ ≤ CAx * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
            Cap * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := add_le_add hAxX hGX
      _ = (CAx + Cap) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring
  · intro hAx
    exact axisRemainderTwo_of_axisAroundAPMean262 hHr hAx hAP

/-- **The unweighted-around-AP axis implies the `1/ℓ`-weighted axis**
(memo §4.2): on the level range `1/ℓ ≤ 1`. -/
theorem axisRemainderTwoWeighted_of_axisAroundAPMean262 {k : ℤ}
    (h : AxisAroundAPMean k) : AxisRemainderTwoWeighted k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨C, hC, X₀, fun X hX => ?_⟩
  have hbX := hb X hX
  calc (∑ ℓ ∈ levelRangeTwo X,
        (1 / (ℓ : ℝ)) *
          (|axisDevTwoLeft k X ℓ| + |axisDevTwoRight k X ℓ|))
      ≤ ∑ ℓ ∈ levelRangeTwo X,
          (|axisDevTwoLeft k X ℓ| + |axisDevTwoRight k X ℓ|) := by
        apply Finset.sum_le_sum
        intro ℓ hℓ
        have hℓ3 : 3 ≤ ℓ := (mem_levelRangeTwo.mp hℓ).1
        have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
        have hinv : (1 / (ℓ : ℝ)) ≤ 1 := by
          rw [div_le_one hℓ0]
          exact_mod_cast (by omega : (1 : ℕ) ≤ ℓ)
        have hnn : (0 : ℝ) ≤
            |axisDevTwoLeft k X ℓ| + |axisDevTwoRight k X ℓ| := by positivity
        calc (1 / (ℓ : ℝ)) *
              (|axisDevTwoLeft k X ℓ| + |axisDevTwoRight k X ℓ|)
            ≤ 1 * (|axisDevTwoLeft k X ℓ| + |axisDevTwoRight k X ℓ|) :=
              mul_le_mul_of_nonneg_right hinv hnn
          _ = _ := one_mul _
    _ ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := hbX

/-! ## 5. The one remaining step of Move 1, named -/

/-- **The remaining step** of memo Move 1, named as an open input: the
low-orbit squares control the unweighted axis-around-AP-mean sum.  This is
exactly the gap documented in section 6; it is not proved here. -/
def AxisLowOrbitToAPMean (k : ℤ) : Prop :=
  AxisLowOrbitLogFive k → AxisAroundAPMean k

/-- **Conditional form of target 2:** every ingredient except the named step
`AxisLowOrbitToAPMean` is proved in this file. -/
theorem axisRemainderTwo_of_axisLowOrbit_cond262 {k : ℤ} (hHr : HrAll k)
    (hStep : AxisLowOrbitToAPMean k) (h : AxisLowOrbitLogFive k)
    (hAP : APLevelDevTwo k) : AxisRemainderTwo k :=
  axisRemainderTwo_of_axisAroundAPMean262 hHr (hStep h) hAP

/-! ## 5b. Repair of the left class identity (the `Ek'` correction) -/
/-- The per-level `Ek'` correction `δ_ℓ = #(apFinset169 X ℓ ∅) − #(apFinset169 X ℓ (Ek' ℓ k))`
(the summand of `sum_card_apFinset169_diff_le169`). -/
noncomputable def deltaEk263 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  ((apFinset169 X ℓ ∅).card : ℝ) - ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ)

/-- `apFinset169` is antitone in the exception set. -/
theorem apFinset169_anti263 {X ℓ : ℕ} {E₁ E₂ : Finset ℕ} (h : E₁ ⊆ E₂) :
    apFinset169 X ℓ E₂ ⊆ apFinset169 X ℓ E₁ := by
  intro p hp
  obtain ⟨h2, hX, hpp, hpE, hdvd⟩ := mem_apFinset169.mp hp
  exact mem_apFinset169.mpr ⟨h2, hX, hpp, fun h1 => hpE (h h1), hdvd⟩

/-- The `Ek'` correction is nonnegative. -/
theorem deltaEk263_nonneg (X ℓ : ℕ) (k : ℤ) : 0 ≤ deltaEk263 X ℓ k := by
  unfold deltaEk263
  apply sub_nonneg.mpr
  exact_mod_cast Finset.card_le_card (apFinset169_anti263 (Finset.empty_subset _))

/-- On the base-2 AP (`3 ≤ ℓ`), a member is an odd prime, so `2ℓ ∣ p − 1`. -/
theorem two_mul_dvd_sub_one_of_mem_apFinsetTwo263 {X ℓ p : ℕ} (hℓp : ℓ.Prime)
    (h3 : 3 ≤ ℓ) {k : ℤ} (hp : p ∈ apFinsetTwo X ℓ k) : 2 * ℓ ∣ p - 1 := by
  obtain ⟨hp3, -, hpp, -, hdvd⟩ := mem_apFinsetTwo.mp hp
  have hpodd : Odd p := hpp.odd_of_ne_two (by omega)
  have hℓodd : Odd ℓ := hℓp.odd_of_ne_two (by omega)
  have h2 : 2 ∣ p - 1 := even_iff_two_dvd.mp (hpp.even_sub_one (by omega))
  exact (Nat.coprime_two_left.mpr hℓodd).mul_dvd_of_dvd_of_dvd h2 hdvd

/-- **The base-2 AP is contained in the `a = 4` AP** (on the level range `3 ≤ ℓ`). -/
theorem apFinsetTwo_subset_apFinset169_empty263 {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} : apFinsetTwo X ℓ k ⊆ apFinset169 X ℓ ∅ := by
  intro p hp
  obtain ⟨hp3, hpX, hpp, -, hdvd⟩ := mem_apFinsetTwo.mp hp
  exact mem_apFinset169.mpr
    ⟨by omega, hpX, hpp, by simp, two_mul_dvd_sub_one_of_mem_apFinsetTwo263 hℓp h3 hp⟩

/-- **The base-2 AP is the `Ek'` AP** (memo §2.1, identity (a)): for `3 ≤ ℓ`,
`apFinsetTwo X ℓ k = apFinset169 X ℓ (Ek' ℓ k)`.  Both are
`{p ∈ apFinset169 X ℓ ∅ : p ∤ k}` (`mem_Ek'_iff_of_mem_apFinset169_empty`). -/
theorem apFinsetTwo_eq_apFinset169_Ek'263 {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) : apFinsetTwo X ℓ k = apFinset169 X ℓ (Ek' ℓ k) := by
  have hkabs : k.natAbs ≠ 0 := fun h => hk (Int.natAbs_eq_zero.mp h)
  rw [apFinset169_Ek'_eq_filter169 hℓp hk]
  refine Finset.Subset.antisymm ?_ ?_
  · intro p hp
    refine Finset.mem_filter.mpr ⟨apFinsetTwo_subset_apFinset169_empty263 hℓp h3 hp, fun hpf => ?_⟩
    obtain ⟨-, -, hpp, hpk, -⟩ := mem_apFinsetTwo.mp hp
    refine hpk ?_
    rw [Int.natCast_dvd]
    have h2k : (2 * k).natAbs = 2 * k.natAbs := by
      rw [Int.natAbs_mul]; norm_num
    rw [h2k]
    exact dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp hpf).2.1 2
  · intro p hp
    obtain ⟨hp0, hpf⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp2, hpX, hpp, -, hdvd⟩ := mem_apFinset169.mp hp0
    have hpne2 : p ≠ 2 := by
      intro h2
      subst h2
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      have := hℓp.two_le
      omega
    have hp3 : 3 ≤ p := by have := hpp.two_le; omega
    refine mem_apFinsetTwo.mpr ⟨hp3, hpX, hpp, fun hd => ?_,
      dvd_trans ⟨2, by ring⟩ hdvd⟩
    rw [Int.natCast_dvd, show (2 * k).natAbs = 2 * k.natAbs from by rw [Int.natAbs_mul]; norm_num] at hd
    rcases hpp.dvd_mul.mp hd with h | h
    · have hle := Nat.le_of_dvd (by norm_num) h
      omega
    · exact hpf (Nat.mem_primeFactors.mpr ⟨hpp, h, hkabs⟩)

/-- **Base-2 and `a = 4` Kummer values have the same `1`-fibre on the base-2 AP**:
both are `2^{(p−1)/ℓ} = 4^{(p−1)/(2ℓ)} = 1`. -/
theorem powResidueValTwo_two_eq_one_iff_powResidueVal169_four263 {X ℓ p : ℕ}
    (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ} (hp : p ∈ apFinsetTwo X ℓ k) :
    powResidueValTwo p ℓ 2 = 1 ↔ powResidueVal169 p ℓ 4 = 1 := by
  obtain ⟨hp3, -, hpp, -, hdvd⟩ := mem_apFinsetTwo.mp hp
  have h2l : 2 * ℓ ∣ p - 1 := two_mul_dvd_sub_one_of_mem_apFinsetTwo263 hℓp h3 hp
  have hp2 : ((2 : ℤ) : ZMod p) ≠ 0 := by
    have h : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd2
      have := Nat.le_of_dvd (by norm_num) hd2
      omega
    simpa using h
  have hp4 : ((4 : ℤ) : ZMod p) ≠ 0 := by
    have h : ((4 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd4
      have hd2 : p ∣ 2 := hpp.dvd_of_dvd_pow (n := 2) (by simpa using hd4)
      have := Nat.le_of_dvd (by norm_num) hd2
      omega
    simpa using h
  have h2l' := h2l
  obtain ⟨m, hm⟩ := h2l'
  have hA : (p - 1) / ℓ = 2 * m := by
    rw [hm, show 2 * ℓ * m = ℓ * (2 * m) by ring]
    exact Nat.mul_div_cancel_left _ hℓp.pos
  have hB : (p - 1) / (2 * ℓ) = m := by
    rw [hm]
    exact Nat.mul_div_cancel_left m (by positivity)
  rw [(powResidueValTwo_spec p ℓ 2 hℓp.pos hpp hdvd hp2).2,
    (powResidueVal169_spec p ℓ 4 hℓp.pos hpp h2l hp4).2.1, hA, hB, pow_mul]
  norm_num

/-! ## 5c. The repaired left identity and the axis bound -/

/-- **Left class identity, repaired (base-169 form):** the left axis count is the
order-`1` class count of the `a = 4` family over the `Ek'` AP (same `1`-fibre). -/
theorem levelCountTwo_eq_filter_Ek'263 {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) :
    levelCountTwo k X ℓ 1 =
      ((apFinset169 X ℓ (Ek' ℓ k)).filter
        (fun p => powResidueVal169 p ℓ (4 : ℤ) = 1)).card := by
  have hAP := apFinsetTwo_eq_apFinset169_Ek'263 (X := X) (ℓ := ℓ) hℓp h3 hk
  rw [levelCountTwo_axis_left_eq_card_filter hℓp h3, hAP]
  congr 1
  apply Finset.filter_congr
  intro p hp
  rw [← hAP] at hp
  exact powResidueValTwo_two_eq_one_iff_powResidueVal169_four263 hℓp h3 hp

/-- **The `a = 4` order-`1` orbit count is the filtered count over the empty
exception set** (`apFinset169_E4'_eq_empty169`). -/
theorem orbitCountFour_one_eq_filter263 {X ℓ : ℕ} (hℓp : ℓ.Prime) {k : ℤ} (hk : k ≠ 0) :
    orbitCountFour237 X ℓ k 1 =
      ((apFinset169 X ℓ ∅).filter (fun p => powResidueVal169 p ℓ (4 : ℤ) = 1)).card := by
  rw [orbitCountFour_one237 hℓp.pos.ne' X k]
  unfold residueCount221
  rw [apFinset169_E4'_eq_empty169 hℓp hk]

/-- **Filtered card difference:** for `t ⊆ s`, the filters lose at most `#s − #t`. -/
theorem card_filter_sub_le_card_sdiff263 {s t : Finset ℕ} (h : t ⊆ s) (f : ℕ → Prop)
    [DecidablePred f] :
    (s.filter f).card - (t.filter f).card ≤ s.card - t.card := by
  have hsub : s.filter f ⊆ t.filter f ∪ (s \ t) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    by_cases hpt : p ∈ t
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpt, hp.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp.1, hpt⟩)
  have h1 : (s.filter f).card ≤ (t.filter f).card + (s \ t).card := by
    calc (s.filter f).card ≤ (t.filter f ∪ (s \ t)).card := Finset.card_le_card hsub
      _ ≤ (t.filter f).card + (s \ t).card := Finset.card_union_le _ _
  have h2 : (s \ t).card = s.card - t.card := Finset.card_sdiff_of_subset h
  omega

/-- **Left axis count is at most the `a = 4` order-`1` orbit count.** -/
theorem levelCountTwo_le_orbitFour_one263 {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) :
    (levelCountTwo k X ℓ 1 : ℝ) ≤ orbitCountFour237 X ℓ k 1 := by
  rw [levelCountTwo_eq_filter_Ek'263 hℓp h3 hk, orbitCountFour_one_eq_filter263 hℓp hk]
  exact_mod_cast Finset.card_le_card
    (Finset.filter_subset_filter (p := fun p => powResidueVal169 p ℓ (4 : ℤ) = 1)
      (apFinset169_anti263 (X := X) (ℓ := ℓ) (Finset.empty_subset (Ek' ℓ k))))

/-- **The left identity error is at most `δ_ℓ`:**
`O₁^{(4)} − L ≤ δ_ℓ`. -/
theorem orbitFour_one_sub_levelCountTwo_le263 {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) :
    orbitCountFour237 X ℓ k 1 - (levelCountTwo k X ℓ 1 : ℝ) ≤ deltaEk263 X ℓ k := by
  have hsub := apFinset169_anti263 (X := X) (ℓ := ℓ)
    (Finset.empty_subset (Ek' ℓ k) : (∅ : Finset ℕ) ⊆ Ek' ℓ k)
  rw [levelCountTwo_eq_filter_Ek'263 hℓp h3 hk, orbitCountFour_one_eq_filter263 hℓp hk]
  have h := card_filter_sub_le_card_sdiff263 (s := apFinset169 X ℓ ∅)
    (t := apFinset169 X ℓ (Ek' ℓ k)) hsub (fun p => powResidueVal169 p ℓ (4 : ℤ) = 1)
  unfold deltaEk263
  have hB : ((apFinset169 X ℓ (Ek' ℓ k)).filter
      (fun p => powResidueVal169 p ℓ (4 : ℤ) = 1)).card ≤
      ((apFinset169 X ℓ ∅).filter
        (fun p => powResidueVal169 p ℓ (4 : ℤ) = 1)).card :=
    Finset.card_le_card
      (Finset.filter_subset_filter (p := fun p => powResidueVal169 p ℓ (4 : ℤ) = 1) hsub)
  have hD : (apFinset169 X ℓ (Ek' ℓ k)).card ≤ (apFinset169 X ℓ ∅).card :=
    Finset.card_le_card hsub
  rw [← Nat.cast_sub hB, ← Nat.cast_sub hD]
  exact_mod_cast h

/-- **Target 1 (the repaired left identity):** the left axis deviation is bounded by the
`a = 4` order-`1` orbit deviation at the empty exception set, plus twice the `Ek'`
correction `δ_ℓ`. -/
theorem abs_axisDevTwoLeft_le_orbitFour_add_delta263 {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) :
    |axisDevTwoLeft k X ℓ| ≤
      |orbitCountFour237 X ℓ k 1 - ((apFinset169 X ℓ ∅).card : ℝ) / (ℓ : ℝ)| +
        2 * deltaEk263 X ℓ k := by
  have hLe := levelCountTwo_le_orbitFour_one263 (X := X) (ℓ := ℓ) hℓp h3 hk
  have hdiff := orbitFour_one_sub_levelCountTwo_le263 (X := X) (ℓ := ℓ) hℓp h3 hk
  have hδnn := deltaEk263_nonneg X ℓ k
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓp.pos
  have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓp.two_le
  set L : ℝ := (levelCountTwo k X ℓ 1 : ℝ)
  set O : ℝ := orbitCountFour237 X ℓ k 1
  set N : ℝ := ((apFinset169 X ℓ ∅).card : ℝ)
  set M : ℝ := ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ)
  have hδeq : deltaEk263 X ℓ k = N - M := rfl
  have hOsubL : O - L ≤ N - M := by rw [hδeq] at hdiff; exact hdiff
  have hMleN : M ≤ N := by linarith
  have hdev : axisDevTwoLeft k X ℓ = L - M / (ℓ : ℝ) := by
    unfold axisDevTwoLeft
    rw [apFinsetTwo_eq_apFinset169_Ek'263 hℓp h3 hk]
  rw [hdev, hδeq]
  have htri : |L - M / (ℓ : ℝ)| ≤
      |L - O| + |O - N / (ℓ : ℝ)| + |N / (ℓ : ℝ) - M / (ℓ : ℝ)| := by
    calc |L - M / (ℓ : ℝ)| = |(L - O) + (O - N / (ℓ : ℝ)) + (N / (ℓ : ℝ) - M / (ℓ : ℝ))| := by
          ring_nf
      _ ≤ |(L - O) + (O - N / (ℓ : ℝ))| + |N / (ℓ : ℝ) - M / (ℓ : ℝ)| := abs_add_le _ _
      _ ≤ (|L - O| + |O - N / (ℓ : ℝ)|) + |N / (ℓ : ℝ) - M / (ℓ : ℝ)| := by
          linarith [abs_add_le (L - O) (O - N / (ℓ : ℝ))]
  have h1 : |L - O| = O - L := by
    rw [abs_of_nonpos (sub_nonpos.mpr hLe), neg_sub]
  have h2 : |N / (ℓ : ℝ) - M / (ℓ : ℝ)| = (N - M) / (ℓ : ℝ) := by
    rw [← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hMleN) hℓ0.le)]
  have h3 : (N - M) / (ℓ : ℝ) ≤ N - M := by
    rw [div_le_iff₀ hℓ0]
    nlinarith [mul_le_mul_of_nonneg_left hℓ2 (sub_nonneg.mpr hMleN),
      sub_nonneg.mpr hMleN]
  rw [h1, h2] at htri
  linarith

/-! ## 5d. The summed left-axis bound -/

/-- **Summed left-axis bound:** summing the repaired left identity over the level
range and inserting the total removal cost `sum_card_apFinset169_diff_le169`
(`∑_ℓ δ_ℓ ≤ B` uniformly in `X`) bounds `∑_ℓ |u_ℓ|` by the unweighted
`a = 4` orbit deviations plus a constant. -/
theorem sum_abs_axisDevTwoLeft_le263 {k : ℤ} (hk : k ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X : ℕ,
      (∑ ℓ ∈ levelRangeTwo X, |axisDevTwoLeft k X ℓ|) ≤
        (∑ ℓ ∈ levelRangeTwo X,
          |orbitCountFour237 X ℓ k 1 -
            ((apFinset169 X ℓ ∅).card : ℝ) / (ℓ : ℝ)|) + B := by
  obtain ⟨B, hB0, hB⟩ := sum_card_apFinset169_diff_le169 (k := k) hk
  refine ⟨2 * B, by positivity, fun X => ?_⟩
  have hpt : ∀ ℓ ∈ levelRangeTwo X, |axisDevTwoLeft k X ℓ| ≤
      |orbitCountFour237 X ℓ k 1 -
        ((apFinset169 X ℓ ∅).card : ℝ) / (ℓ : ℝ)| + 2 * deltaEk263 X ℓ k := by
    intro ℓ hℓ
    obtain ⟨h3, -, hℓp, -⟩ := mem_levelRangeTwo.mp hℓ
    exact abs_axisDevTwoLeft_le_orbitFour_add_delta263 hℓp h3 hk
  calc (∑ ℓ ∈ levelRangeTwo X, |axisDevTwoLeft k X ℓ|)
      ≤ ∑ ℓ ∈ levelRangeTwo X,
          (|orbitCountFour237 X ℓ k 1 -
              ((apFinset169 X ℓ ∅).card : ℝ) / (ℓ : ℝ)| +
            2 * deltaEk263 X ℓ k) := Finset.sum_le_sum hpt
    _ = (∑ ℓ ∈ levelRangeTwo X,
            |orbitCountFour237 X ℓ k 1 -
              ((apFinset169 X ℓ ∅).card : ℝ) / (ℓ : ℝ)|) +
          2 * ∑ ℓ ∈ levelRangeTwo X, deltaEk263 X ℓ k := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (∑ ℓ ∈ levelRangeTwo X,
            |orbitCountFour237 X ℓ k 1 -
              ((apFinset169 X ℓ ∅).card : ℝ) / (ℓ : ℝ)|) + 2 * B := by
        have hδ : (∑ ℓ ∈ levelRangeTwo X, deltaEk263 X ℓ k) ≤ B := by
          have h := hB X
          rw [show levelRangeTwo X = levelRange169 X from rfl]
          simpa only [deltaEk263] using h
        linarith

/-! ## 6. Documentation of the unreached step

The remaining half of memo Move 1 is

`AxisLowOrbitLogFive k → AxisAroundAPMean k` (named `AxisLowOrbitToAPMean`).

The memo's proof plan (RES_AXIS §3.3) factors it through three per-level class
identities (RES_AXIS §2.1):

* `apFinsetTwo X ℓ k = apFinset169 X ℓ (Ek' ℓ k)`;
* `levelCountTwo k X ℓ 1 = orbitCountFour237 X ℓ k 1` (left axis);
* `levelCountTwo k X 1 ℓ = O₁^{(k)} + O₂^{(k)}` (right axis).

Both orbit identities are blocked by the opaque `Classical.choose` defining the
Kummer values:

1. **The left identity is false as an equality.**  `O₁^{(4)}` counts the
   primes of `apFinset169 X ℓ ∅` with `4^{(p-1)/(2ℓ)} = 1`
   (`residueCount221_powResidueVal169_one_four237`,
   `apFinset169_E4'_eq_empty169`), while `levelCountTwo k X ℓ 1` additionally
   removes the primes dividing `k` (`Ek'`).  Witness: `k = 31`, `ℓ = 3`,
   `p = 31`, `X ≥ 31`.  `p = 31` lies in `apFinset169 X 3 ∅` (`6 ∣ 30`) and is
   `4`-split (`4^5 = 1024 ≡ 1 mod 31`), and `31 ∉ E4'` because otherwise
   `apFinset169 X 3 ∅ ≠ apFinset169 X 3 (E4')`, contradicting the proved
   `apFinset169_E4'_eq_empty169`; but `31 ∣ 2·31`, so `31 ∉ apFinsetTwo X 3 31`.
   The correct statement carries the correction
   `δ_ℓ = #(apFinset169 X ℓ ∅) − #(apFinset169 X ℓ (Ek' ℓ k))` (summed bound
   `sum_card_apFinset169_diff_le169`), giving
   `|u_ℓ| ≤ |O₁^{(4)} − N₄/ℓ| + 2δ_ℓ`.
2. **The right identity is not derivable from the specs.**  `powResidueVal169`
   is an opaque choice whose spec (`powResidueVal169_spec`) only fixes the
   `1`-fibre and `z^(2ℓ) = 1`; the exact character representation is the
   named open `KummerCharRep237` (`Phase237KummerCharRep.lean`), and
   `exists_spec_ne_kummerChar237` shows the spec allows several values.  The
   equivalence `z² = 1 ↔ w = 1` (`z = powResidueVal169`, `w =
   powResidueValTwo`) is true for the actual choices but needs their hidden
   internal structure, which the tree deliberately treats as opaque (the only
   in-tree relation is the `1`-fibre agreement
   `powResidueVal169_eq_one_iff_powResidueValC220_eq_one237`).

Nothing in this file assumes either identity; `AxisLowOrbitToAPMean` records
the gap. -/

end ProofGen.Erdos479
