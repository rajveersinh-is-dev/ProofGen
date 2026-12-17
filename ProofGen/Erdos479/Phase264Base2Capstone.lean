module

public import ProofGen.Erdos479.Phase262InteractionBridge
public import ProofGen.Erdos479.Phase262AxisLow
public import ProofGen.Erdos479.Phase261APLevelDev
public import ProofGen.Erdos479.Phase249Base2Instances
public import ProofGen.Erdos479.Phase249KummerTwo

/-!
# Erdős Problem 479: Phase 264 — full base-2 capstone

Packages the complete base-2 chain of Phases 255–262 into one theorem:

`HrAll k → OrbitTwoLogFiveWeighted k → AxisAroundAPMean k → APLevelDevTwo k
  → FullKummerRemainderTwo k`,

by chaining the Phase 262 interaction bridge
(`interactionRemainderTwo_of_orbitTwoLogFive262`), the Phase 262 axis
AP-centre bridge (`axisRemainderTwo_of_axisAroundAPMean262`) and the Phase 258
capstone (`FullKummerRemainderTwo_of_axis_interaction_apLevel`).  At `k = 3`
the finite-side arithmetic input `HrAll 3` is the in-tree instance
`hrAll_three249`, so the corollary `fullKummerRemainderTwo_three_of_inputs264`
needs only the three analytic hypotheses.

## Statement correction (load-bearing)

The requested signature took `hk : k ≠ 0` in place of `HrAll k`.  `k ≠ 0` is
**not sufficient**: `HrAll k` is a genuine arithmetic condition on the
odd-prime valuations of `k` (`Phase75Delta.lean:72`), not a consequence of
non-vanishing.  The counterexample `k = 2` is proved below
(`not_hrAll_two264`): every odd prime has valuation `0` at `2`, so `q = 3`
blocks `HrAll`.  Both `axisRemainderTwo_of_axisAroundAPMean262` and
`FullKummerRemainderTwo_of_axis_interaction_apLevel` require `HrAll k`.
The capstone below therefore keeps the requested `hk : k ≠ 0` (it is what the
downstream `UniformSplitRemainderTwo k hk` interface consumes) and **adds**
the necessary `hHr : HrAll k`.

## Chains recorded

Direct chain (shortest; no split primes, no exception bounds):

* `fullKummerRemainderTwo_of_inputs264`:
  `HrAll k` + `OrbitTwoLogFiveWeighted k` + `AxisAroundAPMean k` +
  `APLevelDevTwo k` ⟹ `FullKummerRemainderTwo k`
  `= KummerSignedRemainderTwo k ∧ AxisRemainderTwo k`;
* `kummerSignedRemainderTwo_of_inputs264`: the diagonal half.

Alternative R2 chain through `KummerSignedRemainderTwo_of_uniformSplit249`
(`Phase249KummerTwo.lean:691`), recorded exactly as
`kummerSignedRemainderTwo_of_uniformSplit264`: for `k ≠ 0`,
`UniformSplitRemainderTwo k hk` plus `UniformExcBoundTwo C` for the R1
exception function `C` of `exists_kummerSignedDevTwo_le_splitDev249` implies
`KummerSignedRemainderTwo k`.  The direct chain above needs neither
`UniformSplitRemainderTwo` nor the exception budget, which is why it is the
shortest one.

A still shorter route to `FullKummerRemainderTwo` exists and is not
re-packaged here: `FullKummerRemainderTwo_of_weightedOrbit_apLevel`
(`Phase255FullKummerTwo.lean:981`) needs `HrAll k`, `OrbitTwoLogFiveWeighted k`
and `APLevelDevTwo k` but **no** axis input; the axis input of this file is
kept because the requested chain packages the Phase 262 axis bridge.

## Not reached here

The three analytic inputs `OrbitTwoLogFiveWeighted`, `AxisAroundAPMean` and
`APLevelDevTwo` are open hypotheses; `APLevelDevTwo` is exactly its
Siegel–Walfisz range part for `Q ≥ (log X)³` (`apLevelDevTwo_iff_smallRange`,
`Phase261APLevelDev.lean:489`).  `UniformSplitRemainderTwo` is equally open.
Erdős 479 remains **OPEN**; nothing here claims infinitude of `A k`.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. `k ≠ 0` does not give `HrAll` -/

/-- **`HrAll` is not implied by non-vanishing.**  At `k = 2` every odd prime
`r₀` has `padicValRat r₀ 2 = 0`, so the blocking prime `q = 3` defeats
`HrAll 2`.  (Contrast `ne_zero_of_hrAll`, the proved converse.) -/
theorem not_hrAll_two264 : ¬ HrAll (2 : ℤ) := by
  intro h
  obtain ⟨r₀, hr₀, hr₀2, hndvd⟩ := h 3 (by norm_num) (by norm_num)
  -- an odd prime is `≥ 3 > 2`, hence cannot divide `2`
  have hlt : 2 < r₀ := lt_of_le_of_ne hr₀.two_le (Ne.symm hr₀2)
  have hnot : ¬ r₀ ∣ 2 := Nat.not_dvd_of_pos_of_lt (by norm_num) hlt
  have hval : padicValRat r₀ ((2 : ℤ) : ℚ) = 0 := by
    have hcast : ((2 : ℤ) : ℚ) = ((2 : ℕ) : ℚ) := by norm_num
    rw [hcast, padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hnot, Nat.cast_zero]
  rw [hval] at hndvd
  exact hndvd (dvd_zero 3)

/-! ## 2. The two halves -/

/-- **Axis half of the chain**: `HrAll k` + `AxisAroundAPMean k` +
`APLevelDevTwo k` imply the axis remainder (Phase 262 bridge re-exported with
the Phase 264 name). -/
theorem axisRemainderTwo_of_inputs264 {k : ℤ} (hHr : HrAll k)
    (hAxis : AxisAroundAPMean k) (hAP : APLevelDevTwo k) :
    AxisRemainderTwo k :=
  axisRemainderTwo_of_axisAroundAPMean262 hHr hAxis hAP

/-- **Interaction half of the chain**: the weighted 2-D orbit hypothesis
implies the interaction remainder (Phase 262 bridge). -/
theorem interactionRemainderTwo_of_inputs264 {k : ℤ}
    (hOrbit : OrbitTwoLogFiveWeighted k) : InteractionRemainderTwo k :=
  interactionRemainderTwo_of_orbitTwoLogFive262 hOrbit

/-! ## 3. The capstone -/

/-- **Main theorem (Phase 264).** The weighted 2-D orbit, the unweighted axis
around the AP mean and the scalar AP discrepancy, together with `HrAll k`
(and the requested `k ≠ 0`, carried for the downstream split interface),
imply the full base-2 Kummer remainder.

This is the full base-2 chain: orbit ⟹ interaction, axis + AP ⟹ axis, and the
Phase 258 capstone reassembling `KummerSignedRemainderTwo ∧
AxisRemainderTwo`. -/
theorem fullKummerRemainderTwo_of_inputs264 {k : ℤ} (_hk : k ≠ 0) (hHr : HrAll k)
    (hOrbit : OrbitTwoLogFiveWeighted k) (hAxis : AxisAroundAPMean k)
    (hAP : APLevelDevTwo k) : FullKummerRemainderTwo k :=
  FullKummerRemainderTwo_of_axis_interaction_apLevel hHr
    (axisRemainderTwo_of_inputs264 hHr hAxis hAP)
    (interactionRemainderTwo_of_inputs264 hOrbit) hAP

/-- **Capstone at `k = 3`**: the finite-side arithmetic input is closed by
`hrAll_three249` (`Phase249Base2Instances.lean:49`), so only the three analytic
hypotheses remain. -/
theorem fullKummerRemainderTwo_three_of_inputs264
    (hOrbit : OrbitTwoLogFiveWeighted 3) (hAxis : AxisAroundAPMean 3)
    (hAP : APLevelDevTwo 3) : FullKummerRemainderTwo 3 :=
  fullKummerRemainderTwo_of_inputs264 (by norm_num) hrAll_three249 hOrbit hAxis hAP

/-- **The diagonal half of the capstone**: the shortest chain to
`KummerSignedRemainderTwo`. -/
theorem kummerSignedRemainderTwo_of_inputs264 {k : ℤ} (hk : k ≠ 0) (hHr : HrAll k)
    (hOrbit : OrbitTwoLogFiveWeighted k) (hAxis : AxisAroundAPMean k)
    (hAP : APLevelDevTwo k) : KummerSignedRemainderTwo k :=
  (fullKummerRemainderTwo_of_inputs264 hk hHr hOrbit hAxis hAP).1

/-! ## 4. The alternative R2 chain, recorded -/

/-- **The `uniformSplit` chain to the diagonal remainder, recorded exactly.**
For `k ≠ 0`, `UniformSplitRemainderTwo k hk` plus a `UniformExcBoundTwo`
budget for the R1 exception function `C` of
`exists_kummerSignedDevTwo_le_splitDev249` implies
`KummerSignedRemainderTwo k` by `KummerSignedRemainderTwo_of_uniformSplit249`.
The exception function is chosen existentially so that the statement records
the exact residual input; this is the parallel route which the direct chain
above bypasses. -/
theorem kummerSignedRemainderTwo_of_uniformSplit264 {k : ℤ} (hk : k ≠ 0)
    (hS : UniformSplitRemainderTwo k hk) :
    ∃ C : ℕ → ℕ, UniformExcBoundTwo C → KummerSignedRemainderTwo k := by
  obtain ⟨C, hC⟩ := exists_kummerSignedDevTwo_le_splitDev249 hk
  exact ⟨C, fun hE => KummerSignedRemainderTwo_of_uniformSplit249 hk hC hS hE⟩

end ProofGen.Erdos479
