module

public import ProofGen.Erdos479.Phase240TerminalTwo
public import ProofGen.Erdos479.Phase240K2MNDensity
public import ProofGen.Erdos479.Phase230GeoConst
public import ProofGen.Erdos479.Phase41UB
public import ProofGen.Erdos479.Phase42LargeTail

/-!
# Erdős Problem 479: Phase 249 — the corrected base-2 sector–density bridge

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

`SectorDensityBridgeTwo` (`Phase240TerminalTwo.lean:588`) is
`KummerSignedRemainderTwo k → FinPassLowerBoundTwo k → SectorGeoTwo k`.
It is **not provable as stated** (`research/wave7/WALL_BASE2.md`, item 3):
the base-4 theorem it ports (`sectorGeo230_of_correctedPiConst230`,
`Phase230GeoConst.lean:457`) consumes

* the FinPass *upper* bound `finPass_card_le` (`Phase41UB.lean:509`),
* the large-level tail `LargeTailHypFour_of_ne` (`Phase42LargeTail.lean:239`),
* deviation control at the **axis levels** `(ℓ,1)` and `(1,ℓ)`,

and `KummerSignedRemainderTwo` only bounds the **diagonal** `(ℓ,ℓ)`.  A
remainder bound is an *upper* bound on a deviation; it can never produce the
*lower* bound `FinPassLowerBoundTwo` on its own, and a lower bound on `finPass`
alone cannot produce a lower bound on `sectorLeTwo` (the sector is a subset of
finPass, and for `k = 1` the sector is empty while finPass has positive
density).  Hence the two intermediate arrows are recorded here as the named
`Prop`s `FullKummerRemainderTwo_to_FinPassLowerBoundTwo` and
`FinPassLowerBoundTwo_to_SectorGeoTwo` (never as axioms), and the corrected
bridge

`FullKummerRemainderTwo → FinPassLowerBoundTwo → SectorGeoTwo`

is proved as `sectorDensityBridgeTwo_corrected249`, with the axis main term
`AxisMainTermTwo` (a genuinely analytic input, the degree-normalised prime
count on the axes) and the large tail (discharged for `k ≠ ±1` by
`LargeTailHypTwo_of_ne`) named explicitly.

## What is proved here (no `sorry`, no new axioms)

1. `FullKummerRemainderTwo` = diagonal remainder + axis remainder
   (`AxisRemainderTwo`), the memo's corrected form.
2. The base-2 port of the FinPass upper bound `finPass_card_le`
   (`finPass_card_le_two`, `finPass_card_le_levelCount_two`) via the case
   split `mem_finPassTwo_cases`.
3. The base-2 port of the large tail (`LargeTailHypTwo_of_ne`).
4. `CorrectedGeoPiConstAtTwo` from `FullKummerRemainderTwo`
   (`correctedGeoPiConstTwo_of_fullKummerRemainderTwo`).
5. The corrected sector-density bridge
   (`sectorGeoTwo_of_correctedPiConstTwo`).

Erdős 479 remains **OPEN**: everything here is conditional on named inputs.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. The full Kummer remainder: diagonal and axis levels

The diagonal `(ℓ,ℓ)` is `KummerSignedRemainderTwo` (Phase 240).  The
FinPass upper-bound argument additionally needs the axis levels `(ℓ,1)`
(the `2`-side bad levels, field `K2MN ℓ 1 k = ℚ(ζ_ℓ, 2^{1/ℓ})`) and `(1,ℓ)`
(the `k`-side bad levels, field `K2MN 1 ℓ k = ℚ(ζ_ℓ, k^{1/ℓ})`). -/

/-- **Axis-level Kummer remainder at base 2.**  The summed absolute
deviation of the two axis level counts from their Chebotarev means
`π(X)/[K2MN ℓ 1 k : ℚ]` and `π(X)/[K2MN 1 ℓ k : ℚ]` is `O(X/(log X)²)`.
This is the second component of the memo's corrected `FullKummerRemainderTwo`
(`WALL_BASE2.md` §4): like the diagonal remainder it is a uniform-PIT input
(`splitCompletely_K2MN_iff_level240` identifies the level counts with split
counts up to a finite exceptional set). -/
def AxisRemainderTwo (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRangeTwo X,
      (|(levelCountTwo k X ℓ 1 : ℝ) -
          (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
       |(levelCountTwo k X 1 ℓ : ℝ) -
          (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|)) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- **The full base-2 Kummer remainder** (`WALL_BASE2.md` §4): the diagonal
remainder `KummerSignedRemainderTwo` together with the two axis remainders
`AxisRemainderTwo`.  This is the exact hypothesis of the corrected bridge; it
is strictly stronger than `KummerSignedRemainderTwo`. -/
def FullKummerRemainderTwo (k : ℤ) : Prop :=
  KummerSignedRemainderTwo k ∧ AxisRemainderTwo k

/-- Unfolding form of `FullKummerRemainderTwo`. -/
theorem fullKummerRemainderTwo_iff {k : ℤ} :
    FullKummerRemainderTwo k ↔
      KummerSignedRemainderTwo k ∧ AxisRemainderTwo k :=
  Iff.rfl

/-- The diagonal part of the full remainder. -/
theorem KummerSignedRemainderTwo_of_full {k : ℤ}
    (h : FullKummerRemainderTwo k) : KummerSignedRemainderTwo k := h.1

/-- The axis part of the full remainder. -/
theorem AxisRemainderTwo_of_full {k : ℤ}
    (h : FullKummerRemainderTwo k) : AxisRemainderTwo k := h.2

/-! ## 2. Bad sets, large tail, and the FinPass upper bound

Base-2 ports of `bad4SetFour`/`badkSetFour`/`largeBadSetFour`
(`Phase41UB.lean:333-351`), of the large-tail argument
(`Phase42LargeTail.lean:239`), and of the FinPass upper bound
`finPass_card_le` (`Phase41UB.lean:509`). -/

/-- The `2`-side bad primes at level `ℓ` (base-2 analogue of
`bad4SetFour`): `p` prime, `ℓ ∣ p - 1` and `2^{(p-1)/ℓ} = 1`. -/
noncomputable def badTwoSet (X ℓ : ℕ) : Finset ℕ :=
  (Finset.Icc 3 X).filter (fun p => p.Prime ∧ ℓ ∣ p - 1 ∧
    (2 : ZMod p) ^ ((p - 1) / ℓ) = 1)

/-- The `k`-side bad primes at level `ℓ` (base-2 analogue of
`badkSetFour`): `p` prime, `ℓ ∣ p - 1` and `k^{(p-1)/ℓ} = 1`. -/
noncomputable def badkTwoSet (k : ℤ) (X ℓ : ℕ) : Finset ℕ :=
  (Finset.Icc 3 X).filter (fun p => p.Prime ∧ ℓ ∣ p - 1 ∧
    (k : ZMod p) ^ ((p - 1) / ℓ) = 1)

/-- Combined bad count at level `ℓ` (base-2 analogue of `badFour`). -/
noncomputable def badTwo (k : ℤ) (X ℓ : ℕ) : ℕ :=
  (badTwoSet X ℓ).card + (badkTwoSet k X ℓ).card

/-- Large bad set (base-2 analogue of `largeBadSetFour`): primes with a bad
prime level `ℓ > √X·log X`. -/
noncomputable def largeBadSetTwo (k : ℤ) (X : ℕ) : Finset ℕ :=
  (Finset.Icc 3 X).filter (fun p => p.Prime ∧
    ∃ ℓ : ℕ, (Real.sqrt X * Real.log X) < (ℓ : ℝ) ∧ ℓ.Prime ∧
      ℓ ∣ p - 1 ∧ ((2 : ZMod p) ^ ((p - 1) / ℓ) = 1 ∨
        (k : ZMod p) ^ ((p - 1) / ℓ) = 1))

/-- **Large-level tail at base 2** (base-2 analogue of `LargeTailHypFour`,
`Phase41UB.lean:603`): the large bad set has density `→ 0`. -/
def LargeTailHypTwo (k : ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀,
    ((largeBadSetTwo k X).card : ℝ) ≤ ε * (Nat.primeCounting X : ℝ)

/-- Large bad primes have small order (for `2` or for `k`); base-2 port of
`largeBadSetFour_subset` with `t = p - 1` in place of `(p - 1)/2` and
`√X / log X` in place of `√X / (2 log X)`. -/
theorem largeBadSetTwo_subset {k : ℤ} (X : ℕ) (hX3 : 3 ≤ X) :
    largeBadSetTwo k X ⊆
      smallOrderSetFour 2 X ⌊Real.sqrt X / Real.log X⌋₊ ∪
      smallOrderSetFour k X ⌊Real.sqrt X / Real.log X⌋₊ := by
  classical
  intro p hp
  obtain ⟨hpIcc, hprime, ℓ, hℓZ, hℓprime, hℓdvd, hor⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp3, hpX⟩ := Finset.mem_Icc.mp hpIcc
  set t : ℕ := p - 1 with htdef
  have ht1 : 1 ≤ t := by omega
  have htX : (t : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : t ≤ X)
  have hlogpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hsqrtpos : 0 < Real.sqrt (X : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < X))
  have hZpos : 0 < Real.sqrt (X : ℝ) * Real.log (X : ℝ) := mul_pos hsqrtpos hlogpos
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓprime.pos
  have htℓ : 1 ≤ t / ℓ :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hℓdvd) hℓprime.pos
  have hkey : ∀ (g : ZMod p), g ^ (t / ℓ) = 1 →
      1 ≤ orderOf g ∧ orderOf g ≤ ⌊Real.sqrt X / Real.log X⌋₊ := by
    intro g hg
    have hdvd : orderOf g ∣ t / ℓ := orderOf_dvd_iff_pow_eq_one.mpr hg
    refine ⟨Nat.pos_of_dvd_of_pos hdvd htℓ, ?_⟩
    apply Nat.le_floor
    have h1 : (orderOf g : ℝ) ≤ ((t / ℓ : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_of_dvd htℓ hdvd
    refine le_trans h1 ?_
    refine le_trans Nat.cast_div_le ?_
    have hid : (X : ℝ) / (Real.sqrt X * Real.log X) = Real.sqrt X / Real.log X := by
      have h1 : (X : ℝ) = Real.sqrt X * Real.sqrt X :=
        (Real.mul_self_sqrt (Nat.cast_nonneg X)).symm
      have h2 : Real.sqrt (X : ℝ) ≠ 0 := ne_of_gt hsqrtpos
      have h3 : Real.log (X : ℝ) ≠ 0 := ne_of_gt hlogpos
      rw [h1]
      field_simp
      rw [Real.sqrt_sq (Real.sqrt_nonneg (X : ℝ))]
    have h2 : (t : ℝ) / (ℓ : ℝ) ≤ (X : ℝ) / (Real.sqrt X * Real.log X) := by
      have h3 : (ℓ : ℝ)⁻¹ ≤ (Real.sqrt X * Real.log X)⁻¹ :=
        inv_anti₀ hZpos hℓZ.le
      have h4 : (t : ℝ) / (ℓ : ℝ) = (t : ℝ) * (ℓ : ℝ)⁻¹ := div_eq_mul_inv _ _
      have h5 : (X : ℝ) / (Real.sqrt X * Real.log X) =
          (X : ℝ) * (Real.sqrt X * Real.log X)⁻¹ := div_eq_mul_inv _ _
      rw [h4, h5]
      exact mul_le_mul htX h3 (inv_nonneg.mpr hℓpos.le) (by positivity)
    exact le_trans h2 hid.le
  rcases hor with h2 | hk
  · refine Finset.mem_union_left _ ?_
    obtain ⟨hord1, hordY⟩ := hkey (2 : ZMod p) h2
    have h2eq : ((2 : ℤ) : ZMod p) = 2 := by simp
    exact Finset.mem_filter.mpr ⟨hpIcc, hprime, by rw [h2eq]; exact hord1,
      by rw [h2eq]; exact hordY⟩
  · refine Finset.mem_union_right _ ?_
    obtain ⟨hord1, hordY⟩ := hkey (k : ZMod p) hk
    exact Finset.mem_filter.mpr ⟨hpIcc, hprime, hord1, hordY⟩

/-- **Large tail vanishes unconditionally for `k ∉ {1, -1}`** (base-2 port of
`LargeTailHypFour_of_ne`, `Phase42LargeTail.lean:239`): with
`Y = ⌊√X / log X⌋` the large bad set is contained in the two small-order
sets, each of size `≤ L₁ (Y+1)²` by `card_smallOrder_le`, and
`(Y+1)² ≤ 2X/log²X + 2 = O(X/log²X) = o(π(X))`. -/
theorem LargeTailHypTwo_of_ne {k : ℤ} (hk1 : k ≠ 1) (hkm1 : k ≠ -1) :
    LargeTailHypTwo k := by
  classical
  intro ε hε
  set L₁ : ℝ := ((Nat.log 2 3 + Nat.log 2 (k.natAbs + 1) + 1 : ℕ) : ℝ) with hL1def
  have hL₁pos : (0 : ℝ) < L₁ := by
    rw [hL1def]
    positivity
  have hL₁ne : L₁ ≠ 0 := ne_of_gt hL₁pos
  have hlogtop : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun X : ℕ => (Real.log (X : ℝ))⁻¹)
      Filter.atTop (nhds 0) := tendsto_inv_atTop_zero.comp hlogtop
  have hdiv : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.1 hinv) (ε / (16 * L₁)) (by positivity)
  obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.1 hdiv) (ε / (16 * L₁)) (by positivity)
  obtain ⟨Xπ, hπ⟩ := primeCounting_bounds_eventually
  refine ⟨max N1 (max N2 (max Xπ 3)), fun X hX => ?_⟩
  have hX1 : N1 ≤ X := le_trans (le_max_left _ _) hX
  have hX2 : N2 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hXπ : Xπ ≤ X :=
    le_trans (le_trans (le_trans (le_max_left Xπ 3) (le_max_right N2 _))
      (le_max_right N1 _)) hX
  have hX3 : 3 ≤ X :=
    le_trans (le_trans (le_trans (le_max_right Xπ 3) (le_max_right N2 _))
      (le_max_right N1 _)) hX
  have hlogpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hXposR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hinvX : (Real.log (X : ℝ))⁻¹ < ε / (16 * L₁) := by
    have h := hN1 X hX1
    rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hlogpos)] at h
    exact h
  have hdivX : Real.log (X : ℝ) / (X : ℝ) < ε / (16 * L₁) := by
    have h := hN2 X hX2
    rw [Real.dist_eq, sub_zero,
      abs_of_pos (div_pos hlogpos hXposR)] at h
    exact h
  have hπX : (X : ℝ) / (2 * Real.log (X : ℝ)) ≤ (Nat.primeCounting X : ℝ) :=
    (hπ X hXπ).1
  set Yv : ℕ := ⌊Real.sqrt X / Real.log X⌋₊ with hYdef
  have hYbound : (Yv : ℝ) ≤ Real.sqrt X / Real.log X := by
    rw [hYdef]
    exact Nat.floor_le (div_nonneg (Real.sqrt_nonneg _) hlogpos.le)
  have hcard2 : ((smallOrderSetFour 2 X Yv).card : ℝ) ≤ L₁ * ((Yv : ℝ) + 1) ^ 2 := by
    have h := card_smallOrder_le (a := (2 : ℤ))
      (fun d hd => pow_ne_one_of_ne (by norm_num) (by norm_num) hd) X Yv
    have hL : ((Nat.log 2 ((2 : ℤ).natAbs + 1) + 1 : ℕ) : ℝ) ≤ L₁ := by
      rw [hL1def]
      have e1 : (2 : ℤ).natAbs = 2 := by decide
      rw [e1]
      push_cast
      have hnn : (0 : ℝ) ≤ (Nat.log 2 (k.natAbs + 1) : ℝ) := Nat.cast_nonneg _
      linarith
    refine le_trans h ?_
    have hcast : (((Nat.log 2 ((2 : ℤ).natAbs + 1) + 1 : ℕ) : ℝ)) *
        ((Yv : ℝ) + 1) ^ 2 ≤ L₁ * ((Yv : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right hL (by positivity)
    convert hcast using 2
    push_cast
    ring_nf
  have hcardk : ((smallOrderSetFour k X Yv).card : ℝ) ≤ L₁ * ((Yv : ℝ) + 1) ^ 2 := by
    have h := card_smallOrder_le (fun d hd => pow_ne_one_of_ne hk1 hkm1 hd) X Yv
    have hL : ((Nat.log 2 (k.natAbs + 1) + 1 : ℕ) : ℝ) ≤ L₁ := by
      rw [hL1def]
      push_cast
      have hnn : (0 : ℝ) ≤ (Nat.log 2 3 : ℝ) := Nat.cast_nonneg _
      linarith
    refine le_trans h ?_
    have hcast : (((Nat.log 2 (k.natAbs + 1) + 1 : ℕ) : ℝ)) *
        ((Yv : ℝ) + 1) ^ 2 ≤ L₁ * ((Yv : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right hL (by positivity)
    convert hcast using 2
    push_cast
    ring_nf
  have hlarge : ((largeBadSetTwo k X).card : ℝ) ≤
      2 * L₁ * ((Yv : ℝ) + 1) ^ 2 := by
    have hnat : (largeBadSetTwo k X).card ≤
        (smallOrderSetFour 2 X Yv).card + (smallOrderSetFour k X Yv).card :=
      le_trans (Finset.card_le_card (largeBadSetTwo_subset X hX3))
        (Finset.card_union_le _ _)
    have hcast : ((largeBadSetTwo k X).card : ℝ) ≤
        ((smallOrderSetFour 2 X Yv).card : ℝ) +
        ((smallOrderSetFour k X Yv).card : ℝ) := by
      exact_mod_cast hnat
    linarith [hcast, hcard2, hcardk]
  have hexp : ((Yv : ℝ) + 1) ^ 2 ≤
      2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 + 2 := by
    have h1 : ((Yv : ℝ) + 1) ^ 2 ≤
        (Real.sqrt X / Real.log X + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith [hYbound]) 2
    have hsq : (Real.sqrt X / Real.log (X : ℝ)) ^ 2 =
        (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg X)]
    have hexp2 : (Real.sqrt X / Real.log (X : ℝ) + 1) ^ 2 ≤
        2 * (Real.sqrt X / Real.log (X : ℝ)) ^ 2 + 2 := by
      nlinarith [sq_nonneg (Real.sqrt X / Real.log (X : ℝ) - 1)]
    calc ((Yv : ℝ) + 1) ^ 2
        ≤ (Real.sqrt X / Real.log X + 1) ^ 2 := h1
      _ ≤ 2 * (Real.sqrt X / Real.log (X : ℝ)) ^ 2 + 2 := hexp2
      _ = 2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 + 2 := by
          rw [hsq]
          ring
  have hsumle : 4 * L₁ / Real.log (X : ℝ) +
      4 * L₁ * (Real.log (X : ℝ) / (X : ℝ)) ≤ ε / 2 := by
    have hA : 4 * L₁ / Real.log (X : ℝ) < ε / 4 := by
      have h1 : 4 * L₁ * (Real.log (X : ℝ))⁻¹ < 4 * L₁ * (ε / (16 * L₁)) :=
        mul_lt_mul_of_pos_left hinvX (by positivity)
      have h2 : (4 : ℝ) * L₁ * (ε / (16 * L₁)) = ε / 4 := by
        field_simp
        ring
      have h3 : 4 * L₁ / Real.log (X : ℝ) = 4 * L₁ * (Real.log (X : ℝ))⁻¹ :=
        div_eq_mul_inv _ _
      linarith [h1, h2, h3.ge]
    have hB : 4 * L₁ * (Real.log (X : ℝ) / (X : ℝ)) < ε / 4 := by
      have h1 : 4 * L₁ * (Real.log (X : ℝ) / (X : ℝ)) < 4 * L₁ * (ε / (16 * L₁)) :=
        mul_lt_mul_of_pos_left hdivX (by positivity)
      have h2 : (4 : ℝ) * L₁ * (ε / (16 * L₁)) = ε / 4 := by
        field_simp
        ring
      linarith [h1, h2.le]
    linarith [hA.le, hB.le]
  have hid : 2 * L₁ * (2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 + 2) =
      ((X : ℝ) / Real.log (X : ℝ)) *
        (4 * L₁ / Real.log (X : ℝ) +
          4 * L₁ * (Real.log (X : ℝ) / (X : ℝ))) := by
    have hne1 : Real.log (X : ℝ) ≠ 0 := ne_of_gt hlogpos
    have hne2 : (X : ℝ) ≠ 0 := ne_of_gt hXposR
    field_simp
    ring
  have hXlog_le : (X : ℝ) / Real.log (X : ℝ) ≤
      2 * (Nat.primeCounting X : ℝ) := by
    have h2 : (X : ℝ) / Real.log (X : ℝ) =
        2 * ((X : ℝ) / (2 * Real.log (X : ℝ))) := by
      field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_left hπX (by norm_num)
  calc ((largeBadSetTwo k X).card : ℝ)
      ≤ 2 * L₁ * ((Yv : ℝ) + 1) ^ 2 := hlarge
    _ ≤ 2 * L₁ * (2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 + 2) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = ((X : ℝ) / Real.log (X : ℝ)) *
        (4 * L₁ / Real.log (X : ℝ) +
          4 * L₁ * (Real.log (X : ℝ) / (X : ℝ))) := hid
    _ ≤ ((X : ℝ) / Real.log (X : ℝ)) * (ε / 2) :=
        mul_le_mul_of_nonneg_left hsumle
          (div_nonneg hXposR.le hlogpos.le)
    _ ≤ (2 * (Nat.primeCounting X : ℝ)) * (ε / 2) :=
        mul_le_mul_of_nonneg_right hXlog_le (by positivity)
    _ = ε * (Nat.primeCounting X : ℝ) := by ring

/-! ## 3. The FinPass case split and upper bound at base 2

Port of `mem_finPassFour_cases` and `finPass_card_le` (`Phase41UB.lean:422`
and `:509`) to the base-2 tower.  The level set `levelSetTwo k X m n` is the
set whose cardinality is `levelCountTwo k X m n`; on `finPass` the bad
levels for `2` (resp. `k`) are exactly the levels of `K2MN ℓ 1 k` (resp.
`K2MN 1 ℓ k`) because `finPass` already forces `2^(p-1) = k^(p-1) = 1`. -/

/-- The splitting level set whose cardinality is `levelCountTwo`. -/
noncomputable def levelSetTwo (k : ℤ) (X m n : ℕ) : Finset ℕ :=
  (Finset.Icc 3 X).filter (fun p => p.Prime ∧ m ∣ p - 1 ∧ n ∣ p - 1 ∧
    (2 : ZMod p) ^ ((p - 1) / m) = 1 ∧ (k : ZMod p) ^ ((p - 1) / n) = 1)

/-- `levelCountTwo` is the cardinality of `levelSetTwo` (definitional). -/
theorem levelCountTwo_eq_levelSetTwo (k : ℤ) (X m n : ℕ) :
    levelCountTwo k X m n = (levelSetTwo k X m n).card := rfl

/-- **FinPass primes are sector primes or bad at some prime level `> y₀`**
(base-2 port of `mem_finPassFour_cases`): if neither `2` nor `k` has order
`p - 1`, some prime `ℓ > y₀` divides `p - 1` with `2^{(p-1)/ℓ} = 1` or
`k^{(p-1)/ℓ} = 1`; otherwise `p` is a sector prime. -/
theorem mem_finPassTwo_cases {k : ℤ} {X y₀ p : ℕ} (hp : p ∈ finPassTwo k X y₀) :
    sectorTwoTwo k p ∨
    (∃ ℓ : ℕ, y₀ < ℓ ∧ ℓ.Prime ∧ ℓ ∣ p - 1 ∧ (2 : ZMod p) ^ ((p - 1) / ℓ) = 1) ∨
    (∃ ℓ : ℕ, y₀ < ℓ ∧ ℓ.Prime ∧ ℓ ∣ p - 1 ∧ (k : ZMod p) ^ ((p - 1) / ℓ) = 1) := by
  classical
  obtain ⟨hpIcc, hprime, h2t, hkt, hsmall⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp3, hpX⟩ := Finset.mem_Icc.mp hpIcc
  have hord2 : orderOf (2 : ZMod p) ∣ p - 1 := orderOf_dvd_iff_pow_eq_one.mpr h2t
  have hordk : orderOf (k : ZMod p) ∣ p - 1 := orderOf_dvd_iff_pow_eq_one.mpr hkt
  have hord2pos : 0 < orderOf (2 : ZMod p) := Nat.pos_of_dvd_of_pos hord2 (by omega)
  have hordkpos : 0 < orderOf (k : ZMod p) := Nat.pos_of_dvd_of_pos hordk (by omega)
  by_cases h2eq : orderOf (2 : ZMod p) = p - 1
  · by_cases hkeq : orderOf (k : ZMod p) = p - 1
    · left
      show p ∈ admissibleTwoPrimes k ∧ orderOf (2 : ZMod p) = p - 1
      refine ⟨?_, h2eq⟩
      simp only [admissibleTwoPrimes, Set.mem_ofPred_eq]
      refine ⟨hprime, by omega, ?_, ?_⟩
      · intro hdvd
        have hk0 : (k : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mpr hdvd
        rw [hk0, zero_pow (by omega : p - 1 ≠ 0)] at hkt
        haveI : Fact (1 < p) := ⟨by omega⟩
        exact zero_ne_one hkt
      · rw [hkeq, h2eq]
    · right
      right
      have hj1 : (p - 1) / orderOf (k : ZMod p) ≠ 1 := by
        intro hj
        apply hkeq
        obtain ⟨e, he⟩ := hordk
        rw [he, Nat.mul_div_cancel_left _ hordkpos] at hj
        rw [he, hj, mul_one]
      obtain ⟨ℓ, hℓprime, hℓdvd⟩ := Nat.exists_prime_and_dvd hj1
      have hℓt : ℓ ∣ p - 1 := dvd_trans hℓdvd (Nat.div_dvd_of_dvd hordk)
      have hkdvd : orderOf (k : ZMod p) ∣ (p - 1) / ℓ := by
        obtain ⟨s, hs⟩ := hℓdvd
        have ht_eq : p - 1 = ℓ * (orderOf (k : ZMod p) * s) := by
          have h1 : orderOf (k : ZMod p) * ((p - 1) / orderOf (k : ZMod p)) = p - 1 :=
            Nat.mul_div_cancel' hordk
          rw [hs] at h1
          rw [← h1]
          ring
        rw [ht_eq, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hℓprime.ne_zero)]
        exact dvd_mul_right _ _
      have hkpow : (k : ZMod p) ^ ((p - 1) / ℓ) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp hkdvd
      by_cases hℓy : ℓ ≤ y₀
      · exact absurd ⟨hℓt, hkpow⟩ (hsmall ℓ hℓy hℓprime).2
      · exact ⟨ℓ, by omega, hℓprime, hℓt, hkpow⟩
  · right
    left
    have hj1 : (p - 1) / orderOf (2 : ZMod p) ≠ 1 := by
      intro hj
      apply h2eq
      obtain ⟨e, he⟩ := hord2
      rw [he, Nat.mul_div_cancel_left _ hord2pos] at hj
      rw [he, hj, mul_one]
    obtain ⟨ℓ, hℓprime, hℓdvd⟩ := Nat.exists_prime_and_dvd hj1
    have hℓt : ℓ ∣ p - 1 := dvd_trans hℓdvd (Nat.div_dvd_of_dvd hord2)
    have h2dvd : orderOf (2 : ZMod p) ∣ (p - 1) / ℓ := by
      obtain ⟨s, hs⟩ := hℓdvd
      have ht_eq : p - 1 = ℓ * (orderOf (2 : ZMod p) * s) := by
        have h1 : orderOf (2 : ZMod p) * ((p - 1) / orderOf (2 : ZMod p)) = p - 1 :=
          Nat.mul_div_cancel' hord2
        rw [hs] at h1
        rw [← h1]
        ring
      rw [ht_eq, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hℓprime.ne_zero)]
      exact dvd_mul_right _ _
    have h2pow : (2 : ZMod p) ^ ((p - 1) / ℓ) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp h2dvd
    by_cases hℓy : ℓ ≤ y₀
    · exact absurd ⟨hℓt, h2pow⟩ (hsmall ℓ hℓy hℓprime).1
    · exact ⟨ℓ, by omega, hℓprime, hℓt, h2pow⟩

/-- FinPass primes lie in the sector or are bad at some prime level `> y₀`
(base-2 port of the inclusion inside `finPass_card_le`). -/
theorem finPass_subset_union_bad {k : ℤ} {X y₀ : ℕ} :
    finPassTwo k X y₀ ⊆ sectorLeTwo k X ∪
      (((Finset.Icc (y₀ + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
        (ℓ : ℝ) ≤ Real.sqrt X * Real.log X)).biUnion
        (fun ℓ => badTwoSet X ℓ ∪ badkTwoSet k X ℓ)) ∪
      largeBadSetTwo k X := by
  intro p hp
  obtain ⟨hpIcc, hprime, -, -, -⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp3, hpX⟩ := Finset.mem_Icc.mp hpIcc
  rcases mem_finPassTwo_cases hp with hsec | hbad2 | hbadk
  · exact Finset.mem_union_left _ (Finset.mem_union_left _
      (mem_sectorLeTwo_iff.mpr ⟨hpX, hsec⟩))
  · obtain ⟨ℓ, hℓgt, hℓprime, hℓdvd, hℓpow⟩ := hbad2
    by_cases hℓZ : (ℓ : ℝ) ≤ Real.sqrt X * Real.log X
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      refine Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, hℓprime, hℓZ⟩, ?_⟩
      · exact le_trans (Nat.le_of_dvd (by omega) hℓdvd) (by omega)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨hpIcc, hprime, hℓdvd, hℓpow⟩)
    · refine Finset.mem_union_right _ ?_
      exact Finset.mem_filter.mpr ⟨hpIcc, hprime, ℓ,
        lt_of_not_ge hℓZ, hℓprime, hℓdvd, Or.inl hℓpow⟩
  · obtain ⟨ℓ, hℓgt, hℓprime, hℓdvd, hℓpow⟩ := hbadk
    by_cases hℓZ : (ℓ : ℝ) ≤ Real.sqrt X * Real.log X
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      refine Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, hℓprime, hℓZ⟩, ?_⟩
      · exact le_trans (Nat.le_of_dvd (by omega) hℓdvd) (by omega)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨hpIcc, hprime, hℓdvd, hℓpow⟩)
    · refine Finset.mem_union_right _ ?_
      exact Finset.mem_filter.mpr ⟨hpIcc, hprime, ℓ,
        lt_of_not_ge hℓZ, hℓprime, hℓdvd, Or.inr hℓpow⟩

/-- **FinPass card bound at base 2** (port of `finPass_card_le`,
`Phase41UB.lean:509`): `finPass ≤ sector + Σ_{y₀<ℓ≤Z} bad + large bad`. -/
theorem finPass_card_le_two (k : ℤ) (X y₀ : ℕ) :
    ((finPassTwo k X y₀).card : ℝ) ≤ ((sectorLeTwo k X).card : ℝ) +
      (∑ ℓ ∈ (Finset.Icc (y₀ + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
        (ℓ : ℝ) ≤ Real.sqrt X * Real.log X), (badTwo k X ℓ : ℝ)) +
      ((largeBadSetTwo k X).card : ℝ) := by
  classical
  set Lset : Finset ℕ := (Finset.Icc (y₀ + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
    (ℓ : ℝ) ≤ Real.sqrt X * Real.log X) with hLdef
  have hnat : (finPassTwo k X y₀).card ≤ (sectorLeTwo k X).card +
      (∑ ℓ ∈ Lset, badTwo k X ℓ) +
      (largeBadSetTwo k X).card := by
    have hbi : (Lset.biUnion (fun ℓ => badTwoSet X ℓ ∪ badkTwoSet k X ℓ)).card ≤
        ∑ ℓ ∈ Lset, badTwo k X ℓ :=
      le_trans Finset.card_biUnion_le
        (Finset.sum_le_sum fun ℓ _ => by
          unfold badTwo
          exact Finset.card_union_le _ _)
    calc (finPassTwo k X y₀).card
        ≤ (sectorLeTwo k X ∪
            (Lset.biUnion (fun ℓ => badTwoSet X ℓ ∪ badkTwoSet k X ℓ)) ∪
            largeBadSetTwo k X).card := Finset.card_le_card finPass_subset_union_bad
      _ ≤ (sectorLeTwo k X ∪
            (Lset.biUnion (fun ℓ => badTwoSet X ℓ ∪ badkTwoSet k X ℓ))).card +
            (largeBadSetTwo k X).card := Finset.card_union_le _ _
      _ ≤ ((sectorLeTwo k X).card +
            (Lset.biUnion (fun ℓ => badTwoSet X ℓ ∪ badkTwoSet k X ℓ)).card) +
            (largeBadSetTwo k X).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ ((sectorLeTwo k X).card +
            (∑ ℓ ∈ Lset, badTwo k X ℓ)) +
            (largeBadSetTwo k X).card :=
          Nat.add_le_add_right (Nat.add_le_add_left hbi _) _
  have hR : (((finPassTwo k X y₀).card : ℕ) : ℝ) ≤
      (((sectorLeTwo k X).card + (∑ ℓ ∈ Lset, badTwo k X ℓ) +
        (largeBadSetTwo k X).card : ℕ) : ℝ) := Nat.cast_le.mpr hnat
  push_cast at hR
  exact hR

/-- FinPass primes lie in the sector or in a level set at `(ℓ,1)`/`(1,ℓ)`
for some prime level `ℓ > y₀`: the refinement of `finPass_subset_union_bad`
that `finPass_card_le_levelCount_two` consumes. -/
theorem finPass_subset_union_level {k : ℤ} {X y₀ : ℕ} :
    finPassTwo k X y₀ ⊆ sectorLeTwo k X ∪
      (((Finset.Icc (y₀ + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
        (ℓ : ℝ) ≤ Real.sqrt X * Real.log X)).biUnion
        (fun ℓ => levelSetTwo k X ℓ 1 ∪ levelSetTwo k X 1 ℓ)) ∪
      largeBadSetTwo k X := by
  intro p hp
  obtain ⟨hpIcc, hprime, h2t, hkt, -⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp3, hpX⟩ := Finset.mem_Icc.mp hpIcc
  rcases mem_finPassTwo_cases hp with hsec | hbad2 | hbadk
  · exact Finset.mem_union_left _ (Finset.mem_union_left _
      (mem_sectorLeTwo_iff.mpr ⟨hpX, hsec⟩))
  · obtain ⟨ℓ, hℓgt, hℓprime, hℓdvd, hℓpow⟩ := hbad2
    by_cases hℓZ : (ℓ : ℝ) ≤ Real.sqrt X * Real.log X
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      refine Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, hℓprime, hℓZ⟩, ?_⟩
      · exact le_trans (Nat.le_of_dvd (by omega) hℓdvd) (by omega)
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨hpIcc, hprime, hℓdvd, one_dvd _, hℓpow, ?_⟩)
        rw [Nat.div_one]
        exact hkt
    · refine Finset.mem_union_right _ ?_
      exact Finset.mem_filter.mpr ⟨hpIcc, hprime, ℓ,
        lt_of_not_ge hℓZ, hℓprime, hℓdvd, Or.inl hℓpow⟩
  · obtain ⟨ℓ, hℓgt, hℓprime, hℓdvd, hℓpow⟩ := hbadk
    by_cases hℓZ : (ℓ : ℝ) ≤ Real.sqrt X * Real.log X
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      refine Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, hℓprime, hℓZ⟩, ?_⟩
      · exact le_trans (Nat.le_of_dvd (by omega) hℓdvd) (by omega)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨hpIcc, hprime, one_dvd _, hℓdvd, ?_, hℓpow⟩)
        rw [Nat.div_one]
        exact h2t
    · refine Finset.mem_union_right _ ?_
      exact Finset.mem_filter.mpr ⟨hpIcc, hprime, ℓ,
        lt_of_not_ge hℓZ, hℓprime, hℓdvd, Or.inr hℓpow⟩

/-- **FinPass card bound in level counts at base 2** (the refinement of
`finPass_card_le_two` used by the bridge): the bad sets are replaced by the
level counts at the axis levels `(ℓ,1)` and `(1,ℓ)`, which are the objects
controlled by `AxisRemainderTwo`. -/
theorem finPass_card_le_levelCount_two (k : ℤ) (X y₀ : ℕ) :
    ((finPassTwo k X y₀).card : ℝ) ≤ ((sectorLeTwo k X).card : ℝ) +
      (∑ ℓ ∈ (Finset.Icc (y₀ + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
        (ℓ : ℝ) ≤ Real.sqrt X * Real.log X),
        ((levelCountTwo k X ℓ 1 : ℝ) + (levelCountTwo k X 1 ℓ : ℝ))) +
      ((largeBadSetTwo k X).card : ℝ) := by
  classical
  set Lset : Finset ℕ := (Finset.Icc (y₀ + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
    (ℓ : ℝ) ≤ Real.sqrt X * Real.log X) with hLdef
  have hnat : (finPassTwo k X y₀).card ≤ (sectorLeTwo k X).card +
      (∑ ℓ ∈ Lset,
        (levelCountTwo k X ℓ 1 + levelCountTwo k X 1 ℓ)) +
      (largeBadSetTwo k X).card := by
    have hbi : (Lset.biUnion (fun ℓ => levelSetTwo k X ℓ 1 ∪ levelSetTwo k X 1 ℓ)).card ≤
        ∑ ℓ ∈ Lset, (levelCountTwo k X ℓ 1 + levelCountTwo k X 1 ℓ) := by
      refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun ℓ _ => ?_)
      rw [levelCountTwo_eq_levelSetTwo, levelCountTwo_eq_levelSetTwo]
      exact Finset.card_union_le _ _
    calc (finPassTwo k X y₀).card
        ≤ (sectorLeTwo k X ∪
            (Lset.biUnion (fun ℓ => levelSetTwo k X ℓ 1 ∪ levelSetTwo k X 1 ℓ)) ∪
            largeBadSetTwo k X).card := Finset.card_le_card finPass_subset_union_level
      _ ≤ (sectorLeTwo k X ∪
            (Lset.biUnion (fun ℓ => levelSetTwo k X ℓ 1 ∪ levelSetTwo k X 1 ℓ))).card +
            (largeBadSetTwo k X).card := Finset.card_union_le _ _
      _ ≤ ((sectorLeTwo k X).card +
            (Lset.biUnion (fun ℓ => levelSetTwo k X ℓ 1 ∪ levelSetTwo k X 1 ℓ)).card) +
            (largeBadSetTwo k X).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ ((sectorLeTwo k X).card +
            (∑ ℓ ∈ Lset,
              (levelCountTwo k X ℓ 1 + levelCountTwo k X 1 ℓ))) +
            (largeBadSetTwo k X).card :=
          Nat.add_le_add_right (Nat.add_le_add_left hbi _) _
  have hR : (((finPassTwo k X y₀).card : ℕ) : ℝ) ≤
      (((sectorLeTwo k X).card + (∑ ℓ ∈ Lset,
        (levelCountTwo k X ℓ 1 + levelCountTwo k X 1 ℓ)) +
        (largeBadSetTwo k X).card : ℕ) : ℝ) := Nat.cast_le.mpr hnat
  push_cast at hR
  exact hR

/-! ## 4. Sector deviation and the corrected geometric π-constant

`CorrectedGeoPiConstAtTwo` is the base-2 port of `CorrectedGeoPiConstAt230`
(`Phase230GeoConst.lean:122`), but read against the *full* sector deviation
(diagonal + axes), i.e. exactly what `FullKummerRemainderTwo` controls. -/

/-- **Sector (corrected triple) deviation at `X`**: the summed absolute
deviation over `levelRangeTwo X` of the diagonal count and the two axis
counts from their Chebotarev means. -/
noncomputable def sectorDevTwo (k : ℤ) (X : ℕ) : ℝ :=
  ∑ ℓ ∈ levelRangeTwo X,
    (kummerSignedDevTwo k X ℓ +
      |(levelCountTwo k X ℓ 1 : ℝ) -
        (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
      |(levelCountTwo k X 1 ℓ : ℝ) -
        (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|)

/-- The sector deviation is nonnegative. -/
theorem sectorDevTwo_nonneg (k : ℤ) (X : ℕ) : 0 ≤ sectorDevTwo k X :=
  Finset.sum_nonneg fun ℓ _ => by
    have h1 : 0 ≤ kummerSignedDevTwo k X ℓ := abs_nonneg _
    have h2 : 0 ≤ |(levelCountTwo k X ℓ 1 : ℝ) -
        (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| := abs_nonneg _
    have h3 : 0 ≤ |(levelCountTwo k X 1 ℓ : ℝ) -
        (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)| := abs_nonneg _
    linarith

/-- **Corrected sector deviation at a fixed π-unit constant, geometric form**
(base-2 port of `CorrectedGeoPiConstAt230`): `sectorDevTwo k X ≤ c·π(X)` along
a geometric subsequence `X = Y·R^j`. -/
def CorrectedGeoPiConstAtTwo (k : ℤ) (c : ℝ) : Prop :=
  ∃ Y R j₀ : ℕ, 1 ≤ Y ∧ 2 ≤ R ∧ ∀ j ≥ j₀,
    sectorDevTwo k (Y * R ^ j) ≤ c * (Nat.primeCounting (Y * R ^ j) : ℝ)

/-- **The full Kummer remainder gives the corrected geometric constant at
every positive π-unit constant**: along any geometric subsequence,
`X/(log X)² = o(π(X))`, so the `O(X/(log X)²)` remainders of
`FullKummerRemainderTwo` are eventually below `c·π(X)` for every `c > 0`. -/
theorem correctedGeoPiConstTwo_of_fullKummerRemainderTwo {k : ℤ}
    (h : FullKummerRemainderTwo k) {c : ℝ} (hc : 0 < c) :
    CorrectedGeoPiConstAtTwo k c := by
  classical
  obtain ⟨C1, hC1, X1, hK⟩ := h.1
  obtain ⟨C2, hC2, X2, hA⟩ := h.2
  set C : ℝ := C1 + C2 with hCdef
  have hCpos : 0 < C := by rw [hCdef]; linarith
  obtain ⟨Xπ, hπ⟩ := primeCounting_bounds_eventually
  obtain ⟨Xlog, hXlog⟩ := exists_forall_log_ge (2 * C / c)
  set Y : ℕ := max (max (max X1 X2) Xπ) (max Xlog 3) with hYdef
  have hY1 : 1 ≤ Y := by rw [hYdef]; omega
  refine ⟨Y, 2, 0, hY1, by norm_num, fun j _ => ?_⟩
  have hYX1 : X1 ≤ Y := by rw [hYdef]; omega
  have hYX2 : X2 ≤ Y := by rw [hYdef]; omega
  have hYXπ : Xπ ≤ Y := by rw [hYdef]; omega
  have hYXlog : Xlog ≤ Y := by rw [hYdef]; omega
  have hY3 : 3 ≤ Y := by rw [hYdef]; omega
  have hX1 : X1 ≤ Y * 2 ^ j :=
    le_trans hYX1 (Nat.le_mul_of_pos_right Y (pow_pos (by norm_num) j))
  have hX2 : X2 ≤ Y * 2 ^ j :=
    le_trans hYX2 (Nat.le_mul_of_pos_right Y (pow_pos (by norm_num) j))
  have hXπ : Xπ ≤ Y * 2 ^ j :=
    le_trans hYXπ (Nat.le_mul_of_pos_right Y (pow_pos (by norm_num) j))
  have hXlogX : Xlog ≤ Y * 2 ^ j :=
    le_trans hYXlog (Nat.le_mul_of_pos_right Y (pow_pos (by norm_num) j))
  have hX3 : 3 ≤ Y * 2 ^ j :=
    le_trans hY3 (Nat.le_mul_of_pos_right Y (pow_pos (by norm_num) j))
  have hlogpos : (0 : ℝ) < Real.log ((Y * 2 ^ j : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Y * 2 ^ j))
  have hXposR : (0 : ℝ) < ((Y * 2 ^ j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < Y * 2 ^ j)
  have hXπle : (Y * 2 ^ j : ℕ) / (2 * Real.log ((Y * 2 ^ j : ℕ) : ℝ)) ≤
      (Nat.primeCounting (Y * 2 ^ j) : ℝ) := (hπ _ hXπ).1
  have hXlog_le : ((Y * 2 ^ j : ℕ) : ℝ) / Real.log ((Y * 2 ^ j : ℕ) : ℝ) ≤
      2 * (Nat.primeCounting (Y * 2 ^ j) : ℝ) := by
    have h2 : ((Y * 2 ^ j : ℕ) : ℝ) / Real.log ((Y * 2 ^ j : ℕ) : ℝ) =
        2 * (((Y * 2 ^ j : ℕ) : ℝ) /
          (2 * Real.log ((Y * 2 ^ j : ℕ) : ℝ))) := by
      field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_left hXπle (by norm_num)
  have hlogge : 2 * C / c ≤ Real.log ((Y * 2 ^ j : ℕ) : ℝ) := hXlog _ hXlogX
  have hCclog : 2 * C ≤ c * Real.log ((Y * 2 ^ j : ℕ) : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hlogge hc.le
    rw [div_mul_cancel₀] at h
    · calc 2 * C ≤ Real.log ((Y * 2 ^ j : ℕ) : ℝ) * c := h
        _ = c * Real.log ((Y * 2 ^ j : ℕ) : ℝ) := by ring
    · exact hc.ne'
  have hdev : sectorDevTwo k (Y * 2 ^ j) ≤
      C * ((Y * 2 ^ j : ℕ) : ℝ) / (Real.log ((Y * 2 ^ j : ℕ) : ℝ)) ^ 2 := by
    unfold sectorDevTwo
    have e1 : (∑ ℓ ∈ levelRangeTwo (Y * 2 ^ j),
          (kummerSignedDevTwo k (Y * 2 ^ j) ℓ +
            |(levelCountTwo k (Y * 2 ^ j) ℓ 1 : ℝ) -
              (Nat.primeCounting (Y * 2 ^ j) : ℝ) /
                (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
            |(levelCountTwo k (Y * 2 ^ j) 1 ℓ : ℝ) -
              (Nat.primeCounting (Y * 2 ^ j) : ℝ) /
                (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|)) =
        (∑ ℓ ∈ levelRangeTwo (Y * 2 ^ j), kummerSignedDevTwo k (Y * 2 ^ j) ℓ) +
          ((∑ ℓ ∈ levelRangeTwo (Y * 2 ^ j),
              |(levelCountTwo k (Y * 2 ^ j) ℓ 1 : ℝ) -
                (Nat.primeCounting (Y * 2 ^ j) : ℝ) /
                  (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)|) +
            (∑ ℓ ∈ levelRangeTwo (Y * 2 ^ j),
              |(levelCountTwo k (Y * 2 ^ j) 1 ℓ : ℝ) -
                (Nat.primeCounting (Y * 2 ^ j) : ℝ) /
                  (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, add_assoc]
    rw [e1, ← Finset.sum_add_distrib]
    have h1 := hK _ hX1
    have h2 := hA _ hX2
    have hsum : (C1 + C2) * ((Y * 2 ^ j : ℕ) : ℝ) /
          (Real.log ((Y * 2 ^ j : ℕ) : ℝ)) ^ 2 =
        C1 * ((Y * 2 ^ j : ℕ) : ℝ) / (Real.log ((Y * 2 ^ j : ℕ) : ℝ)) ^ 2 +
        C2 * ((Y * 2 ^ j : ℕ) : ℝ) / (Real.log ((Y * 2 ^ j : ℕ) : ℝ)) ^ 2 := by
      ring
    rw [hCdef, hsum]
    linarith
  have hconv : C * ((Y * 2 ^ j : ℕ) : ℝ) / (Real.log ((Y * 2 ^ j : ℕ) : ℝ)) ^ 2 ≤
      c * (Nat.primeCounting (Y * 2 ^ j) : ℝ) := by
    have hclog : C / Real.log ((Y * 2 ^ j : ℕ) : ℝ) ≤ c / 2 := by
      rw [div_le_iff₀ hlogpos]
      linarith
    calc C * ((Y * 2 ^ j : ℕ) : ℝ) / (Real.log ((Y * 2 ^ j : ℕ) : ℝ)) ^ 2
        = (((Y * 2 ^ j : ℕ) : ℝ) / Real.log ((Y * 2 ^ j : ℕ) : ℝ)) *
            (C / Real.log ((Y * 2 ^ j : ℕ) : ℝ)) := by
          field_simp
      _ ≤ (2 * (Nat.primeCounting (Y * 2 ^ j) : ℝ)) * (c / 2) :=
          mul_le_mul hXlog_le hclog (div_nonneg hCpos.le hlogpos.le) (by positivity)
      _ = c * (Nat.primeCounting (Y * 2 ^ j) : ℝ) := by ring
  exact le_trans hdev hconv

/-! ## 5. The axis main term (named, open)

The Chebotarev means on the axes sum to `O(π(X)/y₀)` because
`[K2MN ℓ 1 k : ℚ]` and `[K2MN 1 ℓ k : ℚ]` are `≥ ℓ(ℓ-1)` for `ℓ` prime
(the degree formula `finrank_K2MN_eq_arithTwo240` gives exactly `ℓ(ℓ-1)`
under `HrAll k`, and the lower bound alone is a norm argument).  The
statement is recorded as a named input, never as an axiom: it is a
genuine analytic/degree input that `FullKummerRemainderTwo` does not
supply. -/

/-- **Axis main term (named, open).**  For every `ε > 0` and every large
enough cutoff `y₁`, the two axis Chebotarev means sum to at most `ε·π(X)`
over the level range.  Mathematically this is the summability
`∑_{ℓ} 1/[K2MN ℓ 1 k] + 1/[K2MN 1 ℓ k] ≪ 1/y₁`, which follows from the
degree lower bound `ℓ(ℓ-1) ≤ [K2MN ℓ 1 k : ℚ]` (proved from
`finrank_K2MN_eq_arithTwo240` under `HrAll k`). -/
def AxisMainTermTwo (k : ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ y₀ : ℕ, ∀ y₁ ≥ y₀, ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ (Finset.Icc (y₁ + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
      (ℓ : ℝ) ≤ Real.sqrt X * Real.log X),
      ((Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ) +
       (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)))
    ≤ ε * (Nat.primeCounting X : ℝ)

/-- Telescoping over `Icc`: `∑_{ℓ=a+1}^{b} (g (ℓ-1) - g ℓ) = g a - g b`
for `a ≤ b` (empty at `b = a`, one term at `b = a+1`). -/
theorem sum_Icc_pred_sub (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ ℓ ∈ Finset.Icc (a + 1) b, (g (ℓ - 1) - g ℓ) = g a - g b := by
  induction b, hab using Nat.le_induction with
  | base =>
      rw [Finset.Icc_eq_empty_of_lt (by omega : a < a + 1)]
      simp
  | succ b hb ih =>
      rw [Finset.sum_Icc_succ_top (by omega : a + 1 ≤ b + 1), ih]
      simp only [Nat.add_sub_cancel]
      ring

/-- The odd part of an odd number is the number itself. -/
theorem oddPart_eq_self_of_odd {n : ℕ} (hn : Odd n) : oddPart n = n := by
  have h2 : ¬ 2 ∣ n := by
    rw [← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.mpr hn
  have h := two_pow_mul_oddPart (n := n)
  rw [Nat.factorization_eq_zero_of_not_dvd h2, pow_zero, one_mul] at h
  exact h

/-- The odd part of `1` is `1`. -/
theorem oddPart_one : oddPart 1 = 1 := by
  simp [oddPart]

/-- **The axis main term from `HrAll k`** (the named input `AxisMainTermTwo`
is provable under `HrAll`): for an odd prime `ℓ`, the Phase 240 degree formula
`finrank_K2MN_eq_arithTwo240` gives
`[K2MN ℓ 1 k : ℚ] = [K2MN 1 ℓ k : ℚ] = ℓ(ℓ−1)` (the odd-odd branch of
`d2arithTwo`, `oddPart ℓ = ℓ`, `φ(ℓ) = ℓ−1`), so the two axis Chebotarev means
sum to at most `π(X)·∑_{ℓ>y₁} 2/(ℓ(ℓ−1)) ≤ π(X)·2/y₁ ≤ ε·π(X)` once
`y₁ ≥ 2/ε`. -/
theorem axisMainTermTwo_of_hrAll {k : ℤ} (h : HrAll k) : AxisMainTermTwo k := by
  intro ε hε
  -- `k ≠ 0`: at `k = 0` the `hr` control fails for every odd prime `q`
  have hk0 : k ≠ 0 := by
    intro hk
    obtain ⟨r₀, -, -, hr⟩ := h 3 (by norm_num) (by norm_num)
    refine hr ?_
    rw [hk]
    simp [padicValRat.zero]
  -- choose `N` with `2/N ≤ ε`
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_trans (div_pos two_pos hε) hN
  have hNε : 2 / (N : ℝ) ≤ ε := by
    rw [div_le_iff₀ hNpos]
    rw [div_lt_iff₀ hε] at hN
    linarith
  refine ⟨max N 2, fun y₁ hy₁ => ⟨0, fun X _ => ?_⟩⟩
  have hy₁N : N ≤ y₁ := le_trans (le_max_left _ _) hy₁
  have hy₁2 : 2 ≤ y₁ := le_trans (le_max_right _ _) hy₁
  have hy₁pos : (0 : ℝ) < (y₁ : ℝ) := by exact_mod_cast (by omega : 0 < y₁)
  have hNy : (N : ℝ) ≤ (y₁ : ℝ) := by exact_mod_cast hy₁N
  have hy₁ε : 2 / (y₁ : ℝ) ≤ ε :=
    le_trans (div_le_div_of_nonneg_left (by norm_num) hNpos hNy) hNε
  have hπnn : (0 : ℝ) ≤ (Nat.primeCounting X : ℝ) := Nat.cast_nonneg _
  set S : Finset ℕ := (Finset.Icc (y₁ + 1) X).filter (fun ℓ : ℕ =>
    ℓ.Prime ∧ (ℓ : ℝ) ≤ Real.sqrt X * Real.log X) with hSdef
  -- degrees on the axes: `[K2MN ℓ 1 k] = [K2MN 1 ℓ k] = ℓ(ℓ-1)`
  have hdeg : ∀ ℓ ∈ S, Module.finrank ℚ (K2MN ℓ 1 k) = ℓ * (ℓ - 1) ∧
      Module.finrank ℚ (K2MN 1 ℓ k) = ℓ * (ℓ - 1) := by
    intro ℓ hℓ
    have hℓ' : ℓ ∈ (Finset.Icc (y₁ + 1) X).filter (fun ℓ : ℕ =>
        ℓ.Prime ∧ (ℓ : ℝ) ≤ Real.sqrt X * Real.log X) := by
      rwa [hSdef] at hℓ
    obtain ⟨hℓIcc, hℓprime, -⟩ := Finset.mem_filter.mp hℓ'
    have hℓ3 : 3 ≤ ℓ := by
      have := (Finset.mem_Icc.mp hℓIcc).1
      omega
    have hℓ0 : ℓ ≠ 0 := by omega
    have hℓ2 : ℓ ≠ 2 := by omega
    have h2l : ¬ 2 ∣ ℓ := by
      intro hd
      rcases (Nat.dvd_prime hℓprime).mp hd with h1 | hp
      · norm_num at h1
      · exact hℓ2 hp.symm
    have hsq : Squarefree ℓ := hℓprime.squarefree
    have hoddPart : oddPart ℓ = ℓ := oddPart_eq_self_of_odd (hℓprime.odd_of_ne_two hℓ2)
    have htot : ℓ.totient = ℓ - 1 := Nat.totient_prime hℓprime
    constructor
    · letI : NumberField (Fcyc2 ℓ 1 k) := numberField_fcyc2 hℓ0 (by norm_num) k
      letI : NumberField (K2MN ℓ 1 k) := numberField_K2MN hℓ0 (by norm_num) hk0
      have hfr := finrank_K2MN_eq_arithTwo240 hℓ0 (by norm_num) hsq squarefree_one hk0
        (hr_of_HrAll h ℓ 1)
      rw [d2arithTwo_odd_odd h2l (by norm_num : ¬ 2 ∣ 1), mul_one, Nat.lcm_one_right,
        Nat.gcd_one_right, htot, hoddPart, oddPart_one] at hfr
      rw [hfr, Nat.mul_one]
      exact Nat.mul_comm _ _
    · letI : NumberField (Fcyc2 1 ℓ k) := numberField_fcyc2 (by norm_num) hℓ0 k
      letI : NumberField (K2MN 1 ℓ k) := numberField_K2MN (by norm_num) hℓ0 hk0
      have hfr := finrank_K2MN_eq_arithTwo240 (by norm_num) hℓ0 squarefree_one hsq hk0
        (hr_of_HrAll h 1 ℓ)
      rw [d2arithTwo_odd_odd (by norm_num : ¬ 2 ∣ 1) h2l, mul_one, Nat.lcm_one_left,
        Nat.gcd_one_left, htot, hoddPart, oddPart_one] at hfr
      rw [hfr, Nat.mul_one]
      exact Nat.mul_comm _ _
  -- termwise comparison with `π · 2/(ℓ(ℓ-1))`
  have hterm : ∀ ℓ ∈ S,
      ((Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ) +
        (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)) ≤
      (Nat.primeCounting X : ℝ) * (2 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) := by
    intro ℓ hℓ
    obtain ⟨hfa, hfb⟩ := hdeg ℓ hℓ
    have hℓ' : ℓ ∈ (Finset.Icc (y₁ + 1) X).filter (fun ℓ : ℕ =>
        ℓ.Prime ∧ (ℓ : ℝ) ≤ Real.sqrt X * Real.log X) := by
      rwa [hSdef] at hℓ
    have hℓ3 : 3 ≤ ℓ := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ').1).1
      omega
    have hℓR : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 2 ≤ ℓ)
    have hd : (0 : ℝ) < (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by nlinarith
    have hdne : (ℓ : ℝ) * ((ℓ : ℝ) - 1) ≠ 0 := ne_of_gt hd
    have hcast : ((ℓ * (ℓ - 1) : ℕ) : ℝ) = (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
    rw [hfa, hfb, hcast]
    have hkey : (Nat.primeCounting X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) +
        (Nat.primeCounting X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) =
        (Nat.primeCounting X : ℝ) * (2 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) := by
      field_simp
      ring
    exact hkey.le
  have hsum : (∑ ℓ ∈ S,
      ((Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ) +
        (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ))) ≤
      (Nat.primeCounting X : ℝ) * (∑ ℓ ∈ S, 2 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  -- telescoping sum bound `∑_{ℓ>y₁} 2/(ℓ(ℓ-1)) ≤ 2/y₁`
  have htel : (∑ ℓ ∈ S, 2 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) ≤ 2 / (y₁ : ℝ) := by
    have hSsub : S ⊆ Finset.Icc (y₁ + 1) X := by
      rw [hSdef]
      exact Finset.filter_subset _ _
    have hnn : ∀ ℓ ∈ Finset.Icc (y₁ + 1) X, (0 : ℝ) ≤ 2 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) := by
      intro ℓ hℓ
      have hℓ2 : 2 ≤ ℓ := by
        have := (Finset.mem_Icc.mp hℓ).1
        omega
      have hℓR : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
      apply div_nonneg (by norm_num)
      nlinarith
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSsub fun ℓ hℓ _ => hnn ℓ hℓ) ?_
    by_cases hX : y₁ ≤ X
    · have hteq : (∑ ℓ ∈ Finset.Icc (y₁ + 1) X, 2 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) =
          2 / (y₁ : ℝ) - 2 / (X : ℝ) := by
        have h := sum_Icc_pred_sub (fun t : ℕ => 2 / (t : ℝ)) hX
        rw [← h]
        apply Finset.sum_congr rfl
        intro ℓ hℓ
        have hℓ2 : 2 ≤ ℓ := by
          have := (Finset.mem_Icc.mp hℓ).1
          omega
        have hℓR : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
        have hcast : (((ℓ - 1 : ℕ)) : ℝ) = (ℓ : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
        rw [hcast]
        have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by linarith
        have hℓm1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
        have h1 : (ℓ : ℝ) ≠ 0 := ne_of_gt hℓpos
        have h2 : (ℓ : ℝ) - 1 ≠ 0 := ne_of_gt hℓm1
        field_simp
        ring
      rw [hteq]
      have : (0 : ℝ) ≤ 2 / (X : ℝ) := by positivity
      linarith
    · have hempty : Finset.Icc (y₁ + 1) X = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
      rw [hempty]
      simp only [Finset.sum_empty]
      positivity
  calc
    (∑ ℓ ∈ S,
        ((Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ) +
          (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)))
        ≤ (Nat.primeCounting X : ℝ) * (∑ ℓ ∈ S, 2 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) := hsum
    _ ≤ (Nat.primeCounting X : ℝ) * (2 / (y₁ : ℝ)) :=
        mul_le_mul_of_nonneg_left htel hπnn
    _ ≤ (Nat.primeCounting X : ℝ) * ε := mul_le_mul_of_nonneg_left hy₁ε hπnn
    _ = ε * (Nat.primeCounting X : ℝ) := by ring

/-! ## 6. The corrected sector-density bridge

Port of `sectorGeo230_of_correctedPiConst230` (`Phase230GeoConst.lean:457`)
to base 2: the FinPass margin, the corrected π-unit deviation constant
`cπ < δ/2`, the axis main term, and the large tail give `SectorGeoTwo` along
a geometric subsequence. -/

/-- `∑ f ≤ ∑ g + ∑ |f - g|` (termwise `f ≤ g + |f - g|`). -/
theorem sum_le_sum_add_sum_abs_sub {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ s, f i) ≤ (∑ i ∈ s, g i) + ∑ i ∈ s, |f i - g i| := by
  have h : ∀ i ∈ s, f i ≤ g i + |f i - g i| := fun i _ => by
    have := le_abs_self (f i - g i)
    linarith
  calc ∑ i ∈ s, f i ≤ ∑ i ∈ s, (g i + |f i - g i|) := Finset.sum_le_sum h
    _ = ∑ i ∈ s, g i + ∑ i ∈ s, |f i - g i| := Finset.sum_add_distrib

/-- **Sector density on a geometric subsequence from the corrected
π-unit constant below `δ/2`** (base-2 port of
`sectorGeo230_of_correctedPiConst230`): given the FinPass margin
`(δ/2)·π(X) ≤ finPass`, the axis main term, and
`CorrectedGeoPiConstAtTwo k cπ` with `0 ≤ cπ < δ/2`, the sector count is
`≥ (slack/4)·π(X)` along a geometric subsequence, `slack = δ/2 - cπ`.
Proof: `finPass ≤ sector + Σ level counts + large bad`; the level counts
are at most (means + deviations), the means are `≤ η·π`, the deviations
`≤ cπ·π`, the large tail `≤ η·π`, and
`δ/2 - cπ - 2η = slack/2 ≥ slack/4`. -/
theorem sectorGeoTwo_of_correctedPiConstTwo {k : ℤ} {δ cπ : ℝ}
    (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    (hδ : 0 < δ) (hcnn : 0 ≤ cπ) (hcδ : cπ < δ / 2)
    (hfinLB : ∃ y₀s : ℕ, 1 ≤ y₀s ∧ ∀ y₁ ≥ y₀s, ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (δ / 2) * (Nat.primeCounting X : ℝ) ≤ ((finPassTwo k X y₁).card : ℝ))
    (hMain : AxisMainTermTwo k)
    (hCorr : CorrectedGeoPiConstAtTwo k cπ) :
    SectorGeoTwo k := by
  classical
  obtain ⟨y₀s, hy₀s1, hfinLB'⟩ := hfinLB
  obtain ⟨Y, R, j₁, hY, hR, hCorrB⟩ := hCorr
  set slack : ℝ := δ / 2 - cπ with hslackdef
  have hslack : 0 < slack := by rw [hslackdef]; linarith
  set η : ℝ := slack / 4 with hηdef
  have hη : 0 < η := by rw [hηdef]; linarith
  obtain ⟨y₀M, hy₀M⟩ := hMain η hη
  obtain ⟨X₀L, hLarge⟩ := (LargeTailHypTwo_of_ne hk1 hkm1) η hη
  set y₁ : ℕ := max (max y₀s y₀M) 2 with hy₁def
  have hy₁s : y₀s ≤ y₁ := by rw [hy₁def]; omega
  have hy₁M : y₀M ≤ y₁ := by rw [hy₁def]; omega
  have hy₁2 : 2 ≤ y₁ := by rw [hy₁def]; omega
  obtain ⟨X₀fin, hfin⟩ := hfinLB' y₁ hy₁s
  obtain ⟨X₀M, hM⟩ := hy₀M y₁ hy₁M
  obtain ⟨Xπ, hπ⟩ := primeCounting_bounds_eventually
  obtain ⟨j₂, hj₂⟩ := geo_eventually_ge228 hY hR
    (max (max X₀fin X₀M) (max X₀L (max Xπ 3)))
  refine ⟨slack / 4, by linarith, Y, R, max j₁ j₂, hY, hR, fun j hj => ?_⟩
  have hj₁ : j₁ ≤ j := le_trans (le_max_left _ _) hj
  have hj₂' : j₂ ≤ j := le_trans (le_max_right _ _) hj
  set X : ℕ := Y * R ^ j with hXdef
  have hMX : max (max X₀fin X₀M) (max X₀L (max Xπ 3)) ≤ X := hj₂ j hj₂'
  have hXfin : X₀fin ≤ X :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hMX)
  have hXM : X₀M ≤ X :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hMX)
  have hXL : X₀L ≤ X :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hMX)
  have hXπ : Xπ ≤ X :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hMX))
  have hX3 : 3 ≤ X :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hMX))
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hπnn : (0 : ℝ) ≤ (Nat.primeCounting X : ℝ) := Nat.cast_nonneg _
  have hπXle : (X : ℝ) / (2 * Real.log (X : ℝ)) ≤ (Nat.primeCounting X : ℝ) :=
    (hπ X hXπ).1
  set S : Finset ℕ := (Finset.Icc (y₁ + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
    (ℓ : ℝ) ≤ Real.sqrt X * Real.log X) with hSdef
  have hSsub : S ⊆ levelRangeTwo X := by
    intro ℓ hℓ
    rw [hSdef, Finset.mem_filter, Finset.mem_Icc] at hℓ
    obtain ⟨⟨hℓge, hℓX⟩, hℓprime, hℓZ⟩ := hℓ
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hℓX⟩, hℓprime, hℓZ⟩
  -- split the corrected deviation
  have hsplit : sectorDevTwo k X =
      (∑ ℓ ∈ levelRangeTwo X, kummerSignedDevTwo k X ℓ) +
      ((∑ ℓ ∈ levelRangeTwo X,
          |(levelCountTwo k X ℓ 1 : ℝ) -
            (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)|) +
        (∑ ℓ ∈ levelRangeTwo X,
          |(levelCountTwo k X 1 ℓ : ℝ) -
            (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|)) := by
    unfold sectorDevTwo
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, add_assoc]
  set D : ℝ := ∑ ℓ ∈ levelRangeTwo X, kummerSignedDevTwo k X ℓ with hDdef
  set Ax : ℝ := ∑ ℓ ∈ levelRangeTwo X,
    |(levelCountTwo k X ℓ 1 : ℝ) -
      (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| with hAxdef
  set Ak : ℝ := ∑ ℓ ∈ levelRangeTwo X,
    |(levelCountTwo k X 1 ℓ : ℝ) -
      (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)| with hAkdef
  have hcorr : D + (Ax + Ak) ≤ cπ * (Nat.primeCounting X : ℝ) := by
    have h := hCorrB j hj₁
    rwa [hsplit, hDdef, hAxdef, hAkdef] at h
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hAx0 : 0 ≤ Ax := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hAk0 : 0 ≤ Ak := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hD : D ≤ cπ * (Nat.primeCounting X : ℝ) := by linarith
  have hAxAk : Ax + Ak ≤ cπ * (Nat.primeCounting X : ℝ) := by linarith
  have hSdiag : (∑ ℓ ∈ S, kummerSignedDevTwo k X ℓ) ≤ D :=
    Finset.sum_le_sum_of_subset_of_nonneg hSsub (fun _ _ _ => abs_nonneg _)
  have hSax : (∑ ℓ ∈ S,
      |(levelCountTwo k X ℓ 1 : ℝ) -
        (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)|) ≤ Ax :=
    Finset.sum_le_sum_of_subset_of_nonneg hSsub (fun _ _ _ => abs_nonneg _)
  have hSak : (∑ ℓ ∈ S,
      |(levelCountTwo k X 1 ℓ : ℝ) -
        (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|) ≤ Ak :=
    Finset.sum_le_sum_of_subset_of_nonneg hSsub (fun _ _ _ => abs_nonneg _)
  have hmean : (∑ ℓ ∈ S,
      ((Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ) +
       (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ))) ≤
      η * (Nat.primeCounting X : ℝ) := hM X hXM
  have hlargeX : ((largeBadSetTwo k X).card : ℝ) ≤ η * (Nat.primeCounting X : ℝ) :=
    hLarge X hXL
  -- per-level bound
  have hper : ∀ ℓ ∈ S,
      ((levelCountTwo k X ℓ 1 : ℝ) + (levelCountTwo k X 1 ℓ : ℝ)) ≤
      (((Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ) +
        (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)) +
       (|(levelCountTwo k X ℓ 1 : ℝ) -
          (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
        |(levelCountTwo k X 1 ℓ : ℝ) -
          (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|)) := by
    intro ℓ _
    have h1 := le_abs_self ((levelCountTwo k X ℓ 1 : ℝ) -
      (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ))
    have h2 := le_abs_self ((levelCountTwo k X 1 ℓ : ℝ) -
      (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ))
    linarith
  have hsumLC : (∑ ℓ ∈ S,
      ((levelCountTwo k X ℓ 1 : ℝ) + (levelCountTwo k X 1 ℓ : ℝ))) ≤
      η * (Nat.primeCounting X : ℝ) + cπ * (Nat.primeCounting X : ℝ) := by
    have h1 : (∑ ℓ ∈ S,
        ((levelCountTwo k X ℓ 1 : ℝ) + (levelCountTwo k X 1 ℓ : ℝ))) ≤
        (∑ ℓ ∈ S,
          ((Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ) +
           (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ))) +
        (∑ ℓ ∈ S,
          (|(levelCountTwo k X ℓ 1 : ℝ) -
              (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
            |(levelCountTwo k X 1 ℓ : ℝ) -
              (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|)) := by
      calc (∑ ℓ ∈ S,
            ((levelCountTwo k X ℓ 1 : ℝ) + (levelCountTwo k X 1 ℓ : ℝ)))
          ≤ ∑ ℓ ∈ S,
              (((Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ) +
                (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)) +
               (|(levelCountTwo k X ℓ 1 : ℝ) -
                  (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
                |(levelCountTwo k X 1 ℓ : ℝ) -
                  (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|)) :=
            Finset.sum_le_sum hper
        _ = (∑ ℓ ∈ S,
              ((Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ) +
               (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ))) +
            (∑ ℓ ∈ S,
              (|(levelCountTwo k X ℓ 1 : ℝ) -
                  (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
                |(levelCountTwo k X 1 ℓ : ℝ) -
                  (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|)) :=
            Finset.sum_add_distrib
    have h2 : (∑ ℓ ∈ S,
          (|(levelCountTwo k X ℓ 1 : ℝ) -
              (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
            |(levelCountTwo k X 1 ℓ : ℝ) -
              (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|)) =
        (∑ ℓ ∈ S,
          |(levelCountTwo k X ℓ 1 : ℝ) -
            (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)|) +
        (∑ ℓ ∈ S,
          |(levelCountTwo k X 1 ℓ : ℝ) -
            (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|) :=
      Finset.sum_add_distrib
    have h3 : (∑ ℓ ∈ S,
          |(levelCountTwo k X ℓ 1 : ℝ) -
            (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)|) +
        (∑ ℓ ∈ S,
          |(levelCountTwo k X 1 ℓ : ℝ) -
            (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|) ≤
        cπ * (Nat.primeCounting X : ℝ) := by
      linarith [hSax, hSak, hAxAk]
    linarith [h1, h2, h3, hmean]
  have hfinX := hfin X hXfin
  have hbound := finPass_card_le_levelCount_two k X y₁
  have hδ2 : δ / 2 = slack + cπ := by rw [hslackdef]; ring
  rw [hηdef] at hsumLC hlargeX
  rw [hδ2] at hfinX
  have hSge : (slack / 4) * (Nat.primeCounting X : ℝ) ≤ ((sectorLeTwo k X).card : ℝ) := by
    linarith [hfinX, hbound, hsumLC, hlargeX]
  exact hSge

/-! ## 7. The corrected bridge `249`, and why the old statement is not provable

The old `SectorDensityBridgeTwo` (`Phase240TerminalTwo.lean:588`) is
`KummerSignedRemainderTwo k → FinPassLowerBoundTwo k → SectorGeoTwo k`.
Both intermediate arrows are unprovable:

* `KummerSignedRemainderTwo → FinPassLowerBoundTwo`: a remainder is an
  **upper** bound on a deviation, `FinPassLowerBoundTwo` is a **lower**
  bound on `(finPassTwo k X y₁).card`; nothing relates them (at `k = 1` the
  remainder is about diagonal level counts while `FinPassLowerBoundTwo 1`
  is a statement about all odd primes).
* `FinPassLowerBoundTwo → SectorGeoTwo`: `sectorLeTwo k X ⊆ finPassTwo k X y₀`
  for every `y₀` (a sector prime has no bad level at all), so a positive
  lower bound for finPass says nothing about the sector; at `k = 1` the
  sector is empty (`admissibleTwoPrimes 1` forces `orderOf (1 : ZMod p) =
  orderOf (2 : ZMod p)`, hence `orderOf (2 : ZMod p) = 1` and `p ∣ 1`,
  contradicting `2 < p`) while `finPassTwo 1 X 1` is the set of odd primes.

The two arrows are recorded below as named `Prop`s (never as axioms), and
the corrected bridge `sectorDensityBridgeTwo_corrected249` replaces them by
the single correct theorem `FullKummerRemainderTwo → FinPassLowerBoundTwo →
AxisMainTermTwo → SectorGeoTwo`. -/

/-- The literal arrow `FullKummerRemainderTwo k → FinPassLowerBoundTwo k`
requested by the plan.  Not provable (see the section docstring); recorded as
a named `Prop`, never as an axiom. -/
def FullKummerRemainderTwo_to_FinPassLowerBoundTwo (k : ℤ) : Prop :=
  FullKummerRemainderTwo k → FinPassLowerBoundTwo k

/-- The literal arrow `FinPassLowerBoundTwo k → SectorGeoTwo k` requested by
the plan.  Not provable (see the section docstring); recorded as a named
`Prop`, never as an axiom. -/
def FinPassLowerBoundTwo_to_SectorGeoTwo (k : ℤ) : Prop :=
  FinPassLowerBoundTwo k → SectorGeoTwo k

/-- **The corrected base-2 sector–density bridge (Phase 249)**: the full
Kummer remainder (diagonal + axes), the FinPass margin, and the axis main
term imply the sector density along a geometric subsequence, for
`k ∉ {1, -1}`.  This is the honest replacement for the unprovable
`SectorDensityBridgeTwo`. -/
theorem sectorDensityBridgeTwo_corrected249 {k : ℤ}
    (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    (hK : FullKummerRemainderTwo k) (hF : FinPassLowerBoundTwo k)
    (hMain : AxisMainTermTwo k) : SectorGeoTwo k := by
  obtain ⟨δ, hδ, y₀s, hy₀s, hfin⟩ := hF
  have hcnn : (0 : ℝ) ≤ δ / 4 := by linarith
  have hcδ : δ / 4 < δ / 2 := by linarith
  obtain ⟨Y, R, j₀, hY, hR, hcorr⟩ :=
    correctedGeoPiConstTwo_of_fullKummerRemainderTwo hK (by linarith : (0 : ℝ) < δ / 4)
  exact sectorGeoTwo_of_correctedPiConstTwo hk1 hkm1 hδ hcnn hcδ ⟨y₀s, hy₀s, hfin⟩
    hMain ⟨Y, R, j₀, hY, hR, hcorr⟩

end ProofGen.Erdos479
