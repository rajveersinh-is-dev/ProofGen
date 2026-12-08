module

public import ProofGen.Erdos479.Phase41UB

/-!
# Erdős Problem 479: Phase 42 — Unconditional Large-Level Tail Bound

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

**Theorem (proved).** `LargeTailHypFour k` holds for every `k ∉ {1, -1}`,
by elementary divisor counting: a prime in `largeBadSetFour` has
`ord_p(4)` or `ord_p(k)` below `√X/(2 log X)`, and
`#{p ≤ X : 1 ≤ ord_p(a) ≤ Y} ≤ Σ_{d≤Y} ω(a^d−1) ≤ Σ_{d≤Y} d·log₂(|a|+1)
≪_a Y² = O(X/log²X) = o(π(X))`.
The exceptions are sharp: for k=1 (resp. k=−1) the bad-k conditions hold
at a positive-density set of levels, so the large tail does **not**
vanish (Phase 42 S1).

**Corollary.** `SectorUBHypFour` may drop its `LargeTailHypFour`
component for `k ∉ {1,-1}` (`SectorUBHypFour'` package + derivation).
One of the three UB inputs is thereby eliminated unconditionally.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- #{prime factors of N} ≤ log₂ N: distinct primes ≥2, product divides N. -/
theorem card_primeFactors_le_log2 {N : ℕ} (hN : 1 ≤ N) :
    N.primeFactors.card ≤ Nat.log 2 N := by
  have hprod_le : (2 : ℕ) ^ N.primeFactors.card ≤
      ∏ p ∈ N.primeFactors, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' (fun i hi => (Nat.prime_of_mem_primeFactors hi).two_le)
  have hprod_dvd : ∏ p ∈ N.primeFactors, p ≤ N :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
  exact Nat.le_log_of_pow_le (by norm_num) (le_trans hprod_le hprod_dvd)

/-- `log₂(x^d) ≤ d·(log₂ x + 1)`. -/
theorem log2_pow_le (x d : ℕ) : Nat.log 2 (x ^ d) ≤ d * (Nat.log 2 x + 1) := by
  by_cases hd : d = 0
  · subst hd
    simp
  · by_cases hx : x = 0
    · subst hx
      simp [zero_pow hd]
    · by_contra hcon
      push Not at hcon
      have h1 : x < 2 ^ (Nat.log 2 x + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) x
      have h2 : x ^ d < (2 ^ (Nat.log 2 x + 1)) ^ d :=
        pow_lt_pow_left₀ h1 (Nat.zero_le x) (by omega)
      rw [← pow_mul, mul_comm (Nat.log 2 x + 1) d] at h2
      have h3 : (2 : ℕ) ^ (d * (Nat.log 2 x + 1)) ≤ x ^ d :=
        le_trans (Nat.pow_le_pow_right (show (1 : ℕ) ≤ 2 by norm_num) hcon.le)
          (Nat.pow_log_le_self 2 (pow_pos (Nat.pos_of_ne_zero hx) d).ne')
      omega

/-- `|(a^d - 1)| ≤ (|a|+1)^d` in natAbs, for d≥1. -/
theorem natAbs_pow_sub_one_le (a : ℤ) {d : ℕ} (hd : 1 ≤ d) :
    (a ^ d - 1).natAbs ≤ (a.natAbs + 1) ^ d := by
  have h1 : (a ^ d - 1).natAbs ≤ a.natAbs ^ d + 1 := by
    have h2 : (a ^ d - 1).natAbs ≤ (a ^ d).natAbs + (1 : ℤ).natAbs := by
      rw [show a ^ d - 1 = a ^ d + (-1 : ℤ) from by ring]
      exact Int.natAbs_add_le _ _
    rwa [Int.natAbs_pow] at h2
  have haux : ∀ n ≥ 1, a.natAbs ^ n + 1 ≤ (a.natAbs + 1) ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [pow_succ, pow_succ]
      refine le_trans ?_ (Nat.mul_le_mul_right _ ih)
      rw [show (a.natAbs ^ n + 1) * (a.natAbs + 1) =
        a.natAbs ^ n * a.natAbs + (a.natAbs ^ n + a.natAbs + 1) from by ring]
      omega
  exact le_trans h1 (haux d hd)

/-- `a ≠ ±1 ⟹ a^d ≠ 1` for d≥1 (so `a^d - 1 ≠ 0`). -/
theorem pow_ne_one_of_ne {a : ℤ} (ha1 : a ≠ 1) (ham1 : a ≠ -1) {d : ℕ} (hd : 1 ≤ d) :
    a ^ d - 1 ≠ 0 := by
  intro h
  have hpow : a ^ d = 1 := by linarith [h]
  by_cases ha0 : a = 0
  · rw [ha0, zero_pow (by omega : d ≠ 0)] at hpow
    exact one_ne_zero hpow.symm
  · have habs : 2 ≤ a.natAbs := by
      have h1 : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha0
      have h2 : a.natAbs ≠ 1 := by
        intro h2
        rcases Int.natAbs_eq_iff.mp h2 with h | h
        · exact ha1 h
        · exact ham1 h
      omega
    have h3 : (a ^ d).natAbs = 1 := by rw [hpow]; simp
    rw [Int.natAbs_pow] at h3
    have h4 : 2 ^ d ≤ a.natAbs ^ d := Nat.pow_le_pow_left habs d
    have h5 : (2 : ℕ) ^ 1 ≤ 2 ^ d :=
      Nat.pow_le_pow_right (show (1 : ℕ) ≤ 2 by norm_num) hd
    simp only [pow_one] at h5
    omega

/-- Counting primes with bounded multiplicative order (elementary). -/
theorem card_smallOrder_le {a : ℤ}
    (ha : ∀ d ≥ 1, a ^ d - 1 ≠ 0) (X Y : ℕ) :
    (((Finset.Icc 3 X).filter (fun p => p.Prime ∧
      1 ≤ orderOf (a : ZMod p) ∧ orderOf (a : ZMod p) ≤ Y)).card : ℝ) ≤
    (Nat.log 2 (a.natAbs + 1) + 1 : ℝ) * ((Y : ℝ) + 1) ^ 2 := by
  classical
  have hsub : (Finset.Icc 3 X).filter (fun p => p.Prime ∧
        1 ≤ orderOf (a : ZMod p) ∧ orderOf (a : ZMod p) ≤ Y) ⊆
      (Finset.Icc 1 Y).biUnion (fun d => (a ^ d - 1).natAbs.primeFactors) := by
    intro p hp
    obtain ⟨-, hprime, hord1, hordY⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_biUnion.mpr ⟨orderOf (a : ZMod p), ?_, ?_⟩
    · exact Finset.mem_Icc.mpr ⟨hord1, hordY⟩
    · have hpow : (a : ZMod p) ^ (orderOf (a : ZMod p)) = 1 :=
        pow_orderOf_eq_one _
      have hdvdZ : ((p : ℕ) : ℤ) ∣ a ^ orderOf (a : ZMod p) - 1 := by
        have h0 : ((a ^ orderOf (a : ZMod p) - 1 : ℤ) : ZMod p) = 0 := by
          push_cast
          rw [hpow]
          simp
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
      have hdvdN : p ∣ (a ^ orderOf (a : ZMod p) - 1).natAbs := by
        have h1 : ((p : ℕ) : ℤ) ∣ (((a ^ orderOf (a : ZMod p) - 1).natAbs : ℕ) : ℤ) := by
          rw [Int.natCast_natAbs]
          exact (dvd_abs _ _).mpr hdvdZ
        exact Int.natCast_dvd_natCast.mp h1
      exact Nat.mem_primeFactors.mpr
        ⟨hprime, hdvdN, Int.natAbs_ne_zero.mpr (ha _ hord1)⟩
  have hnat : ((Finset.Icc 3 X).filter (fun p => p.Prime ∧
        1 ≤ orderOf (a : ZMod p) ∧ orderOf (a : ZMod p) ≤ Y)).card ≤
      (Nat.log 2 (a.natAbs + 1) + 1) * (Y + 1) ^ 2 := by
    refine le_trans (Finset.card_le_card hsub) ?_
    refine le_trans Finset.card_biUnion_le ?_
    have hterm : ∀ d ∈ Finset.Icc 1 Y,
        ((a ^ d - 1).natAbs.primeFactors).card ≤ d * (Nat.log 2 (a.natAbs + 1) + 1) := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      refine le_trans (card_primeFactors_le_log2
        (Int.natAbs_pos.mpr (ha d hd1))) ?_
      refine le_trans (Nat.log_mono_right (natAbs_pow_sub_one_le a hd1)) ?_
      exact log2_pow_le _ _
    refine le_trans (Finset.sum_le_sum hterm) ?_
    have hsumd : (∑ d ∈ Finset.Icc 1 Y, d * (Nat.log 2 (a.natAbs + 1) + 1)) ≤
        (Nat.log 2 (a.natAbs + 1) + 1) * (Y + 1) ^ 2 := by
      rw [← Finset.sum_mul]
      have hle : (∑ d ∈ Finset.Icc 1 Y, d) ≤ Y * Y := by
        refine le_trans (Finset.sum_le_card_nsmul (Finset.Icc 1 Y) (fun d => d) Y
          (fun d hd => (Finset.mem_Icc.mp hd).2)) ?_
        simp [Nat.card_Icc]
      have hcomm : (∑ d ∈ Finset.Icc 1 Y, d) * (Nat.log 2 (a.natAbs + 1) + 1) ≤
          (Nat.log 2 (a.natAbs + 1) + 1) * (Y + 1) ^ 2 := by
        rw [mul_comm (∑ d ∈ Finset.Icc 1 Y, d) _]
        refine Nat.mul_le_mul_left _ ?_
        refine le_trans hle ?_
        nlinarith [Nat.zero_le Y]
      exact hcomm
    exact hsumd
  have hcast : ((((Finset.Icc 3 X).filter (fun p => p.Prime ∧
        1 ≤ orderOf (a : ZMod p) ∧ orderOf (a : ZMod p) ≤ Y)).card : ℝ)) ≤
      (((Nat.log 2 (a.natAbs + 1) + 1) * (Y + 1) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hcast
  exact hcast

/-- Primes ≤X with `1 ≤ ord_p(a) ≤ Y` (the small-order sets). -/
noncomputable def smallOrderSetFour (a : ℤ) (X Y : ℕ) : Finset ℕ :=
  (Finset.Icc 3 X).filter (fun p => p.Prime ∧
    1 ≤ orderOf (a : ZMod p) ∧ orderOf (a : ZMod p) ≤ Y)

/-- Large bad primes have small order (for 4 or for k). -/
theorem largeBadSetFour_subset {k : ℤ} (X : ℕ)
    (hX3 : 3 ≤ X) :
    largeBadSetFour k X ⊆
      smallOrderSetFour 4 X ⌊Real.sqrt X / (2 * Real.log X)⌋₊ ∪
      smallOrderSetFour k X ⌊Real.sqrt X / (2 * Real.log X)⌋₊ := by
  classical
  intro p hp
  obtain ⟨hpIcc, hprime, ℓ, hℓZ, hℓprime, hℓdvd, hor⟩ :=
    Finset.mem_filter.mp hp
  obtain ⟨hp3, hpX⟩ := Finset.mem_Icc.mp hpIcc
  set t : ℕ := (p - 1) / 2 with htdef
  have ht1 : 1 ≤ t := by omega
  have htX2 : (t : ℝ) ≤ (X : ℝ) / 2 := by
    have h1 : t ≤ X / 2 := Nat.div_le_div_right (by omega : p - 1 ≤ X)
    refine le_trans (show (t : ℝ) ≤ ((X / 2 : ℕ) : ℝ) by exact_mod_cast h1) ?_
    exact Nat.cast_div_le
  have hlogpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hsqrtpos : 0 < Real.sqrt (X : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < X))
  have hZpos : 0 < Real.sqrt (X : ℝ) * Real.log (X : ℝ) := mul_pos hsqrtpos hlogpos
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓprime.pos
  have htℓ : 1 ≤ t / ℓ :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hℓdvd) hℓprime.pos
  have hkey : ∀ (g : ZMod p), g ^ (t / ℓ) = 1 →
      1 ≤ orderOf g ∧ orderOf g ≤ ⌊Real.sqrt X / (2 * Real.log X)⌋₊ := by
    intro g hg
    have hdvd : orderOf g ∣ t / ℓ := orderOf_dvd_iff_pow_eq_one.mpr hg
    refine ⟨Nat.pos_of_dvd_of_pos hdvd htℓ, ?_⟩
    apply Nat.le_floor
    have h1 : (orderOf g : ℝ) ≤ ((t / ℓ : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_of_dvd htℓ hdvd
    refine le_trans h1 ?_
    refine le_trans Nat.cast_div_le ?_
    have hid : ((X : ℝ) / 2) / (Real.sqrt X * Real.log X) =
        Real.sqrt X / (2 * Real.log X) := by
      have h1 : (X : ℝ) = Real.sqrt X * Real.sqrt X :=
        (Real.mul_self_sqrt (Nat.cast_nonneg X)).symm
      have h2 : Real.sqrt (X : ℝ) ≠ 0 := ne_of_gt hsqrtpos
      have h3 : Real.log (X : ℝ) ≠ 0 := ne_of_gt hlogpos
      rw [h1]
      field_simp
      rw [Real.sqrt_sq (Real.sqrt_nonneg (X : ℝ))]
    have h2 : (t : ℝ) / (ℓ : ℝ) ≤ ((X : ℝ) / 2) / (Real.sqrt X * Real.log X) := by
      have h3 : (ℓ : ℝ)⁻¹ ≤ (Real.sqrt X * Real.log X)⁻¹ :=
        inv_anti₀ hZpos hℓZ.le
      have h4 : (t : ℝ) / (ℓ : ℝ) = (t : ℝ) * (ℓ : ℝ)⁻¹ := div_eq_mul_inv _ _
      have h5 : ((X : ℝ) / 2) / (Real.sqrt X * Real.log X) =
          ((X : ℝ) / 2) * (Real.sqrt X * Real.log X)⁻¹ := div_eq_mul_inv _ _
      rw [h4, h5]
      exact mul_le_mul htX2 h3 (inv_nonneg.mpr hℓpos.le) (by positivity)
    exact le_trans h2 hid.le
  rcases hor with h4 | hk
  · refine Finset.mem_union_left _ ?_
    have h4eq : ((4 : ℤ) : ZMod p) = 4 := by simp
    obtain ⟨hord1, hordY⟩ := hkey (4 : ZMod p) h4
    exact Finset.mem_filter.mpr ⟨hpIcc, hprime, by rw [h4eq]; exact hord1, by rw [h4eq]; exact hordY⟩
  · refine Finset.mem_union_right _ ?_
    obtain ⟨hord1, hordY⟩ := hkey (k : ZMod p) hk
    exact Finset.mem_filter.mpr ⟨hpIcc, hprime, hord1, hordY⟩

/-- **Large tail vanishes unconditionally for k ∉ {1, -1}.** -/
theorem LargeTailHypFour_of_ne {k : ℤ} (hk1 : k ≠ 1) (hkm1 : k ≠ -1) :
    LargeTailHypFour k := by
  classical
  intro ε hε
  set L₁ : ℝ := ((Nat.log 2 5 + Nat.log 2 (k.natAbs + 1) + 1 : ℕ) : ℝ) with hL1def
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
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.1 hinv) (ε / (4 * L₁)) (by positivity)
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
  have hinvX : (Real.log (X : ℝ))⁻¹ < ε / (4 * L₁) := by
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
  set Yv : ℕ := ⌊Real.sqrt X / (2 * Real.log X)⌋₊ with hYdef
  have hYbound : (Yv : ℝ) ≤ Real.sqrt X / (2 * Real.log X) := by
    rw [hYdef]
    exact Nat.floor_le (div_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num) hlogpos.le))
  have hcard4 : ((smallOrderSetFour 4 X Yv).card : ℝ) ≤ L₁ * ((Yv : ℝ) + 1) ^ 2 := by
    have h := card_smallOrder_le (a := (4 : ℤ))
      (fun d hd => pow_ne_one_of_ne (by norm_num) (by norm_num) hd) X Yv
    have hL : ((Nat.log 2 ((4 : ℤ).natAbs + 1) + 1 : ℕ) : ℝ) ≤ L₁ := by
      rw [hL1def]
      have e1 : (4 : ℤ).natAbs = 4 := by decide
      rw [e1]
      push_cast
      have hnn : (0 : ℝ) ≤ (Nat.log 2 (k.natAbs + 1) : ℝ) := Nat.cast_nonneg _
      linarith
    refine le_trans h ?_
    have hcast : (((Nat.log 2 ((4 : ℤ).natAbs + 1) + 1 : ℕ) : ℝ)) *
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
      have hnn : (0 : ℝ) ≤ (Nat.log 2 5 : ℝ) := Nat.cast_nonneg _
      linarith
    refine le_trans h ?_
    have hcast : (((Nat.log 2 (k.natAbs + 1) + 1 : ℕ) : ℝ)) *
        ((Yv : ℝ) + 1) ^ 2 ≤ L₁ * ((Yv : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right hL (by positivity)
    convert hcast using 2
    push_cast
    ring_nf
  have hlarge : ((largeBadSetFour k X).card : ℝ) ≤
      2 * L₁ * ((Yv : ℝ) + 1) ^ 2 := by
    have hnat : (largeBadSetFour k X).card ≤
        (smallOrderSetFour 4 X Yv).card + (smallOrderSetFour k X Yv).card :=
      le_trans (Finset.card_le_card (largeBadSetFour_subset X hX3))
        (Finset.card_union_le _ _)
    have hcast : ((largeBadSetFour k X).card : ℝ) ≤
        ((smallOrderSetFour 4 X Yv).card : ℝ) +
        ((smallOrderSetFour k X Yv).card : ℝ) := by
      exact_mod_cast hnat
    linarith [hcast, hcard4, hcardk]
  have hexp : ((Yv : ℝ) + 1) ^ 2 ≤ (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2) + 2 := by
    have h1 : ((Yv : ℝ) + 1) ^ 2 ≤
        (Real.sqrt X / (2 * Real.log X) + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith [hYbound]) 2
    refine le_trans h1 ?_
    have hsq : (Real.sqrt X / (2 * Real.log (X : ℝ))) ^ 2 =
        (X : ℝ) / (4 * (Real.log (X : ℝ)) ^ 2) := by
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg X)]
      congr 1
      ring
    have hexp2 : (Real.sqrt X / (2 * Real.log (X : ℝ)) + 1) ^ 2 ≤
        2 * (Real.sqrt X / (2 * Real.log (X : ℝ))) ^ 2 + 2 := by
      nlinarith [sq_nonneg (Real.sqrt X / (2 * Real.log (X : ℝ)) - 1)]
    rw [hsq] at hexp2
    have hlogne : Real.log (X : ℝ) ≠ 0 := ne_of_gt hlogpos
    have htmp : (2 : ℝ) * ((X : ℝ) / (4 * (Real.log (X : ℝ)) ^ 2)) =
        (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2) := by
      field_simp
      ring
    linarith [hexp2, htmp]
  have hsumle : 2 * L₁ / Real.log (X : ℝ) + 8 * L₁ * (Real.log (X : ℝ) / (X : ℝ)) ≤ ε := by
    have hA : 2 * L₁ / Real.log (X : ℝ) < ε / 2 := by
      have h1 : 2 * L₁ * (Real.log (X : ℝ))⁻¹ < 2 * L₁ * (ε / (4 * L₁)) :=
        mul_lt_mul_of_pos_left hinvX (by positivity)
      have h2 : (2 : ℝ) * L₁ * (ε / (4 * L₁)) = ε / 2 := by
        field_simp
        ring
      have h3 : 2 * L₁ / Real.log (X : ℝ) = 2 * L₁ * (Real.log (X : ℝ))⁻¹ :=
        div_eq_mul_inv _ _
      linarith [h1, h2, h3.ge]
    have hB : 8 * L₁ * (Real.log (X : ℝ) / (X : ℝ)) < ε / 2 := by
      have h1 : 8 * L₁ * (Real.log (X : ℝ) / (X : ℝ)) < 8 * L₁ * (ε / (16 * L₁)) :=
        mul_lt_mul_of_pos_left hdivX (by positivity)
      have h2 : (8 : ℝ) * L₁ * (ε / (16 * L₁)) = ε / 2 := by
        have h8 : ((8 : ℝ) * L₁) ≠ 0 := ne_of_gt (mul_pos (by norm_num) hL₁pos)
        field_simp [hL₁ne, h8]
        ring
      linarith [h1, h2.le]
    linarith [hA.le, hB.le]
  have hid : 2 * L₁ * ((X : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2) + 2) =
      ((X : ℝ) / (2 * Real.log (X : ℝ))) *
        (2 * L₁ / Real.log (X : ℝ) + 8 * L₁ * (Real.log (X : ℝ) / (X : ℝ))) := by
    have hne1 : Real.log (X : ℝ) ≠ 0 := ne_of_gt hlogpos
    have hne2 : (X : ℝ) ≠ 0 := ne_of_gt hXposR
    field_simp
    ring
  calc ((largeBadSetFour k X).card : ℝ) ≤ 2 * L₁ * ((Yv : ℝ) + 1) ^ 2 := hlarge
    _ ≤ 2 * L₁ * ((X : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2) + 2) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = ((X : ℝ) / (2 * Real.log (X : ℝ))) *
        (2 * L₁ / Real.log (X : ℝ) + 8 * L₁ * (Real.log (X : ℝ) / (X : ℝ))) := hid
    _ ≤ ((X : ℝ) / (2 * Real.log (X : ℝ))) * ε :=
        mul_le_mul_of_nonneg_left hsumle
          (div_nonneg hXposR.le (by positivity))
    _ ≤ (Nat.primeCounting X : ℝ) * ε :=
        mul_le_mul_of_nonneg_right hπX hε.le
    _ = ε * (Nat.primeCounting X : ℝ) := mul_comm _ _

/-- **UB package without the large tail** (discharged above for k∉{±1}). -/
def SectorUBHypFour' (k : ℤ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ y₀ : ℕ, ∃ C : ℝ, 0 < C ∧ 1 ≤ y₀ ∧ C / (y₀ : ℝ) < δ / 4 ∧
    (∃ X₀ : ℕ, ∀ X ≥ X₀,
      δ * (Nat.primeCounting X : ℝ) ≤ ((finPassFour k X y₀).card : ℝ)) ∧
    (∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ ℓ : ℕ, ℓ.Prime → y₀ < ℓ →
      (ℓ : ℝ) ≤ Real.sqrt X * Real.log X →
      (badFour k X ℓ : ℝ) ≤ C * (Nat.primeCounting X : ℝ) / (ℓ : ℝ) ^ 2)

/-- **Sector density from UB'** (large tail discharged unconditionally). -/
theorem SectorDensityHypFour_of_SectorUBHypFour' {k : ℤ}
    (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (h : SectorUBHypFour' k) :
    SectorDensityHypFour k := by
  obtain ⟨δ, hδ, y₀, C, hC, hy₀, hCδ, hFin, hUB⟩ := h
  exact SectorDensityHypFour_of_SectorUBHypFour
    ⟨δ, hδ, y₀, C, hC, hy₀, hCδ, hFin, hUB,
      LargeTailHypFour_of_ne hk1 hkm1⟩

end ProofGen.Erdos479
