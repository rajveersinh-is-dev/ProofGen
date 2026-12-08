module

public import ProofGen.Erdos479.Phase29QSide

/-!
# Erdős Problem 479: Phase 30 — Small/Large Order Split and Signed Countermodel

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Direct attack on HT-AD by splitting admissible primes at fixed order
threshold `Y` (Phase 30 S2/S3):

- `smallOrdSumFour k Y X`: defect sum over `ordFour p ≤ Y`.
- **Free small part:** for fixed `Y`, `ordFour p ≤ Y` forces
  `p | 4^{ord} − 1`, hence `p ≤ 4^Y` — only finitely many such primes,
  the small sum is bounded in X, hence `o(Main)` given `Main → ∞`
  (`smallOrdHypFour_of_tendsto_mainFour`, proved).
- `LargeOrdHypFour k Y`: the large part is little-o of Main.
  `HTADFour_of_largeOrdHyp`: HT-AD follows — honestly, for fixed Y this
  is a restructuring (all content is in the large part); the moving
  threshold `Y = X^θ` uniformity is where further content would live.
- `signed_not_implies_HTAD_abstract`: the signed ratio condition does not
  imply HT-AD as sequence statements (Main=X, νSum=X/2 countermodel).

Base-2 analogues included. No input is proved beyond the split identities
and the free small-part bound.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- Defect sum over small-order admissible primes (base 4). -/
noncomputable def smallOrdSumFour (k : ℤ) (Y X : ℕ) : ℝ :=
  ∑ p ∈ (admLeFour k X).filter (fun p => ordFour p ≤ Y),
    ((nuFour k p : ℝ) - mainTermFour k p)

/-- Defect sum over large-order admissible primes (base 4). -/
noncomputable def largeOrdSumFour (k : ℤ) (Y X : ℕ) : ℝ :=
  ∑ p ∈ (admLeFour k X).filter (fun p => ¬ ordFour p ≤ Y),
    ((nuFour k p : ℝ) - mainTermFour k p)

/-- **Split identity (base 4):** defect = small + large. -/
theorem small_add_largeOrdFour (k : ℤ) (Y X : ℕ) :
    smallOrdSumFour k Y X + largeOrdSumFour k Y X =
      nuSumFour k X - mainFour k X := by
  unfold smallOrdSumFour largeOrdSumFour nuSumFour mainFour
  rw [← Finset.sum_sub_distrib, Finset.sum_filter_add_sum_filter_not]

/-- **Large-order hypothesis (base 4).** -/
def LargeOrdHypFour (k : ℤ) (Y : ℕ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop (largeOrdSumFour k Y) (mainFour k)

/-- **Small-order part is free (base 4).** For fixed Y, primes with
`ordFour p ≤ Y` divide `4^{ord} − 1`, hence are ≤ 4^Y: finitely many,
bounded defect sum, little-o of any diverging Main. -/
theorem smallOrdHypFour_of_tendsto_mainFour {k : ℤ}
    (hm : Filter.Tendsto (mainFour k) Filter.atTop Filter.atTop) (Y : ℕ) :
    Asymptotics.IsLittleO Filter.atTop (smallOrdSumFour k Y) (mainFour k) := by
  classical
  set C : ℝ := ∑ p ∈ Finset.Iic (4 ^ Y), ‖((nuFour k p : ℝ) - mainTermFour k p)‖ with hCdef
  have hC_nonneg : 0 ≤ C :=
    Finset.sum_nonneg (fun p _ => norm_nonneg _)
  have hbound : ∀ X : ℕ, ‖smallOrdSumFour k Y X‖ ≤ C := by
    intro X
    unfold smallOrdSumFour
    refine le_trans (norm_sum_le _ _) ?_
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (le_refl C)
    · intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨hpAdm, hord⟩ := hp
      have hpAdm' := (mem_admLeFour_iff.mp hpAdm).2
      obtain ⟨hprime, hpgt, -, -⟩ := hpAdm'
      have hpow : (4 : ZMod p) ^ (ordFour p) = 1 := pow_orderOf_eq_one _
      have hdvd : p ∣ 4 ^ (ordFour p) - 1 := by
        have h1 : (((4 ^ (ordFour p) - 1 : ℕ)) : ZMod p) = 0 := by
          rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
          push_cast
          rw [hpow]
          simp
        exact (ZMod.natCast_eq_zero_iff _ _).mp h1
      have hle : p ≤ 4 ^ (ordFour p) - 1 :=
        Nat.le_of_dvd (by have h1 := Nat.pow_le_pow_right (show 1 ≤ 4 by norm_num) (ordFour_pos_of_mem_admFour (mem_admLeFour_iff.mp hpAdm).2); norm_num at h1; omega) hdvd
      have hle2 : 4 ^ (ordFour p) ≤ 4 ^ Y := Nat.pow_le_pow_right (by norm_num) hord
      exact Finset.mem_Iic.mpr (by omega)
    · intro p _ _
      exact norm_nonneg _
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [hm.eventually_gt_atTop (C / c), Filter.eventually_ge_atTop 0] with X hX _
  simp only [Real.norm_eq_abs, abs_of_nonneg mainFour_nonneg]
  have h1 := hbound X
  have h2 : C ≤ c * mainFour k X := by
    have := (div_lt_iff₀ hc).mp hX
    linarith
  refine le_trans h1 ?_
  exact h2

/-- **HT-AD from large-order hypothesis (base 4).** -/
theorem HTADFour_of_largeOrdHyp {k : ℤ} {Y : ℕ}
    (hm : Filter.Tendsto (mainFour k) Filter.atTop Filter.atTop)
    (hl : LargeOrdHypFour k Y) :
    HTADFour k := by
  have hsmall := smallOrdHypFour_of_tendsto_mainFour hm Y
  have hadd := hsmall.add hl
  unfold HTADFour
  have hfun : (fun X => nuSumFour k X - mainFour k X) =
      (fun X => smallOrdSumFour k Y X + largeOrdSumFour k Y X) := by
    funext X
    rw [small_add_largeOrdFour]
  rw [hfun]
  exact hadd

/-- Defect sum over small-order admissible primes (base 2). -/
noncomputable def smallOrdSumTwo (k : ℤ) (Y X : ℕ) : ℝ :=
  ∑ p ∈ (admLeTwo k X).filter (fun p => ordTwo p ≤ Y),
    ((nuTwo k p : ℝ) - mainTermTwo k p)

/-- Defect sum over large-order admissible primes (base 2). -/
noncomputable def largeOrdSumTwo (k : ℤ) (Y X : ℕ) : ℝ :=
  ∑ p ∈ (admLeTwo k X).filter (fun p => ¬ ordTwo p ≤ Y),
    ((nuTwo k p : ℝ) - mainTermTwo k p)

/-- **Split identity (base 2).** -/
theorem small_add_largeOrdTwo (k : ℤ) (Y X : ℕ) :
    smallOrdSumTwo k Y X + largeOrdSumTwo k Y X =
      nuSumTwo k X - mainTwo k X := by
  unfold smallOrdSumTwo largeOrdSumTwo nuSumTwo mainTwo
  rw [← Finset.sum_sub_distrib, Finset.sum_filter_add_sum_filter_not]

/-- **Large-order hypothesis (base 2).** -/
def LargeOrdHypTwo (k : ℤ) (Y : ℕ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop (largeOrdSumTwo k Y) (mainTwo k)

/-- **Small-order part is free (base 2).** -/
theorem smallOrdHypTwo_of_tendsto_mainTwo {k : ℤ}
    (hm : Filter.Tendsto (mainTwo k) Filter.atTop Filter.atTop) (Y : ℕ) :
    Asymptotics.IsLittleO Filter.atTop (smallOrdSumTwo k Y) (mainTwo k) := by
  classical
  set C : ℝ := ∑ p ∈ Finset.Iic (2 ^ Y), ‖((nuTwo k p : ℝ) - mainTermTwo k p)‖ with hCdef
  have hC_nonneg : 0 ≤ C :=
    Finset.sum_nonneg (fun p _ => norm_nonneg _)
  have hbound : ∀ X : ℕ, ‖smallOrdSumTwo k Y X‖ ≤ C := by
    intro X
    unfold smallOrdSumTwo
    refine le_trans (norm_sum_le _ _) ?_
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (le_refl C)
    · intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨hpAdm, hord⟩ := hp
      have hpAdm' := (mem_admLeTwo_iff.mp hpAdm).2
      obtain ⟨hprime, hpgt, -, -⟩ := hpAdm'
      have hpow : (2 : ZMod p) ^ (ordTwo p) = 1 := pow_orderOf_eq_one _
      have hdvd : p ∣ 2 ^ (ordTwo p) - 1 := by
        have h1 : (((2 ^ (ordTwo p) - 1 : ℕ)) : ZMod p) = 0 := by
          rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
          push_cast
          rw [hpow]
          simp
        exact (ZMod.natCast_eq_zero_iff _ _).mp h1
      have hle : p ≤ 2 ^ (ordTwo p) - 1 :=
        Nat.le_of_dvd (by
          have h1 := Nat.pow_le_pow_right (show 1 ≤ 2 by norm_num)
            (ordTwo_pos_of_mem_admFour (mem_admLeTwo_iff.mp hpAdm).2)
          norm_num at h1; omega) hdvd
      have hle2 : 2 ^ (ordTwo p) ≤ 2 ^ Y := Nat.pow_le_pow_right (by norm_num) hord
      exact Finset.mem_Iic.mpr (by omega)
    · intro p _ _
      exact norm_nonneg _
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [hm.eventually_gt_atTop (C / c), Filter.eventually_ge_atTop 0] with X hX _
  simp only [Real.norm_eq_abs, abs_of_nonneg mainTwo_nonneg]
  have h1 := hbound X
  have h2 : C ≤ c * mainTwo k X := by
    have := (div_lt_iff₀ hc).mp hX
    linarith
  refine le_trans h1 ?_
  exact h2

/-- **HT-AD from large-order hypothesis (base 2).** -/
theorem HTADTwo_of_largeOrdHyp {k : ℤ} {Y : ℕ}
    (hm : Filter.Tendsto (mainTwo k) Filter.atTop Filter.atTop)
    (hl : LargeOrdHypTwo k Y) :
    HTADTwo k := by
  have hsmall := smallOrdHypTwo_of_tendsto_mainTwo hm Y
  have hadd := hsmall.add hl
  unfold HTADTwo
  have hfun : (fun X => nuSumTwo k X - mainTwo k X) =
      (fun X => smallOrdSumTwo k Y X + largeOrdSumTwo k Y X) := by
    funext X
    rw [small_add_largeOrdTwo]
  rw [hfun]
  exact hadd

/-- **Converse (base 4):** HT-AD + Main→∞ ⟹ LargeOrdHyp(Y) for every fixed Y
(the fixed-Y split is vacuous restructuring — S3 audit). -/
theorem largeOrdHypFour_of_HTAD {k : ℤ} {Y : ℕ}
    (hm : Filter.Tendsto (mainFour k) Filter.atTop Filter.atTop)
    (h : HTADFour k) :
    LargeOrdHypFour k Y := by
  have hsmall := smallOrdHypFour_of_tendsto_mainFour hm Y
  have hsub := h.sub hsmall
  have hfun : largeOrdSumFour k Y =
      (fun X => nuSumFour k X - mainFour k X) - smallOrdSumFour k Y := by
    funext X
    simp only [Pi.sub_apply]
    have hsplit := small_add_largeOrdFour k Y X
    linarith [hsplit]
  show Asymptotics.IsLittleO Filter.atTop (largeOrdSumFour k Y) (mainFour k)
  rwa [hfun]

/-- **Fixed-Y equivalence (base 4):** given Main→∞, LargeOrdHyp(Y) ⟺ HT-AD. -/
theorem largeOrdHypFour_iff_HTAD {k : ℤ} {Y : ℕ}
    (hm : Filter.Tendsto (mainFour k) Filter.atTop Filter.atTop) :
    LargeOrdHypFour k Y ↔ HTADFour k :=
  ⟨fun hl => HTADFour_of_largeOrdHyp hm hl, fun h => largeOrdHypFour_of_HTAD hm h⟩

/-- **Converse (base 2).** -/
theorem largeOrdHypTwo_of_HTAD {k : ℤ} {Y : ℕ}
    (hm : Filter.Tendsto (mainTwo k) Filter.atTop Filter.atTop)
    (h : HTADTwo k) :
    LargeOrdHypTwo k Y := by
  have hsmall := smallOrdHypTwo_of_tendsto_mainTwo hm Y
  have hsub := h.sub hsmall
  have hfun : largeOrdSumTwo k Y =
      (fun X => nuSumTwo k X - mainTwo k X) - smallOrdSumTwo k Y := by
    funext X
    simp only [Pi.sub_apply]
    have hsplit := small_add_largeOrdTwo k Y X
    linarith [hsplit]
  show Asymptotics.IsLittleO Filter.atTop (largeOrdSumTwo k Y) (mainTwo k)
  rwa [hfun]

/-- **Fixed-Y equivalence (base 2).** -/
theorem largeOrdHypTwo_iff_HTAD {k : ℤ} {Y : ℕ}
    (hm : Filter.Tendsto (mainTwo k) Filter.atTop Filter.atTop) :
    LargeOrdHypTwo k Y ↔ HTADTwo k :=
  ⟨fun hl => HTADTwo_of_largeOrdHyp hm hl, fun h => largeOrdHypTwo_of_HTAD hm h⟩

/-- **Signed does not imply HT-AD (abstract sequence countermodel).**
Main=X, νSum=X/2: signed ratio 1/2 holds, difference is not little-o. -/
theorem signed_not_implies_HTAD_abstract :
    ∃ Main ν : ℕ → ℝ, (∀ X, 0 ≤ Main X) ∧
      Filter.Tendsto Main Filter.atTop Filter.atTop ∧
      (∀ X, (1 / 2) * Main X ≤ ν X) ∧
      ¬ Asymptotics.IsLittleO Filter.atTop (fun X => ν X - Main X) Main := by
  refine ⟨fun X => (X : ℝ), fun X => (X : ℝ) / 2, fun X => by positivity,
    tendsto_natCast_atTop_atTop, fun X => by
      simp only [ge_iff_le]
      linarith [Nat.cast_nonneg (α := ℝ) X], ?_⟩
  intro h
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (h.bound (show (0 : ℝ) < 1 / 4 by norm_num))
  have hX1 := hX₀ (max X₀ 1) (le_max_left _ _)
  have hge : (1 : ℝ) ≤ ((max X₀ 1 : ℕ) : ℝ) := by
    have h1 : 1 ≤ max X₀ 1 := le_max_right _ _
    exact_mod_cast h1
  have hnorm : ‖((max X₀ 1 : ℕ) : ℝ) / 2 - ((max X₀ 1 : ℕ) : ℝ)‖ =
      ((max X₀ 1 : ℕ) : ℝ) / 2 := by
    have heq : ((max X₀ 1 : ℕ) : ℝ) / 2 - ((max X₀ 1 : ℕ) : ℝ) =
        -(((max X₀ 1 : ℕ) : ℝ) / 2) := by ring
    rw [heq, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  rw [hnorm, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg ((max X₀ 1 : ℕ)))] at hX1
  linarith

end ProofGen.Erdos479
