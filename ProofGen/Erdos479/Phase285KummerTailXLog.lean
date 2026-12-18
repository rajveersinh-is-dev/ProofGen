module

public import ProofGen.Erdos479.Phase220SmallL
public import ProofGen.Erdos479.Phase221MediumL

/-!
# Erdős Problem 479: Phase 285 — Kummer tail at the `X/log X` scale

## What is proved

The Phase 220 file isolated three named Kummer tranches
(`KummerSmallHyp220`, `KummerMidHyp220`, `KummerTailHyp220`,
`Phase220SmallL.lean:443-477`) at the `X/(log X)²` scale, all open, and
proved a *fixed finite set* of levels contributes `O(X/log X)`
(`sum_kummerDev_fixed_finset220`, `:420`).  This file proves the two
unconditional `X/log X`-scale statements that are available from the
trivial per-level bound:

* `sum_kummerDev_tail_le_X_log220` (primary): the **tail** tranche
  `ℓ > levelCut172 X` (and `ℓ > smallCut220 X`) contributes
  `O(X/log X)`.  This is the Kummer analogue of `tailAPDev172_le`
  (`Phase172RemainderSplit.lean:458`), and the first unconditional
  Kummer tail bound in tree.  The `X/(log X)²` shape
  (`KummerTailHyp220`) stays open; the gap is exactly one factor
  `log X` (see the Phase 220 header, items 1-2).
* `sum_kummerDev_small_le_trivial220` (secondary): the **small**
  tranche `ℓ ≤ smallCut220 X = ⌊(log X)^{1/4}⌋₊` contributes at most
  `X·(1 + log log X / 4) + 2·(log X)^{1/4}`.

## Proof ideas

Primary: per level `kummerDev172 X ℓ k ≤ #AP₄ + #AP_k`
(`kummerDev172_le_add_card220`, `:300`) and `#AP_E ≤ #AP_∅`, so the
summand is `≤ 2·#AP_∅(ℓ)`.  Double counting the pairs `(ℓ, p)` with
`p ≤ X` prime and `2ℓ ∣ p − 1` gives `Σ_ℓ #AP_∅(ℓ) ≤ 2·π(X)`: for a
fixed `p`, three distinct prime levels all `> levelCut172 X` would
have product `> X > p − 1`, yet divide `p − 1` (the product divides
`p − 1` because the levels are distinct primes), and
`levelCut172 X + 1 > √X/(log X)³` satisfies `(levelCut172 X + 1)³ > X`
eventually (`(log X)⁹ ≤ √X`).  Then `π(X) ≤ 2X/log X`
(`primeCounting_bounds_eventually`, `Phase39Density.lean:38`).

Secondary: per level `kummerDev172 X ℓ k ≤ X/ℓ + 2`
(`kummerDev172_le_div_add_two220`, `:362`), `Σ_{ℓ≤y} 1/ℓ ≤ 1 + log y`
(`harmonic_le221`, `Phase221MediumL.lean:178`), and
`log ⌊(log X)^{1/4}⌋₊ ≤ log log X / 4`.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## Auxiliary lemmas -/

/-- The AP finset with exceptions is contained in the AP finset with none:
`apFinset169 X ℓ E ⊆ apFinset169 X ℓ ∅`. -/
theorem apFinset169_subset_empty285 {X ℓ : ℕ} (E : Finset ℕ) :
    apFinset169 X ℓ E ⊆ apFinset169 X ℓ ∅ := by
  intro p hp
  rw [mem_apFinset169] at hp ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.1, by simp, hp.2.2.2.2⟩

/-- Per-level bound: for a prime level `ℓ ≥ 3` and `k ≠ 0`, the Kummer
deviation is at most twice the AP count with no exception set. -/
theorem kummerDev172_le_two_card285 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    kummerDev172 X ℓ k ≤ 2 * ((apFinset169 X ℓ ∅).card : ℝ) := by
  have h := kummerDev172_le_add_card220 hℓ h3 hk X
  have hcard4 : ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ≤
      ((apFinset169 X ℓ ∅).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (apFinset169_subset_empty285 (E4' ℓ k))
  have hcardk : ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) ≤
      ((apFinset169 X ℓ ∅).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (apFinset169_subset_empty285 (Ek' ℓ k))
  linarith

/-- Counting lemma: for `2 ≤ p ≤ X < (L + 1)³`, at most two elements of a
finset `T` of primes all `> L` can satisfy `2ℓ ∣ p − 1`.
Indeed three such `ℓ` would have product `≥ (L + 1)³ > X > p − 1`, while
their product (distinct primes) divides `p − 1`. -/
theorem card_prime_gt_dvd_pred_le_two285 {L p X : ℕ} (hp2 : 2 ≤ p) (hpX : p ≤ X)
    (hXL : X < (L + 1) ^ 3) {T : Finset ℕ} (hT : ∀ ℓ ∈ T, ℓ.Prime ∧ L < ℓ) :
    (T.filter (fun ℓ => 2 * ℓ ∣ p - 1)).card ≤ 2 := by
  set s : Finset ℕ := T.filter (fun ℓ => 2 * ℓ ∣ p - 1) with hs
  have hsprime : ∀ ℓ ∈ s, ℓ.Prime := fun ℓ hℓ =>
    (hT ℓ (Finset.mem_filter.mp hℓ).1).1
  have hsgt : ∀ ℓ ∈ s, L < ℓ := fun ℓ hℓ =>
    (hT ℓ (Finset.mem_filter.mp hℓ).1).2
  have hsdvd : ∀ ℓ ∈ s, ℓ ∣ p - 1 := fun ℓ hℓ =>
    (dvd_mul_left ℓ 2).trans (Finset.mem_filter.mp hℓ).2
  have hpne : p - 1 ≠ 0 := by omega
  -- the product of the levels divides `p - 1`
  have hsub : s ⊆ (p - 1).primeFactors := by
    intro ℓ hℓ
    rw [Nat.mem_primeFactors]
    exact ⟨hsprime ℓ hℓ, hsdvd ℓ hℓ, hpne⟩
  have hprod : ∏ ℓ ∈ s, ℓ ∣ p - 1 :=
    (Finset.prod_dvd_prod_of_subset s (p - 1).primeFactors id hsub).trans
      (Nat.prod_primeFactors_dvd (p - 1))
  -- and it is at least `(L+1)^#s`
  have hge : (L + 1) ^ s.card ≤ ∏ ℓ ∈ s, ℓ := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun ℓ hℓ => by
      have := hsgt ℓ hℓ
      omega
  have hle : (L + 1) ^ s.card ≤ p - 1 :=
    hge.trans (Nat.le_of_dvd (by omega) hprod)
  have hlt : (L + 1) ^ s.card < (L + 1) ^ 3 := by
    calc (L + 1) ^ s.card ≤ p - 1 := hle
      _ < X := by omega
      _ < (L + 1) ^ 3 := hXL
  by_contra h
  have h3 : 3 ≤ s.card := by omega
  have hbase : 1 ≤ L + 1 := by omega
  exact absurd (pow_le_pow_right' hbase h3) (not_le.mpr hlt)

/-- Eventually `(levelCut172 X + 1)³ > X`.  Since
`levelCut172 X + 1 > √X/(log X)³`, it suffices that
`(log X)⁹ ≤ √X`, which holds eventually
(`eventually_log_pow_le_sqrt172`). -/
theorem eventually_lt_levelCut_add_one_cube285 :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, X < (levelCut172 X + 1) ^ 3 := by
  obtain ⟨X₁, hX₁⟩ := eventually_log_pow_le_sqrt172 (n := 9) (by norm_num)
    (ε' := 1) (by norm_num)
  refine ⟨max X₁ 3, fun X hX => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  obtain ⟨hlog1, hlog9⟩ := hX₁ X hX1
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlog9' : (Real.log (X : ℝ)) ^ 9 ≤ Real.sqrt (X : ℝ) := by
    simpa using hlog9
  -- `(√X/(log X)³)³ ≥ X`
  have hy3 : (X : ℝ) ≤ (Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3) ^ 3 := by
    have hsq : Real.sqrt (X : ℝ) ^ 2 = (X : ℝ) := Real.sq_sqrt hXpos.le
    have hcube : Real.sqrt (X : ℝ) ^ 3 = (X : ℝ) * Real.sqrt (X : ℝ) := by
      calc Real.sqrt (X : ℝ) ^ 3
          = Real.sqrt (X : ℝ) ^ 2 * Real.sqrt (X : ℝ) := by ring
        _ = (X : ℝ) * Real.sqrt (X : ℝ) := by rw [hsq]
    have hpow : ((Real.log (X : ℝ)) ^ 3) ^ 3 = (Real.log (X : ℝ)) ^ 9 := by ring
    rw [div_pow, hpow]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (Real.log (X : ℝ)) ^ 9)]
    calc (X : ℝ) * (Real.log (X : ℝ)) ^ 9
        ≤ (X : ℝ) * Real.sqrt (X : ℝ) :=
          mul_le_mul_of_nonneg_left hlog9' hXpos.le
      _ = Real.sqrt (X : ℝ) ^ 3 := hcube.symm
  -- `√X/(log X)³ < levelCut172 X + 1`
  have hyL : Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3 <
      ((levelCut172 X + 1 : ℕ) : ℝ) := by
    have h := Nat.lt_floor_add_one (Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3)
    have heq : ((levelCut172 X + 1 : ℕ) : ℝ) =
        ((⌊Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3⌋₊ : ℕ) : ℝ) + 1 := by
      rw [levelCut172]
      push_cast
      ring
    rw [heq]
    exact h
  have hyy : (0 : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3 :=
    div_nonneg (Real.sqrt_nonneg _) (pow_nonneg hlogpos.le 3)
  have hcubeR : (X : ℝ) < ((levelCut172 X + 1 : ℕ) : ℝ) ^ 3 := by
    calc (X : ℝ) ≤ (Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3) ^ 3 := hy3
      _ < ((levelCut172 X + 1 : ℕ) : ℝ) ^ 3 :=
          pow_lt_pow_left₀ hyL hyy (by norm_num : (3 : ℕ) ≠ 0)
  have hc : ((X : ℕ) : ℝ) < (((levelCut172 X + 1) ^ 3 : ℕ) : ℝ) := by
    simpa only [Nat.cast_pow] using hcubeR
  exact_mod_cast hc

/-! ## Primary target: the Kummer tail is `O(X/log X)` -/

/-- **Kummer tail at the `X/log X` scale (Phase 285):** the levels in
`levelRange169 X` above both `smallCut220 X` and `levelCut172 X`
contribute `O(X/log X)` to `kummerDev172`.  This is the first
unconditional Kummer tail bound in tree (the `X/(log X)²` form
`KummerTailHyp220` remains open). -/
theorem sum_kummerDev_tail_le_X_log220 {k : ℤ} (hk : k ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (∑ ℓ ∈ (levelRange169 X).filter
          (fun ℓ => ¬ ℓ ≤ smallCut220 X ∧ ¬ ℓ ≤ levelCut172 X),
          kummerDev172 X ℓ k) ≤ C * (X : ℝ) / Real.log (X : ℝ) := by
  obtain ⟨Xπ, hπ⟩ := primeCounting_bounds_eventually
  obtain ⟨Xc, hXc⟩ := eventually_lt_levelCut_add_one_cube285
  refine ⟨8, by norm_num, max (max Xπ Xc) 3, fun X hX => ?_⟩
  have hXπ : Xπ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXc' : Xc ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  have hXcube : X < (levelCut172 X + 1) ^ 3 := hXc X hXc'
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) :=
    lt_of_lt_of_le one_pos (one_le_log_of_three_le hX3)
  set T : Finset ℕ := (levelRange169 X).filter
      (fun ℓ => ¬ ℓ ≤ smallCut220 X ∧ ¬ ℓ ≤ levelCut172 X) with hT
  have hTprime : ∀ ℓ ∈ T, ℓ.Prime ∧ levelCut172 X < ℓ := by
    intro ℓ hℓ
    obtain ⟨hℓrange, -, hℓcut⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨h3, -, hprime, -⟩ := mem_levelRange169.mp hℓrange
    exact ⟨hprime, by omega⟩
  -- Step A: each summand is at most twice the unexceptional AP count
  have hstepA : (∑ ℓ ∈ T, kummerDev172 X ℓ k) ≤
      ∑ ℓ ∈ T, 2 * ((apFinset169 X ℓ ∅).card : ℝ) := by
    refine Finset.sum_le_sum fun ℓ hℓ => ?_
    obtain ⟨hprime, -⟩ := hTprime ℓ hℓ
    obtain ⟨h3, -, -, -⟩ := mem_levelRange169.mp (Finset.mem_filter.mp hℓ).1
    exact kummerDev172_le_two_card285 hprime h3 hk X
  -- Step B: double counting gives `Σ_ℓ #AP_∅(ℓ) ≤ 2π(X)`
  have hstepB : (∑ ℓ ∈ T, ((apFinset169 X ℓ ∅).card : ℝ)) ≤
      2 * (Nat.primeCounting X : ℝ) := by
    set S : Finset ℕ := (Finset.Icc 2 X).filter Nat.Prime with hS
    have hScard : (S.card : ℝ) ≤ (Nat.primeCounting X : ℝ) := by
      have hπeq : Nat.primeCounting X =
          ((Finset.range (X + 1)).filter Nat.Prime).card := by
        rw [Nat.primeCounting_eq_primeCounting'_succ]
        exact Nat.count_eq_card_filter_range Nat.Prime (X + 1)
      rw [hπeq]
      have hsub : S ⊆ (Finset.range (X + 1)).filter Nat.Prime := by
        intro p hp
        obtain ⟨hpI, hpprime⟩ := Finset.mem_filter.mp hp
        have hpX : p ≤ X := (Finset.mem_Icc.mp hpI).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpprime⟩
      exact_mod_cast Finset.card_le_card hsub
    have hAPeq : ∀ ℓ, apFinset169 X ℓ ∅ = S.filter (fun p => 2 * ℓ ∣ p - 1) := by
      intro ℓ
      rw [hS, apFinset169, Finset.filter_filter]
      congr 1
      funext p
      simp
    calc (∑ ℓ ∈ T, ((apFinset169 X ℓ ∅).card : ℝ))
        = ∑ ℓ ∈ T, ∑ p ∈ S, (if 2 * ℓ ∣ p - 1 then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [hAPeq ℓ, Finset.card_eq_sum_ones, Finset.sum_filter]
          push_cast
          rfl
      _ = ∑ p ∈ S, ∑ ℓ ∈ T, (if 2 * ℓ ∣ p - 1 then (1 : ℝ) else 0) :=
          Finset.sum_comm
      _ ≤ ∑ p ∈ S, (2 : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hpI, hpprime⟩ := Finset.mem_filter.mp hp
          have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hpI).1
          have hpX : p ≤ X := (Finset.mem_Icc.mp hpI).2
          have hcard : ((T.filter (fun ℓ => 2 * ℓ ∣ p - 1)).card : ℝ) =
              ∑ ℓ ∈ T, (if 2 * ℓ ∣ p - 1 then (1 : ℝ) else 0) := by
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
            push_cast
            rfl
          rw [← hcard]
          have hle2 := card_prime_gt_dvd_pred_le_two285 hp2 hpX hXcube hTprime
          exact_mod_cast hle2
      _ = 2 * (S.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ 2 * (Nat.primeCounting X : ℝ) := by
          have := hScard
          linarith
  calc (∑ ℓ ∈ T, kummerDev172 X ℓ k)
      ≤ ∑ ℓ ∈ T, 2 * ((apFinset169 X ℓ ∅).card : ℝ) := hstepA
    _ = 2 * ∑ ℓ ∈ T, ((apFinset169 X ℓ ∅).card : ℝ) := by rw [Finset.mul_sum]
    _ ≤ 2 * (2 * (Nat.primeCounting X : ℝ)) := by
        have := hstepB
        linarith
    _ = 4 * (Nat.primeCounting X : ℝ) := by ring
    _ ≤ 4 * (2 * (X : ℝ) / Real.log (X : ℝ)) := by
        have hpi := (hπ X hXπ).2
        linarith
    _ = 8 * (X : ℝ) / Real.log (X : ℝ) := by ring

/-! ## Secondary target: the small tranche, trivially bounded -/

/-- **Small Kummer tranche, trivial bound (Phase 285):** the levels
`ℓ ≤ smallCut220 X = ⌊(log X)^{1/4}⌋₊` contribute at most
`X·(1 + log log X / 4) + 2·(log X)^{1/4}`.  Per level
`kummerDev172 ≤ X/ℓ + 2`, then `Σ_{ℓ≤y} 1/ℓ ≤ 1 + log y`. -/
theorem sum_kummerDev_small_le_trivial220 {k : ℤ} (hk : k ≠ 0) {X : ℕ} (hX : 3 ≤ X) :
    (∑ ℓ ∈ (levelRange169 X).filter (fun ℓ => ℓ ≤ smallCut220 X),
        kummerDev172 X ℓ k) ≤
      (X : ℝ) * (1 + Real.log (Real.log (X : ℝ)) / 4) +
        2 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) := by
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_three_le hX
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := lt_of_lt_of_le one_pos hlog1
  set y : ℝ := (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) with hy
  have hy1 : (1 : ℝ) ≤ y := by
    rw [hy]
    exact Real.one_le_rpow hlog1 (by norm_num)
  have hynn : (0 : ℝ) ≤ y := le_trans (by norm_num) hy1
  have hLl : ((smallCut220 X : ℕ) : ℝ) ≤ y := by
    rw [smallCut220, hy]
    exact Nat.floor_le (Real.rpow_nonneg hlogpos.le _)
  have hlogy : Real.log y = Real.log (Real.log (X : ℝ)) / 4 := by
    rw [hy, Real.log_rpow hlogpos]
    ring
  have hper : ∀ ℓ ∈ (levelRange169 X).filter (fun ℓ => ℓ ≤ smallCut220 X),
      kummerDev172 X ℓ k ≤ (X : ℝ) / (ℓ : ℝ) + 2 := by
    intro ℓ hℓ
    obtain ⟨hℓrange, -⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨h3, -, hprime, -⟩ := mem_levelRange169.mp hℓrange
    exact kummerDev172_le_div_add_two220 hprime h3 hk X
  have hsub : (levelRange169 X).filter (fun ℓ => ℓ ≤ smallCut220 X) ⊆
      Finset.Icc 1 (smallCut220 X) := by
    intro ℓ hℓ
    obtain ⟨hℓrange, hℓL⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨h3, -, -, -⟩ := mem_levelRange169.mp hℓrange
    exact Finset.mem_Icc.mpr ⟨by omega, hℓL⟩
  have hharm := harmonic_le221 (smallCut220 X)
  have hcardIcc : ((Finset.Icc 1 (smallCut220 X)).card : ℝ) =
      (smallCut220 X : ℝ) := by
    rw [Nat.card_Icc]
    have : smallCut220 X + 1 - 1 = smallCut220 X := by omega
    rw [this]
  have hlogL : Real.log (smallCut220 X : ℝ) ≤ Real.log y := by
    rcases Nat.eq_zero_or_pos (smallCut220 X) with h0 | h0
    · rw [h0]
      simp only [Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg hy1
    · exact Real.log_le_log (by exact_mod_cast h0) hLl
  calc (∑ ℓ ∈ (levelRange169 X).filter (fun ℓ => ℓ ≤ smallCut220 X),
        kummerDev172 X ℓ k)
      ≤ ∑ ℓ ∈ (levelRange169 X).filter (fun ℓ => ℓ ≤ smallCut220 X),
          ((X : ℝ) / (ℓ : ℝ) + 2) := Finset.sum_le_sum hper
    _ ≤ ∑ ℓ ∈ Finset.Icc 1 (smallCut220 X), ((X : ℝ) / (ℓ : ℝ) + 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ℓ _ _ => by
          exact add_nonneg (div_nonneg (Nat.cast_nonneg X) (Nat.cast_nonneg ℓ))
            (by norm_num))
    _ = (X : ℝ) * (∑ ℓ ∈ Finset.Icc 1 (smallCut220 X), (ℓ : ℝ)⁻¹) +
          2 * (smallCut220 X : ℝ) := by
        rw [Finset.sum_add_distrib]
        have h1 : (∑ ℓ ∈ Finset.Icc 1 (smallCut220 X), (X : ℝ) / (ℓ : ℝ)) =
            (X : ℝ) * (∑ ℓ ∈ Finset.Icc 1 (smallCut220 X), (ℓ : ℝ)⁻¹) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ℓ _ => by rw [div_eq_mul_inv]
        have h2 : (∑ _ℓ ∈ Finset.Icc 1 (smallCut220 X), (2 : ℝ)) =
            2 * (smallCut220 X : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcardIcc]
          ring
        rw [h1, h2]
    _ ≤ (X : ℝ) * (1 + Real.log y) + 2 * y := by
        have h1 : (∑ ℓ ∈ Finset.Icc 1 (smallCut220 X), (ℓ : ℝ)⁻¹) ≤
            1 + Real.log y := by
          refine hharm.trans ?_
          have := hlogL
          linarith
        have h2 : 2 * (smallCut220 X : ℝ) ≤ 2 * y := by linarith
        exact add_le_add (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg X)) h2
    _ = (X : ℝ) * (1 + Real.log (Real.log (X : ℝ)) / 4) +
          2 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) := by
        rw [hlogy, hy]

end ProofGen.Erdos479

