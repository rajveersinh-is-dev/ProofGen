module

public import ProofGen.Erdos479.Phase38DivEquid

/-!
# Erdős Problem 479: Phase 39 — Reciprocal Divergence from Positive Density

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

**Density hypothesis (base 4).** `DensityHypFour k` postulates positive
lower density of admissible primes:
`∃ c > 0, ∃ X₀, ∀ X ≥ X₀, c·π(X) ≤ #(admLeFour k X)`.

**Theorem (proved).** `DensityHypFour k ⟹ Tendsto (sumInvPrimeFour k)`
via geometric blocks of ratio `R > 16/c` (any `c>0` works by choosing
`R` large — no AP-uniformity needed), the two-sided PNT bounds
`X/(2 log X) ≤ π(X) ≤ 2X/log X` (from `Nat.isEquivalent_primeCounting`),
and harmonic divergence. Corollaries feed Phase 38 (`divMainFour → ∞`,
divisor-hit existence) from density alone.

DensityHyp itself remains **open** (Chebotarev-in-sectors strength,
Phase 39 audits); this module proves the derivation only.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- **Positive lower density of admissible primes (base 4).** -/
def DensityHypFour (k : ℤ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    c * (Nat.primeCounting X : ℝ) ≤ ((admLeFour k X).card : ℝ)

/-- Two-sided π bounds eventually, from the PNT equivalence. -/
theorem primeCounting_bounds_eventually :
    ∃ Xπ : ℕ, ∀ X ≥ Xπ,
      (X : ℝ) / (2 * Real.log X) ≤ (Nat.primeCounting X : ℝ) ∧
      (Nat.primeCounting X : ℝ) ≤ 2 * (X : ℝ) / Real.log X := by
  have heq := Nat.isEquivalent_primeCounting
  have hrat : Filter.Tendsto
      (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x))
      Filter.atTop (nhds 1) := by
    have hne : ∀ᶠ x : ℝ in Filter.atTop, x / Real.log x ≠ 0 := by
      filter_upwards [Filter.eventually_gt_atTop 1] with x hx
      exact div_ne_zero (by linarith) (ne_of_gt (Real.log_pos hx))
    exact (Asymptotics.isEquivalent_iff_tendsto_one hne).1 heq
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      dist ((Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) 1 < 1 / 2 :=
    (Metric.tendsto_nhds.1 hrat) (1 / 2) (by norm_num)
  have hevN : ∀ᶠ X : ℕ in Filter.atTop,
      dist ((Nat.primeCounting X : ℝ) / ((X : ℝ) / Real.log X)) 1 < 1 / 2 := by
    have h := Filter.Tendsto.eventually tendsto_natCast_atTop_atTop hev
    simp only [Nat.floor_natCast] at h
    exact h
  obtain ⟨Xπ, hXπ⟩ := Filter.eventually_atTop.1 hevN
  refine ⟨max Xπ 3, fun X hX => ?_⟩
  have h3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  have hdist := hXπ X (le_trans (le_max_left _ _) hX)
  have hX1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hlogpos : 0 < Real.log (X : ℝ) := Real.log_pos hX1
  have hgpos : (0 : ℝ) < (X : ℝ) / Real.log X :=
    div_pos (by linarith) hlogpos
  rw [Real.dist_eq] at hdist
  have hlo : (1 : ℝ) / 2 < (Nat.primeCounting X : ℝ) / ((X : ℝ) / Real.log X) := by
    have := (abs_lt.1 hdist).1
    linarith
  have hhi : (Nat.primeCounting X : ℝ) / ((X : ℝ) / Real.log X) < 3 / 2 := by
    have := (abs_lt.1 hdist).2
    linarith
  have h1 : (1 : ℝ) / 2 * ((X : ℝ) / Real.log X) < (Nat.primeCounting X : ℝ) :=
    (lt_div_iff₀ hgpos).1 hlo
  have h2 : (Nat.primeCounting X : ℝ) < 3 / 2 * ((X : ℝ) / Real.log X) :=
    (div_lt_iff₀ hgpos).1 hhi
  constructor
  · have he : (1 : ℝ) / 2 * ((X : ℝ) / Real.log X) = (X : ℝ) / (2 * Real.log X) := by
      field_simp
    linarith [h1, he.le, h1.le]
  · have he : (3 : ℝ) / 2 * ((X : ℝ) / Real.log X) ≤ 2 * (X : ℝ) / Real.log X := by
      have : 3 / 2 * ((X : ℝ) / Real.log X) = (3 / 2) * (2 * (X : ℝ) / Real.log X) / 2 := by
        field_simp
      rw [this]
      have hnn : (0 : ℝ) ≤ 2 * (X : ℝ) / Real.log X := by positivity
      linarith
    linarith [h2.le, he]

/-- Admissible primes up to X are primes up to X. -/
theorem card_admLeFour_le_primeCounting (k : ℤ) (X : ℕ) :
    (admLeFour k X).card ≤ Nat.primeCounting X := by
  have h1 : Nat.primeCounting X =
      ((Finset.range (X + 1)).filter Nat.Prime).card := by
    rw [Nat.primeCounting_eq_primeCounting'_succ]
    exact Nat.count_eq_card_filter_range Nat.Prime (X + 1)
  rw [h1]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hpX, hpAdm⟩ := mem_admLeFour_iff.mp hp
  obtain ⟨hprime, -, -, -⟩ := hpAdm
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpX), hprime⟩

/-- `sumInvPrimeFour` is monotone in X. -/
theorem sumInvPrimeFour_mono {k : ℤ} {X Y : ℕ} (hXY : X ≤ Y) :
    sumInvPrimeFour k X ≤ sumInvPrimeFour k Y := by
  unfold sumInvPrimeFour
  exact Finset.sum_le_sum_of_subset_of_nonneg (admLeFour_mono hXY)
    (fun p _ _ => by positivity)

/-- **Density ⟹ reciprocal divergence** (geometric blocks, base 4).
Ratio `R > 16/c`; per-block `≥ c/(4 log X_{j+1}) ≥ c/(4(j+1)L)`;
summed against harmonic divergence. -/
theorem tendsto_sumInvPrimeFour_of_DensityHyp {k : ℤ}
    (hD : DensityHypFour k) :
    Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop := by
  classical
  obtain ⟨c, hc, X0, hX0⟩ := hD
  obtain ⟨Xπ, hπ⟩ := primeCounting_bounds_eventually
  obtain ⟨R, hRgt⟩ := exists_nat_gt (max (16 / c) 2)
  have hR16 : 16 / c < (R : ℝ) := lt_of_le_of_lt (le_max_left _ _) hRgt
  have hR2 : (2 : ℝ) < (R : ℝ) := lt_of_le_of_lt (le_max_right _ _) hRgt
  have hR3 : 3 ≤ R := by exact_mod_cast (by linarith [hR2] : (2 : ℝ) < R)
  have hR1 : 1 ≤ R := by omega
  have hcR : (16 : ℝ) < (R : ℝ) * c := by
    have h := mul_lt_mul_of_pos_right hR16 hc
    rwa [div_mul_cancel₀ 16 hc.ne'] at h
  -- starting point Y: above density threshold, π threshold, ≥ R, ≥ 3
  set Y : ℕ := max X0 (max Xπ (max R 3)) with hYdef
  have hYX0 : X0 ≤ Y := le_max_left _ _
  have hYXπ : Xπ ≤ Y := le_trans (le_max_left _ _) (le_max_right _ _)
  have hYR : R ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hY3 : 3 ≤ Y := le_trans (le_max_right R 3)
    (le_trans (le_max_right Xπ (max R 3)) (le_max_right X0 (max Xπ (max R 3))))
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hlogY : 0 < Real.log (Y : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  have hlogR : 0 < Real.log (R : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  set L : ℝ := Real.log (Y : ℝ) + Real.log (R : ℝ) with hLdef
  have hLpos : 0 < L := add_pos hlogY hlogR
  -- block endpoints X_j = Y * R^j
  have hXjge : ∀ j : ℕ, Y ≤ Y * R ^ j := by
    intro j
    calc Y = Y * 1 := (mul_one Y).symm
      _ ≤ Y * R ^ j := Nat.mul_le_mul_left Y (one_le_pow₀ hR1)
  have hXjmono : ∀ {i j : ℕ}, i ≤ j → Y * R ^ i ≤ Y * R ^ j :=
    fun h => Nat.mul_le_mul_left Y (pow_le_pow_right₀ hR1 h)
  have hXjsucc : ∀ j : ℕ, Y * R ^ (j + 1) = (Y * R ^ j) * R := by
    intro j
    rw [pow_succ]
    ring
  have hlogXj : ∀ j : ℕ, Real.log ((Y * R ^ j : ℕ) : ℝ) =
      Real.log (Y : ℝ) + (j : ℝ) * Real.log (R : ℝ) := by
    intro j
    have hcast : ((Y * R ^ j : ℕ) : ℝ) = (Y : ℝ) * (R : ℝ) ^ j := by push_cast; ring
    rw [hcast, Real.log_mul hYpos.ne' (pow_ne_zero j (by exact_mod_cast (by omega : R ≠ 0)))]
    rw [Real.log_pow]
  have hlogXjpos : ∀ j : ℕ, 0 < Real.log ((Y * R ^ j : ℕ) : ℝ) := by
    intro j
    rw [hlogXj j]
    have : (0 : ℝ) ≤ (j : ℝ) * Real.log (R : ℝ) :=
      mul_nonneg (Nat.cast_nonneg j) hlogR.le
    linarith
  have hlogstep : ∀ j : ℕ, Real.log ((Y * R ^ (j + 1) : ℕ) : ℝ) ≤
      2 * Real.log ((Y * R ^ j : ℕ) : ℝ) := by
    intro j
    rw [hlogXj (j + 1), hlogXj j]
    have hle : Real.log (R : ℝ) ≤ Real.log (Y : ℝ) + (j : ℝ) * Real.log (R : ℝ) := by
      have h1 : Real.log (R : ℝ) ≤ Real.log (Y : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < R)) (by exact_mod_cast hYR)
      have h2 : (0 : ℝ) ≤ (j : ℝ) * Real.log (R : ℝ) :=
        mul_nonneg (Nat.cast_nonneg j) hlogR.le
      linarith
    push_cast
    linarith
  have hlogle : ∀ j : ℕ, Real.log ((Y * R ^ (j + 1) : ℕ) : ℝ) ≤ ((j : ℝ) + 1) * L := by
    intro j
    rw [hlogXj (j + 1), hLdef]
    push_cast
    have h1 : (0 : ℝ) ≤ (j : ℝ) * Real.log (Y : ℝ) :=
      mul_nonneg (Nat.cast_nonneg j) hlogY.le
    nlinarith [h1]
  -- π(X_j) ≤ (c/2) π(X_{j+1})
  have hπhalf : ∀ j : ℕ, (Nat.primeCounting (Y * R ^ j) : ℝ) ≤
      (c / 2) * (Nat.primeCounting (Y * R ^ (j + 1)) : ℝ) := by
    intro j
    have hbound_j := (hπ (Y * R ^ j) (le_trans hYXπ (hXjge j))).2
    have hbound_succ := (hπ (Y * R ^ (j + 1)) (le_trans hYXπ (hXjge (j + 1)))).1
    have hXjposR : (0 : ℝ) < ((Y * R ^ j : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_pos (by omega) (pow_pos (by omega) j))
    have hsuccposR : (0 : ℝ) < ((Y * R ^ (j + 1) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_pos (by omega) (pow_pos (by omega) (j + 1)))
    have hstep1 : (c / 2) * (((Y * R ^ (j + 1) : ℕ) : ℝ) /
          (2 * Real.log ((Y * R ^ (j + 1) : ℕ) : ℝ))) ≤
        (c / 2) * (Nat.primeCounting (Y * R ^ (j + 1)) : ℝ) :=
      mul_le_mul_of_nonneg_left hbound_succ (by linarith [hc])
    have hstep2 : (c / 2) * (((Y * R ^ (j + 1) : ℕ) : ℝ) /
          (4 * Real.log ((Y * R ^ j : ℕ) : ℝ))) ≤
        (c / 2) * (((Y * R ^ (j + 1) : ℕ) : ℝ) /
          (2 * Real.log ((Y * R ^ (j + 1) : ℕ) : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith [hc])
      rw [div_le_div_iff₀ (by have := hlogXjpos j; positivity : (0:ℝ) < 4 * Real.log ((Y * R ^ j : ℕ) : ℝ))
        (by have := hlogXjpos (j + 1); positivity)]
      have hs := hlogstep j
      have hp1 : (0:ℝ) < Real.log ((Y * R ^ (j+1) : ℕ) : ℝ) := hlogXjpos (j+1)
      have hp2 : (0:ℝ) < Real.log ((Y * R ^ j : ℕ) : ℝ) := hlogXjpos j
      nlinarith [hsuccposR, hs, hp1, hp2]
    have hstep3 : (2 : ℝ) * ((Y * R ^ j : ℕ) : ℝ) / Real.log ((Y * R ^ j : ℕ) : ℝ) ≤
        (c / 2) * (((Y * R ^ (j + 1) : ℕ) : ℝ) /
          (4 * Real.log ((Y * R ^ j : ℕ) : ℝ))) := by
      have heq1 : (c / 2) * (((Y * R ^ (j + 1) : ℕ) : ℝ) /
            (4 * Real.log ((Y * R ^ j : ℕ) : ℝ))) =
          c * ((Y * R ^ (j + 1) : ℕ) : ℝ) / (8 * Real.log ((Y * R ^ j : ℕ) : ℝ)) := by
        field_simp
        ring
      rw [heq1]
      rw [div_le_div_iff₀ (hlogXjpos j)
        (by have := hlogXjpos j; positivity)]
      have hcast : ((Y * R ^ (j + 1) : ℕ) : ℝ) =
          ((Y * R ^ j : ℕ) : ℝ) * (R : ℝ) := by
        rw [hXjsucc j]
        push_cast
        ring
      rw [hcast]
      have h16 : (16 : ℝ) * ((Y * R ^ j : ℕ) : ℝ) ≤
          c * (((Y * R ^ j : ℕ) : ℝ) * (R : ℝ)) := by
        have hnn : (0 : ℝ) ≤ ((R : ℝ) * c - 16) * ((Y * R ^ j : ℕ) : ℝ) :=
          mul_nonneg (by linarith [hcR]) hXjposR.le
        nlinarith [hnn]
      have hlognn : (0 : ℝ) ≤ Real.log ((Y * R ^ j : ℕ) : ℝ) := (hlogXjpos j).le
      nlinarith [mul_le_mul_of_nonneg_right h16 hlognn]
    linarith [hbound_j, hstep1, hstep2, hstep3]
  -- block cardinality lower bound
  have hcard : ∀ j : ℕ, (c / 2) * (Nat.primeCounting (Y * R ^ (j + 1)) : ℝ) ≤
      ((((admLeFour k (Y * R ^ (j + 1))).filter (fun p => Y * R ^ j < p)).card : ℝ)) := by
    intro j
    have hsucc : Y * R ^ j ≤ Y * R ^ (j + 1) := hXjmono (Nat.le_succ j)
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := admLeFour k (Y * R ^ (j + 1))) (p := fun p => p ≤ Y * R ^ j)
    rw [admLeFour_filter_le hsucc] at hsplit
    have hneg : (admLeFour k (Y * R ^ (j + 1))).filter (fun p => ¬ p ≤ Y * R ^ j) =
        (admLeFour k (Y * R ^ (j + 1))).filter (fun p => Y * R ^ j < p) := by
      apply Finset.filter_congr
      intro p _
      simp only [not_le]
    rw [hneg] at hsplit
    have hle_nat : (admLeFour k (Y * R ^ j)).card ≤ (admLeFour k (Y * R ^ (j + 1))).card :=
      Finset.card_le_card (admLeFour_mono hsucc)
    have hcardR : ((((admLeFour k (Y * R ^ (j + 1))).filter
          (fun p => Y * R ^ j < p)).card : ℝ)) =
        ((admLeFour k (Y * R ^ (j + 1))).card : ℝ) -
          ((admLeFour k (Y * R ^ j)).card : ℝ) := by
      have h := congrArg (Nat.cast (R := ℝ)) hsplit
      push_cast at h
      linarith [h]
    have hA1 : c * (Nat.primeCounting (Y * R ^ (j + 1)) : ℝ) ≤
        ((admLeFour k (Y * R ^ (j + 1))).card : ℝ) :=
      hX0 _ (le_trans hYX0 (hXjge (j + 1)))
    have hA2 : ((admLeFour k (Y * R ^ j)).card : ℝ) ≤
        (Nat.primeCounting (Y * R ^ j) : ℝ) := by
      exact_mod_cast card_admLeFour_le_primeCounting k (Y * R ^ j)
    have hhalf := hπhalf j
    rw [hcardR]
    linarith [hA1, hA2, hhalf]
  -- block sum lower bound
  have hsum : ∀ j : ℕ, c / (4 * ((j : ℝ) + 1) * L) ≤
      ∑ p ∈ (admLeFour k (Y * R ^ (j + 1))).filter (fun p => Y * R ^ j < p),
        ((p : ℝ))⁻¹ := by
    intro j
    have hsuccposR : (0 : ℝ) < ((Y * R ^ (j + 1) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_pos (by omega) (pow_pos (by omega) (j + 1)))
    have hlogpos : 0 < Real.log ((Y * R ^ (j + 1) : ℕ) : ℝ) := hlogXjpos (j + 1)
    have hbound_succ := (hπ (Y * R ^ (j + 1)) (le_trans hYXπ (hXjge (j + 1)))).1
    have hcardj := hcard j
    have hge1 : (c / 2) * (((Y * R ^ (j + 1) : ℕ) : ℝ) /
          (2 * Real.log ((Y * R ^ (j + 1) : ℕ) : ℝ))) ≤
        ((((admLeFour k (Y * R ^ (j + 1))).filter (fun p => Y * R ^ j < p)).card : ℝ)) :=
      le_trans (mul_le_mul_of_nonneg_left hbound_succ (by linarith [hc])) hcardj
    calc c / (4 * ((j : ℝ) + 1) * L)
        ≤ c / (4 * Real.log ((Y * R ^ (j + 1) : ℕ) : ℝ)) := by
          apply div_le_div_of_nonneg_left hc.le (by positivity)
          have h := hlogle j
          have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
          nlinarith [h, hLpos, hj1, hlogpos]
      _ = ((c / 2) * (((Y * R ^ (j + 1) : ℕ) : ℝ) /
            (2 * Real.log ((Y * R ^ (j + 1) : ℕ) : ℝ)))) /
            ((Y * R ^ (j + 1) : ℕ) : ℝ) := by
          field_simp
          ring
      _ ≤ ((((admLeFour k (Y * R ^ (j + 1))).filter
              (fun p => Y * R ^ j < p)).card : ℝ)) /
            ((Y * R ^ (j + 1) : ℕ) : ℝ) :=
          by rw [div_le_div_iff₀ hsuccposR hsuccposR]
             exact mul_le_mul_of_nonneg_right hge1 hsuccposR.le
      _ = ∑ p ∈ (admLeFour k (Y * R ^ (j + 1))).filter (fun p => Y * R ^ j < p),
            ((Y * R ^ (j + 1) : ℕ) : ℝ)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ ∑ p ∈ (admLeFour k (Y * R ^ (j + 1))).filter (fun p => Y * R ^ j < p),
            ((p : ℝ))⁻¹ := by
          apply Finset.sum_le_sum
          intro p hp
          have hp1 : p ∈ admLeFour k (Y * R ^ (j + 1)) := (Finset.mem_filter.mp hp).1
          have hp2 : Y * R ^ j < p := (Finset.mem_filter.mp hp).2
          have hpX : p ≤ Y * R ^ (j + 1) := (mem_admLeFour_iff.mp hp1).1
          have hppos : (0 : ℝ) < (p : ℝ) := by
            have : 0 < p := lt_of_le_of_lt (by omega : 0 ≤ Y * R ^ j) hp2
            exact_mod_cast this
          exact inv_anti₀ hppos (by exact_mod_cast hpX)
  -- summed bound at X_J
  have hSJ : ∀ J : ℕ, (c / (4 * L)) *
        (∑ j ∈ Finset.range J, (1 / ((j : ℝ) + 1))) ≤
      sumInvPrimeFour k (Y * R ^ J) := by
    intro J
    have hsub : (Finset.range J).biUnion
          (fun j => (admLeFour k (Y * R ^ (j + 1))).filter (fun p => Y * R ^ j < p)) ⊆
        admLeFour k (Y * R ^ J) := by
      intro p hp
      obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hp
      have hjJ : j < J := Finset.mem_range.mp hj
      have hp1 : p ∈ admLeFour k (Y * R ^ (j + 1)) := (Finset.mem_filter.mp hpj).1
      obtain ⟨hpX, hpAdm⟩ := mem_admLeFour_iff.mp hp1
      exact mem_admLeFour_iff.mpr
        ⟨le_trans hpX (hXjmono (by omega : j + 1 ≤ J)), hpAdm⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range J) : Set ℕ)
        (fun j => (admLeFour k (Y * R ^ (j + 1))).filter (fun p => Y * R ^ j < p)) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro p hpi hpj
      have hpiX : p ≤ Y * R ^ (i + 1) :=
        (mem_admLeFour_iff.mp (Finset.mem_filter.mp hpi).1).1
      have hpjgt : Y * R ^ j < p := (Finset.mem_filter.mp hpj).2
      have hpjX : p ≤ Y * R ^ (j + 1) :=
        (mem_admLeFour_iff.mp (Finset.mem_filter.mp hpj).1).1
      have hpigt : Y * R ^ i < p := (Finset.mem_filter.mp hpi).2
      rcases lt_or_gt_of_ne hij with h | h
      · have hle : Y * R ^ (i + 1) ≤ Y * R ^ j := hXjmono h
        omega
      · have hle : Y * R ^ (j + 1) ≤ Y * R ^ i := hXjmono h
        omega
    have h1 : (∑ j ∈ Finset.range J, c / (4 * ((j : ℝ) + 1) * L)) ≤
        ∑ p ∈ (Finset.range J).biUnion
          (fun j => (admLeFour k (Y * R ^ (j + 1))).filter (fun p => Y * R ^ j < p)),
          ((p : ℝ))⁻¹ := by
      rw [Finset.sum_biUnion hdisj]
      exact Finset.sum_le_sum (fun j _ => hsum j)
    have h2 : (∑ p ∈ (Finset.range J).biUnion
          (fun j => (admLeFour k (Y * R ^ (j + 1))).filter (fun p => Y * R ^ j < p)),
          ((p : ℝ))⁻¹) ≤ sumInvPrimeFour k (Y * R ^ J) := by
      unfold sumInvPrimeFour
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
    have h3 : (∑ j ∈ Finset.range J, c / (4 * ((j : ℝ) + 1) * L)) =
        (c / (4 * L)) * (∑ j ∈ Finset.range J, (1 / ((j : ℝ) + 1))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    linarith [h1, h2, h3.ge]
  -- conclude via harmonic divergence
  rw [Filter.tendsto_atTop]
  intro b
  have hevH := (Filter.tendsto_atTop.1
    Real.tendsto_sum_range_one_div_nat_succ_atTop) ((4 * L / c) * b)
  obtain ⟨J1, hJ1⟩ := Filter.eventually_atTop.1 hevH
  refine Filter.eventually_atTop.2 ⟨Y * R ^ J1, fun X hX => ?_⟩
  have hmono : sumInvPrimeFour k (Y * R ^ J1) ≤ sumInvPrimeFour k X :=
    sumInvPrimeFour_mono hX
  have hH : (4 * L / c) * b ≤ ∑ j ∈ Finset.range J1, (1 / ((j : ℝ) + 1)) := by
    have h := hJ1 J1 (le_refl J1)
    have hcast : (∑ i ∈ Finset.range J1, (1 / (i + 1) : ℝ)) =
        ∑ j ∈ Finset.range J1, (1 / ((j : ℝ) + 1)) := by
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      ring_nf
    rwa [hcast] at h
  have hfact : (c / (4 * L)) * ((4 * L / c) * b) = b := by
    field_simp
  have hge : (c / (4 * L)) * ((4 * L / c) * b) ≤
      (c / (4 * L)) * (∑ j ∈ Finset.range J1, (1 / ((j : ℝ) + 1))) :=
    mul_le_mul_of_nonneg_left hH (by positivity)
  linarith [hSJ J1, hmono, hge, hfact]

/-- **Density ⟹ divMain diverges** (Phase 38 corollary chain). -/
theorem tendsto_divMainFour_of_DensityHyp {k : ℤ} (hD : DensityHypFour k) :
    Filter.Tendsto (divMainFour k) Filter.atTop Filter.atTop :=
  tendsto_divMainFour_of_tendsto_sumInvPrime
    (tendsto_sumInvPrimeFour_of_DensityHyp hD)

/-- **Density + DivEquid ⟹ arbitrarily large divisor hits.** -/
theorem exists_gt_of_DivEquid_of_DensityHyp {k : ℤ} {B₀ : ℕ}
    (hω : ∀ p > B₀, p ∈ admissibleFourPrimes k → 0 < omegaFour k p)
    (hD : DensityHypFour k) (hE : DivEquidHypFour k) :
    ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p ∈ admissibleFourPrimes k ∧ 0 < nuAllFour k p :=
  exists_gt_of_DivEquid hω (tendsto_sumInvPrimeFour_of_DensityHyp hD) hE

end ProofGen.Erdos479
