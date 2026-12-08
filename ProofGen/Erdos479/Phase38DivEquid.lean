module

public import ProofGen.Erdos479.Phase37Sharp

/-!
# Erdős Problem 479: Phase 38 — Divisor-Class First-Moment Equidistribution

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

First-moment cancellation for **all squarefree divisor** class counts
(no sharpness restriction — Phase 38 S2/S3 corrected shape):

- `allSqfreeDivsFour k p`: squarefree divisors of `4^p−k` in class
  `a_p (mod d_p)` (even M allowed; hits automatically coprime to d_p).
- `omegaCoprimeFour k p`: #{q | 4^p−k : q ∤ d_p} (main-term exponent;
  #{unit squarefree divisors} = 2^{ω'}).
- `divMainFour k X`: `Σ_{p≤X} 2^{ω'_p}/φ(d_p)`.
- `tendsto_divMainFour_of_eventually_omega`: divMain→∞ from eventual
  ω≥1 + Σ_{P_k}1/p→∞ (elementary: 2^{ω'}/φ ≥ 2/p).
- `DivEquidHypFour k`: Σν^{all} − divMain = o(divMain).
- `exists_gt_of_DivEquid`: DivEquid + ω-eventual + Σ1/p ⟹ arbitrarily
  large admissible p with a squarefree-divisor hit.

**Honest scope:** divisor hits alone do NOT give elements of A(k)
(sharpness missing). DivEquidHyp remains open at HT-AD strength
(Phase 38 audits); no infinitude is claimed from it alone.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- All squarefree divisors of `4^p − k` in the discrete-log class. -/
noncomputable def allSqfreeDivsFour (k : ℤ) (p : ℕ) : Finset ℕ :=
  (((4 : ℤ) ^ p - k).natAbs.divisors).filter (fun M =>
    Squarefree M ∧ M ≡ discLogFour k p [MOD ordFour p])

/-- Prime divisors of `4^p − k` coprime to `d_p`. -/
noncomputable def omegaCoprimeFour (k : ℤ) (p : ℕ) : ℕ :=
  (((4 : ℤ) ^ p - k).natAbs.primeFactors.filter (fun q => ¬ q ∣ ordFour p)).card

/-- Number of all-squarefree divisor hits at p. -/
noncomputable def nuAllFour (k : ℤ) (p : ℕ) : ℕ :=
  (allSqfreeDivsFour k p).card

/-- Divisor main term: `Σ_{p≤X} 2^{ω'_p}/φ(d_p)`. -/
noncomputable def divMainFour (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeFour k X, (2 : ℝ) ^ (omegaCoprimeFour k p) /
    (Nat.totient (ordFour p) : ℝ)

/-- Summed divisor hits. -/
noncomputable def nuAllSumFour (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeFour k X, (nuAllFour k p : ℝ)

/-- **Divisor-class equidistribution hypothesis (base 4).** -/
def DivEquidHypFour (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop
    (fun X => nuAllSumFour k X - divMainFour k X) (divMainFour k)

/-- Carmichael hits are all-squarefree hits (filter inclusion). -/
theorem compHitDivsFour_subset_allSqfreeDivsFour (k : ℤ) (p : ℕ) :
    compHitDivsFour k p ⊆ allSqfreeDivsFour k p := by
  intro M hM
  rw [compHitDivsFour, Finset.mem_filter] at hM
  rw [allSqfreeDivsFour, Finset.mem_filter]
  exact ⟨hM.1, hM.2.2.2.1, hM.2.2.2.2.2.2⟩

/-- omegaCoprime ≥ omegaFour. -/
theorem omegaFour_le_omegaCoprimeFour (k : ℤ) (p : ℕ) :
    omegaFour k p ≤ omegaCoprimeFour k p := by
  unfold omegaFour omegaCoprimeFour bigPrimeDivsFour
  apply Finset.card_le_card
  intro q hq
  rw [Finset.mem_filter] at hq ⊢
  exact ⟨hq.1, hq.2.2⟩

/-- admLe prefix filter equality. -/
theorem admLeFour_filter_le {k : ℤ} {B X : ℕ} (hBX : B ≤ X) :
    (admLeFour k X).filter (fun p => p ≤ B) = admLeFour k B := by
  ext p
  simp only [Finset.mem_filter, mem_admLeFour_iff]
  constructor
  · rintro ⟨⟨-, hpAdm⟩, hpB⟩
    exact ⟨hpB, hpAdm⟩
  · rintro ⟨hpB, hpAdm⟩
    exact ⟨⟨le_trans hpB hBX, hpAdm⟩, hpB⟩

/-- divMainFour is nonnegative. -/
theorem divMainFour_nonneg (k : ℤ) (X : ℕ) : 0 ≤ divMainFour k X := by
  unfold divMainFour
  exact Finset.sum_nonneg (fun p _ => by positivity)

/-- **divMain diverges** from eventual ω≥1 + Σ1/p divergence:
per term `2^{ω'}/φ ≥ 2/p` eventually. -/
theorem tendsto_divMainFour_of_eventually_omega {k : ℤ} {B₀ : ℕ}
    (hω : ∀ p > B₀, p ∈ admissibleFourPrimes k → 0 < omegaFour k p)
    (hS : Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop) :
    Filter.Tendsto (divMainFour k) Filter.atTop Filter.atTop := by
  classical
  have hfeq : ∀ X : ℕ, B₀ ≤ X →
      (admLeFour k X).filter (fun p => ¬ B₀ < p) = admLeFour k B₀ := by
    intro X hBX
    rw [← admLeFour_filter_le hBX]
    apply Finset.filter_congr
    intro p _
    simp only [not_lt]
  have hsplit : ∀ X : ℕ, B₀ ≤ X →
      sumInvPrimeFour k X = sumInvPrimeFour k B₀ +
        ∑ p ∈ (admLeFour k X).filter (fun p => B₀ < p), ((p : ℝ))⁻¹ := by
    intro X hBX
    unfold sumInvPrimeFour
    rw [← Finset.sum_filter_add_sum_filter_not (admLeFour k X)
      (fun p => B₀ < p) (fun p => ((p : ℝ))⁻¹), hfeq X hBX]
    exact add_comm _ _
  have hdiv_split : ∀ X : ℕ, B₀ ≤ X →
      divMainFour k X = divMainFour k B₀ +
        ∑ p ∈ (admLeFour k X).filter (fun p => B₀ < p),
          (2 : ℝ) ^ (omegaCoprimeFour k p) / (Nat.totient (ordFour p) : ℝ) := by
    intro X hBX
    unfold divMainFour
    rw [← Finset.sum_filter_add_sum_filter_not (admLeFour k X)
      (fun p => B₀ < p) (fun p => (2 : ℝ) ^ (omegaCoprimeFour k p) /
        (Nat.totient (ordFour p) : ℝ)), hfeq X hBX]
    exact add_comm _ _
  rw [Filter.tendsto_atTop] at hS ⊢
  intro b
  filter_upwards [hS ((b + 2 * sumInvPrimeFour k B₀) / 2),
    Filter.eventually_ge_atTop B₀] with X hX hBX
  have hterm : ∀ p ∈ (admLeFour k X).filter (fun p => B₀ < p),
      (2 : ℝ) * ((p : ℝ))⁻¹ ≤
        (2 : ℝ) ^ (omegaCoprimeFour k p) / (Nat.totient (ordFour p) : ℝ) := by
    intro p hp
    have hpAdm : p ∈ admissibleFourPrimes k :=
      (mem_admLeFour_iff.mp (Finset.mem_filter.mp hp).1).2
    have hpgt : B₀ < p := (Finset.mem_filter.mp hp).2
    have hω1 : 1 ≤ omegaCoprimeFour k p :=
      le_trans (hω p hpgt hpAdm) (omegaFour_le_omegaCoprimeFour k p)
    have hφpos_nat : 0 < Nat.totient (ordFour p) :=
      Nat.totient_pos.mpr (ordFour_pos_of_mem_admFour hpAdm)
    have hφposR : (0 : ℝ) < (Nat.totient (ordFour p) : ℝ) := by exact_mod_cast hφpos_nat
    have hφle : (Nat.totient (ordFour p) : ℝ) ≤ (p : ℝ) := by
      have h1 : Nat.totient (ordFour p) ≤ ordFour p := Nat.totient_le _
      have h2 : ordFour p ≤ p := ordFour_le_of_mem hpAdm
      exact_mod_cast le_trans h1 h2
    have h2ω : (2 : ℝ) ≤ (2 : ℝ) ^ (omegaCoprimeFour k p) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ (omegaCoprimeFour k p) :=
            pow_le_pow_right₀ (by norm_num) hω1
    have hppos : (0 : ℝ) < (p : ℝ) := by
      obtain ⟨hprime, hp2, -, -⟩ := hpAdm
      exact_mod_cast (by omega : 0 < p)
    calc (2 : ℝ) * ((p : ℝ))⁻¹ = 2 / (p : ℝ) := (div_eq_mul_inv 2 (p : ℝ)).symm
      _ ≤ (2 : ℝ) ^ (omegaCoprimeFour k p) / (p : ℝ) := by gcongr
      _ ≤ (2 : ℝ) ^ (omegaCoprimeFour k p) / (Nat.totient (ordFour p) : ℝ) := by
          gcongr
  have hge : (2 : ℝ) * ∑ p ∈ (admLeFour k X).filter (fun p => B₀ < p), ((p : ℝ))⁻¹ ≤
      ∑ p ∈ (admLeFour k X).filter (fun p => B₀ < p),
        (2 : ℝ) ^ (omegaCoprimeFour k p) / (Nat.totient (ordFour p) : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  rw [hdiv_split X hBX]
  have hS' := hsplit X hBX
  have hdiv0 : 0 ≤ divMainFour k B₀ := divMainFour_nonneg k B₀
  linarith [hX, hge, hS', hdiv0]

/-- νAll sum is eventually constant if all large hits vanish. -/
theorem nuAllSumFour_eq_of_forall_zero_gt {k : ℤ} {B₀ : ℕ}
    (h : ∀ p > B₀, p ∈ admissibleFourPrimes k → nuAllFour k p = 0) :
    ∀ X ≥ B₀, nuAllSumFour k X = nuAllSumFour k B₀ := by
  intro X hX
  unfold nuAllSumFour
  exact (Finset.sum_subset (admLeFour_mono hX) (fun p hpX hpB => by
    have hpAdm : p ∈ admissibleFourPrimes k := (mem_admLeFour_iff.mp hpX).2
    have hpgt : B₀ < p := by
      by_contra hple
      push Not at hple
      exact hpB (mem_admLeFour_iff.mpr ⟨hple, hpAdm⟩)
    simp [h p hpgt hpAdm])).symm

/-- **DivEquid + ω≥1 + Σ1/p ⟹ arbitrarily large divisor hits.** -/
theorem exists_gt_of_DivEquid {k : ℤ} {B₀ : ℕ}
    (hω : ∀ p > B₀, p ∈ admissibleFourPrimes k → 0 < omegaFour k p)
    (hS : Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop)
    (hE : DivEquidHypFour k) :
    ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p ∈ admissibleFourPrimes k ∧ 0 < nuAllFour k p := by
  classical
  have hdiv : Filter.Tendsto (divMainFour k) Filter.atTop Filter.atTop :=
    tendsto_divMainFour_of_eventually_omega hω hS
  have hb := hE.bound (show (0 : ℝ) < 1 / 2 by norm_num)
  have hnu : Filter.Tendsto (nuAllSumFour k) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop] at hdiv ⊢
    intro b
    filter_upwards [hdiv (2 * b), hb] with X hXmain hXeps
    have hdiv0 : 0 ≤ divMainFour k X := divMainFour_nonneg k X
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hdiv0] at hXeps
    have h1 := (abs_le.mp hXeps).1
    linarith
  intro B
  by_contra hcon
  push Not at hcon
  have hzero : ∀ p > B, p ∈ admissibleFourPrimes k → nuAllFour k p = 0 := by
    intro p hpB hpAdm
    have hle : nuAllFour k p ≤ 0 := hcon p hpB hpAdm
    omega
  obtain ⟨X, hX1, hX2⟩ := (Filter.Eventually.exists
    ((hnu.eventually_gt_atTop (nuAllSumFour k B)).and
      (Filter.eventually_ge_atTop B)))
  have hconst := nuAllSumFour_eq_of_forall_zero_gt hzero X hX2
  linarith [hX1, hconst]

/-- **divMain diverges from Σ1/p alone** (Phase 38 S3 strengthening):
`2^{ω'}/φ ≥ 1/p` unconditionally (ω'≥0), so eventual ω≥1 is not needed. -/
theorem tendsto_divMainFour_of_tendsto_sumInvPrime {k : ℤ}
    (hS : Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop) :
    Filter.Tendsto (divMainFour k) Filter.atTop Filter.atTop := by
  classical
  rw [Filter.tendsto_atTop] at hS ⊢
  intro b
  filter_upwards [hS b] with X hX
  have hterm : ∀ p ∈ admLeFour k X,
      ((p : ℝ))⁻¹ ≤ (2 : ℝ) ^ (omegaCoprimeFour k p) / (Nat.totient (ordFour p) : ℝ) := by
    intro p hp
    have hpAdm : p ∈ admissibleFourPrimes k := (mem_admLeFour_iff.mp hp).2
    have hφpos_nat : 0 < Nat.totient (ordFour p) :=
      Nat.totient_pos.mpr (ordFour_pos_of_mem_admFour hpAdm)
    have hφposR : (0 : ℝ) < (Nat.totient (ordFour p) : ℝ) := by exact_mod_cast hφpos_nat
    have hφle : (Nat.totient (ordFour p) : ℝ) ≤ (p : ℝ) := by
      have h1 : Nat.totient (ordFour p) ≤ ordFour p := Nat.totient_le _
      have h2 : ordFour p ≤ p := ordFour_le_of_mem hpAdm
      exact_mod_cast le_trans h1 h2
    have h2ω : (1 : ℝ) ≤ (2 : ℝ) ^ (omegaCoprimeFour k p) :=
      one_le_pow₀ (by norm_num)
    have hppos : (0 : ℝ) < (p : ℝ) := by
      obtain ⟨hprime, hp2, -, -⟩ := hpAdm
      exact_mod_cast (by omega : 0 < p)
    calc ((p : ℝ))⁻¹ = 1 / (p : ℝ) := (one_div (p : ℝ)).symm
      _ ≤ (2 : ℝ) ^ (omegaCoprimeFour k p) / (p : ℝ) := by gcongr
      _ ≤ (2 : ℝ) ^ (omegaCoprimeFour k p) / (Nat.totient (ordFour p) : ℝ) := by
          gcongr
  unfold divMainFour sumInvPrimeFour at *
  exact le_trans hX (Finset.sum_le_sum hterm)

end ProofGen.Erdos479
