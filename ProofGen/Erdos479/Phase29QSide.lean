module

public import ProofGen.Erdos479.Phase28BMResp

/-!
# Erdős Problem 479: Phase 29 — Q-Side Double-Count Identity for HT-AD

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Direct attack on HT-AD via the q-side: swapping the double sum over
`(p,q)` with `q | 4^p − k` groups by q first. Per pair, orthogonality
collapses the character sum to an indicator:
`φ_p⁻¹Σ_{χ≠1}χ(a_p⁻¹)χ(q) = 1[q≡a_p mod d_p] − 1/φ_p`.

- `avgCharPairFour_eq`: per-(p,q) orthogonality identity (base 4).
- `QSideSumFour`: `Σ_q Σ_{p:q∈big(p)} (1[q≡a_p] − 1/φ_p)`.
- `AvgCharDoubleSumFour_eq_QSide`: fiberwise rearrangement identity.
- `QSHypFour`: q-side little-o hypothesis; `QSHypFour_iff_HTADFour`.
- Complete QSHyp chains both tracks.

**Honest labeling:** QSHyp is HT-AD rearranged over the product index
set (Phase 29 S1: the q-side inner sums have no fixed-modulus
Chebotarev handle — direct attack blocked at exactly that point).
The identity is proved; the estimate remains open.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- Per-pair orthogonality (base 4): for `q ∈ big(p)`,
`φ⁻¹Σ_{χ≠1}χ(a_p⁻¹)χ(q) = 1[q≡a_p] − φ⁻¹`. -/
theorem avgCharPairFour_eq {k : ℤ} {p q : ℕ} (hp : p ∈ admissibleFourPrimes k)
    (hq : q ∈ bigPrimeDivsFour k p) :
    (Nat.totient (ordFour p) : ℂ)⁻¹ *
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
        χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * χ (q : ZMod (ordFour p)) =
    ((if (q : ZMod (ordFour p)) =
      ((discLogFour k p : ℕ) : ZMod (ordFour p)) then (1 : ℂ) else 0)) -
      (Nat.totient (ordFour p) : ℂ)⁻¹ := by
  have hdpos : 0 < ordFour p := ordFour_pos_of_mem_admFour hp
  haveI : NeZero (ordFour p) := ⟨hdpos.ne'⟩
  have hφpos_nat : 0 < Nat.totient (ordFour p) := Nat.totient_pos.mpr hdpos
  have hφne : (Nat.totient (ordFour p) : ℂ) ≠ 0 := by exact_mod_cast hφpos_nat.ne'
  have hcop : Nat.Coprime (discLogFour k p) (ordFour p) := discLogFour_coprime hp
  have haunit : IsUnit ((discLogFour k p : ℕ) : ZMod (ordFour p)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hcop
  have hunitq : IsUnit ((q : ZMod (ordFour p))) :=
    isUnit_cast_of_mem_bigPrimeDivsFour hq
  have hall := DirichletCharacter.sum_char_inv_mul_char_eq ℂ haunit (q : ZMod (ordFour p))
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun χ : DirichletCharacter ℂ (ordFour p) =>
      χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * χ (q : ZMod (ordFour p)))
    (Finset.mem_univ (1 : DirichletCharacter ℂ (ordFour p)))
  have hone : (1 : DirichletCharacter ℂ (ordFour p))
        (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) *
      (1 : DirichletCharacter ℂ (ordFour p)) (q : ZMod (ordFour p)) = 1 := by
    rw [MulChar.one_apply (IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ haunit)),
      MulChar.one_apply hunitq, one_mul]
  have herase : (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
        χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * χ (q : ZMod (ordFour p))) =
      (if ((discLogFour k p : ℕ) : ZMod (ordFour p)) = (q : ZMod (ordFour p))
       then (Nat.totient (ordFour p) : ℂ) else 0) - 1 := by
    rw [← hall, ← hsplit, hone]
    ring
  rw [herase]
  by_cases heq : (q : ZMod (ordFour p)) =
      ((discLogFour k p : ℕ) : ZMod (ordFour p))
  · rw [if_pos heq, if_pos heq.symm]
    field_simp
  · rw [if_neg heq, if_neg (fun h => heq h.symm)]
    simp

/-- Per-pair orthogonality (base 2). -/
theorem avgCharPairTwo_eq {k : ℤ} {p q : ℕ} (hp : p ∈ admissibleTwoPrimes k)
    (hq : q ∈ bigPrimeDivsTwo k p) :
    (Nat.totient (ordTwo p) : ℂ)⁻¹ *
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
        χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * χ (q : ZMod (ordTwo p)) =
    ((if (q : ZMod (ordTwo p)) =
      ((discLogTwo k p : ℕ) : ZMod (ordTwo p)) then (1 : ℂ) else 0)) -
      (Nat.totient (ordTwo p) : ℂ)⁻¹ := by
  have hdpos : 0 < ordTwo p := ordTwo_pos_of_mem_admFour hp
  haveI : NeZero (ordTwo p) := ⟨hdpos.ne'⟩
  have hφpos_nat : 0 < Nat.totient (ordTwo p) := Nat.totient_pos.mpr hdpos
  have hφne : (Nat.totient (ordTwo p) : ℂ) ≠ 0 := by exact_mod_cast hφpos_nat.ne'
  have hcop : Nat.Coprime (discLogTwo k p) (ordTwo p) := discLogTwo_coprime hp
  have haunit : IsUnit ((discLogTwo k p : ℕ) : ZMod (ordTwo p)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hcop
  have hunitq : IsUnit ((q : ZMod (ordTwo p))) :=
    isUnit_cast_of_mem_bigPrimeDivsTwo hq
  have hall := DirichletCharacter.sum_char_inv_mul_char_eq ℂ haunit (q : ZMod (ordTwo p))
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun χ : DirichletCharacter ℂ (ordTwo p) =>
      χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * χ (q : ZMod (ordTwo p)))
    (Finset.mem_univ (1 : DirichletCharacter ℂ (ordTwo p)))
  have hone : (1 : DirichletCharacter ℂ (ordTwo p))
        (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) *
      (1 : DirichletCharacter ℂ (ordTwo p)) (q : ZMod (ordTwo p)) = 1 := by
    rw [MulChar.one_apply (IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ haunit)),
      MulChar.one_apply hunitq, one_mul]
  have herase : (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
        χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * χ (q : ZMod (ordTwo p))) =
      (if ((discLogTwo k p : ℕ) : ZMod (ordTwo p)) = (q : ZMod (ordTwo p))
       then (Nat.totient (ordTwo p) : ℂ) else 0) - 1 := by
    rw [← hall, ← hsplit, hone]
    ring
  rw [herase]
  by_cases heq : (q : ZMod (ordTwo p)) =
      ((discLogTwo k p : ℕ) : ZMod (ordTwo p))
  · rw [if_pos heq, if_pos heq.symm]
    field_simp
  · rw [if_neg heq, if_neg (fun h => heq h.symm)]
    simp

/-- Q-side double sum (base 4): group by q first. -/
noncomputable def QSideSumFour (k : ℤ) (X : ℕ) : ℂ :=
  ∑ q ∈ (admLeFour k X).sup (bigPrimeDivsFour k),
    ∑ p ∈ (admLeFour k X).filter (fun p => q ∈ bigPrimeDivsFour k p),
      (((if (q : ZMod (ordFour p)) =
        ((discLogFour k p : ℕ) : ZMod (ordFour p)) then (1 : ℂ) else 0)) -
        (Nat.totient (ordFour p) : ℂ)⁻¹)

/-- Q-side double sum (base 2). -/
noncomputable def QSideSumTwo (k : ℤ) (X : ℕ) : ℂ :=
  ∑ q ∈ (admLeTwo k X).sup (bigPrimeDivsTwo k),
    ∑ p ∈ (admLeTwo k X).filter (fun p => q ∈ bigPrimeDivsTwo k p),
      (((if (q : ZMod (ordTwo p)) =
        ((discLogTwo k p : ℕ) : ZMod (ordTwo p)) then (1 : ℂ) else 0)) -
        (Nat.totient (ordTwo p) : ℂ)⁻¹)

/-- **Q-side identity (base 4):** AvgCharDoubleSum = QSideSum. -/
theorem AvgCharDoubleSumFour_eq_QSide (k : ℤ) (X : ℕ) :
    AvgCharDoubleSumFour k X = QSideSumFour k X := by
  unfold AvgCharDoubleSumFour QSideSumFour
  rw [Finset.sum_sigma']
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun pq => pq.2)
    (t := (admLeFour k X).sup (bigPrimeDivsFour k))
    (s := (admLeFour k X).sigma (bigPrimeDivsFour k)) ?_]
  · apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_bij (fun pq _ => pq.1)
    · intro pq hpq
      obtain ⟨hp, hq⟩ := Finset.mem_sigma.mp (Finset.mem_filter.mp hpq).1
      rw [Finset.mem_filter] at hpq ⊢
      exact ⟨hp, by rw [← hpq.2]; exact hq⟩
    · intro pq1 hpq1 pq2 hpq2 h
      obtain ⟨p1, q1⟩ := pq1
      obtain ⟨p2, q2⟩ := pq2
      rw [Finset.mem_filter] at hpq1 hpq2
      subst h
      congr 1
      exact hpq1.2.trans hpq2.2.symm
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact ⟨⟨p, q⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_sigma.mpr ⟨hp.1, hp.2⟩, rfl⟩, rfl⟩
    · intro pq hpq
      obtain ⟨hp, hq⟩ := Finset.mem_sigma.mp (Finset.mem_filter.mp hpq).1
      have h2 := avgCharPairFour_eq (mem_admLeFour_iff.mp hp).2 hq
      rw [(Finset.mem_filter.mp hpq).2] at h2 ⊢
      exact h2
  · intro pq hpq
    obtain ⟨hp, hq⟩ := Finset.mem_sigma.mp hpq
    exact Finset.mem_sup.mpr ⟨pq.1, hp, hq⟩

/-- **Q-side identity (base 2).** -/
theorem AvgCharDoubleSumTwo_eq_QSide (k : ℤ) (X : ℕ) :
    AvgCharDoubleSumTwo k X = QSideSumTwo k X := by
  unfold AvgCharDoubleSumTwo QSideSumTwo
  rw [Finset.sum_sigma']
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun pq => pq.2)
    (t := (admLeTwo k X).sup (bigPrimeDivsTwo k))
    (s := (admLeTwo k X).sigma (bigPrimeDivsTwo k)) ?_]
  · apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_bij (fun pq _ => pq.1)
    · intro pq hpq
      obtain ⟨hp, hq⟩ := Finset.mem_sigma.mp (Finset.mem_filter.mp hpq).1
      rw [Finset.mem_filter] at hpq ⊢
      exact ⟨hp, by rw [← hpq.2]; exact hq⟩
    · intro pq1 hpq1 pq2 hpq2 h
      obtain ⟨p1, q1⟩ := pq1
      obtain ⟨p2, q2⟩ := pq2
      rw [Finset.mem_filter] at hpq1 hpq2
      subst h
      congr 1
      exact hpq1.2.trans hpq2.2.symm
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact ⟨⟨p, q⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_sigma.mpr ⟨hp.1, hp.2⟩, rfl⟩, rfl⟩
    · intro pq hpq
      obtain ⟨hp, hq⟩ := Finset.mem_sigma.mp (Finset.mem_filter.mp hpq).1
      have h2 := avgCharPairTwo_eq (mem_admLeTwo_iff.mp hp).2 hq
      rw [(Finset.mem_filter.mp hpq).2] at h2 ⊢
      exact h2
  · intro pq hpq
    obtain ⟨hp, hq⟩ := Finset.mem_sigma.mp hpq
    exact Finset.mem_sup.mpr ⟨pq.1, hp, hq⟩

/-- **Q-side hypothesis (base 4).** -/
def QSHypFour (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop (QSideSumFour k)
    (fun X => ((mainFour k X : ℝ) : ℂ))

/-- **Q-side hypothesis (base 2).** -/
def QSHypTwo (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop (QSideSumTwo k)
    (fun X => ((mainTwo k X : ℝ) : ℂ))

/-- **QSHyp ⟺ HT-AD (base 4)** via MVHyp/double-sum identities. -/
theorem QSHypFour_iff_HTADFour (k : ℤ) :
    QSHypFour k ↔ HTADFour k := by
  have h1 : QSideSumFour k = AvgCharDoubleSumFour k :=
    funext fun X => (AvgCharDoubleSumFour_eq_QSide k X).symm
  unfold QSHypFour
  rw [h1]
  exact (MVHypFour_iff_AvgCharHypFour k).trans (HTADFour_iff_AvgCharHypFour k).symm

/-- **QSHyp ⟺ HT-AD (base 2).** -/
theorem QSHypTwo_iff_HTADTwo (k : ℤ) :
    QSHypTwo k ↔ HTADTwo k := by
  have h1 : QSideSumTwo k = AvgCharDoubleSumTwo k :=
    funext fun X => (AvgCharDoubleSumTwo_eq_QSide k X).symm
  unfold QSHypTwo
  rw [h1]
  exact (MVHypTwo_iff_AvgCharHypTwo k).trans (HTADTwo_iff_AvgCharHypTwo k).symm

/-- **Complete QSHyp chain (base 4, even k).** -/
theorem solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_QSHypFour
    {k : ℤ} (hk_even : Even k) (hk : k ≠ 0)
    (habc : AbcConjecture)
    (hS : Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop)
    (hqs : QSHypFour k) :
    (solutionSet k).Infinite :=
  solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_HTADFour
    hk_even hk habc hS ((QSHypFour_iff_HTADFour k).mp hqs)

/-- **Complete QSHyp chain (base 2).** -/
theorem solutionSet_infinite_of_eventually_omegaTwo_pos_of_tendsto_sumInvPrimeTwo_of_QSHypTwo
    {k : ℤ} (hk1 : k ≠ 1) {B₀ : ℕ}
    (hω : ∀ p > B₀, p ∈ admissibleTwoPrimes k → 0 < omegaTwo k p)
    (hS : Filter.Tendsto (sumInvPrimeTwo k) Filter.atTop Filter.atTop)
    (hqs : QSHypTwo k) :
    (solutionSet k).Infinite :=
  solutionSet_infinite_of_eventually_omegaTwo_pos_of_tendsto_sumInvPrimeTwo_of_HTADTwo
    hk1 hω hS ((QSHypTwo_iff_HTADTwo k).mp hqs)

end ProofGen.Erdos479
