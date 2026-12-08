module

public import ProofGen.Erdos479.Phase23HTAD
public import ProofGen.Erdos479.Phase11DivisorSpectrum

/-!
# Erdős Problem 479: Phase 24 — Averaged Character-Sum Form of HT-AD

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

HT-AD (`νSum − Main = o(Main)`, Phase 23) is equivalent, via the summed
orthogonality identity, to a first-moment averaged character-sum
hypothesis. Formalized here:

- `nuFour_sub_mainTermFour_eq` (+Two): per-prime identity
  `(ν_p − main_p : ℂ) = φ⁻¹ Σ_{χ≠1} χ(a_p⁻¹) T_p(χ)` (extracted from the
  Phase 15/16 orthogonality proofs, which exported only the bound).
- `AvgCharSumFour`/`AvgCharSumTwo` (ℂ-valued averaged sums) and
  `AvgCharHypFour`/`AvgCharHypTwo` (little-o against Main cast to ℂ).
- `HTADFour_iff_AvgCharHypFour` (+Two): the equivalence.
- Complete chains from `AvgCharHyp` in both tracks.

`AvgCharHyp` remains **open**: it is HT-AD repackaged in character terms —
strictly weaker than `err = o(main)` (cancellation across χ and p), but no
Mathlib theorem (large sieve / BV / uniform Chebotarev) implies it.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

theorem nuFour_sub_mainTermFour_eq {k : ℤ} {p : ℕ} (hp : p ∈ admissibleFourPrimes k) :
    (((nuFour k p : ℝ) - mainTermFour k p : ℝ) : ℂ) =
      (Nat.totient (ordFour p) : ℂ)⁻¹ *
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
          χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * charSumFour k p χ := by
  have hspec := discLogFour_spec hp
  have hcop : Nat.Coprime (discLogFour k p) (ordFour p) := discLogFour_coprime hp
  have hdpos : 0 < ordFour p := ordFour_pos_of_mem_admFour hp
  haveI : NeZero (ordFour p) := ⟨hdpos.ne'⟩
  have haunit : IsUnit ((discLogFour k p : ℕ) : ZMod (ordFour p)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hcop
  have hainv_unit : IsUnit (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) :=
    IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ haunit)
  have htotpos : 0 < Nat.totient (ordFour p) := Nat.totient_pos.mpr hdpos
  have htotneC : (Nat.totient (ordFour p) : ℂ) ≠ 0 := by
    exact_mod_cast htotpos.ne'
  have horth : ∀ q ∈ bigPrimeDivsFour k p,
      (∑ χ : DirichletCharacter ℂ (ordFour p),
        χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * χ (q : ZMod (ordFour p))) =
      if ((discLogFour k p : ℕ) : ZMod (ordFour p)) = (q : ZMod (ordFour p))
      then (Nat.totient (ordFour p) : ℂ) else 0 := by
    intro q _
    exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ haunit _
  have hfilter : hitPrimeDivsFour k p =
      (bigPrimeDivsFour k p).filter (fun q : ℕ =>
        ((discLogFour k p : ℕ) : ZMod (ordFour p)) = (q : ZMod (ordFour p))) := by
    unfold hitPrimeDivsFour
    apply Finset.filter_congr
    intro q _
    constructor
    · intro h
      rw [ZMod.natCast_eq_natCast_iff]
      exact h.symm
    · intro h
      have h' : discLogFour k p ≡ q [MOD ordFour p] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mp h
      exact h'.symm
  have hsum_id : (nuFour k p : ℂ) * (Nat.totient (ordFour p) : ℂ) =
      ∑ χ : DirichletCharacter ℂ (ordFour p),
        χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * charSumFour k p χ := by
    calc (nuFour k p : ℂ) * (Nat.totient (ordFour p) : ℂ)
        = ∑ _q ∈ hitPrimeDivsFour k p, (Nat.totient (ordFour p) : ℂ) := by
          simp [nuFour, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ q ∈ bigPrimeDivsFour k p,
            (if ((discLogFour k p : ℕ) : ZMod (ordFour p)) = (q : ZMod (ordFour p))
             then (Nat.totient (ordFour p) : ℂ) else 0) := by
          rw [hfilter, Finset.sum_filter]
      _ = ∑ q ∈ bigPrimeDivsFour k p,
            ∑ χ : DirichletCharacter ℂ (ordFour p),
              χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) *
                χ (q : ZMod (ordFour p)) :=
          Finset.sum_congr rfl (fun q hq => (horth q hq).symm)
      _ = ∑ χ : DirichletCharacter ℂ (ordFour p),
            ∑ q ∈ bigPrimeDivsFour k p,
              χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) *
                χ (q : ZMod (ordFour p)) := Finset.sum_comm
      _ = ∑ χ : DirichletCharacter ℂ (ordFour p),
            χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * charSumFour k p χ := by
          apply Finset.sum_congr rfl
          intro χ _
          rw [charSumFour, Finset.mul_sum]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun χ : DirichletCharacter ℂ (ordFour p) =>
      χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * charSumFour k p χ)
    (Finset.mem_univ (1 : DirichletCharacter ℂ (ordFour p)))
  have hmainχ : (1 : DirichletCharacter ℂ (ordFour p))
        (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * charSumFour k p 1 =
      (omegaFour k p : ℂ) := by
    rw [charSumFour_one, MulChar.one_apply hainv_unit, one_mul]
  have htot_eq : (nuFour k p : ℂ) * (Nat.totient (ordFour p) : ℂ) =
      (omegaFour k p : ℂ) + ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
        χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * charSumFour k p χ := by
    rw [hsum_id, ← hsplit, hmainχ]
  have hnu_eq : (nuFour k p : ℂ) =
      (omegaFour k p : ℂ) / (Nat.totient (ordFour p) : ℂ) +
        (Nat.totient (ordFour p) : ℂ)⁻¹ *
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
            χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * charSumFour k p χ := by
    have hdiv : (nuFour k p : ℂ) =
        ((omegaFour k p : ℂ) + ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
          χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * charSumFour k p χ) /
          (Nat.totient (ordFour p) : ℂ) := by
      rw [eq_div_iff htotneC]
      exact htot_eq
    rw [hdiv, add_div, div_eq_inv_mul, div_eq_inv_mul]
  have hS_le : ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
        χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * charSumFour k p χ‖ ≤
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
        ‖charSumFour k p χ‖ := by
    calc ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
          χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * charSumFour k p χ‖
        ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
            ‖χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * charSumFour k p χ‖ :=
          norm_sum_le _ _
      _ ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
            ‖charSumFour k p χ‖ := by
          apply Finset.sum_le_sum
          intro χ _
          rw [norm_mul]
          calc ‖χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹)‖ *
                ‖charSumFour k p χ‖
              ≤ 1 * ‖charSumFour k p χ‖ := by
                gcongr
                exact DirichletCharacter.norm_le_one _ _
            _ = ‖charSumFour k p χ‖ := one_mul _
  have hcast_main : ((mainTermFour k p : ℝ) : ℂ) =
      (omegaFour k p : ℂ) / (Nat.totient (ordFour p) : ℂ) := by
    simp [mainTermFour]
  have hdiffC : (((nuFour k p : ℝ) - mainTermFour k p : ℝ) : ℂ) =
      (Nat.totient (ordFour p) : ℂ)⁻¹ *
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
          χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * charSumFour k p χ := by
    push_cast
    rw [hnu_eq, hcast_main]
    ring
  exact hdiffC

set_option exponentiation.threshold 1000000 in
set_option maxRecDepth 100000 in
/-- Per-prime identity, main-minus-ν form (base 4). -/
theorem mainTermFour_sub_nuFour_eq {k : ℤ} {p : ℕ} (hp : p ∈ admissibleFourPrimes k) :
    (((mainTermFour k p - (nuFour k p : ℝ)) : ℝ) : ℂ) =
      -((Nat.totient (ordFour p) : ℂ)⁻¹ *
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
          χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * charSumFour k p χ) := by
  have h := nuFour_sub_mainTermFour_eq hp
  push_cast at h ⊢
  rw [← h]
  ring

theorem nuTwo_sub_mainTermTwo_eq {k : ℤ} {p : ℕ} (hp : p ∈ admissibleTwoPrimes k) :
    (((nuTwo k p : ℝ) - mainTermTwo k p : ℝ) : ℂ) =
      (Nat.totient (ordTwo p) : ℂ)⁻¹ *
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
          χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * charSumTwo k p χ := by
  have hspec := discLogTwo_spec hp
  have hcop : Nat.Coprime (discLogTwo k p) (ordTwo p) := discLogTwo_coprime hp
  have hdpos : 0 < ordTwo p := ordTwo_pos_of_mem_admFour hp
  haveI : NeZero (ordTwo p) := ⟨hdpos.ne'⟩
  have haunit : IsUnit ((discLogTwo k p : ℕ) : ZMod (ordTwo p)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hcop
  have hainv_unit : IsUnit (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) :=
    IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ haunit)
  have htotpos : 0 < Nat.totient (ordTwo p) := Nat.totient_pos.mpr hdpos
  have htotneC : (Nat.totient (ordTwo p) : ℂ) ≠ 0 := by
    exact_mod_cast htotpos.ne'
  have horth : ∀ q ∈ bigPrimeDivsTwo k p,
      (∑ χ : DirichletCharacter ℂ (ordTwo p),
        χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * χ (q : ZMod (ordTwo p))) =
      if ((discLogTwo k p : ℕ) : ZMod (ordTwo p)) = (q : ZMod (ordTwo p))
      then (Nat.totient (ordTwo p) : ℂ) else 0 := by
    intro q _
    exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ haunit _
  have hfilter : hitPrimeDivsTwo k p =
      (bigPrimeDivsTwo k p).filter (fun q : ℕ =>
        ((discLogTwo k p : ℕ) : ZMod (ordTwo p)) = (q : ZMod (ordTwo p))) := by
    unfold hitPrimeDivsTwo
    apply Finset.filter_congr
    intro q _
    constructor
    · intro h
      rw [ZMod.natCast_eq_natCast_iff]
      exact h.symm
    · intro h
      have h' : discLogTwo k p ≡ q [MOD ordTwo p] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mp h
      exact h'.symm
  have hsum_id : (nuTwo k p : ℂ) * (Nat.totient (ordTwo p) : ℂ) =
      ∑ χ : DirichletCharacter ℂ (ordTwo p),
        χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * charSumTwo k p χ := by
    calc (nuTwo k p : ℂ) * (Nat.totient (ordTwo p) : ℂ)
        = ∑ _q ∈ hitPrimeDivsTwo k p, (Nat.totient (ordTwo p) : ℂ) := by
          simp [nuTwo, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ q ∈ bigPrimeDivsTwo k p,
            (if ((discLogTwo k p : ℕ) : ZMod (ordTwo p)) = (q : ZMod (ordTwo p))
             then (Nat.totient (ordTwo p) : ℂ) else 0) := by
          rw [hfilter, Finset.sum_filter]
      _ = ∑ q ∈ bigPrimeDivsTwo k p,
            ∑ χ : DirichletCharacter ℂ (ordTwo p),
              χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) *
                χ (q : ZMod (ordTwo p)) :=
          Finset.sum_congr rfl (fun q hq => (horth q hq).symm)
      _ = ∑ χ : DirichletCharacter ℂ (ordTwo p),
            ∑ q ∈ bigPrimeDivsTwo k p,
              χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) *
                χ (q : ZMod (ordTwo p)) := Finset.sum_comm
      _ = ∑ χ : DirichletCharacter ℂ (ordTwo p),
            χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * charSumTwo k p χ := by
          apply Finset.sum_congr rfl
          intro χ _
          rw [charSumTwo, Finset.mul_sum]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun χ : DirichletCharacter ℂ (ordTwo p) =>
      χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * charSumTwo k p χ)
    (Finset.mem_univ (1 : DirichletCharacter ℂ (ordTwo p)))
  have hmainχ : (1 : DirichletCharacter ℂ (ordTwo p))
        (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * charSumTwo k p 1 =
      (omegaTwo k p : ℂ) := by
    rw [charSumTwo_one, MulChar.one_apply hainv_unit, one_mul]
  have htot_eq : (nuTwo k p : ℂ) * (Nat.totient (ordTwo p) : ℂ) =
      (omegaTwo k p : ℂ) + ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
        χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * charSumTwo k p χ := by
    rw [hsum_id, ← hsplit, hmainχ]
  have hnu_eq : (nuTwo k p : ℂ) =
      (omegaTwo k p : ℂ) / (Nat.totient (ordTwo p) : ℂ) +
        (Nat.totient (ordTwo p) : ℂ)⁻¹ *
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
            χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * charSumTwo k p χ := by
    have hdiv : (nuTwo k p : ℂ) =
        ((omegaTwo k p : ℂ) + ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
          χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * charSumTwo k p χ) /
          (Nat.totient (ordTwo p) : ℂ) := by
      rw [eq_div_iff htotneC]
      exact htot_eq
    rw [hdiv, add_div, div_eq_inv_mul, div_eq_inv_mul]
  have hS_le : ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
        χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * charSumTwo k p χ‖ ≤
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
        ‖charSumTwo k p χ‖ := by
    calc ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
          χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * charSumTwo k p χ‖
        ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
            ‖χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * charSumTwo k p χ‖ :=
          norm_sum_le _ _
      _ ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
            ‖charSumTwo k p χ‖ := by
          apply Finset.sum_le_sum
          intro χ _
          rw [norm_mul]
          calc ‖χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹)‖ *
                ‖charSumTwo k p χ‖
              ≤ 1 * ‖charSumTwo k p χ‖ := by
                gcongr
                exact DirichletCharacter.norm_le_one _ _
            _ = ‖charSumTwo k p χ‖ := one_mul _
  have hcast_main : ((mainTermTwo k p : ℝ) : ℂ) =
      (omegaTwo k p : ℂ) / (Nat.totient (ordTwo p) : ℂ) := by
    simp [mainTermTwo]
  have hdiffC : (((nuTwo k p : ℝ) - mainTermTwo k p : ℝ) : ℂ) =
      (Nat.totient (ordTwo p) : ℂ)⁻¹ *
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
          χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * charSumTwo k p χ := by
    push_cast
    rw [hnu_eq, hcast_main]
    ring
  exact hdiffC

/-- The averaged character sum (base 4): `Σ_{p≤X} φ(d_p)⁻¹ Σ_{χ≠1} χ(a_p⁻¹) T_p(χ)`. -/
noncomputable def AvgCharSumFour (k : ℤ) (X : ℕ) : ℂ :=
  ∑ p ∈ admLeFour k X, (Nat.totient (ordFour p) : ℂ)⁻¹ *
    ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
      χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * charSumFour k p χ

/-- The averaged character sum (base 2). -/
noncomputable def AvgCharSumTwo (k : ℤ) (X : ℕ) : ℂ :=
  ∑ p ∈ admLeTwo k X, (Nat.totient (ordTwo p) : ℂ)⁻¹ *
    ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
      χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * charSumTwo k p χ

/-- **Averaged character-sum hypothesis (base 4).** -/
def AvgCharHypFour (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop (AvgCharSumFour k)
    (fun X => ((mainFour k X : ℝ) : ℂ))

/-- **Averaged character-sum hypothesis (base 2).** -/
def AvgCharHypTwo (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop (AvgCharSumTwo k)
    (fun X => ((mainTwo k X : ℝ) : ℂ))

/-- Summed identity (base 4): cast of `νSum − Main` equals AvgCharSum. -/
theorem cast_nuSumFour_sub_mainFour_eq (k : ℤ) (X : ℕ) :
    (((nuSumFour k X - mainFour k X : ℝ)) : ℂ) = AvgCharSumFour k X := by
  unfold AvgCharSumFour nuSumFour mainFour
  rw [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have h := nuFour_sub_mainTermFour_eq (mem_admLeFour_iff.mp hp).2
  push_cast at h
  exact h

/-- Summed identity (base 2). -/
theorem cast_nuSumTwo_sub_mainTwo_eq (k : ℤ) (X : ℕ) :
    (((nuSumTwo k X - mainTwo k X : ℝ)) : ℂ) = AvgCharSumTwo k X := by
  unfold AvgCharSumTwo nuSumTwo mainTwo
  rw [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have h := nuTwo_sub_mainTermTwo_eq (mem_admLeTwo_iff.mp hp).2
  push_cast at h
  exact h

/-- **HT-AD ⟺ averaged character-sum hypothesis (base 4).** The two are the
same first-moment cancellation statement, in real and character form. -/
theorem HTADFour_iff_AvgCharHypFour (k : ℤ) :
    HTADFour k ↔ AvgCharHypFour k := by
  unfold HTADFour AvgCharHypFour
  rw [Asymptotics.isLittleO_iff, Asymptotics.isLittleO_iff]
  constructor
  · intro h c hc
    filter_upwards [h hc] with X hX
    rw [← cast_nuSumFour_sub_mainFour_eq, Complex.norm_real, Complex.norm_real]
    exact hX
  · intro h c hc
    filter_upwards [h hc] with X hX
    rw [← cast_nuSumFour_sub_mainFour_eq, Complex.norm_real, Complex.norm_real] at hX
    exact hX

/-- **HT-AD ⟺ averaged character-sum hypothesis (base 2).** -/
theorem HTADTwo_iff_AvgCharHypTwo (k : ℤ) :
    HTADTwo k ↔ AvgCharHypTwo k := by
  unfold HTADTwo AvgCharHypTwo
  rw [Asymptotics.isLittleO_iff, Asymptotics.isLittleO_iff]
  constructor
  · intro h c hc
    filter_upwards [h hc] with X hX
    rw [← cast_nuSumTwo_sub_mainTwo_eq, Complex.norm_real, Complex.norm_real]
    exact hX
  · intro h c hc
    filter_upwards [h hc] with X hX
    rw [← cast_nuSumTwo_sub_mainTwo_eq, Complex.norm_real, Complex.norm_real] at hX
    exact hX

/-- **Complete AvgChar chain (base 4, even k).** abc + `Σ_{P_k}1/p=∞` +
averaged character-sum hypothesis ⟹ infinite. -/
theorem solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_AvgCharHypFour
    {k : ℤ} (hk_even : Even k) (hk : k ≠ 0)
    (habc : AbcConjecture)
    (hS : Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop)
    (hach : AvgCharHypFour k) :
    (solutionSet k).Infinite :=
  solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_HTADFour
    hk_even hk habc hS ((HTADFour_iff_AvgCharHypFour k).mpr hach)

/-- **Complete AvgChar chain (base 2).** -/
theorem solutionSet_infinite_of_eventually_omegaTwo_pos_of_tendsto_sumInvPrimeTwo_of_AvgCharHypTwo
    {k : ℤ} (hk1 : k ≠ 1) {B₀ : ℕ}
    (hω : ∀ p > B₀, p ∈ admissibleTwoPrimes k → 0 < omegaTwo k p)
    (hS : Filter.Tendsto (sumInvPrimeTwo k) Filter.atTop Filter.atTop)
    (hach : AvgCharHypTwo k) :
    (solutionSet k).Infinite :=
  solutionSet_infinite_of_eventually_omegaTwo_pos_of_tendsto_sumInvPrimeTwo_of_HTADTwo
    hk1 hω hS ((HTADTwo_iff_AvgCharHypTwo k).mpr hach)

/-- `err = o(main)` ⟹ AvgCharHyp (base 4), via HT-AD. -/
theorem AvgCharHypFour_of_isLittleO_err {k : ℤ}
    (herr : Asymptotics.IsLittleO Filter.atTop (errSumFour k) (mainFour k)) :
    AvgCharHypFour k :=
  (HTADFour_iff_AvgCharHypFour k).mp (HTADFour_of_isLittleO_err herr)

/-- `err = o(main)` ⟹ AvgCharHyp (base 2), via HT-AD. -/
theorem AvgCharHypTwo_of_isLittleO_err {k : ℤ}
    (herr : Asymptotics.IsLittleO Filter.atTop (errSumTwo k) (mainTwo k)) :
    AvgCharHypTwo k :=
  (HTADTwo_iff_AvgCharHypTwo k).mp (HTADTwo_of_isLittleO_err herr)

/-- **Explicit witness (k=36):** `1738 ∈ A 36` (reciprocal pair 11·79;
Phase 11 witness, recertified in the Phase 24 S1 census). -/
theorem mem_A_36_1738 : 1738 ∈ A 36 := selfLog_witness_thirty_six

/-- **Explicit witness (k=36):** `21338 = 2·227·47 ∈ A 36`
(`4^47 ≡ 36 (mod 227)` and `47 ∣ 4^227 − 36`), via the self-log pair theorem. -/
theorem mem_A_36_21338 : 21338 ∈ A 36 := by
  have h := selfLog_two_mul_mem_A (k := 36) (p := 227) (a := 47)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

end ProofGen.Erdos479
