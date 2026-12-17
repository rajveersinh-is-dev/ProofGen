module

public import ProofGen.Erdos479.Phase22SignedEquid

/-!
# Erdős Problem 479: Phase 23 — HT-AD Averaged First-Moment Hypothesis

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Phase 22 S1 isolated the exact sufficient averaged form (HT-AD):
`Σ_{p≤X}(ν_p − main_p) = o(Main(X))`. Formalized here:

- `HTADFour` / `HTADTwo`: `IsLittleO` of `νSum − Main` against `Main`.
- `signedEquidHypFour_of_HTAD`: HT-AD ⟹ `SignedEquidHypFour` (δ=1/2 form).
- `abs_nuFour_sub_mainTermFour_le_errFour` (+Two): the two-sided orthogonality
  bound `|ν_p − main_p| ≤ err_p` (extracted from Phase 15/16 proofs, which
  exported only one side).
- `HTADFour_of_isLittleO_err`: `err = o(main)` ⟹ HT-AD (strictly weaker
  hypothesis, cancellation across p allowed).
- Complete chains with HT-AD in place of signed, both tracks.

HT-AD itself remains **open** (averaged first-moment cancellation across
varying moduli d_p; no Mathlib API).
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

theorem abs_nuFour_sub_mainTermFour_le_errFour {k : ℤ} {p : ℕ} (hp : p ∈ admissibleFourPrimes k) :
    |(nuFour k p : ℝ) - mainTermFour k p| ≤ errFour k p := by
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
  have hnormdiff : ‖(((nuFour k p : ℝ) - mainTermFour k p : ℝ) : ℂ)‖ ≤ errFour k p := by
    rw [hdiffC]
    unfold errFour
    calc ‖(Nat.totient (ordFour p) : ℂ)⁻¹ *
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
            χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * charSumFour k p χ‖
        = (Nat.totient (ordFour p) : ℝ)⁻¹ *
            ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
              χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * charSumFour k p χ‖ := by
          rw [norm_mul]
          congr 1
          simp [norm_inv]
      _ ≤ (Nat.totient (ordFour p) : ℝ)⁻¹ *
            ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
              ‖charSumFour k p χ‖ :=
          mul_le_mul_of_nonneg_left hS_le (by positivity)
  rw [Complex.norm_real, Real.norm_eq_abs] at hnormdiff
  exact hnormdiff

set_option exponentiation.threshold 1000000 in
set_option maxRecDepth 100000 in
/-- Two-sided orthogonality bound (base 4): `|ν_p − main_p| ≤ err_p`. -/
theorem abs_mainTermFour_sub_nuFour_le_errFour {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k) :
    |mainTermFour k p - (nuFour k p : ℝ)| ≤ errFour k p := by
  rw [abs_sub_comm]
  exact abs_nuFour_sub_mainTermFour_le_errFour hp

theorem abs_nuTwo_sub_mainTermTwo_le_errTwo {k : ℤ} {p : ℕ} (hp : p ∈ admissibleTwoPrimes k) :
    |(nuTwo k p : ℝ) - mainTermTwo k p| ≤ errTwo k p := by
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
  have hnormdiff : ‖(((nuTwo k p : ℝ) - mainTermTwo k p : ℝ) : ℂ)‖ ≤ errTwo k p := by
    rw [hdiffC]
    unfold errTwo
    calc ‖(Nat.totient (ordTwo p) : ℂ)⁻¹ *
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
            χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * charSumTwo k p χ‖
        = (Nat.totient (ordTwo p) : ℝ)⁻¹ *
            ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
              χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * charSumTwo k p χ‖ := by
          rw [norm_mul]
          congr 1
          simp [norm_inv]
      _ ≤ (Nat.totient (ordTwo p) : ℝ)⁻¹ *
            ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
              ‖charSumTwo k p χ‖ :=
          mul_le_mul_of_nonneg_left hS_le (by positivity)
  rw [Complex.norm_real, Real.norm_eq_abs] at hnormdiff
  exact hnormdiff

/-- **HT-AD (base 4).** Averaged first-moment cancellation:
`νSumFour − mainFour = o(mainFour)`. -/
def HTADFour (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop (fun X => nuSumFour k X - mainFour k X) (mainFour k)

/-- **HT-AD (base 2).** -/
def HTADTwo (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop (fun X => nuSumTwo k X - mainTwo k X) (mainTwo k)

/-- HT-AD ⟹ signed equidistribution (base 4), δ=1/2 form. -/
theorem signedEquidHypFour_of_HTAD {k : ℤ} (h : HTADFour k) :
    SignedEquidHypFour k := by
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (h.bound (show (0 : ℝ) < 1 / 2 by norm_num))
  refine ⟨X₀, fun X hX => ?_⟩
  have hnorm := hX₀ X hX
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg mainFour_nonneg] at hnorm
  have := (abs_le.mp hnorm).1
  linarith

/-- HT-AD ⟹ signed equidistribution (base 2), δ=1/2 form. -/
theorem signedEquidHypTwo_of_HTAD {k : ℤ} (h : HTADTwo k) :
    SignedEquidHypTwo k := by
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (h.bound (show (0 : ℝ) < 1 / 2 by norm_num))
  refine ⟨X₀, fun X hX => ?_⟩
  have hnorm := hX₀ X hX
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg mainTwo_nonneg] at hnorm
  have := (abs_le.mp hnorm).1
  linarith

/-- Summed two-sided bound (base 4): `|νSum − main| ≤ errSum`. -/
theorem abs_nuSumFour_sub_mainFour_le_errSumFour (k : ℤ) (X : ℕ) :
    |nuSumFour k X - mainFour k X| ≤ errSumFour k X := by
  unfold nuSumFour mainFour errSumFour
  rw [abs_le]
  constructor
  · have hle : (∑ p ∈ admLeFour k X, mainTermFour k p) -
          (∑ p ∈ admLeFour k X, errFour k p) ≤
        (∑ p ∈ admLeFour k X, (nuFour k p : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum (fun p hp =>
        mainTermFour_sub_errFour_le (mem_admLeFour_iff.mp hp).2)
    linarith
  · have hle : (∑ p ∈ admLeFour k X, (nuFour k p : ℝ)) -
          (∑ p ∈ admLeFour k X, mainTermFour k p) ≤
        (∑ p ∈ admLeFour k X, errFour k p) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum (fun p hp => ?_)
      have h := abs_nuFour_sub_mainTermFour_le_errFour (mem_admLeFour_iff.mp hp).2
      have := (abs_le.mp h).2
      linarith
    linarith

/-- Summed two-sided bound (base 2). -/
theorem abs_nuSumTwo_sub_mainTwo_le_errSumTwo (k : ℤ) (X : ℕ) :
    |nuSumTwo k X - mainTwo k X| ≤ errSumTwo k X := by
  unfold nuSumTwo mainTwo errSumTwo
  rw [abs_le]
  constructor
  · have hle : (∑ p ∈ admLeTwo k X, mainTermTwo k p) -
          (∑ p ∈ admLeTwo k X, errTwo k p) ≤
        (∑ p ∈ admLeTwo k X, (nuTwo k p : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum (fun p hp =>
        mainTermTwo_sub_errTwo_le (mem_admLeTwo_iff.mp hp).2)
    linarith
  · have hle : (∑ p ∈ admLeTwo k X, (nuTwo k p : ℝ)) -
          (∑ p ∈ admLeTwo k X, mainTermTwo k p) ≤
        (∑ p ∈ admLeTwo k X, errTwo k p) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum (fun p hp => ?_)
      have h := abs_nuTwo_sub_mainTermTwo_le_errTwo (mem_admLeTwo_iff.mp hp).2
      have := (abs_le.mp h).2
      linarith
    linarith

/-- `err = o(main)` ⟹ HT-AD (base 4): summed two-sided bound. -/
theorem HTADFour_of_isLittleO_err {k : ℤ}
    (herr : Asymptotics.IsLittleO Filter.atTop (errSumFour k) (mainFour k)) :
    HTADFour k := by
  have hbig : (fun X => nuSumFour k X - mainFour k X) =O[Filter.atTop] errSumFour k :=
    Asymptotics.IsBigO.of_bound' (Filter.Eventually.of_forall (fun X => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg errSumFour_nonneg]
      exact abs_nuSumFour_sub_mainFour_le_errSumFour k X))
  exact hbig.trans_isLittleO herr

/-- `err = o(main)` ⟹ HT-AD (base 2). -/
theorem HTADTwo_of_isLittleO_err {k : ℤ}
    (herr : Asymptotics.IsLittleO Filter.atTop (errSumTwo k) (mainTwo k)) :
    HTADTwo k := by
  have hbig : (fun X => nuSumTwo k X - mainTwo k X) =O[Filter.atTop] errSumTwo k :=
    Asymptotics.IsBigO.of_bound' (Filter.Eventually.of_forall (fun X => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg errSumTwo_nonneg]
      exact abs_nuSumTwo_sub_mainTwo_le_errSumTwo k X))
  exact hbig.trans_isLittleO herr

/-- **Complete HT-AD chain (base 4, even k).** abc + `Σ_{P_k}1/p=∞` + HT-AD
⟹ `(solutionSet k).Infinite`. -/
theorem solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_HTADFour
    {k : ℤ} (hk_even : Even k) (hk : k ≠ 0)
    (habc : AbcConjecture)
    (hS : Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop)
    (hhtad : HTADFour k) :
    (solutionSet k).Infinite :=
  solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_signedEquidFour
    hk_even hk habc hS (signedEquidHypFour_of_HTAD hhtad)

/-- **Complete HT-AD chain (base 2).** -/
theorem solutionSet_infinite_of_eventually_omegaTwo_pos_of_tendsto_sumInvPrimeTwo_of_HTADTwo
    {k : ℤ} (hk1 : k ≠ 1) {B₀ : ℕ}
    (hω : ∀ p > B₀, p ∈ admissibleTwoPrimes k → 0 < omegaTwo k p)
    (hS : Filter.Tendsto (sumInvPrimeTwo k) Filter.atTop Filter.atTop)
    (hhtad : HTADTwo k) :
    (solutionSet k).Infinite :=
  solutionSet_infinite_of_eventually_omegaTwo_pos_of_tendsto_sumInvPrimeTwo_of_signedEquidTwo
    hk1 hω hS (signedEquidHypTwo_of_HTAD hhtad)

/-- **k = −3 conditional (odd track).** Master supply at −3 ⟹ infinite. -/
theorem solutionSet_infinite_neg_three_of_supply
    (h : ReciprocalTwoPrimeSupply (-3)) :
    (solutionSet (-3)).Infinite :=
  reciprocalTwoPrimeSupply_implies_solutionSet_infinite (by norm_num) h

/-- **k = −3 complete conditional chain (base 2).** Eventual `ω₂ ≥ 1` at −3 +
`Σ_{P_{−3}}1/p=∞` + HT-AD at −3 ⟹ infinite; all inputs open. -/
theorem solutionSet_infinite_neg_three_of_eventually_omegaTwo_of_tendsto_sumInvPrimeTwo_of_HTADTwo
    {B₀ : ℕ}
    (hω : ∀ p > B₀, p ∈ admissibleTwoPrimes (-3) → 0 < omegaTwo (-3) p)
    (hS : Filter.Tendsto (sumInvPrimeTwo (-3)) Filter.atTop Filter.atTop)
    (hhtad : HTADTwo (-3)) :
    (solutionSet (-3)).Infinite :=
  solutionSet_infinite_of_eventually_omegaTwo_pos_of_tendsto_sumInvPrimeTwo_of_HTADTwo
    (by norm_num) hω hS hhtad

/-- HT-AD gives the signed bound at every level `δ < 1` (base 4). -/
theorem eventually_le_nuSumFour_of_HTAD {k : ℤ} {δ : ℝ} (hδ : δ < 1)
    (h : HTADFour k) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → δ * mainFour k X ≤ nuSumFour k X := by
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (h.bound (show (0 : ℝ) < 1 - δ by linarith))
  refine ⟨X₀, fun X hX => ?_⟩
  have hnorm := hX₀ X hX
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg mainFour_nonneg] at hnorm
  have hδ0 : (0 : ℝ) ≤ (1 - δ) * mainFour k X :=
    mul_nonneg (by linarith) mainFour_nonneg
  have h1 := (abs_le.mp hnorm).1
  linarith

/-- HT-AD gives the signed bound at every level `δ < 1` (base 2). -/
theorem eventually_le_nuSumTwo_of_HTAD {k : ℤ} {δ : ℝ} (hδ : δ < 1)
    (h : HTADTwo k) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → δ * mainTwo k X ≤ nuSumTwo k X := by
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (h.bound (show (0 : ℝ) < 1 - δ by linarith))
  refine ⟨X₀, fun X hX => ?_⟩
  have hnorm := hX₀ X hX
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg mainTwo_nonneg] at hnorm
  have hδ0 : (0 : ℝ) ≤ (1 - δ) * mainTwo k X :=
    mul_nonneg (by linarith) mainTwo_nonneg
  have h1 := (abs_le.mp hnorm).1
  linarith

/-- **Explicit witness:** `5 ∈ A (-3)` (first finite seed, cf. Phase 23 S2
dossier: spectrum-data collapse to six distinct values). -/
theorem five_mem_A_neg_three : 5 ∈ A (-3) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 1000000 in
set_option maxRecDepth 100000 in
/-- **Explicit witness:** `917 ∈ A (-3)`. -/
theorem mem_A_neg_three_917 : 917 ∈ A (-3) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 1000000 in
set_option maxRecDepth 100000 in
/-- **Explicit witness:** `3223 ∈ A (-3)`. -/
theorem mem_A_neg_three_3223 : 3223 ∈ A (-3) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 1000000 in
set_option maxRecDepth 100000 in
/-- **Explicit witness:** `62911 ∈ A (-3)`. -/
theorem mem_A_neg_three_62911 : 62911 ∈ A (-3) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 1000000 in
set_option maxRecDepth 100000 in
/-- **Explicit witness:** `326329 ∈ A (-3)`. -/
theorem mem_A_neg_three_326329 : 326329 ∈ A (-3) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 1000000 in
set_option maxRecDepth 100000 in
/-- **Explicit witness:** `395819 ∈ A (-3)`. -/
theorem mem_A_neg_three_395819 : 395819 ∈ A (-3) := ⟨by norm_num, by decide⟩

end ProofGen.Erdos479
