module

public import ProofGen.Erdos479.Phase12SupplyEquivalence
public import ProofGen.Erdos479.Phase9PrimePairConstruction
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Erdős Problem 479: Phase 15 — Finite Averaged Bridge (HD′½, Steps C–F)

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

This module formalizes the finite-combinatorics part of the averaged-supply bridge
designed in `research/phase15/PHASE15_HD_BRIDGE_DESIGN.md`:

1. Concrete definitions: admissible primes up to `X`, reduced large prime divisors
   of `4 ^ p - k`, hit count `nuFour`, character sums, main/error terms and sums.
2. The orthogonality bound `mainTermFour_sub_errFour_le` (hence
   `hdPerPrimeBound_all`: `HDPerPrimeBound` holds unconditionally) and the summed
   inequality `mainFour - errSumFour ≤ nuSumFour`.
3. `HDPrimeHalf`: divergence of the main term plus eventual error at most half
   the main term.
4. `hdPrimeHalf_reciprocalFourPrimeSupply`: the conditional bridge to
   `ReciprocalFourPrimeSupply`. **It does not prove `HDPrimeHalf` for any `k`**;
   the per-prime character bound is discharged by orthogonality in this module.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- Boolean test for admissibility (avoids decidability friction in filters). -/
noncomputable def admFourBool (k : ℤ) (p : ℕ) : Bool :=
  decide (p.Prime ∧ 2 < p ∧ ¬ (p : ℤ) ∣ k ∧
    orderOf (k : ZMod p) = orderOf (4 : ZMod p))

/-- Admissible primes up to `X`. -/
noncomputable def admLeFour (k : ℤ) (X : ℕ) : Finset ℕ :=
  (Finset.Icc 0 X).filter fun p => admFourBool k p = true

/-- The order of `4` modulo `p`. -/
noncomputable def ordFour (p : ℕ) : ℕ := orderOf (4 : ZMod p)

/-- A chosen discrete logarithm of `k` base `4` modulo `p` (junk value `0` outside
the existence case; all lemmas are stated under admissibility). -/
noncomputable def discLogFour (k : ℤ) (p : ℕ) : ℕ :=
  if h : ∃ a : ℕ, a < ordFour p ∧ (4 : ZMod p) ^ a = (k : ZMod p)
  then Classical.choose h else 0

/-- Large prime divisors of `4 ^ p - k` not dividing the order modulus. -/
noncomputable def bigPrimeDivsFour (k : ℤ) (p : ℕ) : Finset ℕ :=
  (((4 : ℤ) ^ p - k).natAbs.primeFactors).filter fun q => p < q ∧ ¬ q ∣ ordFour p

/-- The reduced large-prime-divisor count `ω(p)`. -/
noncomputable def omegaFour (k : ℤ) (p : ℕ) : ℕ := (bigPrimeDivsFour k p).card

/-- Prime divisors in the supply class `a_p (mod d_p)`. -/
noncomputable def hitPrimeDivsFour (k : ℤ) (p : ℕ) : Finset ℕ :=
  (bigPrimeDivsFour k p).filter fun q => q ≡ discLogFour k p [MOD ordFour p]

/-- The hit count `ν(p)`. -/
noncomputable def nuFour (k : ℤ) (p : ℕ) : ℕ := (hitPrimeDivsFour k p).card

/-- Character sum `T_p(χ)` over the reduced large prime divisors. -/
noncomputable def charSumFour (k : ℤ) (p : ℕ)
    (χ : DirichletCharacter ℂ (ordFour p)) : ℂ :=
  ∑ q ∈ bigPrimeDivsFour k p, χ (q : ZMod (ordFour p))

/-- Main term `ω(p) / φ(d_p)`. -/
noncomputable def mainTermFour (k : ℤ) (p : ℕ) : ℝ :=
  (omegaFour k p : ℝ) / (Nat.totient (ordFour p) : ℝ)

/-- Error term `(1 / φ(d_p)) ∑_{χ ≠ 1} ‖T_p(χ)‖`. -/
noncomputable def errFour (k : ℤ) (p : ℕ) : ℝ :=
  (Nat.totient (ordFour p) : ℝ)⁻¹ *
    ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
      ‖charSumFour k p χ‖

/-- Summed main term up to `X`. -/
noncomputable def mainFour (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeFour k X, mainTermFour k p

/-- Summed error term up to `X`. -/
noncomputable def errSumFour (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeFour k X, errFour k p

/-- Summed hit count up to `X`, as a real number. -/
noncomputable def nuSumFour (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeFour k X, (nuFour k p : ℝ)

/-- The per-prime character bound (orthogonality step), isolated as a hypothesis. -/
def HDPerPrimeBound (k : ℤ) : Prop :=
  ∀ p ∈ admissibleFourPrimes k,
    mainTermFour k p - errFour k p ≤ (nuFour k p : ℝ)

/-- **HD′½**: divergence of the main term and eventual error at most half the main
term. Assumed, not proved, for `k ∈ K_remaining`. -/
def HDPrimeHalf (k : ℤ) : Prop :=
  Filter.Tendsto (mainFour k) Filter.atTop Filter.atTop ∧
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → errSumFour k X ≤ (1 / 2) * mainFour k X

theorem mem_admLeFour_iff {k : ℤ} {X p : ℕ} :
    p ∈ admLeFour k X ↔ p ≤ X ∧ p ∈ admissibleFourPrimes k := by
  simp [admLeFour, admFourBool, admissibleFourPrimes]

theorem admLeFour_mono {k : ℤ} {X Y : ℕ} (hXY : X ≤ Y) :
    admLeFour k X ⊆ admLeFour k Y := by
  intro p hp
  rw [mem_admLeFour_iff] at hp ⊢
  exact ⟨hp.1.trans hXY, hp.2⟩

theorem discLogFour_spec {k : ℤ} {p : ℕ} (hp : p ∈ admissibleFourPrimes k) :
    discLogFour k p < ordFour p ∧ (4 : ZMod p) ^ discLogFour k p = (k : ZMod p) := by
  obtain ⟨hpPrime, hp2gt, hpk, hord⟩ := hp
  have hp_ne2 : p ≠ 2 := by omega
  have horddvd : orderOf (k : ZMod p) ∣ orderOf (4 : ZMod p) := by
    rw [hord]
  have hex : ∃ a : ℕ, a < ordFour p ∧ (4 : ZMod p) ^ a = (k : ZMod p) :=
    exists_discreteLog_four_of_orderOf_dvd hpPrime hp_ne2 hpk horddvd
  unfold discLogFour
  rw [dif_pos hex]
  exact Classical.choose_spec hex

theorem ordFour_pos_of_mem_admFour {k : ℤ} {p : ℕ} (hp : p ∈ admissibleFourPrimes k) :
    0 < ordFour p := by
  obtain ⟨hpPrime, hp2gt, -, -⟩ := hp
  have : Fact p.Prime := ⟨hpPrime⟩
  have hp_ne2 : p ≠ 2 := by omega
  have h4ne : (4 : ZMod p) ≠ 0 := by
    intro hz
    have hh := (ZMod.natCast_eq_zero_iff 4 p).1 (by simpa using hz)
    have hp2dvd : p ∣ 2 := hpPrime.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using hh)
    exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq hpPrime Nat.prime_two).mp hp2dvd)
  exact Nat.pos_of_dvd_of_pos (ZMod.orderOf_dvd_card_sub_one h4ne)
    (Nat.sub_pos_of_lt hpPrime.one_lt)

theorem discLogFour_coprime {k : ℤ} {p : ℕ} (hp : p ∈ admissibleFourPrimes k) :
    Nat.Coprime (discLogFour k p) (ordFour p) := by
  obtain ⟨-, ha_eq⟩ := discLogFour_spec hp
  obtain ⟨hpPrime, hp2gt, -, hord⟩ := hp
  exact gcd_pow_discreteLog_orderOf hpPrime (by omega) hord ha_eq

theorem mem_bigPrimeDivsFour_iff {k : ℤ} {p q : ℕ}
    (hN : (4 : ℤ) ^ p - k ≠ 0) :
    q ∈ bigPrimeDivsFour k p ↔ q.Prime ∧ p < q ∧ ¬ q ∣ ordFour p ∧
      (q : ℤ) ∣ (4 : ℤ) ^ p - k := by
  simp only [bigPrimeDivsFour, Finset.mem_filter, Nat.mem_primeFactors, ne_eq,
    Int.natCast_dvd]
  constructor
  · rintro ⟨⟨hprime, hdvd, _⟩, hlt, hndvd⟩
    exact ⟨hprime, hlt, hndvd, hdvd⟩
  · rintro ⟨hprime, hlt, hndvd, hdvd⟩
    exact ⟨⟨hprime, hdvd, Int.natAbs_ne_zero.mpr hN⟩, hlt, hndvd⟩

/-- Every retained prime divisor is a unit modulo `ordFour p`. -/
theorem isUnit_cast_of_mem_bigPrimeDivsFour {k : ℤ} {p q : ℕ}
    (hq : q ∈ bigPrimeDivsFour k p) : IsUnit (q : ZMod (ordFour p)) := by
  obtain ⟨hqmem, -, hndvd⟩ := Finset.mem_filter.mp hq
  rw [Nat.mem_primeFactors] at hqmem
  exact (ZMod.isUnit_iff_coprime q (ordFour p)).mpr
    ((hqmem.1.coprime_iff_not_dvd).mpr hndvd)

/-- The principal character sum is the reduced divisor count. -/
theorem charSumFour_one {k : ℤ} {p : ℕ} :
    charSumFour k p 1 = (omegaFour k p : ℂ) := by
  unfold charSumFour omegaFour
  calc (∑ q ∈ bigPrimeDivsFour k p, (1 : DirichletCharacter ℂ (ordFour p)) (q : ZMod (ordFour p)))
      = ∑ _q ∈ bigPrimeDivsFour k p, (1 : ℂ) :=
        Finset.sum_congr rfl (fun q hq => MulChar.one_apply (isUnit_cast_of_mem_bigPrimeDivsFour hq))
    _ = ((bigPrimeDivsFour k p).card : ℂ) := by simp

/-- A positive hit count yields a supply divisor at `p`. -/
theorem exists_prime_of_zero_lt_nuFour {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k) (h : 0 < nuFour k p) :
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q : ℤ) ∣ (4 : ℤ) ^ p - k ∧
      q ≡ discLogFour k p [MOD ordFour p] := by
  obtain ⟨q, hqhit⟩ := Finset.card_pos.mp h
  have hqbig : q ∈ bigPrimeDivsFour k p := Finset.mem_filter.mp hqhit |>.1
  have hqmod : q ≡ discLogFour k p [MOD ordFour p] := Finset.mem_filter.mp hqhit |>.2
  obtain ⟨hqmem, hq_lt, -⟩ := Finset.mem_filter.mp hqbig
  rw [Nat.mem_primeFactors] at hqmem
  obtain ⟨hprime, hqdvd, hN⟩ := hqmem
  exact ⟨q, hprime, hq_lt, Int.natCast_dvd.mpr hqdvd, hqmod⟩

/-- **Per-prime character bound.** For admissible `p`,
`mainTermFour k p - errFour k p ≤ ν(p)`, by Dirichlet-character orthogonality.
This discharges `HDPerPrimeBound` (see `hdPerPrimeBound_all` below). -/
theorem mainTermFour_sub_errFour_le {k : ℤ} {p : ℕ} (hp : p ∈ admissibleFourPrimes k) :
    mainTermFour k p - errFour k p ≤ (nuFour k p : ℝ) := by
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
  rw [Complex.norm_real] at hnormdiff
  have habs := (abs_le.mp hnormdiff).1
  linarith

/-- The per-prime character bound holds unconditionally (orthogonality). -/
theorem hdPerPrimeBound_all (k : ℤ) : HDPerPrimeBound k :=
  fun _ hp => mainTermFour_sub_errFour_le hp

/-- Summed bridge inequality, assuming the per-prime character bound. -/
theorem mainFour_sub_errSumFour_le_nuSumFour {k : ℤ} (hper : HDPerPrimeBound k) (X : ℕ) :
    mainFour k X - errSumFour k X ≤ nuSumFour k X := by
  unfold mainFour errSumFour nuSumFour
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro p hp
  exact hper p (mem_admLeFour_iff.mp hp).2

/-- The hit sum is eventually constant if all large hits vanish. -/
theorem nuSumFour_eq_of_forall_zero_gt {k : ℤ} {B₀ : ℕ}
    (h : ∀ p > B₀, p ∈ admissibleFourPrimes k → nuFour k p = 0) :
    ∀ X ≥ B₀, nuSumFour k X = nuSumFour k B₀ := by
  intro X hX
  unfold nuSumFour
  exact (Finset.sum_subset (admLeFour_mono hX) (fun p hpX hpB => by
    have hpAdm : p ∈ admissibleFourPrimes k := (mem_admLeFour_iff.mp hpX).2
    have hp_gt : B₀ < p := by
      by_contra hple
      push Not at hple
      exact hpB (mem_admLeFour_iff.mpr ⟨hple, hpAdm⟩)
    rw [h p hp_gt hpAdm]
    simp)).symm

/-- **Averaged hits are unbounded** under `HDPerPrimeBound` and `HDPrimeHalf`. -/
theorem hdPrimeHalf_unbounded {k : ℤ} (hper : HDPerPrimeBound k) (H : HDPrimeHalf k) :
    ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p ∈ admissibleFourPrimes k ∧ 0 < nuFour k p := by
  intro B
  by_contra hcon
  push Not at hcon
  have hzero : ∀ p > B, p ∈ admissibleFourPrimes k → nuFour k p = 0 := by
    intro p hpB hpAdm
    have hle : nuFour k p ≤ 0 := hcon p hpB hpAdm
    omega
  obtain ⟨X0, hX0⟩ := H.2
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp
    (H.1.eventually_gt_atTop (2 * nuSumFour k B))
  set X := max (max X0 B) X1 with hXdef
  have hX0le : X0 ≤ X := le_trans (le_max_left _ _) (le_max_left _ _)
  have hBle : B ≤ X := le_trans (le_max_right _ _) (le_max_left _ _)
  have hX1le : X1 ≤ X := le_max_right _ _
  have hmain : 2 * nuSumFour k B < mainFour k X := hX1 X hX1le
  have herr : errSumFour k X ≤ (1 / 2) * mainFour k X := hX0 X hX0le
  have hineq : mainFour k X - errSumFour k X ≤ nuSumFour k X :=
    mainFour_sub_errSumFour_le_nuSumFour hper X
  have hconst : nuSumFour k X = nuSumFour k B := nuSumFour_eq_of_forall_zero_gt hzero X hBle
  linarith

/-- **Conditional bridge:** per-prime character bound plus `HDPrimeHalf` implies the
master supply `ReciprocalFourPrimeSupply`. (The per-prime bound is discharged
unconditionally by `hdPerPrimeBound_all`; only `HDPrimeHalf` remains assumed.) -/
theorem hdPrimeHalf_reciprocalFourPrimeSupply_of_perPrimeBound {k : ℤ}
    (hper : HDPerPrimeBound k) (H : HDPrimeHalf k) :
    ReciprocalFourPrimeSupply k := by
  intro B
  obtain ⟨p, hBp, hpAdm, hnu⟩ := hdPrimeHalf_unbounded hper H B
  obtain ⟨q, hqprime, hpq, hqdvd, hqmod⟩ := exists_prime_of_zero_lt_nuFour hpAdm hnu
  obtain ⟨ha_lt, ha_eq⟩ := discLogFour_spec hpAdm
  obtain ⟨hp, hp2, -, -⟩ := hpAdm
  exact ⟨p, q, discLogFour k p, hBp, hpq, hp, hqprime, hp2, ha_lt, ha_eq, hqdvd, hqmod⟩

/-- **Conditional HD′ bridge (final form).** `HDPrimeHalf k` alone implies
`ReciprocalFourPrimeSupply k`: the per-prime character bound is discharged by
orthogonality (`hdPerPrimeBound_all`). `HDPrimeHalf` itself remains an open
analytic hypothesis. -/
theorem hdPrimeHalf_reciprocalFourPrimeSupply {k : ℤ} (H : HDPrimeHalf k) :
    ReciprocalFourPrimeSupply k :=
  hdPrimeHalf_reciprocalFourPrimeSupply_of_perPrimeBound (hdPerPrimeBound_all k) H

/-- **Final conditional form.** `HDPrimeHalf k` implies `(solutionSet k).Infinite`
for even `k ≠ 0`, via the master supply bridge. -/
theorem hdPrimeHalf_solutionSet_infinite {k : ℤ} (hk_even : Even k) (hk0 : k ≠ 0)
    (H : HDPrimeHalf k) : (solutionSet k).Infinite :=
  reciprocalFourPrimeSupply_implies_infinite hk_even hk0
    (hdPrimeHalf_reciprocalFourPrimeSupply H)

/-- Error terms are nonnegative. -/
theorem errFour_nonneg {k : ℤ} {p : ℕ} : 0 ≤ errFour k p := by
  unfold errFour
  positivity

/-- Main terms are nonnegative. -/
theorem mainTermFour_nonneg {k : ℤ} {p : ℕ} : 0 ≤ mainTermFour k p := by
  unfold mainTermFour
  positivity

/-- Summed error terms are nonnegative. -/
theorem errSumFour_nonneg {k : ℤ} {X : ℕ} : 0 ≤ errSumFour k X := by
  unfold errSumFour
  exact Finset.sum_nonneg (fun p _ => errFour_nonneg)

/-- Summed main terms are nonnegative. -/
theorem mainFour_nonneg {k : ℤ} {X : ℕ} : 0 ≤ mainFour k X := by
  unfold mainFour
  exact Finset.sum_nonneg (fun p _ => mainTermFour_nonneg)

/-- **Little-o implies the half bound.** If `errSumFour k =o[atTop] mainFour k`,
then eventually `errSumFour k X ≤ (1 / 2) * mainFour k X`. -/
theorem eventually_errSumFour_le_half_of_isLittleO {k : ℤ}
    (h : Asymptotics.IsLittleO Filter.atTop (errSumFour k) (mainFour k)) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → errSumFour k X ≤ (1 / 2) * mainFour k X := by
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp
    (h.bound (show (0 : ℝ) < 1 / 2 by norm_num))
  refine ⟨X0, fun X hX => ?_⟩
  have hnorm := hX0 X hX
  rwa [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg errSumFour_nonneg, abs_of_nonneg mainFour_nonneg] at hnorm

/-! ## Phase 17: redundancy, smoothness reformulation, and the dichotomy -/

/-- **Redundancy of the reduced condition.** For admissible `p`, every prime
`q > p` automatically satisfies `¬ q ∣ ordFour p`, because
`ordFour p ∣ (p - 1) / 2 < p < q` and `ordFour p > 0`. Hence the `q ∤ d_p`
filter in `bigPrimeDivsFour` is redundant on the `q > p` range. -/
theorem not_dvd_ordFour_of_gt {k : ℤ} {p q : ℕ} (hp : p ∈ admissibleFourPrimes k)
    (hq : p < q) : ¬ q ∣ ordFour p := by
  have hpos : 0 < ordFour p := ordFour_pos_of_mem_admFour hp
  obtain ⟨hpPrime, hp2gt, -, -⟩ := hp
  intro hqdvd
  have hle1 : q ≤ ordFour p := Nat.le_of_dvd hpos hqdvd
  have hle2 : ordFour p ≤ (p - 1) / 2 :=
    Nat.le_of_dvd (by omega) (orderOf_four_dvd_half hpPrime (by omega))
  omega

/-- **Smoothness reformulation.** For admissible `p` with `4 ^ p ≠ k`,
`omegaFour k p = 0` iff every prime divisor of `4 ^ p - k` is at most `p`
(i.e. `4 ^ p - k` is `p`-smooth). -/
theorem omegaFour_eq_zero_iff_smooth {k : ℤ} {p : ℕ} (hp : p ∈ admissibleFourPrimes k)
    (hN : (4 : ℤ) ^ p - k ≠ 0) :
    omegaFour k p = 0 ↔ ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (4 : ℤ) ^ p - k → q ≤ p := by
  constructor
  · intro hω q hqprime hqdvd
    by_contra hgt
    push Not at hgt
    have hqmem : q ∈ bigPrimeDivsFour k p := by
      rw [mem_bigPrimeDivsFour_iff hN]
      exact ⟨hqprime, hgt, not_dvd_ordFour_of_gt hp hgt, hqdvd⟩
    have hpos : 0 < omegaFour k p := Finset.card_pos.mpr ⟨q, hqmem⟩
    omega
  · intro hsmooth
    unfold omegaFour
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro q hqmem
    obtain ⟨hqprime, hq_lt, -, hqdvd⟩ := (mem_bigPrimeDivsFour_iff hN).mp hqmem
    exact absurd (hsmooth q hqprime hqdvd) (by omega)

/-- **Per-prime dichotomy.** If `p` is admissible and not a hit (`ν(p) = 0`),
then its main term is dominated by its error term. -/
theorem mainTermFour_le_errFour_of_nuFour_eq_zero {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k) (hν : nuFour k p = 0) :
    mainTermFour k p ≤ errFour k p := by
  have h := mainTermFour_sub_errFour_le hp
  rw [hν] at h
  simp only [Nat.cast_zero] at h
  linarith

/-- **Summed dichotomy.** If all large admissible primes are non-hits, the main
sum is at most the error sum plus a fixed finite prefix. -/
theorem mainFour_le_errSumFour_add_of_forall_nuFour_eq_zero {k : ℤ} {B₀ : ℕ}
    (h : ∀ p > B₀, p ∈ admissibleFourPrimes k → nuFour k p = 0) {X : ℕ} (hX : B₀ ≤ X) :
    mainFour k X ≤ errSumFour k X + nuSumFour k B₀ := by
  have hle := mainFour_sub_errSumFour_le_nuSumFour (hdPerPrimeBound_all k) X
  have hconst : nuSumFour k X = nuSumFour k B₀ :=
    nuSumFour_eq_of_forall_zero_gt h X hX
  linarith

/-- **Necessity of divergence.** If hits are bounded and the error is eventually
at most half the main term, then the main sum is bounded. Contrapositively, the
divergence clause of `HDPrimeHalf` is necessary for unbounded hits under the
error clause. -/
theorem bounded_mainFour_of_bounded_hits {k : ℤ} {B₀ X₀ : ℕ}
    (hν : ∀ p > B₀, p ∈ admissibleFourPrimes k → nuFour k p = 0)
    (herr : ∀ X ≥ X₀, errSumFour k X ≤ (1 / 2) * mainFour k X) :
    ∃ C : ℝ, ∀ X ≥ max B₀ X₀, mainFour k X ≤ C := by
  refine ⟨2 * nuSumFour k B₀, fun X hX => ?_⟩
  have hBX : B₀ ≤ X := le_trans (le_max_left _ _) hX
  have hX0X : X₀ ≤ X := le_trans (le_max_right _ _) hX
  have h1 := mainFour_le_errSumFour_add_of_forall_nuFour_eq_zero hν hBX
  have h2 := herr X hX0X
  linarith

/-! ## Phase 18: divergence packaging -/

/-- The reciprocal-totient summand. -/
noncomputable def invTotientFour (k : ℤ) (p : ℕ) : ℝ :=
  ((Nat.totient (ordFour p) : ℝ))⁻¹

/-- Summed reciprocal totients over admissible primes up to X (the S(X) of
the divergence clause). -/
noncomputable def sumInvTotientFour (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeFour k X, invTotientFour k p

theorem invTotientFour_nonneg {k : ℤ} {p : ℕ} : 0 ≤ invTotientFour k p := by
  unfold invTotientFour
  positivity

theorem sumInvTotientFour_nonneg {k : ℤ} {X : ℕ} : 0 ≤ sumInvTotientFour k X := by
  unfold sumInvTotientFour
  exact Finset.sum_nonneg (fun p _ => invTotientFour_nonneg)

/-- **Term comparison.** If ω(p) ≥ 1 then 1 / φ(d_p) ≤ mainTermFour k p. -/
theorem invTotientFour_le_mainTermFour {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k) (hω : 0 < omegaFour k p) :
    invTotientFour k p ≤ mainTermFour k p := by
  have hφpos : (0 : ℝ) < (Nat.totient (ordFour p) : ℝ) := by
    have h := Nat.totient_pos.mpr (ordFour_pos_of_mem_admFour hp)
    exact_mod_cast h
  have hωge : (1 : ℝ) ≤ (omegaFour k p : ℝ) := by exact_mod_cast hω
  unfold invTotientFour mainTermFour
  rw [inv_eq_one_div, div_le_div_iff_of_pos_right hφpos]
  exact hωge

theorem disjoint_admLeFour_filter_gt {k : ℤ} {B₀ X : ℕ} :
    Disjoint (admLeFour k B₀) ((admLeFour k X).filter (fun p => B₀ < p)) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  have ha_le : a ≤ B₀ := (mem_admLeFour_iff.mp ha).1
  have hb_gt : B₀ < a := (Finset.mem_filter.mp hb).2
  omega

/-- **Prefix comparison.** The reciprocal-totient sum up to X is at most the main
sum plus the fixed prefix up to B₀, assuming ω(p) ≥ 1 beyond B₀. -/
theorem sumInvTotientFour_le_mainFour_add_prefix {k : ℤ} {B₀ : ℕ}
    (hω : ∀ p > B₀, p ∈ admissibleFourPrimes k → 0 < omegaFour k p)
    {X : ℕ} (hX : B₀ ≤ X) :
    sumInvTotientFour k X ≤ mainFour k X + sumInvTotientFour k B₀ := by
  have hsplit : admLeFour k X =
      admLeFour k B₀ ∪ ((admLeFour k X).filter (fun p => B₀ < p)) := by
    ext p
    simp only [mem_admLeFour_iff, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hpX, hpAdm⟩
      by_cases hple : p ≤ B₀
      · exact Or.inl ⟨hple, hpAdm⟩
      · exact Or.inr ⟨⟨hpX, hpAdm⟩, by omega⟩
    · rintro (⟨hple, hpAdm⟩ | ⟨⟨hpX, hpAdm⟩, -⟩)
      · exact ⟨le_trans hple hX, hpAdm⟩
      · exact ⟨hpX, hpAdm⟩
  have htail : (∑ p ∈ (admLeFour k X).filter (fun p => B₀ < p), invTotientFour k p) ≤
      ∑ p ∈ (admLeFour k X).filter (fun p => B₀ < p), mainTermFour k p := by
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hpX, hp_gt⟩ := Finset.mem_filter.mp hp
    have hpAdm : p ∈ admissibleFourPrimes k := (mem_admLeFour_iff.mp hpX).2
    exact invTotientFour_le_mainTermFour hpAdm (hω p hp_gt hpAdm)
  have hprefix_nonneg : 0 ≤ ∑ p ∈ admLeFour k B₀, mainTermFour k p :=
    Finset.sum_nonneg (fun _ _ => mainTermFour_nonneg)
  have hsum_split : sumInvTotientFour k X =
      sumInvTotientFour k B₀ +
        ∑ p ∈ (admLeFour k X).filter (fun p => B₀ < p), invTotientFour k p := by
    have h1 : (∑ p ∈ admLeFour k X, invTotientFour k p)
        = ∑ p ∈ admLeFour k B₀ ∪ ((admLeFour k X).filter (fun p => B₀ < p)),
            invTotientFour k p := by
      conv_lhs => rw [hsplit]
    unfold sumInvTotientFour
    rw [h1, Finset.sum_union disjoint_admLeFour_filter_gt]
  have hmain_split : mainFour k X =
      (∑ p ∈ admLeFour k B₀, mainTermFour k p) +
        ∑ p ∈ (admLeFour k X).filter (fun p => B₀ < p), mainTermFour k p := by
    have h1 : (∑ p ∈ admLeFour k X, mainTermFour k p)
        = ∑ p ∈ admLeFour k B₀ ∪ ((admLeFour k X).filter (fun p => B₀ < p)),
            mainTermFour k p := by
      conv_lhs => rw [hsplit]
    unfold mainFour
    rw [h1, Finset.sum_union disjoint_admLeFour_filter_gt]
  rw [hsum_split, hmain_split]
  linarith

/-- **Divergence transfer.** If ω(p) ≥ 1 beyond some bound and the reciprocal-totient
sum diverges, then the main sum diverges. -/
theorem tendsto_mainFour_of_eventually_omegaFour_pos_of_tendsto_sumInvTotient {k : ℤ} {B₀ : ℕ}
    (hω : ∀ p > B₀, p ∈ admissibleFourPrimes k → 0 < omegaFour k p)
    (hS : Filter.Tendsto (sumInvTotientFour k) Filter.atTop Filter.atTop) :
    Filter.Tendsto (mainFour k) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop] at hS ⊢
  intro b
  filter_upwards [hS (b + sumInvTotientFour k B₀ + 1),
    Filter.eventually_ge_atTop B₀] with X hX hBX
  have hle := sumInvTotientFour_le_mainFour_add_prefix hω hBX
  linarith

end ProofGen.Erdos479
