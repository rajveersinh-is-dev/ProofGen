module

public import ProofGen.Erdos479.Phase251SignedFour
public import ProofGen.Erdos479.Phase252SignedThreshold
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Erdős Problem 479: Phase 255 — signed linear L² package (N1, N2)

Implements `research/wave14/WALL_SIGNED5_ROUND2.md` §§1–3:
- N1: `mainSquareSumFour`, Cauchy–Schwarz, Parseval comparison, and the
  conditional reduction from the open linear L²-main bound
  `MainSquareLinearFour255` to `SignedEquidPositive237 4`.
- N2: order-divisibility hit criterion and `orderWitnessCountFour` witness
  count, plus the conditional `φ_p`-witness supply threshold.
The open analytic input is `MainSquareLinearFour255` (and the open eventual
supply `OrderWitnessSupplyFour255` for N2); nothing here proves either.
Erdős 479 remains OPEN.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. N1: L² main sum, Parseval bound, reduction -/

/-- Sum of squared per-prime main terms over admissible `p ≤ X`. -/
noncomputable def mainSquareSumFour (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeFour k X, (mainTermFour k p) ^ 2

/-- Step 1.1: Cauchy–Schwarz over `admLeFour k X`. -/
theorem mainFour_sq_le_card_mul_mainSquareSum255 (k : ℤ) (X : ℕ) :
    (mainFour k X) ^ 2 ≤
      ((admLeFour k X).card : ℝ) * mainSquareSumFour k X := by
  unfold mainFour mainSquareSumFour
  exact sq_sum_le_card_mul_sum_sq

/-- Step 1.2: Phase-167 Parseval identity plus nonnegativity of the unweighted
second moment gives the square-sum comparison. -/
theorem mainSquareSumFour_le_main_add_offDiag255 (k : ℤ) (X : ℕ) :
    mainSquareSumFour k X ≤ mainFour k X + OffDiagFour k X := by
  have hid := unweightedCharSecondMomentFour_eq167 k X
  have hnonneg : 0 ≤ unweightedCharSecondMomentFour k X := by
    unfold unweightedCharSecondMomentFour
    refine Finset.sum_nonneg (fun p _ => ?_)
    unfold charSecondMomentTermFour
    exact div_nonneg
      (Finset.sum_nonneg (fun χ _ => sq_nonneg _))
      (sq_nonneg _)
  unfold mainSquareSumFour
  linarith [hid, hnonneg]

/-- Exact open analytic input for N1: eventual `L²`-linear main bound at `k = 4`. -/
def MainSquareLinearFour255 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    mainSquareSumFour (4 : ℤ) X ≤
      C * ((admLeFour (4 : ℤ) X).card : ℝ)

/-- Step 1.3: termwise Bang positivity gives `N_X ≤ νSum`. -/
private theorem card_admLeFour_four_le_nuSumFour255 (X : ℕ) :
    ((admLeFour (4 : ℤ) X).card : ℝ) ≤ nuSumFour (4 : ℤ) X := by
  calc ((admLeFour (4 : ℤ) X).card : ℝ)
      = ∑ _p ∈ admLeFour (4 : ℤ) X, (1 : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ admLeFour (4 : ℤ) X, (nuFour (4 : ℤ) p : ℝ) := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hadm : p ∈ admissibleFourPrimes (4 : ℤ) :=
          (mem_admLeFour_iff.mp hp).2
        exact_mod_cast Nat.succ_le_of_lt (nuFour_four_pos251 hadm)
    _ = nuSumFour (4 : ℤ) X := rfl

/-- Step 1.4: **N1 reduction** from `MainSquareLinearFour255`. -/
theorem signedEquidPositive237_four_of_mainSquareLinear255
    (h : MainSquareLinearFour255) :
    SignedEquidPositive237 (4 : ℤ) := by
  obtain ⟨C, hC0, X₀, hX⟩ := h
  have hsq : ∀ X : ℕ, X₀ ≤ X →
      (mainFour (4 : ℤ) X) ^ 2 ≤
        C * ((admLeFour (4 : ℤ) X).card : ℝ) ^ 2 := by
    intro X hX0
    have hcs := mainFour_sq_le_card_mul_mainSquareSum255 (4 : ℤ) X
    have hN0 : 0 ≤ ((admLeFour (4 : ℤ) X).card : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left (hX X hX0) hN0
    calc (mainFour (4 : ℤ) X) ^ 2
        ≤ ((admLeFour (4 : ℤ) X).card : ℝ) *
            mainSquareSumFour (4 : ℤ) X := hcs
      _ ≤ ((admLeFour (4 : ℤ) X).card : ℝ) *
            (C * ((admLeFour (4 : ℤ) X).card : ℝ)) := hmul
      _ = C * ((admLeFour (4 : ℤ) X).card : ℝ) ^ 2 := by ring
  have hmain_le : ∀ X : ℕ, X₀ ≤ X →
      mainFour (4 : ℤ) X ≤
        Real.sqrt C * ((admLeFour (4 : ℤ) X).card : ℝ) := by
    intro X hX0
    have hN0 : 0 ≤ ((admLeFour (4 : ℤ) X).card : ℝ) := by positivity
    have hmain0 : 0 ≤ mainFour (4 : ℤ) X := mainFour_nonneg
    have hroot := Real.sqrt_le_sqrt (hsq X hX0)
    rw [Real.sqrt_sq hmain0] at hroot
    have hrhs : Real.sqrt
        (C * ((admLeFour (4 : ℤ) X).card : ℝ) ^ 2) =
        Real.sqrt C * ((admLeFour (4 : ℤ) X).card : ℝ) := by
      rw [Real.sqrt_mul hC0, Real.sqrt_sq hN0]
    rwa [hrhs] at hroot
  let c : ℝ := 1 / (Real.sqrt C + 1)
  have hsqrt0 : 0 ≤ Real.sqrt C := Real.sqrt_nonneg C
  have hden : 0 < Real.sqrt C + 1 := by linarith
  have hcpos : 0 < c := by positivity
  have hc_sqrt_le_one : c * Real.sqrt C ≤ 1 := by
    have hdiv : c * Real.sqrt C = Real.sqrt C / (Real.sqrt C + 1) := by
      dsimp only [c]
      field_simp
    rw [hdiv, div_le_one hden]
    linarith
  apply signedEquidPositive237_of_weak hcpos
  refine ⟨X₀, fun X hX0 => ?_⟩
  have hN0 : 0 ≤ ((admLeFour (4 : ℤ) X).card : ℝ) := by positivity
  calc c * mainFour (4 : ℤ) X
      ≤ c * (Real.sqrt C * ((admLeFour (4 : ℤ) X).card : ℝ)) :=
        mul_le_mul_of_nonneg_left (hmain_le X hX0) hcpos.le
    _ = (c * Real.sqrt C) * ((admLeFour (4 : ℤ) X).card : ℝ) := by ring
    _ ≤ ((admLeFour (4 : ℤ) X).card : ℝ) := by
        simpa using mul_le_mul_of_nonneg_right hc_sqrt_le_one hN0
    _ ≤ nuSumFour (4 : ℤ) X := card_admLeFour_four_le_nuSumFour255 X

/-- Wrapper with the raw unfolded hypothesis (same proposition as
`MainSquareLinearFour255`). -/
theorem signedEquidPositive237_four_of_mainSquareSum_linear255
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      mainSquareSumFour (4 : ℤ) X ≤
        C * ((admLeFour (4 : ℤ) X).card : ℝ)) :
    SignedEquidPositive237 (4 : ℤ) :=
  signedEquidPositive237_four_of_mainSquareLinear255 h

/-! ## 2. N2: order-divisibility hit test and witness count -/

/-- Step 2.1: retained `q` at `k = 4` has `ord_q(4) ∣ p − 1`. -/
theorem orderOf_four_dvd_pred255 {p q : ℕ}
    (hp : p ∈ admissibleFourPrimes (4 : ℤ))
    (hq : q ∈ bigPrimeDivsFour (4 : ℤ) p) :
    orderOf (4 : ZMod q) ∣ p - 1 := by
  obtain ⟨hpPrime, hp2⟩ := mem_admissibleFourPrimes_four237.mp hp
  have hp3 : 3 ≤ p := by omega
  have hN : (4 : ℤ) ^ p - 4 ≠ 0 := by
    have hlt : (4 : ℤ) < (4 : ℤ) ^ p :=
      lt_self_pow₀ (by norm_num) (by omega : 1 < p)
    linarith
  obtain ⟨hqPrime, hpq, -, hqdvd⟩ := (mem_bigPrimeDivsFour_iff hN).mp hq
  have hqgt : 3 < q := by omega
  have : Fact q.Prime := ⟨hqPrime⟩
  have h4ne : (4 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ 4 := (ZMod.natCast_eq_zero_iff 4 q).mp h0
    have hq2 : q ∣ 2 := hqPrime.dvd_of_dvd_pow (n := 2) (by simpa using hdvd)
    have hqeq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hqPrime Nat.prime_two).mp hq2
    omega
  have h0 : (((4 : ℤ) ^ p - 4 : ℤ) : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hqdvd
  have hpow4 : (4 : ZMod q) ^ p = 4 := by
    have h1 : (4 : ZMod q) ^ p - 4 = 0 := by
      push_cast at h0
      simpa using h0
    exact sub_eq_zero.mp h1
  have hp1 : 1 ≤ p := by omega
  have hsplit : (4 : ZMod q) ^ p = (4 : ZMod q) ^ (p - 1) * 4 := by
    conv_lhs => rw [show p = p - 1 + 1 by omega, pow_succ]
  have hcancel : (4 : ZMod q) ^ (p - 1) = 1 := by
    have h2 : (4 : ZMod q) ^ (p - 1) * 4 = 1 * 4 := by
      rw [← hsplit, hpow4, one_mul]
    exact mul_right_cancel₀ h4ne h2
  exact orderOf_dvd_iff_pow_eq_one.mpr hcancel

/-- Step 2.2: order-multiple condition is sufficient for a hit at `k = 4`. -/
theorem mem_hitPrimeDivsFour_four_of_dvd_orderOf255 {p q : ℕ}
    (hp : p ∈ admissibleFourPrimes (4 : ℤ))
    (hq : q ∈ bigPrimeDivsFour (4 : ℤ) p)
    (hdvd : ordFour p ∣ orderOf (4 : ZMod q)) :
    q ∈ hitPrimeDivsFour (4 : ℤ) p := by
  obtain ⟨hpPrime, hp2⟩ := mem_admissibleFourPrimes_four237.mp hp
  have hp3 : 3 ≤ p := by omega
  have hN : (4 : ℤ) ^ p - 4 ≠ 0 := by
    have hlt : (4 : ℤ) < (4 : ℤ) ^ p :=
      lt_self_pow₀ (by norm_num) (by omega : 1 < p)
    linarith
  obtain ⟨hqPrime, hpq, -, -⟩ := (mem_bigPrimeDivsFour_iff hN).mp hq
  have hqgt : 3 < q := by omega
  have : Fact q.Prime := ⟨hqPrime⟩
  have h4ne : (4 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ 4 := (ZMod.natCast_eq_zero_iff 4 q).mp h0
    have hq2 : q ∣ 2 := hqPrime.dvd_of_dvd_pow (n := 2) (by simpa using hdvd)
    have hqeq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hqPrime Nat.prime_two).mp hq2
    omega
  have hordq : orderOf (4 : ZMod q) ∣ q - 1 :=
    ZMod.orderOf_dvd_card_sub_one h4ne
  have hdvd1 : ordFour p ∣ q - 1 := hdvd.trans hordq
  have hqmod : q ≡ 1 [MOD ordFour p] :=
    ((Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mpr hdvd1).symm
  have hdisc : discLogFour (4 : ℤ) p ≡ 1 [MOD ordFour p] := by
    have h := discLogFour_four237 hp
    have h' : ((discLogFour (4 : ℤ) p : ℕ) : ZMod (ordFour p)) =
        ((1 : ℕ) : ZMod (ordFour p)) := by
      simpa using h
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h'
  rw [hitPrimeDivsFour, Finset.mem_filter]
  exact ⟨hq, hqmod.trans hdisc.symm⟩

/-- Number of retained divisors whose `4`-order is a multiple of `ord_p(4)`. -/
noncomputable def orderWitnessCountFour (p : ℕ) : ℕ :=
  ((bigPrimeDivsFour (4 : ℤ) p).filter
    (fun q => ordFour p ∣ orderOf (4 : ZMod q))).card

/-- Step 2.3: every order witness is a hit. -/
theorem orderWitnessCountFour_le_nuFour255 {p : ℕ}
    (hp : p ∈ admissibleFourPrimes (4 : ℤ)) :
    orderWitnessCountFour p ≤ nuFour (4 : ℤ) p := by
  unfold orderWitnessCountFour nuFour
  refine Finset.card_le_card ?_
  intro q hq
  rw [Finset.mem_filter] at hq
  have hhit := mem_hitPrimeDivsFour_four_of_dvd_orderOf255 hp hq.1 hq.2
  simpa only [hitPrimeDivsFour] using hhit

/-- Step 2.4: `φ_p` order witnesses force `m_p ≥ 1` (threshold failure). -/
theorem one_le_mainTermFour_four_of_orderWitnessSupply255 {p : ℕ}
    (hp : p ∈ admissibleFourPrimes (4 : ℤ))
    (h : (Nat.totient (ordFour p) : ℝ) ≤
      (orderWitnessCountFour p : ℝ)) :
    1 ≤ mainTermFour (4 : ℤ) p := by
  have h1 : orderWitnessCountFour p ≤ nuFour (4 : ℤ) p :=
    orderWitnessCountFour_le_nuFour255 hp
  have h2 : nuFour (4 : ℤ) p ≤ omegaFour (4 : ℤ) p :=
    nuFour_le_omegaFour251 (4 : ℤ) p
  have hω : (Nat.totient (ordFour p) : ℝ) ≤ (omegaFour (4 : ℤ) p : ℝ) :=
    le_trans h (by exact_mod_cast le_trans h1 h2)
  have hdpos : 0 < ordFour p := ordFour_pos_of_mem_admFour hp
  have hφpos : (0 : ℝ) < (Nat.totient (ordFour p) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hdpos
  unfold mainTermFour
  rw [le_div_iff₀ hφpos]
  simpa using hω

/-! ## 3. Named open inputs (never proved here) -/

/-- Open eventual order-witness supply at `k = 4` (not proved in the tree;
Bang supplies one hit, not `φ_p` order-multiple witnesses). -/
def OrderWitnessSupplyFour255 : Prop :=
  ∀ᶠ p : ℕ in Filter.atTop,
    p ∈ admissibleFourPrimes (4 : ℤ) →
      (Nat.totient (ordFour p) : ℝ) ≤ (orderWitnessCountFour p : ℝ)

/-- **Conditional N2 consequence:** an eventual `φ_p`-sized order-witness
supply would make `mainTermFour 4 p ≥ 1` eventually on admissible primes,
i.e. refute the threshold shape (hence it is a much stronger open input). -/
theorem eventually_one_le_mainTermFour_four_of_orderWitnessSupply255
    (h : OrderWitnessSupplyFour255) :
    ∀ᶠ p : ℕ in Filter.atTop,
      p ∈ admissibleFourPrimes (4 : ℤ) → 1 ≤ mainTermFour (4 : ℤ) p := by
  filter_upwards [h] with p hp hadm
  exact one_le_mainTermFour_four_of_orderWitnessSupply255 hadm (hp hadm)

end ProofGen.Erdos479
