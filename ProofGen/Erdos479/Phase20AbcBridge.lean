module

public import ProofGen.Erdos479.Phase19ABC
public import ProofGen.Erdos479.Phase16HDBridgeTwo
public import ProofGen.Erdos479.Phase12SupplyEquivalence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Erdős Problem 479: Phase 20 — RPow Bridge, Base-2 Obstruction, Reciprocal Reduction

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Three deliverables:

1. **RPow bridge.** `AbcConjecture` (full rpow form, ∀ ε > 0) implies `AbcPow10`
   (Phase 19's integer-power hypothesis), by specializing at ε = 1/10. Hence the
   full abc conjecture implies eventual non-smoothness (base 4). **The bridge is
   proved; `AbcConjecture` itself remains an open hypothesis.**

2. **Base-2 obstruction.** The Phase 19 argument does *not* port to base 2:
   it would need a primorial bound `primorial p ≤ exp(c·p)` with
   `(11/10)·c < log 2`, but PNT (`log (primorial p) / p → 1`) rules out every
   `c < 1`. Formalized below as `no_primorial_constant_for_base_two`.

3. **Reciprocal reduction.** For admissible `p`, `1/p ≤ 1/φ(d_p)` in both tracks
   (since `φ(d_p) ≤ d_p ≤ p`), so divergence of `Σ_{p ∈ P_k} 1/p` implies
   divergence of `Σ 1/φ(d_p)` — the Phase 18 input. The former is still open
   (it is a Dirichlet-density/Chebotarev statement), but the reduction is proved.
-/

@[expose] public section

namespace ProofGen.Erdos479

open UniqueFactorizationMonoid

/-- **The abc conjecture (rpow form).** For every ε > 0 there is a constant `C`
such that every coprime positive triple `a + b = c` satisfies
`c ≤ C · rad(a·b·c)^(1+ε)`. This is a hypothesis, not a theorem. -/
def AbcConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ C * ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε)

/-- **RPow bridge:** the full abc conjecture implies `AbcPow10`
(Phase 19's ε = 1/10 integer-power form). -/
theorem abcConjecture_imp_abcPow10 (h : AbcConjecture) : AbcPow10 := by
  obtain ⟨C, hC⟩ := h (1 / 10) (by norm_num)
  have hCpos1 : (1 : ℝ) ≤ max C 1 := le_max_right _ _
  have hCle : C ≤ max C 1 := le_max_left _ _
  refine ⟨⌈(max C 1) ^ 10⌉₊, ?_, fun a b c ha hb habc hcop => ?_⟩
  · have h1 : (1 : ℝ) ≤ (max C 1) ^ 10 := one_le_pow₀ hCpos1
    have hceil := Nat.le_ceil ((max C 1) ^ 10)
    have h2 : (0 : ℝ) < (⌈(max C 1) ^ 10⌉₊ : ℝ) :=
      lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (le_trans h1 hceil)
    exact_mod_cast h2
  · have hrad0 : (0 : ℝ) ≤ ((radical (a * b * c) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hrpow_nonneg : (0 : ℝ) ≤ ((radical (a * b * c) : ℕ) : ℝ) ^ (11 / 10 : ℝ) :=
      Real.rpow_nonneg hrad0 _
    have h1 : (c : ℝ) ≤ (max C 1) * ((radical (a * b * c) : ℕ) : ℝ) ^ (11 / 10 : ℝ) := by
      have hh := hC a b c ha hb habc hcop
      have heq : (1 + (1 / 10 : ℝ)) = 11 / 10 := by norm_num
      rw [heq] at hh
      exact le_trans hh (mul_le_mul_of_nonneg_right hCle hrpow_nonneg)
    have h10 : (c : ℝ) ^ 10 ≤
        ((max C 1) * (((radical (a * b * c) : ℕ) : ℝ) ^ (11 / 10 : ℝ))) ^ 10 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h1 10
    have hrpow10 : (((radical (a * b * c) : ℕ) : ℝ) ^ (11 / 10 : ℝ)) ^ 10 =
        ((radical (a * b * c) : ℕ) : ℝ) ^ 11 := by
      rw [← Real.rpow_mul_natCast hrad0 (11 / 10 : ℝ) 10]
      have hexp : (11 / 10 : ℝ) * ((10 : ℕ) : ℝ) = ((11 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
    rw [mul_pow, hrpow10] at h10
    have hceil : (max C 1) ^ 10 ≤ (⌈(max C 1) ^ 10⌉₊ : ℝ) := Nat.le_ceil _
    have hrad11_nonneg : (0 : ℝ) ≤ ((radical (a * b * c) : ℕ) : ℝ) ^ 11 :=
      pow_nonneg hrad0 11
    have hle : (c : ℝ) ^ 10 ≤
        (⌈(max C 1) ^ 10⌉₊ : ℝ) * (((radical (a * b * c) : ℕ) : ℝ)) ^ 11 :=
      le_trans h10 (mul_le_mul_of_nonneg_right hceil hrad11_nonneg)
    have hnatcast : ((c ^ 10 : ℕ) : ℝ) ≤
        ((⌈(max C 1) ^ 10⌉₊ * (radical (a * b * c)) ^ 11 : ℕ) : ℝ) := by
      push_cast
      exact hle
    exact_mod_cast hnatcast

/-- **Full abc implies eventual non-smoothness (base 4).** Composition of the
rpow bridge with Phase 19's `omegaFour_pos_eventually_of_abcPow10`. -/
theorem omegaFour_pos_eventually_of_abcConjecture {k : ℤ} (hk : k ≠ 0)
    (h : AbcConjecture) :
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p → p ∈ admissibleFourPrimes k →
      0 < omegaFour k p :=
  omegaFour_pos_eventually_of_abcPow10 hk (abcConjecture_imp_abcPow10 h)

/-- The base-2 analogue of Phase 19's `δ > 0` is **negative**:
`10 · log 2 < 66 / 5`. -/
theorem ten_log_two_lt : 10 * Real.log 2 < 66 / 5 := by
  have h := Real.log_two_lt_d9
  linarith

/-- **No sub-1 primorial constant.** PNT (`log (primorial p) / p → 1`) rules out
every eventual bound `primorial p ≤ exp(c·p)` with `c < 1`. -/
theorem not_exists_primorial_le_exp_of_lt_one {c : ℝ} (hc : c < 1) :
    ¬ ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p → (primorial p : ℝ) ≤ Real.exp (c * p) := by
  rintro ⟨P₀, hP₀⟩
  have hT := Nat.tendsto_log_primorial_div_atTop
  have hev : ∀ᶠ n : ℕ in Filter.atTop, c < Real.log (primorial n) / (n : ℝ) :=
    hT.eventually (Ioi_mem_nhds hc)
  obtain ⟨P₁, hP₁⟩ := Filter.eventually_atTop.mp hev
  set p : ℕ := max (max P₀ P₁) 1 with hpdef
  have hp0 : P₀ ≤ p := le_trans (le_max_left _ _) (le_max_left _ _)
  have hp1 : P₁ ≤ p := le_trans (le_max_right _ _) (le_max_left _ _)
  have hp_pos : (0 : ℝ) < p := by
    have h1 : 1 ≤ p := le_max_right _ _
    exact_mod_cast h1
  have hprim_pos : (0 : ℝ) < (primorial p : ℝ) := by
    exact_mod_cast primorial_pos p
  have hle := hP₀ p hp0
  have hlog_le : Real.log (primorial p : ℝ) ≤ c * p := by
    have h := Real.log_le_log hprim_pos hle
    rwa [Real.log_exp] at h
  have hgt := hP₁ p hp1
  have hle2 : Real.log (primorial p : ℝ) / (p : ℝ) ≤ c := by
    rw [div_le_iff₀ hp_pos]
    linarith [hlog_le]
  linarith

/-- **Base-2 obstruction.** There is no constant `c` with `(11/10)·c < log 2`
admitting an eventual primorial bound — so the Phase 19 primorial/abc argument
cannot be ported to base 2 (where the required margin is `(11/10)·c < log 2 ≈ 0.693`,
forcing `c < 0.64 < 1`, contradicting PNT). -/
theorem no_primorial_constant_for_base_two :
    ¬ ∃ c : ℝ, (11 / 10) * c < Real.log 2 ∧
      ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p → (primorial p : ℝ) ≤ Real.exp (c * p) := by
  rintro ⟨c, hc, hbound⟩
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hc1 : c < 1 := by linarith
  exact not_exists_primorial_le_exp_of_lt_one hc1 hbound

/-! ## Reciprocal reduction (both tracks) -/

/-- **Termwise reciprocal bound (base 4).** For admissible `p`,
`1/p ≤ 1/φ(d_p)`, since `φ(d_p) ≤ d_p ∣ (p−1)/2 ≤ p`. -/
theorem inv_le_invTotientFour {k : ℤ} {p : ℕ} (hp : p ∈ admissibleFourPrimes k) :
    ((p : ℝ))⁻¹ ≤ invTotientFour k p := by
  have hordpos : 0 < ordFour p := ordFour_pos_of_mem_admFour hp
  obtain ⟨hprime, hpgt, -, -⟩ := hp
  have hp_pos : 0 < p := by omega
  have hφpos_nat : 0 < Nat.totient (ordFour p) :=
    Nat.totient_pos.mpr hordpos
  have hdvd : ordFour p ∣ (p - 1) / 2 :=
    orderOf_four_dvd_half hprime (by omega)
  have hhalf_pos : 0 < (p - 1) / 2 := by omega
  have hd_le : ordFour p ≤ p := by
    have h1 : ordFour p ≤ (p - 1) / 2 := Nat.le_of_dvd hhalf_pos hdvd
    omega
  have hφ_le : Nat.totient (ordFour p) ≤ p :=
    le_trans (Nat.totient_le _) hd_le
  have hφposR : (0 : ℝ) < (Nat.totient (ordFour p) : ℝ) := by exact_mod_cast hφpos_nat
  have hleR : (Nat.totient (ordFour p) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hφ_le
  unfold invTotientFour
  rw [inv_eq_one_div, inv_eq_one_div]
  exact one_div_le_one_div_of_le hφposR hleR

/-- The reciprocal-prime sum over admissible primes (base 4). -/
noncomputable def sumInvPrimeFour (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeFour k X, ((p : ℝ))⁻¹

theorem sumInvPrimeFour_le_sumInvTotientFour (k : ℤ) (X : ℕ) :
    sumInvPrimeFour k X ≤ sumInvTotientFour k X := by
  unfold sumInvPrimeFour sumInvTotientFour
  apply Finset.sum_le_sum
  intro p hp
  exact inv_le_invTotientFour (mem_admLeFour_iff.mp hp).2

/-- **Divergence reduction (base 4).** Divergence of `Σ_{p∈P_k} 1/p` implies
divergence of `Σ 1/φ(d_p)`. -/
theorem tendsto_sumInvTotientFour_of_tendsto_sumInvPrimeFour {k : ℤ}
    (h : Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop) :
    Filter.Tendsto (sumInvTotientFour k) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (fun X => sumInvPrimeFour_le_sumInvTotientFour k X) h

/-- **Termwise reciprocal bound (base 2).** For admissible `p`,
`1/p ≤ 1/φ(d_p)`, since `φ(d_p) ≤ d_p ∣ p−1 ≤ p`. -/
theorem inv_le_invTotientTwo {k : ℤ} {p : ℕ} (hp : p ∈ admissibleTwoPrimes k) :
    ((p : ℝ))⁻¹ ≤ invTotientTwo k p := by
  have hordpos : 0 < ordTwo p := ordTwo_pos_of_mem_admFour hp
  obtain ⟨hprime, hpgt, -, -⟩ := hp
  have hp_pos : 0 < p := by omega
  have hφpos_nat : 0 < Nat.totient (ordTwo p) :=
    Nat.totient_pos.mpr hordpos
  have h2ne : (2 : ZMod p) ≠ 0 := by
    have : Fact p.Prime := ⟨hprime⟩
    intro hz
    have hh := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using hz)
    exact (by omega : p ≠ 2) ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp hh)
  have hdvd : ordTwo p ∣ p - 1 := by
    have : Fact p.Prime := ⟨hprime⟩
    exact ZMod.orderOf_dvd_card_sub_one h2ne
  have hd_le : ordTwo p ≤ p := by
    have h1 : ordTwo p ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hφ_le : Nat.totient (ordTwo p) ≤ p :=
    le_trans (Nat.totient_le _) hd_le
  have hφposR : (0 : ℝ) < (Nat.totient (ordTwo p) : ℝ) := by exact_mod_cast hφpos_nat
  have hleR : (Nat.totient (ordTwo p) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hφ_le
  unfold invTotientTwo
  rw [inv_eq_one_div, inv_eq_one_div]
  exact one_div_le_one_div_of_le hφposR hleR

/-- The reciprocal-prime sum over admissible primes (base 2). -/
noncomputable def sumInvPrimeTwo (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeTwo k X, ((p : ℝ))⁻¹

theorem sumInvPrimeTwo_le_sumInvTotientTwo (k : ℤ) (X : ℕ) :
    sumInvPrimeTwo k X ≤ sumInvTotientTwo k X := by
  unfold sumInvPrimeTwo sumInvTotientTwo
  apply Finset.sum_le_sum
  intro p hp
  have hp2 := inv_le_invTotientTwo (mem_admLeTwo_iff.mp hp).2
  exact hp2

/-- **Divergence reduction (base 2).** Divergence of `Σ_{p∈P_k} 1/p` implies
divergence of `Σ 1/φ(d_p)`. -/
theorem tendsto_sumInvTotientTwo_of_tendsto_sumInvPrimeTwo {k : ℤ}
    (h : Filter.Tendsto (sumInvPrimeTwo k) Filter.atTop Filter.atTop) :
    Filter.Tendsto (sumInvTotientTwo k) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (fun X => sumInvPrimeTwo_le_sumInvTotientTwo k X) h

/-- **Combined conditional chain (base 4).** Full abc plus divergence of
`Σ_{p∈P_k} 1/p` implies divergence of the main term `Main`. (The error clause
of `HDPrimeHalf` is separate and is not supplied by either input.) -/
theorem tendsto_mainFour_of_abcConjecture_of_tendsto_sumInvPrimeFour {k : ℤ}
    (hk : k ≠ 0) (habc : AbcConjecture)
    (hS : Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop) :
    Filter.Tendsto (mainFour k) Filter.atTop Filter.atTop := by
  obtain ⟨P₀, hP₀⟩ := omegaFour_pos_eventually_of_abcConjecture hk habc
  exact tendsto_mainFour_of_eventually_omegaFour_pos_of_tendsto_sumInvTotient
    (B₀ := P₀) (fun p hp hpAdm => hP₀ p hp.le hpAdm)
    (tendsto_sumInvTotientFour_of_tendsto_sumInvPrimeFour hS)

end ProofGen.Erdos479
