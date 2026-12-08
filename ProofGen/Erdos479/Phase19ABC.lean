module

public import ProofGen.Erdos479.Phase15HDBridge
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.NumberTheory.Primorial
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Erdős Problem 479: Phase 19 — Conditional ABC Route to Eventual Non-Smoothness

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

This module formalizes the conditional implication (Phase 18 S4 blueprint):

  `AbcPow10` (abc with ε = 1/10, integer-power form) ⟹ eventual non-smoothness:
  for fixed `k ≠ 0`, all sufficiently large admissible primes `p` satisfy
  `0 < omegaFour k p`.

**`AbcPow10` is a hypothesis, not a theorem.** The proof divides the triple
`(X, Y, Z)` (with `X + Y = Z` built from `4^p` and `|k|`) by `g = gcd X Y` to get a
coprime triple, bounds each radical (`rad(4^p) = 2`, `rad(|k|) ≤ |k|`,
`rad(N) ≤ primorial p` under smoothness, `primorial p ≤ exp((6/5)p)` eventually by
PNT), and closes with `log` arithmetic using `(6/5)·11 = 13.2 < 10·log 4`.

The coprimality fix (Phase 19 S5): the naive triple `(4^p, |k|, |4^p − k|)` is
never coprime for even `k`; dividing by `g = gcd` repairs this at the cost of the
fixed factor `g ≤ |k|` in the `Z'` lower bound.
-/

@[expose] public section

namespace ProofGen.Erdos479

open UniqueFactorizationMonoid

/-- **ABC with ε = 1/10 (integer-power form).** For coprime positive `a, b` with
`a + b = c`, `c ^ 10 ≤ C₀ * rad(a * b * c) ^ 11`. -/
def AbcPow10 : Prop :=
  ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    c ^ 10 ≤ C₀ * (radical (a * b * c)) ^ 11

/-- The radical of a power of four. -/
theorem radical_four_pow {p : ℕ} (hp : p ≠ 0) :
    radical ((4 : ℕ) ^ p) = 2 := by
  have h4 : (4 : ℕ) ^ p = 2 ^ (2 * p) := by
    rw [pow_mul]; norm_num
  rw [Nat.radical_eq_prod_primeFactors, h4,
    Nat.primeFactors_prime_pow (by omega : 2 * p ≠ 0) Nat.prime_two]
  simp

/-- If `n ≠ 0` is `p`-smooth (all prime factors `≤ p`), then `rad n ≤ primorial p`. -/
theorem radical_le_primorial_of_smooth {n p : ℕ} (_hn : n ≠ 0)
    (h : ∀ q ∈ n.primeFactors, q ≤ p) :
    radical n ≤ primorial p := by
  apply Nat.le_of_dvd (primorial_pos p)
  rw [Nat.radical_dvd_iff (primorial_ne_zero p), primeFactors_primorial]
  intro q hq
  rw [Nat.mem_primesLE]
  exact ⟨h q hq, Nat.prime_of_mem_primeFactors hq⟩

/-- **Exponential primorial bound.** Eventually `(primorial p : ℝ) ≤ exp ((6/5) * p)`,
from `Nat.tendsto_log_primorial_div_atTop` (PNT: `log (primorial n) / n → 1`). -/
theorem exists_primorial_le_exp :
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p → (primorial p : ℝ) ≤ Real.exp ((6 / 5 : ℝ) * p) := by
  have h := Nat.tendsto_log_primorial_div_atTop
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (primorial n) / (n : ℝ) ≤ 6 / 5 := by
    have hlim := h.eventually_le_const (show (1 : ℝ) < 6 / 5 by norm_num)
    exact hlim
  obtain ⟨P₀, hP₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max P₀ 1, fun p hp => ?_⟩
  have hp_ge : P₀ ≤ p := le_trans (le_max_left _ _) hp
  have hp_pos : (0 : ℝ) < p := by
    have h1 : 1 ≤ p := le_trans (le_max_right _ _) hp
    exact_mod_cast h1
  have h1 := hP₀ p hp_ge
  have hlog : Real.log (primorial p : ℝ) ≤ (6 / 5 : ℝ) * p := by
    have h2 := (div_le_iff₀ hp_pos).mp h1
    linarith
  have hprim_pos : (0 : ℝ) < (primorial p : ℝ) := by
    exact_mod_cast primorial_pos p
  calc (primorial p : ℝ) = Real.exp (Real.log (primorial p : ℝ)) := by
        rw [Real.exp_log hprim_pos]
    _ ≤ Real.exp ((6 / 5 : ℝ) * p) := Real.exp_le_exp.mpr hlog

/-- **ABC implies eventual non-smoothness (base 4).** Assuming `AbcPow10`, for each
fixed `k ≠ 0` there is `P₀` such that every admissible prime `p ≥ P₀` satisfies
`0 < omegaFour k p`. (Admissibility is used only through
`omegaFour_eq_zero_iff_smooth`; the argument in fact shows every large prime
`p` (admissible or not, with `p ∤ k` handled by the triple when `p ∣ k` via
`g` absorbing it... precisely: the conclusion below is stated for admissible
`p`, matching `HDPrimeHalf`'s needs.)

Proof outline (S4 blueprint steps 1–8): thresholds give `4^p > |k|` and `N ≠ 0`;
smoothness gives `rad(N) ≤ primorial p ≤ exp((6/5)p)`; dividing the ℕ triple by
`g = gcd` and applying `AbcPow10` gives `10 log Z' ≤ log C₀ + 11(log 2 + log K +
log primorial p)` while `log Z' ≥ p log 4 − log K`; since
`δ = 10 log 4 − 66/5 > 0.66 > 0`, this bounds `p`, contradiction for large `p`. -/
theorem omegaFour_pos_eventually_of_abcPow10 {k : ℤ} (hk : k ≠ 0)
    (habc : AbcPow10) :
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p → p ∈ admissibleFourPrimes k →
      0 < omegaFour k p := by
  classical
  obtain ⟨C₀, hC₀pos, hC₀⟩ := habc
  obtain ⟨Pθ, hθ⟩ := exists_primorial_le_exp
  set K : ℕ := k.natAbs with hKdef
  have hKpos : 0 < K := Int.natAbs_pos.mpr hk
  -- δ = 10 log 4 − 66/5 > 0
  have hδ : (0 : ℝ) < 10 * Real.log 4 - 66 / 5 := by
    have h1 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have h2 : Real.log 4 = 2 * Real.log 2 := Real.log_four_eq
    linarith
  set A : ℝ := Real.log C₀ + 11 * Real.log 2 + 21 * Real.log K with hAdef
  obtain ⟨P₁, hP₁⟩ := exists_nat_gt (A / (10 * Real.log 4 - 66 / 5))
  refine ⟨max (max P₁ Pθ) (K + 1), fun p hp_le hpAdm => ?_⟩
  have hp1 : P₁ ≤ p := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hp_le)
  have hpθ : Pθ ≤ p := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hp_le)
  have hpK : K + 1 ≤ p := le_trans (le_max_right _ _) hp_le
  have hp_pos : 0 < p := by omega
  -- 4^p > K (so N ≠ 0 and natAbs identities work)
  have h4gtK : K < 4 ^ p := by
    calc K < p := by omega
      _ < 2 ^ p := Nat.lt_two_pow_self
      _ ≤ 4 ^ p := Nat.pow_le_pow_left (by norm_num) p
  set F : ℕ := 4 ^ p with hFdef
  have hFpos : 0 < F := by positivity
  -- N ≠ 0 (as needed for omegaFour_eq_zero_iff_smooth)
  have hN : (4 : ℤ) ^ p - k ≠ 0 := by
    have h1 : (4 : ℤ) ^ p > (K : ℤ) := by exact_mod_cast h4gtK
    have h2 : (K : ℤ) = |k| := (Int.abs_eq_natAbs k).symm
    have h3 : (K : ℤ) ≥ k := by rw [h2]; exact le_abs_self k
    intro hzero
    have : (4 : ℤ) ^ p = k := by linear_combination hzero
    linarith
  by_contra hcon
  push Not at hcon
  have hω0 : omegaFour k p = 0 := by omega
  -- smoothness: every prime divisor of N is ≤ p
  have hsmooth : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (4 : ℤ) ^ p - k → q ≤ p :=
    (omegaFour_eq_zero_iff_smooth hpAdm hN).mp hω0
  -- Nnat and its radical bound
  set Nnat : ℕ := ((4 : ℤ) ^ p - k).natAbs with hNnatdef
  have hNnat_pos : 0 < Nnat := Int.natAbs_pos.mpr hN
  have hradN : radical Nnat ≤ primorial p := by
    apply radical_le_primorial_of_smooth (n := Nnat) hNnat_pos.ne'
    intro q hq
    rw [Nat.mem_primeFactors] at hq
    obtain ⟨hqprime, hqdvd, -⟩ := hq
    have hqdvdZ : (q : ℤ) ∣ (4 : ℤ) ^ p - k := Int.natCast_dvd.mpr hqdvd
    exact hsmooth q hqprime hqdvdZ
  -- The ℕ triple X + Y = Z with F ≤ Z, Z = Nnat or <related>, rad(XYZ) ≤ 2K·primorial p
  -- Unified: X := min F K-side... Use cases on sign of k via an existential triple.
  obtain ⟨X, Y, Z, hXY, hXpos, hYeq, hFleZ, hradbound, hZpos⟩ :
      ∃ X Y Z : ℕ, X + Y = Z ∧ 0 < X ∧ Y = K ∧ F ≤ Z ∧
        radical X * radical Y * radical Z ≤ 2 * K * primorial p ∧ 0 < Z := by
    rcases le_total (0:ℤ) k with hkpos | hkneg
    · -- k ≥ 0 (k ≠ 0 so k > 0): X = F - K, Y = K, Z = F; Nnat = X
      refine ⟨F - K, K, F, by omega, by omega, rfl, le_rfl, ?_, hFpos⟩
      have hNnat_eq : Nnat = F - K := by
        rw [hNnatdef]
        have hcast : ((F - K : ℕ) : ℤ) = (4 : ℤ) ^ p - k := by
          rw [Nat.cast_sub h4gtK.le]
          push_cast [hFdef]
          rw [Int.natCast_natAbs, abs_of_nonneg hkpos]
        rw [← hcast, Int.natAbs_natCast]
      have hradX : radical (F - K) ≤ primorial p := hNnat_eq ▸ hradN
      have hradY : radical K ≤ K := Nat.radical_le_self_iff.mpr hKpos.ne'
      have hradZ : radical F = 2 := by
        rw [hFdef]
        exact radical_four_pow hp_pos.ne'
      calc radical (F - K) * radical K * radical F
          ≤ primorial p * K * 2 := by
            apply Nat.mul_le_mul
            · exact Nat.mul_le_mul hradX hradY
            · exact le_of_eq hradZ
        _ = 2 * K * primorial p := by ring
    · -- k < 0: X = F, Y = K, Z = F + K; Nnat = Z
      refine ⟨F, K, F + K, rfl, hFpos, rfl, Nat.le_add_right _ _, ?_, by omega⟩
      have hNnat_eq : Nnat = F + K := by
        rw [hNnatdef]
        have hcast : ((F + K : ℕ) : ℤ) = (4 : ℤ) ^ p - k := by
          push_cast [hFdef]
          rw [Int.natCast_natAbs, abs_of_neg (lt_of_le_of_ne hkneg hk)]
          ring
        rw [← hcast, Int.natAbs_natCast]
      have hradZ : radical (F + K) ≤ primorial p := hNnat_eq ▸ hradN
      have hradX : radical F = 2 := by
        rw [hFdef]
        exact radical_four_pow hp_pos.ne'
      have hradY : radical K ≤ K := Nat.radical_le_self_iff.mpr hKpos.ne'
      calc radical F * radical K * radical (F + K)
          = 2 * (radical K * radical (F + K)) := by rw [hradX]; ring
        _ ≤ 2 * (K * primorial p) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul hradY hradZ)
        _ = 2 * K * primorial p := by ring
  -- divide by g
  set g : ℕ := Nat.gcd X Y with hgdef
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left Y hXpos
  set X' : ℕ := X / g with hX'def
  set Y' : ℕ := Y / g with hY'def
  set Z' : ℕ := Z / g with hZ'def
  have hX'dvd : X' ∣ X := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left X Y)
  have hY'dvd : Y' ∣ Y := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right X Y)
  have hZ'dvd : Z' ∣ Z := by
    have hgZ : g ∣ Z := by
      rw [← hXY]
      exact Nat.dvd_add (Nat.gcd_dvd_left X Y) (Nat.gcd_dvd_right X Y)
    exact Nat.div_dvd_of_dvd hgZ
  have hYpos : 0 < Y := by rw [hYeq]; exact hKpos
  have hX'pos : 0 < X' := Nat.div_pos (Nat.gcd_le_left Y hXpos) hgpos
  have hY'pos : 0 < Y' := Nat.div_pos (Nat.gcd_le_right X hYpos) hgpos
  have hcop' : Nat.Coprime X' Y' := Nat.coprime_div_gcd_div_gcd hgpos
  have hXY'Z' : X' + Y' = Z' := by
    have h1 : X + Y = Z := hXY
    have hgX : g ∣ X := Nat.gcd_dvd_left X Y
    have hgY : g ∣ Y := Nat.gcd_dvd_right X Y
    have h2 : (X + Y) / g = Z / g := congrArg (· / g) h1
    rw [Nat.add_div_of_dvd_right hgX] at h2
    exact h2
  have hZ'ge : F ≤ Z' * K := by
    have hgZ : Z' * g = Z := Nat.div_mul_cancel (by
      rw [← hXY]; exact Nat.dvd_add (Nat.gcd_dvd_left X Y) (Nat.gcd_dvd_right X Y))
    have hgle : g ≤ K := by
      have hle : g ≤ Y := Nat.gcd_le_right X hYpos
      rwa [hYeq] at hle
    calc F ≤ Z := hFleZ
      _ = Z' * g := hgZ.symm
      _ ≤ Z' * K := Nat.mul_le_mul_left Z' hgle
  have hYne : Y ≠ 0 := hYpos.ne'
  have hrad_triple_dvd : radical (X' * Y' * Z') ∣ radical X * radical Y * radical Z := by
    refine dvd_trans (UniqueFactorizationMonoid.radical_mul_dvd) ?_
    refine dvd_trans (Nat.mul_dvd_mul_right UniqueFactorizationMonoid.radical_mul_dvd
      (radical Z')) ?_
    exact Nat.mul_dvd_mul
      (Nat.mul_dvd_mul
        (UniqueFactorizationMonoid.radical_dvd_radical hX'dvd hXpos.ne')
        (UniqueFactorizationMonoid.radical_dvd_radical hY'dvd hYne))
      (UniqueFactorizationMonoid.radical_dvd_radical hZ'dvd hZpos.ne')
  have hrad_triple : radical (X' * Y' * Z') ≤ radical X * radical Y * radical Z := by
    apply Nat.le_of_dvd _ hrad_triple_dvd
    exact Nat.mul_pos (Nat.mul_pos (Nat.radical_pos X) (Nat.radical_pos Y))
      (Nat.radical_pos Z)
  have habc_ineq : (Z' : ℝ) ^ 10 ≤ (C₀ : ℝ) * (2 * K * primorial p : ℝ) ^ 11 := by
    have hnat := hC₀ X' Y' Z' hX'pos hY'pos hXY'Z' hcop'
    have hrad_le : radical (X' * Y' * Z') ≤ 2 * K * primorial p :=
      le_trans hrad_triple hradbound
    have hmono : (radical (X' * Y' * Z')) ^ 11 ≤ (2 * K * primorial p) ^ 11 :=
      Nat.pow_le_pow_left hrad_le 11
    have hle_nat : Z' ^ 10 ≤ C₀ * (2 * K * primorial p) ^ 11 :=
      le_trans hnat (Nat.mul_le_mul_left C₀ hmono)
    exact_mod_cast hle_nat
  -- log contradiction
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp_pos
  have hZ'posR : (0 : ℝ) < Z' := by exact_mod_cast (Nat.pos_of_ne_zero (by
    intro h
    rw [h] at hZ'ge
    simp at hZ'ge
    omega))
  have hKposR : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hC₀posR : (0 : ℝ) < C₀ := by exact_mod_cast hC₀pos
  have hprimposR : (0 : ℝ) < primorial p := by exact_mod_cast primorial_pos p
  have hlog1 : (10 : ℝ) * Real.log Z' ≤
      Real.log C₀ + 11 * (Real.log 2 + Real.log K) + 11 * Real.log (primorial p : ℝ) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (Z' : ℝ) ^ 10) habc_ineq
    rw [Real.log_pow, Real.log_mul hC₀posR.ne' (by positivity), Real.log_pow] at h
    rw [show ((2 : ℝ) * K * primorial p) = (2 * (K : ℝ)) * (primorial p : ℝ) from rfl,
      Real.log_mul (by positivity : (2 * (K : ℝ)) ≠ 0) hprimposR.ne',
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hKposR.ne'] at h
    push_cast at h
    linarith
  have hlog2 : (10 : ℝ) * (p * Real.log 4 - Real.log K) ≤ 10 * Real.log Z' := by
    have hFle : ((4 : ℝ) ^ p) / K ≤ Z' := by
      have h1 : (F : ℝ) ≤ Z' * K := by exact_mod_cast hZ'ge
      rw [hFdef] at h1
      push_cast at h1
      rw [div_le_iff₀ hKposR]
      linarith
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (4 : ℝ) ^ p / K) hFle
    rw [Real.log_div (by positivity) hKposR.ne', Real.log_pow] at h
    linarith
  have hlogprim : Real.log (primorial p : ℝ) ≤ (6 / 5 : ℝ) * p := by
    have hθp := hθ p hpθ
    have h := Real.log_le_log hprimposR hθp
    rwa [Real.log_exp] at h
  have hp_gt : (A / (10 * Real.log 4 - 66 / 5) : ℝ) < p := by
    have h1 : (P₁ : ℝ) ≤ p := by exact_mod_cast hp1
    exact lt_of_lt_of_le hP₁ h1
  have hδpos : (0 : ℝ) < 10 * Real.log 4 - 66 / 5 := hδ
  have hmain_ineq : (p : ℝ) * (10 * Real.log 4 - 66 / 5) ≤ A := by
    have hA : A = Real.log C₀ + 11 * Real.log 2 + 21 * Real.log K := rfl
    rw [hA] at *
    linarith
  have := (div_lt_iff₀ hδpos).mp hp_gt
  linarith

end ProofGen.Erdos479
