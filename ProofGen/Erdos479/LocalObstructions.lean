module

public import ProofGen.Erdos479.Statement
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.NormNum.Prime

/-!
# Erdős Problem 479: Track 4 — Local Obstructions and Non-Triviality

We formalize the exact local arithmetic obstructions for `n ∈ A k` and prove
that `A k` contains at least one element `n > 1` for EVERY integer `k ≠ 1`:

1. `odd_of_mem_A_of_odd`: If `k` is odd and `n ∈ A k`, then `Odd n` (no even solutions).
2. `two_pow_dvd_k_of_mem_A`: If `2 ^ a ∣ n` and `n ∈ A k`, then `(2 ^ a : ℤ) ∣ k`.
   (So for `k ≠ 0`, `v_2(n) ≤ v_2(k)`.)
3. `not_dvd_of_mem_A_of_odd_prime_dvd_k`: If `p` is an odd prime and `(p : ℤ) ∣ k`,
   then `¬ p ∣ n` for every `n ∈ A k`.
4. `prime_mem_A_iff`: For a prime `p`, `p ∈ A k ↔ (p : ℤ) ∣ 2 - k`.
5. `two_mem_A_of_even`: For every even `k : ℤ`, `2 ∈ A k`.
6. `exists_gt_one_mem_A`: For every `k : ℤ` with `k ≠ 1`, there exists `n > 1` with `n ∈ A k`
   (including the verified witness `4700063497 ∈ A 3`).
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- If `k` is odd (`k % 2 = 1`) and `n ∈ A k`, then `n` is odd. -/
theorem odd_of_mem_A_of_odd {k : ℤ} (hk : k % 2 = 1) {n : ℕ} (hn : n ∈ A k) : Odd n := by
  rw [Nat.odd_iff]
  by_contra hne
  have h2n : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
  have h2nz : (2 : ℤ) ∣ (2 : ℤ) ^ n - k := (Int.natCast_dvd_natCast.mpr h2n).trans hn.2
  have h2pow : (2 : ℤ) ∣ (2 : ℤ) ^ n := dvd_pow_self (2 : ℤ) hn.1.ne'
  have h2k : (2 : ℤ) ∣ k := by
    have := dvd_sub h2pow h2nz
    simpa using this
  omega

/-- If `2 ^ a ∣ n` and `n ∈ A k`, then `(2 ^ a : ℤ) ∣ k`. In particular, for `k ≠ 0`,
the `2`-adic valuation of `n` is bounded by that of `k`. -/
theorem two_pow_dvd_k_of_mem_A {k : ℤ} {n a : ℕ} (hn : n ∈ A k) (h2a : 2 ^ a ∣ n) :
    ((2 ^ a : ℕ) : ℤ) ∣ k := by
  have han : a ≤ n := by
    have ha_le_pow : a ≤ 2 ^ a := Nat.lt_two_pow_self.le
    exact ha_le_pow.trans (Nat.le_of_dvd hn.1 h2a)
  have hdiv_pow : ((2 ^ a : ℕ) : ℤ) ∣ (2 : ℤ) ^ n := by
    push_cast
    exact pow_dvd_pow (2 : ℤ) han
  have hdiv_diff : ((2 ^ a : ℕ) : ℤ) ∣ (2 : ℤ) ^ n - k :=
    (Int.natCast_dvd_natCast.mpr h2a).trans hn.2
  have hsub := dvd_sub hdiv_pow hdiv_diff
  simpa using hsub

/-- If `p` is an odd prime dividing `k`, then `p` cannot divide any `n ∈ A k`. -/
theorem not_dvd_of_mem_A_of_odd_prime_dvd_k {k : ℤ} {p n : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hpk : (p : ℤ) ∣ k) (hn : n ∈ A k) : ¬ p ∣ n := by
  intro hpn
  have hp_diff : (p : ℤ) ∣ (2 : ℤ) ^ n - k := (Int.natCast_dvd_natCast.mpr hpn).trans hn.2
  have hp_pow : (p : ℤ) ∣ (2 : ℤ) ^ n := by
    have := dvd_add hp_diff hpk
    simpa using this
  have hp_pow_nat : p ∣ 2 ^ n := Int.natCast_dvd_natCast.mp (by simpa using hp_pow)
  have hp_two : p ∣ 2 := hp.dvd_of_dvd_pow hp_pow_nat
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_two)

/-- For a prime `p`, `p ∈ A k ↔ (p : ℤ) ∣ 2 - k`. -/
theorem prime_mem_A_iff {k : ℤ} {p : ℕ} (hp : p.Prime) :
    p ∈ A k ↔ (p : ℤ) ∣ 2 - k := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨fun h => ?_, fun h => ⟨hp.pos, ?_⟩⟩
  · have h1 : ((2 : ℤ) ^ p - k : ZMod p) = 0 := by
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h.2
    have h2 : (2 : ZMod p) ^ p = 2 := by simp
    have h3 : ((2 - k : ℤ) : ZMod p) = 0 := by
      push_cast at h1 ⊢
      rw [← h2]
      exact h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h3
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h1 : ((2 - k : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h
    have h2 : (2 : ZMod p) ^ p = 2 := by simp
    push_cast at h1 ⊢
    rw [h2]
    exact h1

/-- For every even integer `k`, `2 ∈ A k`. -/
theorem two_mem_A_of_even {k : ℤ} (hk : k % 2 = 0) : 2 ∈ A k := by
  refine ⟨by norm_num, ?_⟩
  omega

/-- Concrete witness `4700063497 ∈ A 3` (`4700063497 = 19 * 47 * 5263229`), proved via
modular arithmetic over its three prime factors without computing `2 ^ 4700063497`. -/
theorem witness_4700063497_mem_A_three : 4700063497 ∈ A 3 := by
  refine ⟨by norm_num, ?_⟩
  have hfac : ((4700063497 : ℕ) : ℤ) = ((19 : ℕ) : ℤ) * ((47 : ℕ) : ℤ) * ((5263229 : ℕ) : ℤ) := by
    norm_num
  conv_lhs => rw [hfac]
  have hcop1 : IsCoprime ((19 : ℕ) : ℤ) ((47 : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (by decide)
  have hcop2 : IsCoprime (((19 : ℕ) : ℤ) * ((47 : ℕ) : ℤ)) ((5263229 : ℕ) : ℤ) := by
    have hc : Nat.Coprime (19 * 47) 5263229 := by decide
    simpa using Nat.isCoprime_iff_coprime.mpr hc
  refine hcop2.mul_dvd (hcop1.mul_dvd ?_ ?_) ?_
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hexp : 4700063497 = 18 * 261114638 + 13 := by norm_num
    have h18 : (2 : ZMod 19) ^ 18 = 1 := by decide
    have h13 : (2 : ZMod 19) ^ 13 = 3 := by decide
    simp only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat]
    rw [hexp, pow_add, pow_mul, h18, one_pow, one_mul, h13, sub_self]
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hexp : 4700063497 = 23 * 204350586 + 19 := by norm_num
    have h23 : (2 : ZMod 47) ^ 23 = 1 := by decide
    have h19 : (2 : ZMod 47) ^ 19 = 3 := by decide
    simp only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat]
    rw [hexp, pow_add, pow_mul, h23, one_pow, one_mul, h19, sub_self]
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hp : Nat.Prime 5263229 := by norm_num
    have hexp : 4700063497 = 5263229 * 893 := by norm_num
    have h893 : (2 : ZMod 5263229) ^ 893 = 3 := by decide
    have : Fact (Nat.Prime 5263229) := ⟨hp⟩
    simp only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat]
    rw [hexp, pow_mul, ZMod.pow_card, h893, sub_self]

/-- For EVERY integer `k ≠ 1`, `A k` contains at least one element `n > 1`. -/
theorem exists_gt_one_mem_A {k : ℤ} (hk : k ≠ 1) : ∃ n : ℕ, 1 < n ∧ n ∈ A k := by
  by_cases heven : k % 2 = 0
  · exact ⟨2, by norm_num, two_mem_A_of_even heven⟩
  · by_cases hk3 : k = 3
    · subst hk3
      exact ⟨4700063497, by norm_num, witness_4700063497_mem_A_three⟩
    · have hgt1 : 1 < (2 - k).natAbs := by omega
      let p := (2 - k).natAbs.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdvd_nat : p ∣ (2 - k).natAbs := Nat.minFac_dvd _
      have hpdvd : (p : ℤ) ∣ 2 - k := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpdvd_nat)
      exact ⟨p, hp.one_lt, (prime_mem_A_iff hp).mpr hpdvd⟩

end ProofGen.Erdos479
