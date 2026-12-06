module

public import ProofGen.Erdos479.PrimeAdjoining
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.NormNum.Prime

/-!
# Erdős Problem 479: Track B — Multi-Prime Adjoining and Strict Bypass Witnesses

We formalize the exact equivalences for coprime and squarefree multi-prime adjoining
from an anchor `n ∈ A k`:

1. `adjoin_coprime_iff`: For `n ∈ A k`, `0 < Q`, and `Nat.Coprime n Q`,
   `n * Q ∈ A k ↔ k ^ Q ≡ k [ZMOD (n : ℤ)] ∧ (Q : ℤ) ∣ (2 : ℤ) ^ (n * Q) - k`.
2. `adjoin_squarefree_finset_iff`: For a finite set `P` of primes not dividing `n`
   and `Q = ∏ p ∈ P, p`,
   `n * Q ∈ A k ↔ k ^ Q ≡ k [ZMOD (n : ℤ)] ∧ ∀ p ∈ P, (p : ℤ) ∣ (2 : ℤ) ^ (n * (Q / p)) - k`.
3. `bypass_ten_witness` and `bypass_twelve_witness`: Kernel-verified concrete witnesses
   proving that multi-prime adjoining (`n ↦ n * p₁ * p₂`) strictly escapes single-prime
   adjoining dead ends (`4 * (23 * 1823) ∈ A 12` whereas `4 * p ∉ A 12` for all primes `p ∤ 4`).
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- Exact iff characterization of coprime multi-prime adjoining. -/
theorem adjoin_coprime_iff {k : ℤ} {n Q : ℕ}
    (hn : n ∈ A k) (hQ : 0 < Q) (hcop : Nat.Coprime n Q) :
    n * Q ∈ A k ↔ k ^ Q ≡ k [ZMOD (n : ℤ)] ∧ (Q : ℤ) ∣ (2 : ℤ) ^ (n * Q) - k := by
  constructor
  · intro hnQ
    have hdiv_nQ : ((n * Q : ℕ) : ℤ) ∣ (2 : ℤ) ^ (n * Q) - k := hnQ.2
    have hdiv_n : (n : ℤ) ∣ (2 : ℤ) ^ (n * Q) - k :=
      (Int.natCast_dvd_natCast.mpr (dvd_mul_right n Q)).trans hdiv_nQ
    have hdiv_Q : (Q : ℤ) ∣ (2 : ℤ) ^ (n * Q) - k :=
      (Int.natCast_dvd_natCast.mpr (dvd_mul_left Q n)).trans hdiv_nQ
    refine ⟨?_, hdiv_Q⟩
    have hmod_n : (2 : ℤ) ^ n ≡ k [ZMOD (n : ℤ)] := Int.ModEq.symm (Int.modEq_iff_dvd.mpr hn.2)
    have hpow_n : ((2 : ℤ) ^ n) ^ Q ≡ k ^ Q [ZMOD (n : ℤ)] := hmod_n.pow Q
    rw [← pow_mul] at hpow_n
    have h2nQ : (2 : ℤ) ^ (n * Q) ≡ k [ZMOD (n : ℤ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr hdiv_n)
    exact hpow_n.symm.trans h2nQ
  · rintro ⟨hkQ, hQdvd⟩
    exact adjoin_coprime_of_dvd hn hQ hcop hQdvd hkQ

/-- Divisibility by a product of distinct primes equals divisibility by each prime. -/
private lemma prod_prime_finset_dvd_int_iff (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℤ) :
    ((∏ p ∈ P, p : ℕ) : ℤ) ∣ z ↔ ∀ p ∈ P, (p : ℤ) ∣ z := by
  rw [Int.natCast_dvd]
  have hiff : (∏ p ∈ P, p) ∣ z.natAbs ↔ ∀ p ∈ P, p ∣ z.natAbs := by
    constructor
    · intro hprod p hp
      exact (Finset.dvd_prod_of_mem _ hp).trans hprod
    · intro hall
      induction P using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        have ha : a.Prime := hP a (Finset.mem_insert_self a s)
        have hs : ∀ p ∈ s, p.Prime := fun p hp => hP p (Finset.mem_insert_of_mem hp)
        have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
          refine Nat.Coprime.prod_right fun p hp => ?_
          have hp_prime := hs p hp
          refine (Nat.coprime_primes ha hp_prime).mpr ?_
          intro hEq
          subst hEq
          exact has hp
        rw [Finset.prod_insert has]
        exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop (hall a (Finset.mem_insert_self a s))
          (ih hs fun p hp => hall p (Finset.mem_insert_of_mem hp))
  simpa only [Int.natCast_dvd] using hiff

/-- Exact iff characterization of adjoining a squarefree finite set of new primes `P`. -/
theorem adjoin_squarefree_finset_iff {k : ℤ} {n : ℕ} {P : Finset ℕ}
    (hn : n ∈ A k) (hP_prime : ∀ p ∈ P, p.Prime) (hP_disj : ∀ p ∈ P, ¬ p ∣ n) :
    n * (∏ p ∈ P, p) ∈ A k ↔
      k ^ (∏ p ∈ P, p) ≡ k [ZMOD (n : ℤ)] ∧
        ∀ p ∈ P, (p : ℤ) ∣ (2 : ℤ) ^ (n * ((∏ q ∈ P, q) / p)) - k := by
  set Q := ∏ p ∈ P, p
  have hQ_pos : 0 < Q := Finset.prod_pos fun p hp => (hP_prime p hp).pos
  have hcop : Nat.Coprime n Q := by
    refine Nat.Coprime.prod_right fun p hp => ?_
    exact ((hP_prime p hp).coprime_iff_not_dvd.mpr (hP_disj p hp)).symm
  rw [adjoin_coprime_iff hn hQ_pos hcop, prod_prime_finset_dvd_int_iff P hP_prime]
  refine and_congr_right fun _ => ?_
  refine forall₂_congr fun p hp => ?_
  have hp_prime : p.Prime := hP_prime p hp
  have : Fact p.Prime := ⟨hp_prime⟩
  have hpQ : p ∣ Q := Finset.dvd_prod_of_mem _ hp
  have hQ_eq : Q / p * p = Q := Nat.div_mul_cancel hpQ
  have hpow : (2 : ZMod p) ^ (n * Q) = (2 : ZMod p) ^ (n * (Q / p)) := by
    conv_lhs => rw [← hQ_eq, ← mul_assoc, pow_mul, ZMod.pow_card]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [hpow]

/-- Strict two-prime bypass witness for `k = 10`:
`2 * 13 * 641 ∈ A 10` even though `2 * 13 ∉ A 10` and `2 * 641 ∉ A 10`. -/
theorem bypass_ten_witness :
    2 * (13 * 641) ∈ A 10 ∧ 2 * 13 ∉ A 10 ∧ 2 * 641 ∉ A 10 := by
  refine ⟨⟨by norm_num, ?_⟩, ?_, ?_⟩
  · have hcop1 : IsCoprime ((2 : ℕ) : ℤ) ((13 : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (by decide)
    have hcop2 : IsCoprime (((2 : ℕ) : ℤ) * ((13 : ℕ) : ℤ)) ((641 : ℕ) : ℤ) := by
      have hc : Nat.Coprime (2 * 13) 641 := by decide
      simpa using Nat.isCoprime_iff_coprime.mpr hc
    have hfac : ((2 * (13 * 641) : ℕ) : ℤ) = ((2 : ℕ) : ℤ) * ((13 : ℕ) : ℤ) * ((641 : ℕ) : ℤ) := by
      norm_num
    rw [hfac]
    refine hcop2.mul_dvd (hcop1.mul_dvd ?_ ?_) ?_
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h2_2 : (2 : ZMod 2) = 0 := by decide
      simp only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat]
      rw [h2_2, zero_pow (by norm_num)]
      decide
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hexp : 2 * (13 * 641) = 12 * 1388 + 10 := by norm_num
      have h12 : (2 : ZMod 13) ^ 12 = 1 := by decide
      have h10 : (2 : ZMod 13) ^ 10 = 10 := by decide
      simp only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat]
      rw [hexp, pow_add, pow_mul, h12, one_pow, one_mul, h10, sub_self]
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hexp : 2 * (13 * 641) = 64 * 260 + 26 := by norm_num
      have h16 : (2 : ZMod 641) ^ 16 = 154 := by decide
      have h64 : (2 : ZMod 641) ^ 64 = 1 := by
        rw [show 64 = 16 * 4 by norm_num, pow_mul, h16]
        decide
      have h26 : (2 : ZMod 641) ^ 26 = 10 := by
        rw [show 26 = 16 + 10 by norm_num, pow_add, h16]
        decide
      simp only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat]
      rw [hexp, pow_add, pow_mul, h64, one_pow, one_mul, h26, sub_self]
  · intro h
    have hdiv : ((13 : ℕ) : ℤ) ∣ (2 : ℤ) ^ 26 - 10 :=
      (Int.natCast_dvd_natCast.mpr (by norm_num : 13 ∣ 2 * 13)).trans h.2
    have h0 : ((2 : ZMod 13) ^ 26 - 10 : ZMod 13) = 0 := by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).2 hdiv
      simp only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat] at hz
      exact hz
    revert h0
    decide
  · intro h
    have hdiv : ((641 : ℕ) : ℤ) ∣ (2 : ℤ) ^ 1282 - 10 :=
      (Int.natCast_dvd_natCast.mpr (by norm_num : 641 ∣ 2 * 641)).trans h.2
    have h0 : ((2 : ZMod 641) ^ 1282 - 10 : ZMod 641) = 0 := by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 641).2 hdiv
      simp only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat] at hz
      exact hz
    have h16 : (2 : ZMod 641) ^ 16 = 154 := by decide
    have h64 : (2 : ZMod 641) ^ 64 = 1 := by
      rw [show 64 = 16 * 4 by norm_num, pow_mul, h16]
      decide
    have h1282 : (2 : ZMod 641) ^ 1282 = 4 := by
      rw [show 1282 = 64 * 20 + 2 by norm_num, pow_add, pow_mul, h64, one_pow, one_mul]
      decide
    rw [h1282] at h0
    revert h0
    decide

/-- Strict two-prime bypass witness for `k = 12`:
`4 * (23 * 1823) ∈ A 12` whereas NO prime `p ∤ 4` gives `4 * p ∈ A 12`! -/
theorem bypass_twelve_witness :
    4 * (23 * 1823) ∈ A 12 ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ 4 → 4 * p ∉ A 12 := by
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · have hcop1 : IsCoprime ((4 : ℕ) : ℤ) ((23 : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (by decide)
    have hcop2 : IsCoprime (((4 : ℕ) : ℤ) * ((23 : ℕ) : ℤ)) ((1823 : ℕ) : ℤ) := by
      have hc : Nat.Coprime (4 * 23) 1823 := by decide
      simpa using Nat.isCoprime_iff_coprime.mpr hc
    have hfac : ((4 * (23 * 1823) : ℕ) : ℤ) =
        ((4 : ℕ) : ℤ) * ((23 : ℕ) : ℤ) * ((1823 : ℕ) : ℤ) := by norm_num
    rw [hfac]
    refine hcop2.mul_dvd (hcop1.mul_dvd ?_ ?_) ?_
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hexp : 4 * (23 * 1823) = 2 + 167714 := by norm_num
      have h4 : (4 : ZMod 4) = 0 := by decide
      simp only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat]
      rw [hexp, pow_add, show (2 : ZMod 4) ^ 2 = 4 by norm_num, h4, zero_mul]
      decide
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hexp : 4 * (23 * 1823) = 11 * 15246 + 10 := by norm_num
      have h11 : (2 : ZMod 23) ^ 11 = 1 := by decide
      have h10 : (2 : ZMod 23) ^ 10 = 12 := by decide
      simp only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat]
      rw [hexp, pow_add, pow_mul, h11, one_pow, one_mul, h10, sub_self]
    · have h16 : (2 : ZMod 1823) ^ 16 = 1731 := by decide
      have h92 : (2 : ZMod 1823) ^ 92 = 12 := by
        rw [show 92 = 16 * 5 + 12 by norm_num, pow_add, pow_mul, h16]
        decide
      have hp : Nat.Prime 1823 := by norm_num
      have : Fact (Nat.Prime 1823) := ⟨hp⟩
      have hexp : 4 * (23 * 1823) = 1823 * 92 := by norm_num
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat]
      rw [hexp, pow_mul, ZMod.pow_card, h92, sub_self]
  · intro p hp hp4 h4p
    have : Fact p.Prime := ⟨hp⟩
    have hdiv : ((p : ℕ) : ℤ) ∣ (2 : ℤ) ^ (4 * p) - 12 :=
      (Int.natCast_dvd_natCast.mpr (dvd_mul_left p 4)).trans h4p.2
    have h0 : ((2 : ZMod p) ^ (4 * p) - 12 : ZMod p) = 0 := by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hdiv
      simp only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat] at hz
      exact hz
    have hflt : (2 : ZMod p) ^ (4 * p) = (2 : ZMod p) ^ 4 := by
      rw [mul_comm, pow_mul, ZMod.pow_card]
    rw [hflt] at h0
    have h4mod : (((2 : ℤ) ^ 4 - 12 : ℤ) : ZMod p) = 0 := by
      simp only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat]
      exact h0
    have hpdvd4 : (p : ℤ) ∣ 4 := by
      have h1 : (2 : ℤ) ^ 4 - 12 = 4 := by norm_num
      rw [h1] at h4mod
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd 4 p).1 h4mod
    exact hp4 (Int.natCast_dvd_natCast.mp hpdvd4)

end ProofGen.Erdos479
