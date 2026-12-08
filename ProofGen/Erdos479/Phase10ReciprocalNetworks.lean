module

public import ProofGen.Erdos479.Phase9PrimePairConstruction
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Erdős Problem 479: Phase 10 — Reciprocal Networks & Sharp Composite Partners

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

This module formalizes Phase 10 reciprocal-network criteria:

1. **Squarefree Anchored Network Criterion (`squarefree_anchored_network_mem_A_iff`):**
   for even `k`, `1 ≤ c`, and a finset `S` of odd primes, writing
   `n = 2^c * S.prod id`, membership `n ∈ A k` is equivalent to
   `((2^c : ℕ) : ℤ) ∣ k` together with, for every `p ∈ S`,
   `(4 : ZMod p) ^ (2^(c-1) * (S.erase p).prod id) = (k : ZMod p)`.
2. **Neutral-Rest Cycle Criterion (`neutral_rest_cycle_mem_A_iff`):**
   at `c = 1`, a designated predecessor `pred p` satisfying
   `(4 : ZMod p) ^ (pred p) = k` reduces membership to neutrality of the
   remaining product: `(k : ZMod p) ^ (rest product) = k`.
3. **Sharp Composite Partner (`CompositeSharp`,
   `two_mul_prime_mul_composite_mem_A_iff`):**
   for even `k`, an odd prime `p ∤ M` with `p ∣ 4^M - k` and `M ∣ 4^p - k`,
   `2 * p * M ∈ A k` iff `orderOf (4 : ZMod (r^e)) ∣ p * (M - 1)` for every
   prime power `r^e ∣ M`.
4. **Composite Supply Reduction (`ReciprocalCompositeSupply`,
   `reciprocalCompositeSupply_implies_infinite`,
   `reciprocalFourPrimeSupply_implies_composite`).**
5. **Concrete witnesses and counterexamples:** the `k = -6` directed
   3-cycle failure at `81370`, the non-cyclic `k = -8` witness `2838`,
   the `k = 4`, `c = 2` unweighted-cycle counterexample, the naïve
   composite counterexample at `k = 10`, and the composite contribution
   witness `215326 ∈ A 2`.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. Helper Lemmas -/

private lemma phase10_two_pow_mul_eq_four_pow_zmod {s t : ℕ} :
    (2 : ZMod s) ^ (2 * t) = (4 : ZMod s) ^ t := by
  rw [pow_mul]
  norm_num

private lemma phase10_two_pow_mul_eq_four_pow_int {t : ℕ} :
    (2 : ℤ) ^ (2 * t) = (4 : ℤ) ^ t := by
  rw [pow_mul]
  norm_num

private lemma phase10_zmod_eq_of_int_dvd_four_pow_sub {s : ℕ} {k : ℤ} {t : ℕ}
    (h : ((s : ℕ) : ℤ) ∣ (4 : ℤ) ^ t - k) :
    (4 : ZMod s) ^ t = (k : ZMod s) := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ s).2 h
  push_cast at hz
  exact sub_eq_zero.mp hz

private lemma phase10_int_dvd_of_zmod_eq_four_pow {s : ℕ} {k : ℤ} {t : ℕ}
    (h : (4 : ZMod s) ^ t = (k : ZMod s)) :
    ((s : ℕ) : ℤ) ∣ (4 : ℤ) ^ t - k := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]
  push_cast
  rw [h, sub_self]

private lemma phase10_four_ne_zero_zmod_prime_pow {r e : ℕ} (hr : r.Prime)
    (hr2 : r ≠ 2) (he : 1 ≤ e) : (4 : ZMod (r ^ e)) ≠ 0 := by
  intro hz
  have hh := (ZMod.natCast_eq_zero_iff 4 (r ^ e)).1 (by simpa using hz)
  have hr_dvd_4 : r ∣ 4 :=
    (dvd_pow_self r (by omega : e ≠ 0)).trans hh
  have hr_dvd_2 : r ∣ 2 := hr.dvd_of_dvd_pow (show r ∣ 2 ^ 2 by simpa using hr_dvd_4)
  exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr_dvd_2)

private lemma phase10_four_ne_zero_zmod_prime {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) : (4 : ZMod p) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hh := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using hz)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh)
  have h4 : (4 : ZMod p) = (2 : ZMod p) ^ 2 := by norm_num
  rw [h4]
  exact pow_ne_zero 2 h2ne

/-- A finite product of distinct primes divides an integer as soon as each
prime factor does. -/
private lemma phase10_prod_dvd_of_forall_prime_dvd {S : Finset ℕ} {x : ℤ}
    (hS : ∀ p ∈ S, p.Prime) (h : ∀ p ∈ S, (p : ℤ) ∣ x) :
    ((S.prod id : ℕ) : ℤ) ∣ x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha : a.Prime := hS a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime a (s.prod id) := by
      apply Nat.Coprime.prod_right
      intro p hp
      have hp_pr : p.Prime := hS p (Finset.mem_insert_of_mem hp)
      have hne : a ≠ p := by rintro rfl; exact has hp
      exact (Nat.coprime_primes ha hp_pr).mpr hne
    rw [Finset.prod_insert has, Nat.cast_mul]
    exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd
      (h a (Finset.mem_insert_self a s))
      (ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))
        (fun p hp => h p (Finset.mem_insert_of_mem hp)))

/-- If every maximal prime-power divisor `r ^ (M.factorization r)` divides
`x` in `ℤ`, then `M` itself divides `x`. -/
private lemma phase10_natCast_dvd_of_primeFactors_pow_dvd {M : ℕ} (hM : M ≠ 0)
    {x : ℤ} (h : ∀ r ∈ M.primeFactors,
      ((r ^ M.factorization r : ℕ) : ℤ) ∣ x) :
    (M : ℤ) ∣ x := by
  have hprod : ∀ P : Finset ℕ, (∀ r ∈ P, r ∈ M.primeFactors) →
      ((∏ r ∈ P, r ^ M.factorization r : ℕ) : ℤ) ∣ x := by
    intro P
    induction P using Finset.induction_on with
    | empty => intro _; simp
    | @insert r s hrs ih =>
      intro hall
      have hr_pf := hall r (Finset.mem_insert_self r s)
      have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_pf
      have hrpow_dvd : ((r ^ M.factorization r : ℕ) : ℤ) ∣ x := h r hr_pf
      have hcop : Nat.Coprime (r ^ M.factorization r)
          (∏ y ∈ s, y ^ M.factorization y) := by
        apply Nat.Coprime.prod_right
        intro y hy
        have hy_pr : y.Prime :=
          Nat.prime_of_mem_primeFactors (hall y (Finset.mem_insert_of_mem hy))
        have hne : r ≠ y := by rintro rfl; exact hrs hy
        exact ((Nat.coprime_primes hr_pr hy_pr).mpr hne).pow _ _
      rw [Finset.prod_insert hrs, Nat.cast_mul]
      exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd hrpow_dvd
        (ih fun y hy => hall y (Finset.mem_insert_of_mem hy))
  have hMprod : M = ∏ r ∈ M.primeFactors, r ^ M.factorization r :=
    Nat.prod_primeFactors_pow_factorization hM
  rw [hMprod]
  exact hprod _ fun r hr => hr

/-! ## 2. Squarefree Anchored Network Criterion -/

/-- **Squarefree Anchored Network Criterion:**
For even `k`, `1 ≤ c`, and a finset `S` of odd primes, writing
`n = 2^c * S.prod id`, we have `n ∈ A k` iff `((2^c : ℕ) : ℤ) ∣ k` and,
for every `p ∈ S`, `(4 : ZMod p) ^ (2^(c-1) * (S.erase p).prod id) = k`
in `ZMod p`. The evenness of `k` is redundant given `1 ≤ c` and the
`2^c ∣ k` clause, but is retained in the statement for uniformity. -/
theorem squarefree_anchored_network_mem_A_iff {k : ℤ} {c : ℕ} {S : Finset ℕ}
    (_hk_even : Even k) (hc : 1 ≤ c) (hS : ∀ p ∈ S, p.Prime ∧ 2 < p) :
    (2 ^ c * S.prod id) ∈ A k ↔
      (((2 ^ c : ℕ) : ℤ) ∣ k ∧
        ∀ p ∈ S, (4 : ZMod p) ^ (2 ^ (c - 1) * (S.erase p).prod id) =
          (k : ZMod p)) := by
  have hPpos : 0 < S.prod id := by
    apply Finset.prod_pos
    intro p hp
    exact (hS p hp).1.pos
  have hn_half : 2 ^ c * S.prod id = 2 * (2 ^ (c - 1) * S.prod id) := by
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    rw [pow_succ]
    simp only [Nat.add_sub_cancel]
    ring
  have hc_le_n : c ≤ 2 ^ c * S.prod id :=
    (Nat.lt_pow_self (by decide : 1 < 2)).le.trans
      (Nat.le_mul_of_pos_right _ hPpos)
  have h2c_dvd_pow : ((2 ^ c : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 ^ c * S.prod id) := by
    push_cast
    exact pow_dvd_pow 2 hc_le_n
  have hexp_of_mem : ∀ p ∈ S,
      2 ^ c * S.prod id = 2 * ((2 ^ (c - 1) * (S.erase p).prod id) * p) := by
    intro p hp
    have hprod : S.prod id = p * (S.erase p).prod id := by
      have hmul := Finset.mul_prod_erase S id hp
      simpa using hmul.symm
    rw [hn_half, hprod]
    ring
  constructor
  · intro hmem
    obtain ⟨_, hndvd⟩ := hmem
    constructor
    · have h2c_dvd_n : ((2 ^ c : ℕ) : ℤ) ∣ ((2 ^ c * S.prod id : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _)
      have h2c_dvd_diff := h2c_dvd_n.trans hndvd
      have hk_eq : k = (2 : ℤ) ^ (2 ^ c * S.prod id) -
          ((2 : ℤ) ^ (2 ^ c * S.prod id) - k) := by ring
      rw [hk_eq]
      exact dvd_sub h2c_dvd_pow h2c_dvd_diff
    · intro p hp
      obtain ⟨hp_pr, _⟩ := hS p hp
      have : Fact p.Prime := ⟨hp_pr⟩
      have hp_dvd_n : p ∣ 2 ^ c * S.prod id :=
        dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hp) _
      have hp_dvd_diff : ((p : ℕ) : ℤ) ∣
          (2 : ℤ) ^ (2 ^ c * S.prod id) - k :=
        (Int.natCast_dvd_natCast.mpr hp_dvd_n).trans hndvd
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hp_dvd_diff
      push_cast at hz
      have h2n : (2 : ZMod p) ^ (2 ^ c * S.prod id) = (k : ZMod p) :=
        sub_eq_zero.mp hz
      rw [hexp_of_mem p hp, phase10_two_pow_mul_eq_four_pow_zmod, pow_mul,
        ZMod.pow_card] at h2n
      exact h2n
  · rintro ⟨h2c_dvd_k, hp_cond⟩
    refine ⟨Nat.mul_pos (pow_pos (by norm_num) _) hPpos, ?_⟩
    have h2c_dvd : ((2 ^ c : ℕ) : ℤ) ∣
        (2 : ℤ) ^ (2 ^ c * S.prod id) - k :=
      dvd_sub h2c_dvd_pow h2c_dvd_k
    have hp_dvd_all : ∀ p ∈ S, ((p : ℕ) : ℤ) ∣
        (2 : ℤ) ^ (2 ^ c * S.prod id) - k := by
      intro p hp
      obtain ⟨hp_pr, _⟩ := hS p hp
      have : Fact p.Prime := ⟨hp_pr⟩
      have h2n_eq : (2 : ZMod p) ^ (2 ^ c * S.prod id) = (k : ZMod p) := by
        rw [hexp_of_mem p hp, phase10_two_pow_mul_eq_four_pow_zmod, pow_mul,
          ZMod.pow_card]
        exact hp_cond p hp
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]
      push_cast
      rw [h2n_eq, sub_self]
    have hP_dvd : ((S.prod id : ℕ) : ℤ) ∣
        (2 : ℤ) ^ (2 ^ c * S.prod id) - k :=
      phase10_prod_dvd_of_forall_prime_dvd
        (fun p hp => (hS p hp).1) hp_dvd_all
    have hcop_two_prod : Nat.Coprime 2 (S.prod id) := by
      apply Nat.Coprime.prod_right
      intro p hp
      obtain ⟨hp_pr, hp_gt⟩ := hS p hp
      refine Nat.prime_two.coprime_iff_not_dvd.mpr fun h => ?_
      have h2p : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_pr).mp h
      omega
    have hcop : Nat.Coprime (2 ^ c) (S.prod id) := hcop_two_prod.pow_left c
    have hfinal : ((2 ^ c * S.prod id : ℕ) : ℤ) ∣
        (2 : ℤ) ^ (2 ^ c * S.prod id) - k := by
      rw [Nat.cast_mul]
      exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd h2c_dvd hP_dvd
    exact hfinal

/-! ## 3. Neutral-Rest Cycle Criterion -/

/-- **Neutral-Rest Cycle Criterion:**
At `c = 1`, if `pred p ∈ S.erase p` and `(4 : ZMod p) ^ (pred p) = k`
for every `p ∈ S`, then `2 * S.prod id ∈ A k` iff the remaining
(“rest”) product is neutral at every `p`:
`(k : ZMod p) ^ (((S.erase p).erase (pred p)).prod id) = k`. -/
theorem neutral_rest_cycle_mem_A_iff {k : ℤ} {S : Finset ℕ} {pred : ℕ → ℕ}
    (hk_even : Even k) (hS : ∀ p ∈ S, p.Prime ∧ 2 < p)
    (hpred : ∀ p ∈ S, pred p ∈ S.erase p ∧
      (4 : ZMod p) ^ (pred p) = (k : ZMod p)) :
    2 * S.prod id ∈ A k ↔
      ∀ p ∈ S, (k : ZMod p) ^ (((S.erase p).erase (pred p)).prod id) =
        (k : ZMod p) := by
  have h1 := squarefree_anchored_network_mem_A_iff (k := k) (c := 1) (S := S)
    hk_even (by norm_num) hS
  have h1' : 2 * S.prod id ∈ A k ↔
      (((2 ^ (1 : ℕ) : ℕ) : ℤ) ∣ k ∧
        ∀ p ∈ S, (4 : ZMod p) ^ (2 ^ (1 - 1) * (S.erase p).prod id) =
          (k : ZMod p)) := by
    simpa using h1
  have h2dvd : (((2 ^ (1 : ℕ) : ℕ) : ℤ) ∣ k) := by
    obtain ⟨t, ht⟩ := hk_even
    refine ⟨t, ?_⟩
    push_cast
    rw [ht]
    ring
  refine h1'.trans ?_
  constructor
  · rintro ⟨_, hcond⟩ p hp
    obtain ⟨hpred_mem, hpred_eq⟩ := hpred p hp
    have hprod_eq : (S.erase p).prod id =
        pred p * (((S.erase p).erase (pred p)).prod id) := by
      have hmul := Finset.mul_prod_erase (S.erase p) id hpred_mem
      simpa using hmul.symm
    have h4pow : (4 : ZMod p) ^ ((S.erase p).prod id) = (k : ZMod p) := by
      simpa using hcond p hp
    rw [hprod_eq, pow_mul, hpred_eq] at h4pow
    exact h4pow
  · intro hcond
    refine ⟨h2dvd, fun p hp => ?_⟩
    obtain ⟨hpred_mem, hpred_eq⟩ := hpred p hp
    have hprod_eq : (S.erase p).prod id =
        pred p * (((S.erase p).erase (pred p)).prod id) := by
      have hmul := Finset.mul_prod_erase (S.erase p) id hpred_mem
      simpa using hmul.symm
    have h4pow : (4 : ZMod p) ^ ((S.erase p).prod id) = (k : ZMod p) := by
      rw [hprod_eq, pow_mul, hpred_eq]
      exact hcond p hp
    simpa using h4pow

/-! ## 4. Sharp Composite Partner Criterion -/

/-- The sharpness condition on a composite partner `M` for a prime `p`:
every prime-power divisor `r^e` of `M` has `orderOf (4 : ZMod (r^e))`
dividing `p * (M - 1)`. -/
def CompositeSharp (p M : ℕ) : Prop :=
  ∀ r e : ℕ, r.Prime → 1 ≤ e → r ^ e ∣ M →
    orderOf (4 : ZMod (r ^ e)) ∣ p * (M - 1)

/-- **Sharp Composite Criterion:**
For even `k`, a prime `p` with `2 < p`, and `M > 1` odd and coprime to `p`,
assuming `(p : ℤ) ∣ 4^M - k` and `(M : ℤ) ∣ 4^p - k`, we have
`2 * p * M ∈ A k` iff `CompositeSharp p M`. -/
theorem two_mul_prime_mul_composite_mem_A_iff {k : ℤ} {p M : ℕ}
    (hk_even : Even k) (hp : p.Prime) (hp2 : 2 < p) (hM : 1 < M)
    (hM_odd : Odd M) (hcop : Nat.Coprime p M)
    (hpdvd : (p : ℤ) ∣ (4 : ℤ) ^ M - k) (hMdvd : (M : ℤ) ∣ (4 : ℤ) ^ p - k) :
    2 * p * M ∈ A k ↔ CompositeSharp p M := by
  have hp_ne2 : p ≠ 2 := by omega
  have hMpos : 0 < M := by omega
  have hexpM : p * M = p + p * (M - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  have hsplit_gen : ∀ {s : ℕ},
      (4 : ZMod s) ^ (p * M) = (4 : ZMod s) ^ p * (4 : ZMod s) ^ (p * (M - 1)) := by
    intro s
    rw [← pow_add, ← hexpM]
  constructor
  · intro hmem r e hr he hrM_dvd
    have hr_ne2 : r ≠ 2 := by
      intro hr2eq
      have hr_dvd_M : r ∣ M :=
        (dvd_pow_self r (by omega : e ≠ 0)).trans hrM_dvd
      have h2_dvd_M : 2 ∣ M := hr2eq ▸ hr_dvd_M
      obtain ⟨t, ht⟩ := hM_odd
      obtain ⟨u, hu⟩ := h2_dvd_M
      omega
    have hcop2r : Nat.Coprime 2 r :=
      Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
        hr_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h).symm
    have hcop4s : Nat.Coprime 4 (r ^ e) := by
      have h4r : Nat.Coprime 4 r := by simpa using hcop2r.pow_left 2
      exact h4r.pow_right e
    have h4unit : IsUnit (4 : ZMod (r ^ e)) := by
      rw [show (4 : ZMod (r ^ e)) = ((4 : ℕ) : ZMod (r ^ e)) by rfl,
        ZMod.isUnit_iff_coprime]
      exact hcop4s
    have hs_dvd_4p : ((r ^ e : ℕ) : ℤ) ∣ (4 : ℤ) ^ p - k :=
      (Int.natCast_dvd_natCast.mpr hrM_dvd).trans hMdvd
    have h4p_eq : (4 : ZMod (r ^ e)) ^ p = (k : ZMod (r ^ e)) :=
      phase10_zmod_eq_of_int_dvd_four_pow_sub hs_dvd_4p
    have hs_dvd_n : r ^ e ∣ 2 * p * M := by
      obtain ⟨t, ht⟩ := hrM_dvd
      exact ⟨2 * p * t, by rw [ht]; ring⟩
    have hs_dvd_diff : ((r ^ e : ℕ) : ℤ) ∣
        (2 : ℤ) ^ (2 * p * M) - k :=
      (Int.natCast_dvd_natCast.mpr hs_dvd_n).trans hmem.2
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (r ^ e)).2 hs_dvd_diff
    push_cast at hz
    have h2pow_eq : (2 : ZMod (r ^ e)) ^ (2 * p * M) = (k : ZMod (r ^ e)) :=
      sub_eq_zero.mp hz
    have h4pM_eq : (4 : ZMod (r ^ e)) ^ (p * M) = (k : ZMod (r ^ e)) := by
      have h2eq := phase10_two_pow_mul_eq_four_pow_zmod
        (s := r ^ e) (t := p * M)
      rw [show 2 * p * M = 2 * (p * M) by ring] at h2pow_eq
      rw [h2eq] at h2pow_eq
      exact h2pow_eq
    have hmul_eq : (4 : ZMod (r ^ e)) ^ p * (4 : ZMod (r ^ e)) ^ (p * (M - 1)) =
        (4 : ZMod (r ^ e)) ^ p * 1 := by
      rw [← hsplit_gen, h4pM_eq, h4p_eq, mul_one]
    have hpow1 : (4 : ZMod (r ^ e)) ^ (p * (M - 1)) = 1 :=
      (h4unit.pow p).mul_left_cancel hmul_eq
    exact orderOf_dvd_iff_pow_eq_one.mpr hpow1
  · intro hsharp
    have : Fact p.Prime := ⟨hp⟩
    have h4M_p : (4 : ZMod p) ^ M = (k : ZMod p) :=
      phase10_zmod_eq_of_int_dvd_four_pow_sub hpdvd
    have hp_dvd_X : (p : ℤ) ∣ (4 : ℤ) ^ (p * M) - k := by
      apply phase10_int_dvd_of_zmod_eq_four_pow
      rw [mul_comm p M, pow_mul, h4M_p]
      exact ZMod.pow_card _
    have h2_dvd_X : (2 : ℤ) ∣ (4 : ℤ) ^ (p * M) - k := by
      have h2pow : (2 : ℤ) ∣ (4 : ℤ) ^ (p * M) := by
        have hpos : 0 < p * M := Nat.mul_pos hp.pos hMpos
        exact (by norm_num : (2 : ℤ) ∣ 4).trans
          (dvd_pow_self 4 hpos.ne')
      exact dvd_sub h2pow (even_iff_two_dvd.mp hk_even)
    have hM_dvd_X : (M : ℤ) ∣ (4 : ℤ) ^ (p * M) - k := by
      apply phase10_natCast_dvd_of_primeFactors_pow_dvd (by omega : M ≠ 0)
      intro r hr_mem
      have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
      have hr_dvd_M : r ∣ M := Nat.dvd_of_mem_primeFactors hr_mem
      have he_pos : 1 ≤ M.factorization r :=
        Nat.Prime.factorization_pos_of_dvd hr_pr hMpos.ne' hr_dvd_M
      have hs_dvd_M_pow : r ^ M.factorization r ∣ M := Nat.ordProj_dvd M r
      have hsharp_r := hsharp r (M.factorization r) hr_pr he_pos hs_dvd_M_pow
      have hord_pow1 : (4 : ZMod (r ^ M.factorization r)) ^ (p * (M - 1)) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp hsharp_r
      have hs_dvd_4p : ((r ^ M.factorization r : ℕ) : ℤ) ∣
          (4 : ℤ) ^ p - k :=
        (Int.natCast_dvd_natCast.mpr hs_dvd_M_pow).trans hMdvd
      have h4p_eq : (4 : ZMod (r ^ M.factorization r)) ^ p =
          (k : ZMod (r ^ M.factorization r)) :=
        phase10_zmod_eq_of_int_dvd_four_pow_sub hs_dvd_4p
      apply phase10_int_dvd_of_zmod_eq_four_pow
      rw [hsplit_gen, h4p_eq, hord_pow1, mul_one]
    have hpM_dvd : ((p * M : ℕ) : ℤ) ∣ (4 : ℤ) ^ (p * M) - k := by
      rw [Nat.cast_mul]
      exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd hp_dvd_X hM_dvd_X
    have hcop2p : Nat.Coprime 2 p :=
      Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
        have h2p : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
        omega
    have hcop2M : Nat.Coprime 2 M :=
      Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
        obtain ⟨t, ht⟩ := hM_odd
        obtain ⟨u, hu⟩ := h
        omega
    have hcop2_pM : Nat.Coprime 2 (p * M) := hcop2p.mul_right hcop2M
    have hfinal : ((2 * p * M : ℕ) : ℤ) ∣ (4 : ℤ) ^ (p * M) - k := by
      have hcop2pM : IsCoprime (2 : ℤ) (((p * M : ℕ)) : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr hcop2_pM
      have hmul_dvd := hcop2pM.mul_dvd h2_dvd_X hpM_dvd
      simpa [Nat.cast_mul, mul_assoc] using hmul_dvd
    refine ⟨Nat.mul_pos (Nat.mul_pos (by norm_num) hp.pos) hMpos, ?_⟩
    rw [show 2 * p * M = 2 * (p * M) by ring,
      phase10_two_pow_mul_eq_four_pow_int]
    simpa [mul_assoc] using hfinal

/-! ## 5. Composite Supply Reduction -/

/-- Unbounded supply of sharp composite reciprocal partners:
for every bound `B` there are a prime `p > B` and an odd composite-or-prime
partner `M > 1`, coprime to `p`, with `p ∣ 4^M - k`, `M ∣ 4^p - k`, and
`CompositeSharp p M`. -/
def ReciprocalCompositeSupply (k : ℤ) : Prop :=
  ∀ B : ℕ, ∃ p M : ℕ, B < p ∧ p.Prime ∧ 2 < p ∧ 1 < M ∧ Odd M ∧
    Nat.Coprime p M ∧ (p : ℤ) ∣ (4 : ℤ) ^ M - k ∧
    (M : ℤ) ∣ (4 : ℤ) ^ p - k ∧ CompositeSharp p M

/-- Composite supply implies infinitude of `A k` (hence of `solutionSet k`)
for every even `k ≠ 0`. -/
theorem reciprocalCompositeSupply_implies_infinite {k : ℤ} (hk_even : Even k)
    (_hk0 : k ≠ 0) (hs : ReciprocalCompositeSupply k) :
    (solutionSet k).Infinite := by
  have hk1 : k ≠ 1 := by
    obtain ⟨t, ht⟩ := hk_even
    omega
  rw [solutionSet_eq_A hk1]
  refine Set.infinite_of_forall_exists_gt fun B => ?_
  obtain ⟨p, M, hBp, hp, hp2, hM, hM_odd, hcop, hpdvd, hMdvd, hsharp⟩ := hs B
  have hmem : 2 * p * M ∈ A k :=
    (two_mul_prime_mul_composite_mem_A_iff hk_even hp hp2 hM hM_odd hcop
      hpdvd hMdvd).mpr hsharp
  have hBlt : B < 2 * p * M := by
    apply lt_of_lt_of_le hBp
    calc p ≤ 2 * p := Nat.le_mul_of_pos_left p (by norm_num : (0 : ℕ) < 2)
      _ ≤ 2 * p * M := Nat.le_mul_of_pos_right (2 * p) (by omega : 0 < M)
  exact ⟨2 * p * M, hmem, hBlt⟩

/-- **Prime Supply Embeds into Composite Supply:**
`ReciprocalFourPrimeSupply k` implies `ReciprocalCompositeSupply k`,
by taking the composite partner to be the prime `q` itself; sharpness is
then automatic from `orderOf (4 : ZMod q) ∣ q - 1`. -/
theorem reciprocalFourPrimeSupply_implies_composite {k : ℤ}
    (hs : ReciprocalFourPrimeSupply k) : ReciprocalCompositeSupply k := by
  intro B
  obtain ⟨p, q, a, hBp, hpq_lt, hp, hq, hp2, ha_lt, ha_eq, hqdvd4, hq_mod⟩ :=
    hs B
  have hp_ne2 : p ≠ 2 := by omega
  have hq_ne2 : q ≠ 2 := by have := hq.two_le; omega
  have hpdvd4 : (p : ℤ) ∣ (4 : ℤ) ^ q - k := by
    rw [four_pow_sub_dvd_iff_discreteLog hp hp_ne2]
    refine ⟨?_, ?_, a, ha_lt, ha_eq, hq_mod⟩
    · intro hrk
      have hz : (4 : ZMod p) ^ a = 0 := by
        rw [ha_eq]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd k p).2 hrk
      have : Fact p.Prime := ⟨hp⟩
      have h4ne0 : (4 : ZMod p) ≠ 0 :=
        phase10_four_ne_zero_zmod_prime hp hp_ne2
      exact pow_ne_zero a h4ne0 hz
    · rw [← ha_eq]
      exact orderOf_pow_dvd (n := a)
  refine ⟨p, q, hBp, hp, hp2, by have := hq.two_le; omega,
    hq.odd_of_ne_two hq_ne2,
    (Nat.coprime_primes hp hq).mpr (ne_of_lt hpq_lt), hpdvd4, hqdvd4, ?_⟩
  intro r e hr he hrq_dvd
  have hre_eq : r ^ e = q := by
    rcases (Nat.dvd_prime hq).mp hrq_dvd with h1 | h1
    · exfalso
      have hgt : 1 < r ^ e :=
        lt_of_lt_of_le hr.one_lt (Nat.le_self_pow (by omega : e ≠ 0) r)
      omega
    · exact h1
  rw [hre_eq]
  have : Fact q.Prime := ⟨hq⟩
  have h4ne0 : (4 : ZMod q) ≠ 0 :=
    phase10_four_ne_zero_zmod_prime hq hq_ne2
  have hord_dvd : orderOf (4 : ZMod q) ∣ q - 1 :=
    ZMod.orderOf_dvd_card_sub_one h4ne0
  exact dvd_mul_of_dvd_right hord_dvd p

/-! ## 6. Concrete Witnesses and Counterexamples -/

/-- **The `k = -6` Directed 3-Cycle Failure:**
`5 ∣ 4^79 + 6`, `103 ∣ 4^5 + 6`, and `79 ∣ 4^103 + 6` (a directed cycle
`5 → 103 → 79 → 5`), yet `81370 = 2 * 5 * 103 * 79 ∉ A (-6)`. -/
theorem k_neg_six_three_cycle_not_mem_A :
    ((5 : ℕ) : ℤ) ∣ (4 : ℤ) ^ 79 - (-6) ∧
      ((103 : ℕ) : ℤ) ∣ (4 : ℤ) ^ 5 - (-6) ∧
      ((79 : ℕ) : ℤ) ∣ (4 : ℤ) ^ 103 - (-6) ∧
      81370 ∉ A (-6) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro hmem
  have hS : ∀ p ∈ ({5, 103, 79} : Finset ℕ), p.Prime ∧ 2 < p := by decide
  have hmem_form :
      2 ^ (1 : ℕ) * ({5, 103, 79} : Finset ℕ).prod id ∈ A (-6) := by
    rw [show 2 ^ (1 : ℕ) * ({5, 103, 79} : Finset ℕ).prod id = 81370 by decide]
    exact hmem
  have hcond := ((squarefree_anchored_network_mem_A_iff (k := -6) (c := 1)
    (S := ({5, 103, 79} : Finset ℕ)) (by decide) (by norm_num) hS).mp
    hmem_form).2 103 (by decide)
  have hne : ¬ ((4 : ZMod 103) ^
      (2 ^ (1 - 1) * (({5, 103, 79} : Finset ℕ).erase 103).prod id) =
      ((-6 : ℤ) : ZMod 103)) := by decide
  exact hne hcond

/-- **Non-Cyclic Product-Compensation Witness at `k = -8`:**
`2838 = 2 * 3 * 11 * 43 ∈ A (-8)`, verified through the squarefree network
criterion at `c = 1`. -/
theorem k_neg_eight_non_cyclic_mem_A : 2838 ∈ A (-8) := by
  have hS : ∀ p ∈ ({3, 11, 43} : Finset ℕ), p.Prime ∧ 2 < p := by decide
  have hmem_form :
      2 ^ (1 : ℕ) * ({3, 11, 43} : Finset ℕ).prod id ∈ A (-8) :=
    (squarefree_anchored_network_mem_A_iff (k := -8) (c := 1)
      (S := ({3, 11, 43} : Finset ℕ)) (by decide) (by norm_num) hS).mpr
      ⟨by norm_num, by decide⟩
  rwa [show 2 ^ (1 : ℕ) * ({3, 11, 43} : Finset ℕ).prod id = 2838 by decide]
    at hmem_form

/-- **Unweighted-Cycle Counterexample at `k = 4`, `c = 2`:**
`2 * 11 * 31 * 41 ∈ A 4`, but the unweighted cycle condition at anchor
`2^2` fails: `4 * 11 * 31 * 41 ∉ A 4`. -/
theorem k_four_c2_unweighted_cycle_counterexample :
    2 * 11 * 31 * 41 ∈ A 4 ∧ 4 * 11 * 31 * 41 ∉ A 4 := by
  have hS : ∀ p ∈ ({11, 31, 41} : Finset ℕ), p.Prime ∧ 2 < p := by decide
  constructor
  · have hmem_form :
        2 ^ (1 : ℕ) * ({11, 31, 41} : Finset ℕ).prod id ∈ A 4 :=
      (squarefree_anchored_network_mem_A_iff (k := 4) (c := 1)
        (S := ({11, 31, 41} : Finset ℕ)) (by decide) (by norm_num) hS).mpr
        ⟨by norm_num, by decide⟩
    rwa [show 2 ^ (1 : ℕ) * ({11, 31, 41} : Finset ℕ).prod id =
      2 * 11 * 31 * 41 by decide] at hmem_form
  · intro hmem
    have hmem_form :
        2 ^ (2 : ℕ) * ({11, 31, 41} : Finset ℕ).prod id ∈ A 4 := by
      rw [show 2 ^ (2 : ℕ) * ({11, 31, 41} : Finset ℕ).prod id =
        4 * 11 * 31 * 41 by decide]
      exact hmem
    have hcond := ((squarefree_anchored_network_mem_A_iff (k := 4) (c := 2)
      (S := ({11, 31, 41} : Finset ℕ)) (by decide) (by norm_num) hS).mp
      hmem_form).2 11 (by decide)
    have hne : ¬ ((4 : ZMod 11) ^
        (2 ^ (2 - 1) * (({11, 31, 41} : Finset ℕ).erase 11).prod id) =
        ((4 : ℤ) : ZMod 11)) := by decide
    exact hne hcond

/-- **Naïve Composite Counterexample at `k = 10`:**
`71 ∣ 4^2307 - 10` and `2307 ∣ 4^71 - 10`, yet
`327594 = 2 * 71 * 2307 ∉ A 10`, refuted through the sharp composite
criterion at the prime power `769`. -/
theorem naive_composite_counterexample_ten :
    ((71 : ℕ) : ℤ) ∣ (4 : ℤ) ^ 2307 - 10 ∧
      ((2307 : ℕ) : ℤ) ∣ (4 : ℤ) ^ 71 - 10 ∧
      327594 ∉ A 10 := by
  have h71 : ((71 : ℕ) : ℤ) ∣ (4 : ℤ) ^ 2307 - 10 := by
    have hpow : (4 : ZMod 71) ^ 2307 = 10 := by decide
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]
    simpa [sub_eq_zero] using hpow
  have h2307 : ((2307 : ℕ) : ℤ) ∣ (4 : ℤ) ^ 71 - 10 := by norm_num
  refine ⟨h71, h2307, ?_⟩
  intro hmem
  have hmem_form : 2 * 71 * 2307 ∈ A 10 := by
    rw [show 2 * 71 * 2307 = 327594 by norm_num]
    exact hmem
  have hsharp : CompositeSharp 71 2307 :=
    (two_mul_prime_mul_composite_mem_A_iff (k := 10) (p := 71) (M := 2307)
      (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
      (by decide) h71 h2307).mp hmem_form
  have hdvd := hsharp 769 1 (by norm_num) (by norm_num) (by decide)
  have hpow1 : (4 : ZMod 769) ^ (71 * (2307 - 1)) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (by simpa using hdvd)
  have hne : (4 : ZMod 769) ^ (71 * 2306) ≠ 1 := by decide
  have hexp : 71 * (2307 - 1) = 71 * 2306 := by norm_num
  rw [hexp] at hpow1
  exact hne hpow1

/-- **Composite Contribution Witness at `k = 2`:**
`215326 = 2 * 23 * 4681 ∈ A 2` with the composite partner
`4681 = 31 * 151`, verified through the sharp composite criterion. -/
theorem composite_only_two_witness : 215326 ∈ A 2 := by
  have h23dvd : ((23 : ℕ) : ℤ) ∣ (4 : ℤ) ^ 4681 - 2 := by
    have hpow : (4 : ZMod 23) ^ 4681 = 2 := by decide
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]
    simpa [sub_eq_zero] using hpow
  have h4681dvd : ((4681 : ℕ) : ℤ) ∣ (4 : ℤ) ^ 23 - 2 := by norm_num
  have hsharp : CompositeSharp 23 4681 := by
    intro r e hr he hrdvd
    have hr_dvd : r ∣ 4681 :=
      (dvd_pow_self r (by omega : e ≠ 0)).trans hrdvd
    have hr_or : r = 31 ∨ r = 151 := by
      have h4681 : (4681 : ℕ) = 31 * 151 := by norm_num
      rw [h4681] at hr_dvd
      rcases hr.dvd_mul.mp hr_dvd with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h)
    have he1 : e = 1 := by
      by_contra hne
      have he2 : 2 ≤ e := by omega
      have hsq_dvd : r ^ 2 ∣ 4681 := (Nat.pow_dvd_pow r he2).trans hrdvd
      rcases hr_or with rfl | rfl <;> norm_num at hsq_dvd
    subst he1
    rcases hr_or with rfl | rfl
    · change orderOf (4 : ZMod 31) ∣ 23 * (4681 - 1)
      apply orderOf_dvd_iff_pow_eq_one.mpr
      have h5 : (4 : ZMod 31) ^ 5 = 1 := by decide
      have hexp : 23 * (4681 - 1) = 5 * 21528 := by norm_num
      rw [hexp, pow_mul, h5, one_pow]
    · change orderOf (4 : ZMod 151) ∣ 23 * (4681 - 1)
      apply orderOf_dvd_iff_pow_eq_one.mpr
      have h15 : (4 : ZMod 151) ^ 15 = 1 := by decide
      have hexp : 23 * (4681 - 1) = 15 * 7176 := by norm_num
      rw [hexp, pow_mul, h15, one_pow]
  have hmem_form : 2 * 23 * 4681 ∈ A 2 :=
    (two_mul_prime_mul_composite_mem_A_iff (k := 2) (p := 23) (M := 4681)
      (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
      (by decide) h23dvd h4681dvd).mpr hsharp
  rwa [show 2 * 23 * 4681 = 215326 by norm_num] at hmem_form

end ProofGen.Erdos479
