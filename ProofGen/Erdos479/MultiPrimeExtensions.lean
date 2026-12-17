module

public import ProofGen.Erdos479.MultiPrime
public import ProofGen.Erdos479.BoundedSupport
public import ProofGen.Erdos479.LocalObstructions
public import ProofGen.Erdos479.StructuralTheorems
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Dvd

/-!
# Erdős Problem 479: Phase 3 Track B — Composite Adjoining, `k^Q ≡ k (mod n)`, and `H_adjoin`

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

This module formalizes our Phase 3 Track B theorems:

1. `odd_prime_pow_dvd_two_pow_mul_sub_iff`: Exact prime-power lifting equivalence
   for odd prime `p`, `1 ≤ e`:
   `(p^e : ℤ) ∣ 2^(M * p^e) - k ↔ (p : ℤ) ∣ 2^M - k ∧ (p^e : ℤ) ∣ k^(p-1) - 1`.
2. `adjoin_composite_odd_iff`: Exact iff characterization for adjoining an arbitrary
   odd composite `Q = ∏ p ∈ P, p ^ e p` (`gcd(n, Q) = 1`) from `n ∈ A k`.
3. `pow_modEq_self_mem_A_iff_orderOf`: Exact reduction of `k^Q ≡ k [ZMOD n]` for
   `n ∈ A k` to `orderOf (k : ZMod (oddPart n)) ∣ Q - 1` (since `2^(v_2(n)) ∣ k` and
   `Nat.Coprime k.natAbs (oddPart n)` hold automatically).
4. `unbounded_orderOf_k_mod_oddPart_of_infinite`: For `k ∉ {-1, 0, 1}`, along every
   infinite subset `T ⊆ A k`, `orderOf (k : ZMod (oddPart n))` is unbounded.
5. `H_adjoin_implies_infinite`: Gap-free conditional reduction from the multi-prime
   adjoining existence hypothesis to `(solutionSet k).Infinite`.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- Lifting congruence by prime powers: if `p` is prime and `a ≡ b [ZMOD p]`, then
`a ^ (p ^ t) ≡ b ^ (p ^ t) [ZMOD p ^ (t + 1)]`. -/
lemma modEq_pow_prime_pow {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (h : a ≡ b [ZMOD (p : ℤ)]) (t : ℕ) :
    a ^ (p ^ t) ≡ b ^ (p ^ t) [ZMOD ((p ^ (t + 1) : ℕ) : ℤ)] := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    have hdvd : ((p ^ (t + 1) : ℕ) : ℤ) ∣ a ^ (p ^ t) - b ^ (p ^ t) := ih.symm.dvd
    obtain ⟨c, hc⟩ := hdvd
    have ha_eq : a ^ (p ^ t) = b ^ (p ^ t) + c * ((p ^ (t + 1) : ℕ) : ℤ) := by linarith
    have hexp : p ^ (t + 1) = p ^ t * p := pow_succ p t
    rw [hexp, pow_mul, pow_mul, ha_eq]
    refine Int.ModEq.symm (Int.modEq_iff_dvd.mpr ?_)
    have hsplit : ∑ i ∈ Finset.range (p + 1),
        (b ^ (p ^ t)) ^ i * (c * ((p ^ (t + 1) : ℕ) : ℤ)) ^ (p - i) * (p.choose i : ℤ) =
        (∑ i ∈ Finset.range p,
          (b ^ (p ^ t)) ^ i * (c * ((p ^ (t + 1) : ℕ) : ℤ)) ^ (p - i) * (p.choose i : ℤ)) +
        (b ^ (p ^ t)) ^ p := by
      rw [Finset.sum_range_succ]
      simp
    have hdiff : (b ^ (p ^ t) + c * ((p ^ (t + 1) : ℕ) : ℤ)) ^ p - (b ^ (p ^ t)) ^ p =
        ∑ i ∈ Finset.range p,
          (b ^ (p ^ t)) ^ i * (c * ((p ^ (t + 1) : ℕ) : ℤ)) ^ (p - i) * (p.choose i : ℤ) := by
      rw [add_pow, hsplit]
      ring
    rw [hdiff]
    refine Finset.dvd_sum fun i hi => ?_
    have hi_lt : i < p := Finset.mem_range.mp hi
    by_cases hi0 : i = 0
    · subst hi0
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      have hpow_dvd : ((p ^ (t + 2) : ℕ) : ℤ) ∣ ((p ^ (t + 1) : ℕ) : ℤ) ^ p := by
        have hnat : p ^ (t + 2) ∣ (p ^ (t + 1)) ^ p := by
          rw [← pow_mul]
          refine pow_dvd_pow p ?_
          have hp2 : 2 ≤ p := hp.two_le
          nlinarith
        exact_mod_cast hnat
      exact hpow_dvd.trans (by rw [mul_pow]; exact dvd_mul_left _ _)
    · have hp_choose : (p : ℤ) ∣ (p.choose i : ℤ) := by
        exact_mod_cast Nat.Prime.dvd_choose_self hp hi0 hi_lt
      have hm_dvd : ((p ^ (t + 1) : ℕ) : ℤ) ∣ (c * ((p ^ (t + 1) : ℕ) : ℤ)) ^ (p - i) := by
        have hpos : p - i ≠ 0 := by omega
        exact (dvd_mul_left _ c).trans (dvd_pow_self _ hpos)
      have hmul : ((p ^ (t + 2) : ℕ) : ℤ) ∣
          (c * ((p ^ (t + 1) : ℕ) : ℤ)) ^ (p - i) * (p.choose i : ℤ) := by
        have hcast : ((p ^ (t + 2) : ℕ) : ℤ) = ((p ^ (t + 1) : ℕ) : ℤ) * (p : ℤ) := by
          push_cast; rw [pow_succ]
        rw [hcast]
        exact mul_dvd_mul hm_dvd hp_choose
      have hassoc :
          (b ^ (p ^ t)) ^ i * (c * ((p ^ (t + 1) : ℕ) : ℤ)) ^ (p - i) * (p.choose i : ℤ) =
          (b ^ (p ^ t)) ^ i * ((c * ((p ^ (t + 1) : ℕ) : ℤ)) ^ (p - i) * (p.choose i : ℤ)) := by
        ring
      rw [hassoc]
      exact dvd_mul_of_dvd_right hmul _

/-- Exact prime-power lifting equivalence for odd primes `p` and `1 ≤ e`:
`((p ^ e : ℕ) : ℤ) ∣ 2 ^ (M * p ^ e) - k ↔`
`(p : ℤ) ∣ 2 ^ M - k ∧ ((p ^ e : ℕ) : ℤ) ∣ k ^ (p - 1) - 1`. -/
theorem odd_prime_pow_dvd_two_pow_mul_sub_iff {k : ℤ} {p e M : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    ((p ^ e : ℕ) : ℤ) ∣ (2 : ℤ) ^ (M * p ^ e) - k ↔
      (p : ℤ) ∣ (2 : ℤ) ^ M - k ∧ ((p ^ e : ℕ) : ℤ) ∣ k ^ (p - 1) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hdvd
    refine ⟨?_, ?_⟩
    · have hp_dvd : (p : ℤ) ∣ (2 : ℤ) ^ (M * p ^ e) - k :=
        (Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by omega))).trans hdvd
      have hz : ((2 : ZMod p) ^ (M * p ^ e) - k : ZMod p) = 0 := by
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hp_dvd
        simpa [Int.cast_sub, Int.cast_pow] using h0
      have hpow : (2 : ZMod p) ^ (M * p ^ e) = (2 : ZMod p) ^ M := by
        rw [mul_comm, pow_mul, pow_prime_pow_two_zmod]
      rw [hpow] at hz
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
        (by simpa [Int.cast_sub, Int.cast_pow] using hz)
    · have h2n_mod : (2 : ℤ) ^ (M * p ^ e) ≡ k [ZMOD ((p ^ e : ℕ) : ℤ)] :=
        Int.ModEq.symm (Int.modEq_iff_dvd.mpr hdvd)
      have hpow_k : (2 : ℤ) ^ (M * p ^ e * (p - 1)) ≡ k ^ (p - 1) [ZMOD ((p ^ e : ℕ) : ℤ)] := by
        simpa [pow_mul] using h2n_mod.pow (p - 1)
      have hcop : Nat.Coprime 2 (p ^ e) :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 =>
          hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2).symm).pow_right e
      have heul : (2 : ℕ) ^ (p ^ e).totient ≡ 1 [MOD p ^ e] := Nat.ModEq.pow_totient hcop
      have htot : (p ^ e).totient = p ^ (e - 1) * (p - 1) := Nat.totient_prime_pow hp he
      have hexp : M * p ^ e * (p - 1) = (p ^ e).totient * (M * p) := by
        rw [htot]
        have hpe : p ^ e = p ^ (e - 1) * p := by
          conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
        rw [hpe]
        ring
      have h2_nat : (2 : ℕ) ^ (M * p ^ e * (p - 1)) ≡ 1 [MOD p ^ e] := by
        rw [hexp, pow_mul]
        simpa [one_pow] using heul.pow (M * p)
      have h2_int : (2 : ℤ) ^ (M * p ^ e * (p - 1)) ≡ 1 [ZMOD ((p ^ e : ℕ) : ℤ)] := by
        exact_mod_cast h2_nat
      exact (h2_int.symm.trans hpow_k).dvd
  · rintro ⟨hp_dvd, hk_dvd⟩
    have h2M_mod : (2 : ℤ) ^ M ≡ k [ZMOD (p : ℤ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr hp_dvd)
    have hpow_pe1 : ((2 : ℤ) ^ M) ^ (p ^ e) ≡ k ^ (p ^ e) [ZMOD ((p ^ (e + 1) : ℕ) : ℤ)] :=
      modEq_pow_prime_pow hp h2M_mod e
    have hpow_pe : (2 : ℤ) ^ (M * p ^ e) ≡ k ^ (p ^ e) [ZMOD ((p ^ e : ℕ) : ℤ)] := by
      rw [pow_mul]
      have hdvd_pe : ((p ^ e : ℕ) : ℤ) ∣ ((p ^ (e + 1) : ℕ) : ℤ) := by
        exact_mod_cast pow_dvd_pow p (Nat.le_succ e)
      exact hpow_pe1.of_dvd hdvd_pe
    have hk_mod : k ^ (p - 1) ≡ 1 [ZMOD ((p ^ e : ℕ) : ℤ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr hk_dvd)
    have hp_sub1_dvd : p - 1 ∣ p ^ e - 1 := by
      have hp1 : 1 ≤ p := hp.one_lt.le
      have hmod1 : p ≡ 1 [MOD p - 1] := ((Nat.modEq_iff_dvd' hp1).mpr dvd_rfl).symm
      have hpow1 : p ^ e ≡ 1 [MOD p - 1] := by simpa [one_pow] using hmod1.pow e
      exact (Nat.modEq_iff_dvd' (pow_pos hp.pos e)).mp hpow1.symm
    obtain ⟨t, ht⟩ := hp_sub1_dvd
    have hpe_pos : 1 ≤ p ^ e := pow_pos hp.pos e
    have hk_pe : k ^ (p ^ e) ≡ k [ZMOD ((p ^ e : ℕ) : ℤ)] := by
      have hexp : p ^ e = (p - 1) * t + 1 := by omega
      conv_lhs => rw [hexp, pow_add, pow_mul, pow_one]
      have h1 : (k ^ (p - 1)) ^ t ≡ 1 [ZMOD ((p ^ e : ℕ) : ℤ)] := by
        simpa [one_pow] using hk_mod.pow t
      simpa [one_mul] using h1.mul_right k
    exact (hpow_pe.trans hk_pe).symm.dvd

private lemma prod_prime_pow_finset_dvd_int_iff (P : Finset ℕ) (e : ℕ → ℕ)
    (hP : ∀ p ∈ P, p.Prime) (z : ℤ) :
    ((∏ p ∈ P, p ^ e p : ℕ) : ℤ) ∣ z ↔ ∀ p ∈ P, ((p ^ e p : ℕ) : ℤ) ∣ z := by
  rw [Int.natCast_dvd]
  have hiff : (∏ p ∈ P, p ^ e p) ∣ z.natAbs ↔ ∀ p ∈ P, p ^ e p ∣ z.natAbs := by
    constructor
    · intro hprod p hp
      exact (Finset.dvd_prod_of_mem _ hp).trans hprod
    · intro hall
      induction P using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        have ha : a.Prime := hP a (Finset.mem_insert_self a s)
        have hs : ∀ p ∈ s, p.Prime := fun p hp => hP p (Finset.mem_insert_of_mem hp)
        have hcop : Nat.Coprime (a ^ e a) (∏ p ∈ s, p ^ e p) := by
          refine Nat.Coprime.prod_right fun p hp => ?_
          have hp_prime := hs p hp
          have hne : a ≠ p := by
            rintro rfl
            exact has hp
          exact ((Nat.coprime_primes ha hp_prime).mpr hne).pow (e a) (e p)
        rw [Finset.prod_insert has]
        exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop (hall a (Finset.mem_insert_self a s))
          (ih hs fun p hp => hall p (Finset.mem_insert_of_mem hp))
  simpa only [Int.natCast_dvd] using hiff

/-- Exact iff characterization for adjoining a composite odd multiplier `Q = ∏ p ∈ P, p ^ e p`
from `n ∈ A k` (with `P` disjoint from `n`'s prime factors). -/
theorem adjoin_composite_odd_iff {k : ℤ} {n : ℕ} {P : Finset ℕ} {e : ℕ → ℕ}
    (hn : n ∈ A k) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ n) (he : ∀ p ∈ P, 1 ≤ e p) :
    n * (∏ p ∈ P, p ^ e p) ∈ A k ↔
      k ^ (∏ p ∈ P, p ^ e p) ≡ k [ZMOD (n : ℤ)] ∧
        ∀ p ∈ P, (p : ℤ) ∣ (2 : ℤ) ^ (n * ((∏ q ∈ P, q ^ e q) / p ^ e p)) - k ∧
          ((p ^ e p : ℕ) : ℤ) ∣ k ^ (p - 1) - 1 := by
  set Q := ∏ p ∈ P, p ^ e p
  have hQ_pos : 0 < Q := Finset.prod_pos fun p hp => pow_pos (hP p hp).1.pos _
  have hcop : Nat.Coprime n Q := by
    refine Nat.Coprime.prod_right fun p hp => ?_
    exact (((hP p hp).1.coprime_iff_not_dvd.mpr (hP p hp).2.2).symm).pow_right (e p)
  rw [adjoin_coprime_iff hn hQ_pos hcop,
    prod_prime_pow_finset_dvd_int_iff P e (fun p hp => (hP p hp).1)]
  refine and_congr_right fun _ => ?_
  refine forall₂_congr fun p hp => ?_
  have hpQ : p ^ e p ∣ Q := Finset.dvd_prod_of_mem _ hp
  have hQ_eq : Q / p ^ e p * p ^ e p = Q := Nat.div_mul_cancel hpQ
  have hexp : n * Q = (n * (Q / p ^ e p)) * p ^ e p := by
    calc n * Q = n * (Q / p ^ e p * p ^ e p) := by rw [hQ_eq]
      _ = (n * (Q / p ^ e p)) * p ^ e p := by ring
  rw [hexp]
  exact odd_prime_pow_dvd_two_pow_mul_sub_iff (hP p hp).1 (hP p hp).2.1 (he p hp)

/-- The odd part of `n`: `oddPart n = n / 2 ^ (n.factorization 2)`. -/
def oddPart (n : ℕ) : ℕ :=
  n / 2 ^ (n.factorization 2)

lemma two_pow_mul_oddPart {n : ℕ} :
    2 ^ (n.factorization 2) * oddPart n = n :=
  Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)

lemma not_two_dvd_oddPart {n : ℕ} (hn : n ≠ 0) : ¬ 2 ∣ oddPart n := by
  intro h2
  have hmul : 2 ^ (n.factorization 2 + 1) ∣ n := by
    rw [pow_succ]
    nth_rw 2 [← two_pow_mul_oddPart (n := n)]
    exact mul_dvd_mul_left _ h2
  have hle : n.factorization 2 + 1 ≤ n.factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn).mp hmul
  omega

lemma coprime_two_pow_oddPart {n : ℕ} (hn : n ≠ 0) :
    Nat.Coprime (2 ^ (n.factorization 2)) (oddPart n) :=
  (Nat.prime_two.coprime_iff_not_dvd.mpr (not_two_dvd_oddPart hn)).pow_left _

lemma oddPart_pos {n : ℕ} (hn : 0 < n) : 0 < oddPart n := by
  have h := two_pow_mul_oddPart (n := n)
  by_contra h0
  have : oddPart n = 0 := by omega
  rw [this, mul_zero] at h
  omega

lemma coprime_k_oddPart_of_mem_A {k : ℤ} {n : ℕ} (hn : n ∈ A k) :
    Nat.Coprime k.natAbs (oddPart n) := by
  refine Nat.coprime_of_dvd fun p hp hpk hpo => ?_
  have hpn : p ∣ n := hpo.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2))
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact not_two_dvd_oddPart hn.1.ne' hpo
  have hpkZ : (p : ℤ) ∣ k := Int.natCast_dvd.mpr hpk
  exact not_dvd_of_mem_A_of_odd_prime_dvd_k hp hp2 hpkZ hn hpn

private lemma zmod_isUnit_of_coprime_int {k : ℤ} {m : ℕ} (hcop : Nat.Coprime k.natAbs m) :
    IsUnit (k : ZMod m) := by
  have his : IsCoprime k (m : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hcop
  obtain ⟨a, b, hab⟩ := his
  have hcast : (a : ZMod m) * (k : ZMod m) = 1 := by
    have hz := congrArg (Int.cast : ℤ → ZMod m) hab
    push_cast at hz
    simpa [ZMod.natCast_self, mul_zero, add_zero] using hz
  exact ⟨⟨(k : ZMod m), (a : ZMod m), by rw [mul_comm, hcast], hcast⟩, rfl⟩

/-- Exact characterization of `k ^ Q ≡ k [ZMOD n]` for `n ∈ A k` and `1 ≤ Q`:
the `2`-adic part holds unconditionally for all `Q ≥ 1`, leaving the unit-group
order condition `orderOf (k : ZMod (oddPart n)) ∣ Q - 1`. -/
theorem pow_modEq_self_mem_A_iff_orderOf {k : ℤ} {n Q : ℕ}
    (hn : n ∈ A k) (hQ : 1 ≤ Q) :
    k ^ Q ≡ k [ZMOD (n : ℤ)] ↔ orderOf (k : ZMod (oddPart n)) ∣ Q - 1 := by
  have ho_pos : 0 < oddPart n := oddPart_pos hn.1
  have : NeZero (oddPart n) := ⟨ho_pos.ne'⟩
  have hcop2o : Nat.Coprime (2 ^ (n.factorization 2)) (oddPart n) :=
    coprime_two_pow_oddPart hn.1.ne'
  have hcop2oZ : IsCoprime ((2 ^ (n.factorization 2) : ℕ) : ℤ) ((oddPart n : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr hcop2o
  have h2_auto : k ^ Q ≡ k [ZMOD ((2 ^ (n.factorization 2) : ℕ) : ℤ)] := by
    have h2_dvd_k : ((2 ^ (n.factorization 2) : ℕ) : ℤ) ∣ k :=
      two_pow_dvd_k_of_mem_A hn (Nat.ordProj_dvd n 2)
    have hsub : k ^ Q - k = k * (k ^ (Q - 1) - 1) := by
      have hQ1 : Q = 1 + (Q - 1) := (Nat.add_sub_cancel' hQ).symm
      conv_lhs => rw [hQ1, pow_add, pow_one]
      ring
    exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr
      (by rw [hsub]; exact dvd_mul_of_dvd_left h2_dvd_k _))
  have hsplit : k ^ Q ≡ k [ZMOD (n : ℤ)] ↔ k ^ Q ≡ k [ZMOD ((oddPart n : ℕ) : ℤ)] := by
    constructor
    · intro h
      have hdvd : ((oddPart n : ℕ) : ℤ) ∣ (n : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2))
      exact h.of_dvd hdvd
    · intro ho
      have hdvd_n : (n : ℤ) ∣ k ^ Q - k := by
        have hn_eq : (n : ℤ) = ((2 ^ (n.factorization 2) : ℕ) : ℤ) * ((oddPart n : ℕ) : ℤ) := by
          exact_mod_cast two_pow_mul_oddPart.symm
        rw [hn_eq]
        exact hcop2oZ.mul_dvd h2_auto.symm.dvd ho.symm.dvd
      exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr hdvd_n)
  rw [hsplit]
  have hunit : IsUnit (k : ZMod (oddPart n)) :=
    zmod_isUnit_of_coprime_int (coprime_k_oddPart_of_mem_A hn)
  constructor
  · intro ho
    rw [← ZMod.intCast_eq_intCast_iff] at ho
    have hQ1 : Q = (Q - 1) + 1 := (Nat.sub_add_cancel hQ).symm
    conv_lhs at ho => rw [hQ1]
    push_cast at ho
    rw [pow_add, pow_one] at ho
    have h1 : (k : ZMod (oddPart n)) ^ (Q - 1) = 1 := by
      have hmul : (k : ZMod (oddPart n)) ^ (Q - 1) * (k : ZMod (oddPart n)) =
          1 * (k : ZMod (oddPart n)) := by simpa using ho
      exact hunit.mul_right_cancel hmul
    exact orderOf_dvd_iff_pow_eq_one.mpr h1
  · intro hord
    exact pow_modEq_self_of_orderOf_dvd hQ hord

/-- For `k ∉ {-1, 0, 1}`, along every infinite subset `T ⊆ A k`,
the congruence modulus `orderOf (k : ZMod (oddPart n))` is unbounded. -/
theorem unbounded_orderOf_k_mod_oddPart_of_infinite {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    {T : Set ℕ} (hTA : T ⊆ A k) (hTinf : T.Infinite) (L : ℕ) :
    ∃ n ∈ T, L < orderOf (k : ZMod (oddPart n)) := by
  by_contra hle
  push Not at hle
  let M : ℕ := ∏ d ∈ Finset.Icc 1 L, (k ^ d - 1).natAbs
  have hk_pow_ne0 : ∀ d : ℕ, 1 ≤ d → k ^ d - 1 ≠ 0 := by
    intro d hd h0
    have h1 : k ^ d = 1 := sub_eq_zero.mp h0
    have habs : k.natAbs ^ d = 1 := by rw [← Int.natAbs_pow, h1]; rfl
    have habs1 : k.natAbs = 1 := (Nat.pow_eq_one.mp habs).resolve_right (by omega)
    rcases Int.natAbs_eq k with hpos | hneg
    · exact hk1 (by omega)
    · exact hkm1 (by omega)
  have hM_pos : 0 < M := Finset.prod_pos fun d hd =>
    Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (hk_pow_ne0 d (Finset.mem_Icc.mp hd).1))
  let S : Finset ℕ := insert 2 M.primeFactors
  have hfin := finite_mem_A_of_primeFactors_subset hk0 hk1 hkm1 S
  refine hTinf (hfin.subset fun n hnT => ⟨hTA hnT, fun p hp_pf => ?_⟩)
  by_cases hp2 : p = 2
  · subst hp2; simp [S]
  · have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp_pf
    have hpo : p ∣ oddPart n := by
      have hcop2p : Nat.Coprime (2 ^ (n.factorization 2)) p :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
          hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm).pow_left _
      have hmul : p ∣ 2 ^ (n.factorization 2) * oddPart n := by
        rw [two_pow_mul_oddPart]; exact hpn
      exact hcop2p.symm.dvd_of_dvd_mul_left hmul
    have ho_pos : 0 < oddPart n := oddPart_pos (hTA hnT).1
    have : NeZero (oddPart n) := ⟨ho_pos.ne'⟩
    have hunit : IsUnit (k : ZMod (oddPart n)) :=
      zmod_isUnit_of_coprime_int (coprime_k_oddPart_of_mem_A (hTA hnT))
    obtain ⟨u, hu⟩ := hunit
    let d := orderOf (k : ZMod (oddPart n))
    have hd_pos : 0 < d := by
      have hu_pos : 0 < orderOf u := orderOf_pos u
      have hord_eq : orderOf (k : ZMod (oddPart n)) = orderOf u := by
        rw [← hu]
        exact orderOf_units
      simpa [d, hord_eq] using hu_pos
    have hd_le : d ≤ L := hle n hnT
    have hkd : (k : ZMod (oddPart n)) ^ d = 1 := pow_orderOf_eq_one _
    have hkd_dvd : ((oddPart n : ℕ) : ℤ) ∣ k ^ d - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hkd, sub_self]
    have hp_dvd_kd : p ∣ (k ^ d - 1).natAbs :=
      Int.natCast_dvd.mp (by simpa using (Int.natCast_dvd_natCast.mpr hpo).trans hkd_dvd)
    have hp_dvd_M : p ∣ M :=
      hp_dvd_kd.trans (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩))
    simp only [S, Finset.mem_insert, Nat.mem_primeFactors]
    exact Or.inr ⟨hp, hp_dvd_M, hM_pos.ne'⟩

/-- Clean conditional reduction (`H_adjoin(k) ⟹ (solutionSet k).Infinite`):
if from every `n ∈ A k` there exists a nontrivial coprime multiplier `Q > 1`
satisfying `k ^ Q ≡ k [ZMOD n]` and `(Q : ℤ) ∣ 2 ^ (n * Q) - k`, then `A k`
(and hence `solutionSet k`) is infinite. -/
theorem H_adjoin_implies_infinite {k : ℤ} (hk : k ≠ 1)
    (hstep : ∀ n ∈ A k, ∃ Q : ℕ, 1 < Q ∧ Nat.Coprime n Q ∧
      k ^ Q ≡ k [ZMOD (n : ℤ)] ∧ (Q : ℤ) ∣ (2 : ℤ) ^ (n * Q) - k) :
    (solutionSet k).Infinite := by
  rw [solutionSet_eq_A hk]
  refine Set.infinite_of_forall_exists_gt fun M => ?_
  have hex : ∀ m : ℕ, ∃ n ∈ A k, m < n := by
    intro m
    induction m with
    | zero =>
      obtain ⟨n, hn1, hnA⟩ := exists_gt_one_mem_A hk
      exact ⟨n, hnA, by omega⟩
    | succ m ih =>
      obtain ⟨n, hnA, hmn⟩ := ih
      obtain ⟨Q, hQ1, hcop, hkQ, hQdvd⟩ := hstep n hnA
      have hnQ : n * Q ∈ A k := adjoin_coprime_of_dvd hnA (by omega) hcop hQdvd hkQ
      have hlt : n < n * Q := lt_mul_of_one_lt_right hnA.1 hQ1
      exact ⟨n * Q, hnQ, by omega⟩
  exact hex M

end ProofGen.Erdos479
