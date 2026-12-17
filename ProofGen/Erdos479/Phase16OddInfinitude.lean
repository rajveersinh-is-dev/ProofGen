module

public import ProofGen.Erdos479.Phase15OddSupply
public import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Erd?s Problem 479: Phase 16 ? Base-2 Admissible Infinitude

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

This module ports the Phase 9 Dirichlet infinitude theorem from base 4 to base 2:

1. `admissibleTwoPrimes_infinite`: for `k ? {-1, 0, 1}` there are infinitely many
   odd primes `p ? k` with `orderOf (k : ZMod p) = orderOf (2 : ZMod p)`.
2. `admissibleTwoPrimes_infinite_iff`: exact characterization.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- If an odd prime `r` divides `2 ^ x - k`, then `r ∤ k`. -/
theorem not_dvd_k_of_dvd_two_pow_sub {k : ℤ} {r x : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hdvd : (r : ℤ) ∣ (2 : ℤ) ^ x - k) : ¬ (r : ℤ) ∣ k := by
  intro hrk
  have hr2pow : (r : ℤ) ∣ (2 : ℤ) ^ x := by
    simpa using dvd_add hdvd hrk
  have hr2_nat : r ∣ 2 ^ x := by exact_mod_cast hr2pow
  exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hr2_nat))

/-- Helper: for any odd prime `r ∣ 1 - 2 * k`, `v_r(2^(q+1) - 1) > v_r(1 - 2*k)` forces
`v_r(2^q - k) = v_r(1 - 2*k)`. Stated via exact prime-power divisibility without `padicVal`. -/
private lemma two_pow_sub_dvd_of_congr_neg_one {k : ℤ} {q r e : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) (hq_div : r ^ e * (r - 1) ∣ q + 1)
    (he_dvd : ((r ^ e : ℕ) : ℤ) ∣ 1 - 2 * k) :
    ((r ^ e : ℕ) : ℤ) ∣ (2 : ℤ) ^ q - k := by
  have hcop4r : Nat.Coprime 2 (r ^ (e + 1)) := by
    refine Nat.Coprime.pow_right (e + 1) ?_
    have h2r : Nat.Coprime 2 r := Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h).symm
    exact h2r
  have heul : 2 ^ (r ^ e * (r - 1)) ≡ 1 [MOD r ^ (e + 1)] := by
    have h := Nat.ModEq.pow_totient hcop4r
    rwa [Nat.totient_prime_pow hr (by omega : 1 ≤ e + 1), Nat.add_sub_cancel] at h
  have heulZ : (2 : ℤ) ^ (r ^ e * (r - 1)) ≡ 1 [ZMOD ((r ^ (e + 1) : ℕ) : ℤ)] := by
    exact_mod_cast heul
  obtain ⟨t, ht⟩ := hq_div
  have h4q1 : ((r ^ (e + 1) : ℕ) : ℤ) ∣ (2 : ℤ) ^ (q + 1) - 1 := by
    have hpow := heulZ.pow t
    rw [one_pow, ← pow_mul, ← ht] at hpow
    exact hpow.symm.dvd
  have hre_dvd : ((r ^ e : ℕ) : ℤ) ∣ (2 : ℤ) ^ (q + 1) - 1 := by
    have hpow_dvd : r ^ e ∣ r ^ (e + 1) := Nat.pow_dvd_pow r (Nat.le_succ e)
    exact (Int.natCast_dvd_natCast.mpr hpow_dvd).trans h4q1
  have h4mul : ((r ^ e : ℕ) : ℤ) ∣ 2 * ((2 : ℤ) ^ q - k) := by
    have heq : 2 * ((2 : ℤ) ^ q - k) = ((2 : ℤ) ^ (q + 1) - 1) + (1 - 2 * k) := by
      rw [pow_succ']
      ring
    rw [heq]
    exact dvd_add hre_dvd he_dvd
  have hcop_re2 : IsCoprime ((r ^ e : ℕ) : ℤ) 2 := by
    have hnat : Nat.Coprime (r ^ e) 2 := by
      refine Nat.Coprime.pow_left e ?_
      have h2r : Nat.Coprime r 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
        hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h).symm).symm
      exact h2r
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr hnat
  exact hcop_re2.dvd_of_dvd_mul_left h4mul

private lemma two_pow_sub_not_dvd_succ {k : ℤ} {q r e : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) (hq_div : r ^ e * (r - 1) ∣ q + 1)
    (he_not : ¬ ((r ^ (e + 1) : ℕ) : ℤ) ∣ 1 - 2 * k) :
    ¬ ((r ^ (e + 1) : ℕ) : ℤ) ∣ (2 : ℤ) ^ q - k := by
  intro hdvd
  have hcop4r : Nat.Coprime 2 (r ^ (e + 1)) := by
    refine Nat.Coprime.pow_right (e + 1) ?_
    have h2r : Nat.Coprime 2 r := Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h).symm
    exact h2r
  have heul : 2 ^ (r ^ e * (r - 1)) ≡ 1 [MOD r ^ (e + 1)] := by
    have h := Nat.ModEq.pow_totient hcop4r
    rwa [Nat.totient_prime_pow hr (by omega : 1 ≤ e + 1), Nat.add_sub_cancel] at h
  have heulZ : (2 : ℤ) ^ (r ^ e * (r - 1)) ≡ 1 [ZMOD ((r ^ (e + 1) : ℕ) : ℤ)] := by
    exact_mod_cast heul
  obtain ⟨t, ht⟩ := hq_div
  have h4q1 : ((r ^ (e + 1) : ℕ) : ℤ) ∣ (2 : ℤ) ^ (q + 1) - 1 := by
    have hpow := heulZ.pow t
    rw [one_pow, ← pow_mul, ← ht] at hpow
    exact hpow.symm.dvd
  have h4mul : ((r ^ (e + 1) : ℕ) : ℤ) ∣ 2 * ((2 : ℤ) ^ q - k) := dvd_mul_of_dvd_right hdvd 2
  have heq : 1 - 2 * k = 2 * ((2 : ℤ) ^ q - k) - ((2 : ℤ) ^ (q + 1) - 1) := by
    rw [pow_succ']
    ring
  exact he_not (heq ▸ dvd_sub h4mul h4q1)

/-- **Theorem B (base-`2` port):**
For every integer `k ∉ {-1, 0, 1}`, there exist infinitely many odd primes `p ∤ k`
such that `orderOf (k : ZMod p) = orderOf (2 : ZMod p)`.

Warning: the auxiliary Dirichlet prime `q` in the proof is **not** the supply
partner of `ReciprocalTwoPrimeSupply`, and admissible infinitude alone does not
yield reciprocal supply. -/
theorem admissibleTwoPrimes_infinite {k : ℤ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) :
    (admissibleTwoPrimes k).Infinite := by
  refine Set.infinite_of_forall_exists_gt fun B => ?_
  let c : ℤ := 1 - 2 * k
  have hc_ne0 : c ≠ 0 := by omega
  have hc_odd : c.natAbs % 2 = 1 := by
    dsimp [c]
    omega
  have hc_ge3 : 3 ≤ c.natAbs := by
    have hpos : 0 < c.natAbs := Int.natAbs_pos.mpr hc_ne0
    have hne1 : c.natAbs ≠ 1 := by
      intro h1
      have hcast : (c.natAbs : ℤ) = 1 := by exact_mod_cast h1
      have hcabs : (c.natAbs : ℤ) = |c| := (Int.abs_eq_natAbs c).symm
      rw [hcabs] at hcast
      dsimp [c] at hcast
      omega
    omega
  let a : ℕ := k.natAbs.factorization 2
  let B1 : ℕ := max B (max c.natAbs 2)
  have hB1_ge3 : 3 ≤ B1 := by omega
  let S : Finset ℕ := (Finset.Icc 3 B1).filter Nat.Prime
  let M : ℕ := ∏ r ∈ S, r ^ (c.natAbs.factorization r + 1) * (r - 1)
  have hM_pos : 0 < M := by
    refine Finset.prod_pos fun r hr => ?_
    have hr_ge3 : 3 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    have hsub : 0 < r - 1 := by omega
    have hr_pos : 0 < r := by omega
    positivity
  let Q0 : ℕ := max (2 ^ a * c.natAbs + k.natAbs)
    (max ((2 - k - (2 ^ a : ℤ) * (c.natAbs : ℤ)).natAbs) (max a B1))
  have hcop_neg1 : IsCoprime (-1 : ℤ) M := ⟨-1, 0, by ring⟩
  obtain ⟨q, hqQ0, hq_prime, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq Q0 hM_pos.ne' hcop_neg1
  have hq_gt_B1 : B1 < q := by dsimp [Q0] at hqQ0; omega
  have hq_gt_a : a < q := by dsimp [Q0] at hqQ0; omega
  have hq_gt_2 : 2 < q := by omega
  have hM_dvd_q1 : M ∣ q + 1 := by
    have hdvdZ : (M : ℤ) ∣ (q : ℤ) - (-1) := (Int.modEq_iff_dvd.mp hq_mod.symm)
    have heq : (q : ℤ) - (-1) = ((q + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [heq] at hdvdZ
    exact Int.natCast_dvd_natCast.mp hdvdZ
  -- Part 1: exact 2^a divisibility of 4^q - k
  have h2a_dvd_k : ((2 ^ a : ℕ) : ℤ) ∣ k := by
    have hnat : 2 ^ a ∣ k.natAbs := Nat.ordProj_dvd k.natAbs 2
    exact Int.natCast_dvd.mpr hnat
  have h2a_dvd_2q : ((2 ^ a : ℕ) : ℤ) ∣ (2 : ℤ) ^ q := by
    have ha_le_q : a ≤ q := by omega
    exact Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 ha_le_q)
  have h2a_dvd_diff : ((2 ^ a : ℕ) : ℤ) ∣ (2 : ℤ) ^ q - k := dvd_sub h2a_dvd_2q h2a_dvd_k
  -- Part 2: |c| divides 4^q - k (prime-power by prime-power)
  have hc_dvd_diff : (c.natAbs : ℤ) ∣ (2 : ℤ) ^ q - k := by
    have hc_prod : c.natAbs = ∏ r ∈ c.natAbs.primeFactors, r ^ (c.natAbs.factorization r) :=
      Nat.prod_primeFactors_pow_factorization (Int.natAbs_ne_zero.mpr hc_ne0)
    have hprod_dvd : ∀ P : Finset ℕ, (∀ r ∈ P, r ∈ c.natAbs.primeFactors) →
        ((∏ r ∈ P, r ^ (c.natAbs.factorization r) : ℕ) : ℤ) ∣ (2 : ℤ) ^ q - k := by
      intro P
      induction P using Finset.induction_on with
      | empty => intro _; simp
      | @insert r s hrs ih =>
        intro hall
        have hr_pf := hall r (Finset.mem_insert_self r s)
        have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_pf
        have hr_dvd_c : r ∣ c.natAbs := Nat.dvd_of_mem_primeFactors hr_pf
        have hr2 : r ≠ 2 := by
          intro h2
          rw [h2] at hr_dvd_c
          omega
        have hr_ge3 : 3 ≤ r := by have := hr_pr.two_le; omega
        have hr_le_B1 : r ≤ B1 := by
          have hr_le_c : r ≤ c.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hc_ne0) hr_dvd_c
          omega
        have hr_S : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr_ge3, hr_le_B1⟩, hr_pr⟩
        have hfac_dvd : r ^ (c.natAbs.factorization r + 1) * (r - 1) ∣ M :=
          Finset.dvd_prod_of_mem _ hr_S
        have hq_div : r ^ (c.natAbs.factorization r + 1) * (r - 1) ∣ q + 1 :=
          hfac_dvd.trans hM_dvd_q1
        have hre_dvd_c : ((r ^ (c.natAbs.factorization r) : ℕ) : ℤ) ∣ c := by
          have h1 : r ^ (c.natAbs.factorization r) ∣ c.natAbs := Nat.ordProj_dvd c.natAbs r
          exact Int.natCast_dvd.mpr h1
        have hre_dvd_q : ((r ^ (c.natAbs.factorization r) : ℕ) : ℤ) ∣ (2 : ℤ) ^ q - k := by
          refine two_pow_sub_dvd_of_congr_neg_one hr_pr hr2 ?_ hre_dvd_c
          exact (mul_dvd_mul_right (Nat.pow_dvd_pow r (Nat.le_succ _)) (r - 1)).trans hq_div
        have hcop_rs : Nat.Coprime (r ^ (c.natAbs.factorization r))
            (∏ x ∈ s, x ^ (c.natAbs.factorization x)) := by
          refine Nat.Coprime.prod_right fun x hx => ?_
          have hx_pr := Nat.prime_of_mem_primeFactors (hall x (Finset.mem_insert_of_mem hx))
          have hne : r ≠ x := by rintro rfl; exact hrs hx
          exact ((Nat.coprime_primes hr_pr hx_pr).mpr hne).pow _ _
        rw [Finset.prod_insert hrs, Nat.cast_mul]
        exact (Nat.isCoprime_iff_coprime.mpr hcop_rs).mul_dvd hre_dvd_q
          (ih fun x hx => hall x (Finset.mem_insert_of_mem hx))
    rw [hc_prod]
    exact hprod_dvd _ fun r hr => hr
  -- Combine 2^a and c.natAbs into D = 2^a * c.natAbs
  let D : ℕ := 2 ^ a * c.natAbs
  have hD_pos : 0 < D := by positivity
  have hcop_2ac : Nat.Coprime (2 ^ a) c.natAbs := by
    refine Nat.Coprime.pow_left a ?_
    exact Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by omega
  have hD_dvd_diff : (D : ℤ) ∣ (2 : ℤ) ^ q - k := by
    rw [Nat.cast_mul]
    exact (Nat.isCoprime_iff_coprime.mpr hcop_2ac).mul_dvd h2a_dvd_diff hc_dvd_diff
  have h2q_gt : (D : ℤ) + |k| < (2 : ℤ) ^ q := by
    have hq_gt_D : D + k.natAbs < q := by dsimp [Q0] at hqQ0; omega
    have h2q_lt : q < 2 ^ q := Nat.lt_pow_self (by decide : 1 < 2)
    have hq_le_2q : (q : ℤ) + 1 ≤ (2 : ℤ) ^ q := by
      exact_mod_cast (by omega : q + 1 ≤ 2 ^ q)
    have hk_eq : |k| = (k.natAbs : ℤ) := Int.abs_eq_natAbs k
    rw [hk_eq]
    omega
  have hdiff_gt : (D : ℤ) < (2 : ℤ) ^ q - k := by
    have hk_le : k ≤ |k| := le_abs_self k
    omega
  obtain ⟨NqZ, hNq_eq⟩ := hD_dvd_diff
  have hNq_posZ : 1 < NqZ := by nlinarith
  let Nq : ℕ := NqZ.toNat
  have hNq_gt1 : 1 < Nq := by omega
  have hNq_cast : (Nq : ℤ) = NqZ := Int.toNat_of_nonneg (by omega)
  have hNq_formula : (D : ℤ) * (Nq : ℤ) = (2 : ℤ) ^ q - k := by rw [hNq_cast, ← hNq_eq]
  -- Part 3: every prime p ∣ Nq satisfies B1 < p
  have hp_gt_B1_of_dvd : ∀ p : ℕ, p.Prime → p ∣ Nq → B1 < p := by
    intro p hp hpN
    by_contra hle
    push Not at hle
    rcases eq_or_ne p 2 with rfl | hp2
    · -- p = 2 contradicts v_2(k) = a (since 2^(a+1) ∤ k and 2a > a)
      have h2_dvd_Nq : (2 : ℤ) ∣ (Nq : ℤ) := Int.natCast_dvd_natCast.mpr hpN
      have h2a1_dvd_diff : ((2 ^ (a + 1) : ℕ) : ℤ) ∣ (2 : ℤ) ^ q - k := by
        rw [← hNq_formula, pow_succ]
        have h2a_D : ((2 ^ a : ℕ) : ℤ) ∣ (D : ℤ) := by
          dsimp [D]; push_cast; exact dvd_mul_right _ _
        push_cast
        exact mul_dvd_mul h2a_D h2_dvd_Nq
      have h2a1_dvd_2q : ((2 ^ (a + 1) : ℕ) : ℤ) ∣ (2 : ℤ) ^ q := by
        have hle2 : a + 1 ≤ q := by omega
        exact Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 hle2)
      have h2a1_dvd_k : ((2 ^ (a + 1) : ℕ) : ℤ) ∣ k := by
        have hk_eq : k = (2 : ℤ) ^ q - ((2 : ℤ) ^ q - k) := by ring
        rw [hk_eq]
        exact dvd_sub h2a1_dvd_2q h2a1_dvd_diff
      have h2a1_nat : 2 ^ (a + 1) ∣ k.natAbs := Int.natCast_dvd.mp (by simpa using h2a1_dvd_k)
      have hle_fac := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two
        (Int.natAbs_ne_zero.mpr hk0)).mp h2a1_nat
      change a + 1 ≤ a at hle_fac
      omega
    · -- p odd prime ≤ B1 contradicts exact exponent of p in c.natAbs
      have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
      have hp_S : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_ge3, hle⟩, hp⟩
      have hfac_dvd : p ^ (c.natAbs.factorization p + 1) * (p - 1) ∣ M :=
        Finset.dvd_prod_of_mem _ hp_S
      have hq_div : p ^ (c.natAbs.factorization p + 1) * (p - 1) ∣ q + 1 :=
        hfac_dvd.trans hM_dvd_q1
      have hpe_not : ¬ ((p ^ (c.natAbs.factorization p + 1) : ℕ) : ℤ) ∣ 1 - 2 * k := by
        intro hdvd
        have hnat : p ^ (c.natAbs.factorization p + 1) ∣ c.natAbs :=
          Int.natCast_dvd.mp (by simpa [c] using hdvd)
        have hle_f := (Nat.Prime.pow_dvd_iff_le_factorization hp
          (Int.natAbs_ne_zero.mpr hc_ne0)).mp hnat
        omega
      have hq_div' : p ^ (c.natAbs.factorization p) * (p - 1) ∣ q + 1 :=
        (mul_dvd_mul_right (Nat.pow_dvd_pow p (Nat.le_succ _)) (p - 1)).trans hq_div
      have hnot_diff := two_pow_sub_not_dvd_succ hp hp2 hq_div' hpe_not
      have hpe_D : ((p ^ (c.natAbs.factorization p) : ℕ) : ℤ) ∣ (D : ℤ) := by
        have h1 : p ^ (c.natAbs.factorization p) ∣ c.natAbs := Nat.ordProj_dvd c.natAbs p
        have h2 : p ^ (c.natAbs.factorization p) ∣ D := h1.trans (dvd_mul_left _ _)
        exact Int.natCast_dvd_natCast.mpr h2
      have hp_Nq : (p : ℤ) ∣ (Nq : ℤ) := Int.natCast_dvd_natCast.mpr hpN
      have hdvd_diff : ((p ^ (c.natAbs.factorization p + 1) : ℕ) : ℤ) ∣ (2 : ℤ) ^ q - k := by
        rw [← hNq_formula, pow_succ]
        push_cast
        exact mul_dvd_mul hpe_D hp_Nq
      exact hnot_diff hdvd_diff
  -- Part 4: Nq ≢ 1 (mod q) so some prime p ∣ Nq satisfies p ≢ 1 (mod q)
  have hNq_not_mod1 : ¬ (Nq ≡ 1 [MOD q]) := by
    intro hmod1
    have hNq1Z : (Nq : ℤ) ≡ 1 [ZMOD (q : ℤ)] := by exact_mod_cast hmod1
    have h4q_mod : (2 : ℤ) ^ q ≡ 2 [ZMOD (q : ℤ)] := by
      have : Fact q.Prime := ⟨hq_prime⟩
      rw [← ZMod.intCast_eq_intCast_iff]
      push_cast
      exact ZMod.pow_card (2 : ZMod q)
    have hlhs : (D : ℤ) * (Nq : ℤ) ≡ (D : ℤ) [ZMOD (q : ℤ)] := by
      simpa using hNq1Z.mul_left (D : ℤ)
    have hrhs : (2 : ℤ) ^ q - k ≡ 2 - k [ZMOD (q : ℤ)] := h4q_mod.sub_right k
    rw [hNq_formula] at hlhs
    have hcong : (2 - k : ℤ) ≡ (D : ℤ) [ZMOD (q : ℤ)] := hrhs.symm.trans hlhs
    have hqdvd : (q : ℤ) ∣ 2 - k - (D : ℤ) := Int.modEq_iff_dvd.mp hcong.symm
    have hnonzero : (2 - k - (D : ℤ)) ≠ 0 := by
      have h2a_ge1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
      have hD_ge_c : (c.natAbs : ℤ) ≤ (D : ℤ) := by
        dsimp [D]; nlinarith
      rcases le_or_gt 2 k with hk2 | hkm2
      · have hc_abs : (c.natAbs : ℤ) = 2 * k - 1 := by
          dsimp [c]; omega
        omega
      · have hkm2' : k ≤ -2 := by omega
        have hc_abs : (c.natAbs : ℤ) = 1 - 2 * k := by
          dsimp [c]; omega
        omega
    have hq_le : q ≤ (2 - k - (D : ℤ)).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hnonzero) (Int.natCast_dvd.mp (by simpa using hqdvd))
    have hq_gt_diff : (2 - k - (2 ^ a : ℤ) * (c.natAbs : ℤ)).natAbs < q := by
      dsimp [Q0] at hqQ0; omega
    dsimp [D] at hq_le
    omega
  have hex_prime_not_mod1 : ∃ p : ℕ, p.Prime ∧ p ∣ Nq ∧ ¬ (p ≡ 1 [MOD q]) := by
    by_contra hall
    push Not at hall
    have hprod_eq : Nq = ∏ p ∈ Nq.primeFactors, p ^ Nq.factorization p :=
      Nat.prod_primeFactors_pow_factorization (by omega : Nq ≠ 0)
    have hmod_prod : ∀ P : Finset ℕ, (∀ p ∈ P, p ∈ Nq.primeFactors) →
        (∏ p ∈ P, p ^ Nq.factorization p) ≡ 1 [MOD q] := by
      intro P
      induction P using Finset.induction_on with
      | empty => intro _; simp [Nat.ModEq]
      | @insert p s hrs ih =>
        intro hmem
        have hp_pf := hmem p (Finset.mem_insert_self p s)
        have hp_pr := Nat.prime_of_mem_primeFactors hp_pf
        have hp_N := Nat.dvd_of_mem_primeFactors hp_pf
        have hp1 := hall p hp_pr hp_N
        have hpow : p ^ Nq.factorization p ≡ 1 [MOD q] := by
          simpa using hp1.pow (Nq.factorization p)
        rw [Finset.prod_insert hrs]
        simpa using hpow.mul (ih fun x hx => hmem x (Finset.mem_insert_of_mem hx))
    have hNq_mod1 : Nq ≡ 1 [MOD q] := by
      conv_lhs => rw [hprod_eq]
      exact hmod_prod _ fun p hp => hp
    exact hNq_not_mod1 hNq_mod1
  obtain ⟨p, hp, hpN, hp_not_mod1⟩ := hex_prime_not_mod1
  have hp_gt_B1 : B1 < p := hp_gt_B1_of_dvd p hp hpN
  have hp_gt_B : B < p := lt_of_le_of_lt (le_max_left _ _) hp_gt_B1
  have hp_gt_2 : 2 < p := by omega
  have hp2 : p ≠ 2 := by omega
  have hp_dvd_diff : (p : ℤ) ∣ (2 : ℤ) ^ q - k := by
    have h1 : (p : ℤ) ∣ (Nq : ℤ) := Int.natCast_dvd_natCast.mpr hpN
    have h2 : (Nq : ℤ) ∣ (2 : ℤ) ^ q - k := ⟨D, by rw [mul_comm, hNq_formula]⟩
    exact h1.trans h2
  have hpk : ¬ (p : ℤ) ∣ k := not_dvd_k_of_dvd_two_pow_sub hp hp2 hp_dvd_diff
  -- Part 5: since p ≢ 1 (mod q) and q is prime, gcd(orderOf (2 : ZMod p), q) = 1
  have hnot_q_dvd_p1 : ¬ q ∣ p - 1 := by
    intro hqdvd
    apply hp_not_mod1
    have h1le : 1 ≤ p := hp.pos
    have hdvdZ : (q : ℤ) ∣ (p : ℤ) - 1 := by
      have h1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      rw [← h1]
      exact Int.natCast_dvd_natCast.mpr hqdvd
    exact Int.natCast_modEq_iff.mp (Int.ModEq.symm (Int.modEq_iff_dvd.mpr hdvdZ))
  have : Fact p.Prime := ⟨hp⟩
  have h2ne0 : (2 : ZMod p) ≠ 0 := fun hz => hp2 (by
    have hh := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using hz)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh)
  have hord_dvd_p1 : orderOf (2 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
  have hnot_q_dvd_ord : ¬ q ∣ orderOf (2 : ZMod p) := fun hd => hnot_q_dvd_p1 (hd.trans hord_dvd_p1)
  have hcop_ord_q : Nat.Coprime (orderOf (2 : ZMod p)) q :=
    (hq_prime.coprime_iff_not_dvd.mpr hnot_q_dvd_ord).symm
  have h2q_eq_k : (2 : ZMod p) ^ q = (k : ZMod p) := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hp_dvd_diff
    push_cast at hz
    exact sub_eq_zero.mp hz
  have hord_eq : orderOf (k : ZMod p) = orderOf (2 : ZMod p) := by
    rw [← h2q_eq_k, orderOf_pow' (2 : ZMod p) hq_prime.ne_zero, hcop_ord_q, Nat.div_one]
  exact ⟨p, ⟨hp, hp_gt_2, hpk, hord_eq⟩, hp_gt_B⟩

/-- Exact characterization: `admissibleTwoPrimes k` is infinite iff
`k ∉ {-1, 0, 1}`. For `k = -1` the set is `{3}`; for `k = 0, 1` it is empty. -/
theorem admissibleTwoPrimes_infinite_iff (k : ℤ) :
    (admissibleTwoPrimes k).Infinite ↔ k ≠ 0 ∧ k ≠ 1 ∧ k ≠ -1 := by
  constructor
  · intro hinf
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      have hemp : admissibleTwoPrimes 0 = ∅ := by
        ext p
        simp [admissibleTwoPrimes]
      rw [hemp] at hinf
      exact hinf (Set.finite_empty)
    · rintro rfl
      have hemp : admissibleTwoPrimes 1 = ∅ := by
        ext p
        simp only [admissibleTwoPrimes, Set.mem_setOf_eq, Set.mem_empty_iff_false,
          iff_false]
        rintro ⟨hp, hp2, _, hord⟩
        have h1 : orderOf ((1 : ℤ) : ZMod p) = 1 := by simp
        rw [h1] at hord
        have h2eq : (2 : ZMod p) = 1 := by
          have h := pow_orderOf_eq_one (2 : ZMod p)
          rw [← hord] at h
          simpa using h
        have hp_dvd_one : p ∣ 1 := by
          rw [← ZMod.natCast_eq_zero_iff]
          have hsub0 : (2 : ZMod p) - 1 = 0 := sub_eq_zero.mpr h2eq
          norm_num at hsub0
          exact_mod_cast hsub0
        exact hp.not_dvd_one hp_dvd_one
      rw [hemp] at hinf
      exact hinf (Set.finite_empty)
    · rintro rfl
      have hsub : admissibleTwoPrimes (-1) ⊆ {3} := by
        intro p ⟨hp, hp2, _, hord⟩
        have : Fact p.Prime := ⟨hp⟩
        have hneg1_ne1 : ((-1 : ℤ) : ZMod p) ≠ 1 := by
          intro h
          have h2 : p ∣ 2 := by
            rw [← ZMod.natCast_eq_zero_iff]
            have h0 : ((-1 : ℤ) : ZMod p) - 1 = 0 := sub_eq_zero.mpr h
            have h2z : (2 : ZMod p) = 0 := by
              calc (2 : ZMod p) = -(((-1 : ℤ) : ZMod p) - 1) := by ring
                _ = 0 := by rw [h0, neg_zero]
            exact h2z
          have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
          omega
        have hneg1_sq : ((-1 : ℤ) : ZMod p) ^ 2 = 1 := by norm_num
        have hord_neg1 : orderOf ((-1 : ℤ) : ZMod p) = 2 := by
          have hpos : 0 < orderOf ((-1 : ℤ) : ZMod p) := by
            have hne0 : ((-1 : ℤ) : ZMod p) ≠ 0 := by norm_num
            obtain ⟨u, hu⟩ := Ne.isUnit hne0
            simpa [← hu, orderOf_units] using orderOf_pos u
          have hdvd2 := orderOf_dvd_iff_pow_eq_one.mpr hneg1_sq
          have hle2 := Nat.le_of_dvd (by decide) hdvd2
          have hne1 : orderOf ((-1 : ℤ) : ZMod p) ≠ 1 := by
            intro h1
            have h := pow_orderOf_eq_one ((-1 : ℤ) : ZMod p)
            rw [h1, pow_one] at h
            exact hneg1_ne1 h
          omega
        rw [hord_neg1] at hord
        have h2sq : (2 : ZMod p) ^ 2 = 1 := by
          have h := pow_orderOf_eq_one (2 : ZMod p)
          rwa [← hord] at h
        have hp_dvd3 : p ∣ 3 := by
          rw [← ZMod.natCast_eq_zero_iff]
          have hsub0 : (2 : ZMod p) ^ 2 - 1 = 0 := sub_eq_zero.mpr h2sq
          norm_num at hsub0
          exact_mod_cast hsub0
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp_dvd3
      exact hinf ((Set.finite_singleton 3).subset hsub)
  · rintro ⟨hk0, hk1, hkm1⟩
    exact admissibleTwoPrimes_infinite hk0 hk1 hkm1

end ProofGen.Erdos479
