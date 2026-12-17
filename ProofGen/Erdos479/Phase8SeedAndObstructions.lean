module

public import ProofGen.Erdos479.Phase7UnboundedLiftAndTrackE
public import ProofGen.Erdos479.Phase7MonomialAndAlignment
public import ProofGen.Erdos479.TrackFAnalyticDynamics
public import Mathlib.Tactic.NormNum.Prime

/-!
# Erdős Problem 479: Phase 8 — Seed Obstructions, Reciprocal Orders & Local-to-Global Bounds

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

This module formalizes Phase 8 Tracks A, C, D, E, and F theorems:

1. **Tracks A & E (Pre-Seed Cofactor Unboundedness & Prime-Adjoining):**
   - `preseed_cofactor_orderOf_k_dvd_outsideOrderIndex`: even for a non-solution cofactor
     `M ≥ 1`, `M * p^e ∈ A k` (`p ∤ 2M`, `e ≥ 1`) forces `orderOf (k : ZMod q) ∣ outsideOrderIndex M`
     for every odd prime `q ∣ M`, hence `oddPart M ∣ k ^ outsideOrderIndex M - 1`,
     `(2 ^ M.factorization 2 : ℤ) ∣ k`, and `(p : ℤ) ∣ 2 ^ M - k`.
   - `finite_mem_A_mul_prime_pow_of_outsideOrderIndex_le`: finiteness of all `M * p^e ∈ A k`
     with `outsideOrderIndex M ≤ B` when `k ∉ {-1, 0, 1}` and `∀ i, k ≠ 2^i`.
   - `outsideOrderIndex_mul_prime_eq_lcm`: `outsideOrderIndex (n * p) = Nat.lcm
     (outsideOrderIndex n) (orderOf (k : ZMod p))` when `n, n * p ∈ A k` (`p ∤ 2n`).
   - `even_mem_A_two` & `anchored_reciprocal_two_implies_infinite`: collapses anchored
     reciprocal pairs on even `k ≠ 0` to `(p : ℤ) ∣ 2^(2q) - k ∧ (q : ℤ) ∣ 2^(2p) - k`.
   - `dead_end_prime_adjoin_examples`: explicit prime-adjoining dead-end counterexamples
     at `(12, 2), (12, 4), (12, 5), (-26, 7), (18, 14), (53, 15)`.
2. **Track C (Order-Equality Legendre & Odd-Exponent Criteria):**
   - `reciprocal_smaller_prime_orderOf_eq`: for odd primes `p < q`, `(p : ℤ) ∣ 2^q - k`
     forces `orderOf (k : ZMod p) = orderOf (2 : ZMod p)`.
   - `legendre_two_mul_k_eq_one_of_orderOf_eq`: `orderOf (k : ZMod p) = orderOf (2 : ZMod p)`
     implies `((2 * k : ℤ) : ZMod p) ^ ((p - 1) / 2) = 1`.
   - `odd_exp_dvd_prime_iff_orderOf_quot_odd`: `(∃ q, Odd q ∧ (p : ℤ) ∣ 2^q - k) ↔
     orderOf (k : ZMod p) ∣ orderOf (2 : ZMod p) ∧ Odd (orderOf (2 : ZMod p) / orderOf (k : ZMod p))`.
   - `even_mem_A_legendre_k_eq_one`: when `2 ∣ n ∈ A k`, odd prime `p ∣ n` gives
     `((k : ℤ) : ZMod p) ^ ((p - 1) / 2) = 1`.
3. **Track D (Carmichael Generalization & Anti-Circularity Equivalence):**
   - `finite_carmichael_alignment_fixed_s`: finiteness for every fixed `s` with `k ≠ 2^s`.
   - `exists_aligned_s_iff_mem_A`: existential Carmichael alignment over `s` is equivalent
     to `n ∈ A k` for odd `n > 1`.
4. **Track F (Independent `p`-adic Teichmüller Cap & Gap Witness `k = 21`):**
   - `padic_teichmuller_prime_pow_cap`: elementary `p`-adic bound without `outsideOrderIndex`.
   - `gap_twenty_one_second_witness`: `3175999 = 1069 * 2971 ∈ A 21` (second witness `> 1`).
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. Tracks A & E: Pre-Seed Cofactor Unboundedness & Prime-Adjoining -/

private lemma orderOf_two_mod_prime_pos_p8 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    0 < orderOf (2 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne0 : (2 : ZMod p) ≠ 0 := fun hz => hp2 (by
    have hh := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using hz)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh)
  obtain ⟨u, hu⟩ := Ne.isUnit h2ne0
  simpa [← hu, orderOf_units] using orderOf_pos u

private lemma prime_dvd_two_pow_sub_of_mul_pow_mem_A {k : ℤ} {M p e : ℕ}
    (hp : p.Prime) (_hpM : ¬ p ∣ M) (he : 1 ≤ e) (hmem : M * p ^ e ∈ A k) :
    (p : ℤ) ∣ (2 : ℤ) ^ M - k := by
  have : Fact p.Prime := ⟨hp⟩
  have he_ne0 : e ≠ 0 := by omega
  have hpe_dvd_mem : (p : ℤ) ∣ (2 : ℤ) ^ (M * p ^ e) - k :=
    (Int.natCast_dvd_natCast.mpr ((dvd_pow_self p he_ne0).trans (dvd_mul_left _ M))).trans hmem.2
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hpe_dvd_mem
  push_cast at hz
  have h2Mp : (2 : ZMod p) ^ (M * p ^ e) = (2 : ZMod p) ^ M := by
    clear hz hpe_dvd_mem hmem he he_ne0
    induction e with
    | zero => simp
    | succ d ih =>
      rw [pow_succ, ← mul_assoc, pow_mul, ZMod.pow_card]
      exact ih
  rw [h2Mp] at hz
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact hz

/-- **Pre-Seed Cofactor Structural Theorem (Tracks A & E):**
Even when `M` is NOT assumed to lie in `A k`, if `1 ≤ M`, `p` is prime with `¬ p ∣ 2 * M`,
`1 ≤ e`, and `M * p ^ e ∈ A k`, then:
1. For every odd prime `q ∣ M`, `orderOf (k : ZMod q) ∣ outsideOrderIndex M`;
2. `((oddPart M : ℕ) : ℤ) ∣ k ^ outsideOrderIndex M - 1`;
3. `((2 ^ M.factorization 2 : ℕ) : ℤ) ∣ k`;
4. `(p : ℤ) ∣ (2 : ℤ) ^ M - k`. -/
theorem preseed_cofactor_orderOf_k_dvd_outsideOrderIndex {k : ℤ} {M p e : ℕ}
    (hM : 1 ≤ M) (hp : p.Prime) (hpM : ¬ p ∣ 2 * M) (he : 1 ≤ e) (hmem : M * p ^ e ∈ A k) :
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ M → orderOf (k : ZMod q) ∣ outsideOrderIndex M) ∧
      ((oddPart M : ℕ) : ℤ) ∣ k ^ outsideOrderIndex M - 1 ∧
      ((2 ^ M.factorization 2 : ℕ) : ℤ) ∣ k ∧
      (p : ℤ) ∣ (2 : ℤ) ^ M - k := by
  have hM_ne0 : M ≠ 0 := by omega
  have hpnM : ¬ p ∣ M := fun h => hpM (h.trans (dvd_mul_left M 2))
  have hq_ord : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ M →
      orderOf (k : ZMod q) ∣ outsideOrderIndex M := by
    intro q hq hq2 hqM
    have : Fact q.Prime := ⟨hq⟩
    have hq_mem_pe : q ∣ M * p ^ e := hqM.trans (dvd_mul_right M _)
    have hq_dvd_Z : (q : ℤ) ∣ (2 : ℤ) ^ (M * p ^ e) - k :=
      (Int.natCast_dvd_natCast.mpr hq_mem_pe).trans hmem.2
    have h2Mp_k : ((2 : ZMod q) ^ M) ^ (p ^ e) = (k : ZMod q) := by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 hq_dvd_Z
      push_cast at hz
      rw [← pow_mul]
      exact sub_eq_zero.mp hz
    have hord_k_dvd_2M : orderOf (k : ZMod q) ∣ orderOf ((2 : ZMod q) ^ M) := by
      rw [← h2Mp_k]
      exact orderOf_pow_dvd (n := p ^ e)
    have hord_2M_eq : orderOf ((2 : ZMod q) ^ M) =
        orderOf (2 : ZMod q) / Nat.gcd (orderOf (2 : ZMod q)) M :=
      orderOf_pow' (2 : ZMod q) hM_ne0
    have hq_supp : q ∈ oddPrimeSupport M :=
      mem_oddPrimeSupport.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq, hqM, hM_ne0⟩, hq2⟩
    have hdiv_dvd : orderOf (2 : ZMod q) / Nat.gcd (orderOf (2 : ZMod q)) M ∣
        (oddPrimeSupport M).lcm
          (fun r => orderOf (2 : ZMod r) / Nat.gcd (orderOf (2 : ZMod r)) M) :=
      Finset.dvd_lcm hq_supp
    have hlcm_eq : (oddPrimeSupport M).lcm
          (fun r => orderOf (2 : ZMod r) / Nat.gcd (orderOf (2 : ZMod r)) M) =
        outsideOrderIndex M := by
      change (oddPrimeSupport M).lcm
          (fun r => orderOf (2 : ZMod r) / Nat.gcd (orderOf (2 : ZMod r)) M) =
        oddPrimeOrderLcm M / Nat.gcd (oddPrimeOrderLcm M) M
      exact lcm_div_gcd_eq (oddPrimeSupport M) (fun r => orderOf (2 : ZMod r)) M hM_ne0
        fun r hr => (orderOf_two_mod_prime_pos_p8
          (Nat.prime_of_mem_primeFactors (mem_oddPrimeSupport.mp hr).1)
          (mem_oddPrimeSupport.mp hr).2).ne'
    rw [hord_2M_eq] at hord_k_dvd_2M
    exact hlcm_eq ▸ (hord_k_dvd_2M.trans hdiv_dvd)
  have ho_dvd : ((oddPart M : ℕ) : ℤ) ∣ k ^ outsideOrderIndex M - 1 := by
    have ho_pos : 0 < oddPart M := oddPart_pos hM
    have ho_pf : (oddPart M).primeFactors = oddPrimeSupport M := by
      ext q
      rw [mem_oddPrimeSupport, Nat.mem_primeFactors, Nat.mem_primeFactors]
      constructor
      · rintro ⟨hq, hqo, _⟩
        exact ⟨⟨hq, hqo.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd M 2)), hM_ne0⟩,
          fun h => not_two_dvd_oddPart hM_ne0 (h ▸ hqo)⟩
      · rintro ⟨⟨hq, hqM, _⟩, hq2⟩
        have hcop2q : Nat.Coprime (2 ^ M.factorization 2) q :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
            hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm).pow_left _
        exact ⟨hq, hcop2q.symm.dvd_of_dvd_mul_left (by rw [two_pow_mul_oddPart]; exact hqM),
          ho_pos.ne'⟩
    have ho_prod : oddPart M =
        ∏ q ∈ oddPrimeSupport M, q ^ (oddPart M).factorization q := by
      rw [← ho_pf]
      exact Nat.prod_primeFactors_pow_factorization ho_pos.ne'
    have hprod_dvd : ∀ P : Finset ℕ, (∀ q ∈ P, q.Prime) →
        (∀ q ∈ P, ((q ^ (oddPart M).factorization q : ℕ) : ℤ) ∣ k ^ outsideOrderIndex M - 1) →
        ((∏ q ∈ P, q ^ (oddPart M).factorization q : ℕ) : ℤ) ∣ k ^ outsideOrderIndex M - 1 := by
      intro P
      induction P using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert r s hrs ih =>
        intro hPr hall
        have hr := hPr r (Finset.mem_insert_self r s)
        have hs : ∀ q ∈ s, q.Prime := fun q hq => hPr q (Finset.mem_insert_of_mem hq)
        have hcop : Nat.Coprime (r ^ (oddPart M).factorization r)
            (∏ q ∈ s, q ^ (oddPart M).factorization q) := by
          refine Nat.Coprime.prod_right fun q hq => ?_
          have hne : r ≠ q := by rintro rfl; exact hrs hq
          exact ((Nat.coprime_primes hr (hs q hq)).mpr hne).pow _ _
        rw [Finset.prod_insert hrs, Nat.cast_mul]
        exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd
          (hall r (Finset.mem_insert_self r s))
          (ih hs fun q hq => hall q (Finset.mem_insert_of_mem hq))
    rw [ho_prod]
    refine hprod_dvd (oddPrimeSupport M)
      (fun q hq => Nat.prime_of_mem_primeFactors (mem_oddPrimeSupport.mp hq).1) fun q hq => ?_
    have hq_pf := (mem_oddPrimeSupport.mp hq).1
    have hq_pr := Nat.prime_of_mem_primeFactors hq_pf
    have hq2 := (mem_oddPrimeSupport.mp hq).2
    have hqM : q ∣ M := Nat.dvd_of_mem_primeFactors hq_pf
    have hfac_eq : (oddPart M).factorization q = M.factorization q := by
      have hmul := two_pow_mul_oddPart (n := M)
      conv_rhs => rw [← hmul]
      rw [Nat.factorization_mul (by positivity) ho_pos.ne', Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.Prime.factorization Nat.prime_two]
      simp [hq2]
    have he_pos : 1 ≤ M.factorization q :=
      Nat.Prime.factorization_pos_of_dvd hq_pr hM_ne0 hqM
    have hqe_dvd : q ^ M.factorization q ∣ M * p ^ e :=
      (Nat.ordProj_dvd M q).trans (dvd_mul_right M _)
    have hqe_k := odd_prime_pow_dvd_k_pow_orderOf_sub_one hq_pr hq2 he_pos hqe_dvd hmem
    have hord_dvd_X := hq_ord q hq_pr hq2 hqM
    obtain ⟨t, ht⟩ := hord_dvd_X
    have hmod : k ^ orderOf (k : ZMod q) ≡ 1 [ZMOD ((q ^ M.factorization q : ℕ) : ℤ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr hqe_k)
    have hpow := hmod.pow t
    rw [one_pow, ← pow_mul, ← ht] at hpow
    rw [hfac_eq]
    exact hpow.symm.dvd
  have h2_dvd : ((2 ^ M.factorization 2 : ℕ) : ℤ) ∣ k :=
    two_pow_dvd_k_of_mem_A hmem ((Nat.ordProj_dvd M 2).trans (dvd_mul_right M _))
  have hp_dvd := prime_dvd_two_pow_sub_of_mul_pow_mem_A hp hpnM he hmem
  exact ⟨hq_ord, ho_dvd, h2_dvd, hp_dvd⟩

/-- **Pre-Seed Cofactor Boundedness Finiteness:**
For `k ∉ {-1, 0, 1}` and `∀ i, k ≠ 2 ^ i` (necessary because `i * p ∈ A (2 ^ i)` has bounded
`outsideOrderIndex i`), there are only finitely many `n = M * p^e ∈ A k` (`M ≥ 1`, `p` prime,
`¬ p ∣ 2 * M`, `1 ≤ e`) with `outsideOrderIndex M ≤ B`. -/
theorem finite_mem_A_mul_prime_pow_of_outsideOrderIndex_le {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hk2pow : ∀ i : ℕ, k ≠ (2 : ℤ) ^ i) (B : ℕ) :
    { n : ℕ | ∃ M p e : ℕ, 1 ≤ M ∧ p.Prime ∧ ¬ p ∣ 2 * M ∧ 1 ≤ e ∧
      n = M * p ^ e ∧ outsideOrderIndex M ≤ B ∧ n ∈ A k }.Finite := by
  have hkC_ne : ∀ C : ℕ, 1 ≤ C → k ^ C - 1 ≠ 0 := by
    intro C hC h0
    have hC0 : C ≠ 0 := by omega
    have h1 : k ^ C = 1 := sub_eq_zero.mp h0
    have habs : k.natAbs ^ C = 1 := by rw [← Int.natAbs_pow, h1]; rfl
    have habs1 : k.natAbs = 1 := (Nat.pow_eq_one.mp habs).resolve_right hC0
    rcases Int.natAbs_eq k with hpos | hneg
    · exact hk1 (by omega)
    · exact hkm1 (by omega)
  let Mmax : ℕ := ∏ C ∈ Finset.Icc 1 B, (k ^ C - 1).natAbs
  have hMmax_pos : 0 < Mmax := Finset.prod_pos fun C hC =>
    Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (hkC_ne C (Finset.mem_Icc.mp hC).1))
  let Nbound : ℕ := k.natAbs * Mmax
  let Pbound : ℕ := 2 ^ Nbound + k.natAbs
  let Ebound : ℕ := ∏ p ∈ Finset.Icc 2 Pbound, (k ^ (p - 1) - 1).natAbs
  have hEbound_pos : 0 < Ebound := by
    refine Finset.prod_pos fun p hp => ?_
    have hp_ge2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
    have hp1 : 1 ≤ p - 1 := by omega
    exact Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (hkC_ne (p - 1) hp1))
  refine (Set.finite_Iic (Nbound * Ebound)).subset ?_
  rintro n ⟨M, p, e, hM, hp, hpM, he, rfl, hXB, hmem⟩
  change M * p ^ e ≤ Nbound * Ebound
  obtain ⟨_, ho_dvd, h2_dvd, hp_dvd⟩ :=
    preseed_cofactor_orderOf_k_dvd_outsideOrderIndex hM hp hpM he hmem
  have h2_le : 2 ^ M.factorization 2 ≤ k.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hk0) (Int.natCast_dvd.mp (by simpa using h2_dvd))
  have hL_pos : 0 < oddPrimeOrderLcm M := oddPrimeOrderLcm_pos hM
  have hX_pos : 0 < outsideOrderIndex M :=
    Nat.div_pos (Nat.le_of_dvd hL_pos (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left M hL_pos)
  have hX_mem : outsideOrderIndex M ∈ Finset.Icc 1 B := Finset.mem_Icc.mpr ⟨hX_pos, hXB⟩
  have ho_dvd_nat : oddPart M ∣ (k ^ outsideOrderIndex M - 1).natAbs :=
    Int.natCast_dvd.mp (by simpa using ho_dvd)
  have ho_le : oddPart M ≤ Mmax :=
    Nat.le_of_dvd hMmax_pos (ho_dvd_nat.trans (Finset.dvd_prod_of_mem _ hX_mem))
  have hM_le : M ≤ Nbound := by
    rw [← two_pow_mul_oddPart (n := M)]
    exact Nat.mul_le_mul h2_le ho_le
  have h2Mk_ne0 : (2 : ℤ) ^ M - k ≠ 0 := fun h0 => hk2pow M (sub_eq_zero.mp h0).symm
  have hp_dvd_nat : p ∣ ((2 : ℤ) ^ M - k).natAbs := Int.natCast_dvd.mp (by simpa using hp_dvd)
  have hp_le_abs : p ≤ ((2 : ℤ) ^ M - k).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr h2Mk_ne0) hp_dvd_nat
  have habs_le : ((2 : ℤ) ^ M - k).natAbs ≤ Pbound := by
    have htri : ((2 : ℤ) ^ M - k).natAbs ≤ ((2 : ℤ) ^ M).natAbs + k.natAbs := by
      simpa [sub_eq_add_neg] using Int.natAbs_add_le ((2 : ℤ) ^ M) (-k)
    have h2M_le : ((2 : ℤ) ^ M).natAbs ≤ 2 ^ Nbound := by
      have hcast : ((2 : ℤ) ^ M).natAbs = 2 ^ M := by norm_cast
      rw [hcast]
      exact Nat.pow_le_pow_right (by norm_num) hM_le
    dsimp [Pbound]
    omega
  have hp_le : p ≤ Pbound := hp_le_abs.trans habs_le
  have hp2 : p ≠ 2 := fun h2 => hpM (h2 ▸ dvd_mul_right 2 M)
  have hpe_dvd_pred : ((p ^ e : ℕ) : ℤ) ∣ k ^ (p - 1) - 1 :=
    odd_prime_pow_dvd_k_pow_pred_sub_one hmem hp hp2 (dvd_mul_left _ M)
  have hpe_dvd_nat : p ^ e ∣ (k ^ (p - 1) - 1).natAbs :=
    Int.natCast_dvd.mp (by simpa using hpe_dvd_pred)
  have hp_mem : p ∈ Finset.Icc 2 Pbound := Finset.mem_Icc.mpr ⟨hp.two_le, hp_le⟩
  have hpe_le : p ^ e ≤ Ebound :=
    Nat.le_of_dvd hEbound_pos (hpe_dvd_nat.trans (Finset.dvd_prod_of_mem _ hp_mem))
  exact Nat.mul_le_mul hM_le hpe_le

/-- Exact outside-order-index growth under coprime prime-adjoining:
when `n ∈ A k` and `n * p ∈ A k` (`p` odd prime, `¬ p ∣ n`),
`outsideOrderIndex (n * p) = Nat.lcm (outsideOrderIndex n) (orderOf (k : ZMod p))`. -/
theorem outsideOrderIndex_mul_prime_eq_lcm {k : ℤ} {n p : ℕ}
    (hn : n ∈ A k) (hnp : n * p ∈ A k) (hp : p.Prime) (hp2 : p ≠ 2) (hpn : ¬ p ∣ n) :
    outsideOrderIndex (n * p) = Nat.lcm (outsideOrderIndex n) (orderOf (k : ZMod p)) := by
  have hcop_np : Nat.Coprime (oddPart n) p := by
    have hcop2 : Nat.Coprime n p := (hp.coprime_iff_not_dvd.mpr hpn).symm
    exact hcop2.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2))
  have hop_eq : oddPart (n * p) = oddPart n * p := by
    have hfac2 : (n * p).factorization 2 = n.factorization 2 := by
      rw [Nat.factorization_mul hn.1.ne' hp.ne_zero, Finsupp.add_apply]
      have hp_fac2 : p.factorization 2 = 0 := by
        rw [hp.factorization, Finsupp.single_apply, ite_eq_right_iff.mpr fun h => absurd h hp2]
      rw [hp_fac2, add_zero]
    have hmul := two_pow_mul_oddPart (n := n * p)
    have hmul_n := two_pow_mul_oddPart (n := n)
    rw [hfac2] at hmul
    have h2pos : 0 < 2 ^ n.factorization 2 := by positivity
    apply Nat.mul_left_cancel h2pos
    rw [hmul, ← mul_assoc, hmul_n]
  rw [← orderOf_k_mod_oddPart_eq_outsideOrderIndex hnp,
    ← orderOf_k_mod_oddPart_eq_outsideOrderIndex hn, hop_eq]
  have ho_pos : 0 < oddPart n := oddPart_pos hn.1
  have : NeZero (oddPart n) := ⟨ho_pos.ne'⟩
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (oddPart n * p) := ⟨(Nat.mul_pos ho_pos hp.pos).ne'⟩
  apply Nat.dvd_antisymm
  · rw [orderOf_dvd_iff_pow_eq_one]
    have hlcm_dvd : ((oddPart n * p : ℕ) : ℤ) ∣
        k ^ Nat.lcm (orderOf (k : ZMod (oddPart n))) (orderOf (k : ZMod p)) - 1 := by
      rw [Nat.cast_mul]
      refine (Nat.isCoprime_iff_coprime.mpr hcop_np).mul_dvd ?_ ?_
      · obtain ⟨t, ht⟩ := Nat.dvd_lcm_left (orderOf (k : ZMod (oddPart n))) (orderOf (k : ZMod p))
        have h1 : (k : ZMod (oddPart n)) ^ orderOf (k : ZMod (oddPart n)) = 1 :=
          pow_orderOf_eq_one _
        have hpow : (k : ZMod (oddPart n)) ^
            Nat.lcm (orderOf (k : ZMod (oddPart n))) (orderOf (k : ZMod p)) = 1 := by
          rw [ht, pow_mul, h1, one_pow]
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [hpow, sub_self]
      · obtain ⟨t, ht⟩ := Nat.dvd_lcm_right (orderOf (k : ZMod (oddPart n))) (orderOf (k : ZMod p))
        have h1 : (k : ZMod p) ^ orderOf (k : ZMod p) = 1 := pow_orderOf_eq_one _
        have hpow : (k : ZMod p) ^
            Nat.lcm (orderOf (k : ZMod (oddPart n))) (orderOf (k : ZMod p)) = 1 := by
          rw [ht, pow_mul, h1, one_pow]
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [hpow, sub_self]
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (oddPart n * p)).2 hlcm_dvd
    push_cast at hz
    exact sub_eq_zero.mp hz
  · refine Nat.lcm_dvd ?_ ?_
    · rw [orderOf_dvd_iff_pow_eq_one]
      let φ := ZMod.castHom (dvd_mul_right (oddPart n) p) (ZMod (oddPart n))
      have h1 : (k : ZMod (oddPart n * p)) ^ orderOf (k : ZMod (oddPart n * p)) = 1 :=
        pow_orderOf_eq_one _
      have h2 := congrArg φ h1
      rw [map_pow, map_one, map_intCast] at h2
      exact h2
    · rw [orderOf_dvd_iff_pow_eq_one]
      let φ := ZMod.castHom (dvd_mul_left p (oddPart n)) (ZMod p)
      have h1 : (k : ZMod (oddPart n * p)) ^ orderOf (k : ZMod (oddPart n * p)) = 1 :=
        pow_orderOf_eq_one _
      have h2 := congrArg φ h1
      rw [map_pow, map_one, map_intCast] at h2
      exact h2

/-- Every even `k` satisfies `2 ∈ A k` with `outsideOrderIndex 2 = 1`. -/
theorem even_mem_A_two {k : ℤ} (hk_even : Even k) :
    2 ∈ A k ∧ outsideOrderIndex 2 = 1 := by
  refine ⟨⟨by decide, ?_⟩, ?_⟩
  · obtain ⟨s, hs⟩ := hk_even
    refine ⟨2 - s, ?_⟩
    omega
  · have hemp : oddPrimeSupport 2 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hp_pf := (mem_oddPrimeSupport.mp hp).1
      have hp_pr := Nat.prime_of_mem_primeFactors hp_pf
      have hp2 := (mem_oddPrimeSupport.mp hp).2
      have hpdvd2 : p ∣ 2 := Nat.dvd_of_mem_primeFactors hp_pf
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp_pr Nat.prime_two).mp hpdvd2)
    simp [outsideOrderIndex, oddPrimeOrderLcm, hemp]

/-- Anchored 2-prime reciprocal reduction for ANY even `k ≠ 0` (witnessed by `n₀ = 2`):
`∀ B, ∃ p q, B < p ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧ 2 < p ∧ 2 < q ∧ p ∣ 2^(2q) - k ∧ q ∣ 2^(2p) - k`
implies `(solutionSet k).Infinite`. -/
theorem anchored_reciprocal_two_implies_infinite {k : ℤ} (hk_even : Even k) (_hk0 : k ≠ 0)
    (hrec : ∀ B : ℕ, ∃ p q : ℕ, B < p ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧ 2 < p ∧ 2 < q ∧
      (p : ℤ) ∣ (2 : ℤ) ^ (2 * q) - k ∧ (q : ℤ) ∣ (2 : ℤ) ^ (2 * p) - k) :
    (solutionSet k).Infinite := by
  have hk_ne1 : k ≠ 1 := by obtain ⟨s, hs⟩ := hk_even; omega
  rw [solutionSet_eq_A hk_ne1]
  refine Set.infinite_of_forall_exists_gt fun B => ?_
  obtain ⟨p, q, hBp, hp, hq, hpq, hp2, hq2, hpdvd, hqdvd⟩ := hrec B
  have hcop2p : Nat.Coprime 2 p :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      (by omega : p ≠ 2) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  have hcop2q : Nat.Coprime 2 q :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      (by omega : q ≠ 2) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hcop_2pq : Nat.Coprime 2 (p * q) := hcop2p.mul_right hcop2q
  have h2_dvd : (2 : ℤ) ∣ (2 : ℤ) ^ (2 * p * q) - k := by
    have hpow2 : (2 : ℤ) ∣ (2 : ℤ) ^ (2 * p * q) := dvd_pow_self 2 (by positivity)
    obtain ⟨s, hs⟩ := hk_even
    exact dvd_sub hpow2 ⟨s, by omega⟩
  have hp_dvd_pq : (p : ℤ) ∣ (2 : ℤ) ^ (2 * p * q) - k := by
    have : Fact p.Prime := ⟨hp⟩
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hpdvd
    push_cast at hz
    have h2q : (2 : ZMod p) ^ (2 * q) = (k : ZMod p) := sub_eq_zero.mp hz
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [show 2 * p * q = 2 * q * p by ring, pow_mul, h2q, ZMod.pow_card, sub_self]
  have hq_dvd_pq : (q : ℤ) ∣ (2 : ℤ) ^ (2 * p * q) - k := by
    have : Fact q.Prime := ⟨hq⟩
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 hqdvd
    push_cast at hz
    have h2p : (2 : ZMod q) ^ (2 * p) = (k : ZMod q) := sub_eq_zero.mp hz
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [pow_mul, h2p, ZMod.pow_card, sub_self]
  have hpq_dvd : ((p * q : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 * p * q) - k := by
    rw [Nat.cast_mul]
    exact (Nat.isCoprime_iff_coprime.mpr hcop_pq).mul_dvd hp_dvd_pq hq_dvd_pq
  have h2pq_dvd : ((2 * (p * q) : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 * p * q) - k := by
    rw [Nat.cast_mul]
    exact (Nat.isCoprime_iff_coprime.mpr hcop_2pq).mul_dvd h2_dvd hpq_dvd
  have hmem_2pq : 2 * p * q ∈ A k := ⟨by positivity, by simpa [mul_assoc] using h2pq_dvd⟩
  have hlt : B < 2 * p * q := by
    have hp_le : p ≤ p * q := Nat.le_mul_of_pos_right p hq.pos
    have hq_le : p * q ≤ 2 * (p * q) := Nat.le_mul_of_pos_left _ (by decide)
    rw [mul_assoc]
    exact lt_of_lt_of_le hBp (hp_le.trans hq_le)
  exact ⟨2 * p * q, hmem_2pq, hlt⟩

private lemma no_adjoin_prime_of_two_pow_sub_eq {k : ℤ} {n : ℕ} (_hn_pos : 0 < n)
    (hnone : ∀ p : ℕ, p.Prime → ¬ p ∣ n → (p : ℤ) ∣ (2 : ℤ) ^ n - k → ¬ n * p ∈ A k) :
    ¬ ∃ p : ℕ, p.Prime ∧ ¬ p ∣ n ∧ n * p ∈ A k := by
  rintro ⟨p, hp, hpn, hmem⟩
  have hdvd : (p : ℤ) ∣ (2 : ℤ) ^ n - k := by
    have : Fact p.Prime := ⟨hp⟩
    have hp_mem : (p : ℤ) ∣ (2 : ℤ) ^ (n * p) - k :=
      (Int.natCast_dvd_natCast.mpr (dvd_mul_left p n)).trans hmem.2
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hp_mem
    push_cast at hz
    rw [pow_mul, ZMod.pow_card] at hz
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact hz
  exact hnone p hp hpn hdvd hmem

/-- **Explicit Dead-End Counterexamples for Single-Step Prime-Adjoining:**
Universal 1-step prime-adjoining fails across the top Phase 8 seeds `(k = 12, n ∈ {2,4,5})`,
`(k = -26, n = 7)`, `(k = 18, n = 14)`, and `(k = 53, n = 15)`. -/
theorem dead_end_prime_adjoin_examples :
    (2 ∈ A 12 ∧ ¬ ∃ p : ℕ, p.Prime ∧ ¬ p ∣ 2 ∧ 2 * p ∈ A 12) ∧
    (4 ∈ A 12 ∧ ¬ ∃ p : ℕ, p.Prime ∧ ¬ p ∣ 4 ∧ 4 * p ∈ A 12) ∧
    (5 ∈ A 12 ∧ ¬ ∃ p : ℕ, p.Prime ∧ ¬ p ∣ 5 ∧ 5 * p ∈ A 12) ∧
    (7 ∈ A (-26) ∧ ¬ ∃ p : ℕ, p.Prime ∧ ¬ p ∣ 7 ∧ 7 * p ∈ A (-26)) ∧
    (14 ∈ A 18 ∧ ¬ ∃ p : ℕ, p.Prime ∧ ¬ p ∣ 14 ∧ 14 * p ∈ A 18) ∧
    (15 ∈ A 53 ∧ ¬ ∃ p : ℕ, p.Prime ∧ ¬ p ∣ 15 ∧ 15 * p ∈ A 53) := by
  refine ⟨⟨⟨by decide, by decide⟩, ?_⟩, ⟨⟨by decide, by decide⟩, ?_⟩,
    ⟨⟨by decide, by decide⟩, ?_⟩, ⟨⟨by decide, by decide⟩, ?_⟩,
    ⟨⟨by decide, by decide⟩, ?_⟩, ⟨⟨by decide, by decide⟩, ?_⟩⟩
  · refine no_adjoin_prime_of_two_pow_sub_eq (by decide) fun p hp hpn hdvd _ => ?_
    have h8 : p ∣ 8 :=
      Int.natCast_dvd.mp (by simpa [show (2 : ℤ) ^ 2 - 12 = -8 by norm_num] using hdvd)
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num] at h8
    exact absurd (hp.dvd_of_dvd_pow h8) hpn
  · refine no_adjoin_prime_of_two_pow_sub_eq (by decide) fun p hp hpn hdvd _ => ?_
    have h4 : p ∣ 4 :=
      Int.natCast_dvd.mp (by simpa [show (2 : ℤ) ^ 4 - 12 = 4 by norm_num] using hdvd)
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num] at h4
    exact absurd ((hp.dvd_of_dvd_pow h4).trans (by decide : 2 ∣ 4)) hpn
  · refine no_adjoin_prime_of_two_pow_sub_eq (by decide) fun p hp hpn hdvd hmem => ?_
    have h20 : p ∣ 20 :=
      Int.natCast_dvd.mp (by simpa [show (2 : ℤ) ^ 5 - 12 = 20 by norm_num] using hdvd)
    rw [show (20 : ℕ) = 2 ^ 2 * 5 by norm_num] at h20
    rcases hp.dvd_mul.mp h20 with h2 | h5
    · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
      subst hp2
      have hdiv : ((5 * 2 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (5 * 2) - 12 := hmem.2
      revert hdiv; decide
    · exact absurd h5 hpn
  · refine no_adjoin_prime_of_two_pow_sub_eq (by decide) fun p hp hpn hdvd hmem => ?_
    have h154 : p ∣ 154 :=
      Int.natCast_dvd.mp (by simpa [show (2 : ℤ) ^ 7 - (-26) = 154 by norm_num] using hdvd)
    rw [show (154 : ℕ) = 2 * (7 * 11) by norm_num] at h154
    rcases hp.dvd_mul.mp h154 with h2 | h711
    · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      subst hp2
      have hdiv : ((7 * 2 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (7 * 2) - (-26) := hmem.2
      revert hdiv; decide
    · rcases hp.dvd_mul.mp h711 with h7 | h11
      · exact absurd h7 hpn
      · have hp11 : p = 11 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)).mp h11
        subst hp11
        have hdiv : ((7 * 11 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (7 * 11) - (-26) := hmem.2
        have hz : (2 : ZMod 7) ^ (7 * 11) = (-26 : ZMod 7) := by
          have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).2
            ((Int.natCast_dvd_natCast.mpr (by decide : 7 ∣ 7 * 11)).trans hdiv)
          push_cast at h0
          exact sub_eq_zero.mp h0
        have hpow3 : (2 : ZMod 7) ^ 3 = 1 := by decide
        have hexp : (2 : ZMod 7) ^ (7 * 11) = (2 : ZMod 7) ^ 2 := by
          rw [show 7 * 11 = 3 * 25 + 2 by norm_num, pow_add, pow_mul, hpow3, one_pow, one_mul]
        rw [hexp] at hz
        revert hz; decide
  · refine no_adjoin_prime_of_two_pow_sub_eq (by decide) fun p hp hpn hdvd hmem => ?_
    have h16366 : p ∣ 16366 :=
      Int.natCast_dvd.mp (by simpa [show (2 : ℤ) ^ 14 - 18 = 16366 by norm_num] using hdvd)
    rw [show (16366 : ℕ) = 2 * (7 ^ 2 * 167) by norm_num] at h16366
    rcases hp.dvd_mul.mp h16366 with h2 | hrest
    · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      exact absurd (hp2 ▸ (by decide : 2 ∣ 14)) hpn
    · rcases hp.dvd_mul.mp hrest with h7 | h167
      · have hp7 : p = 7 :=
          (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp (hp.dvd_of_dvd_pow h7)
        exact absurd (hp7 ▸ (by decide : 7 ∣ 14)) hpn
      · have hp167 : p = 167 :=
          (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 167)).mp h167
        subst hp167
        have hpow3 : (2 : ZMod 7) ^ 3 = 1 := by decide
        have hexp : (2 : ZMod 7) ^ (14 * 167) = (2 : ZMod 7) ^ 1 := by
          rw [show 14 * 167 = 3 * 779 + 1 by norm_num, pow_add, pow_mul, hpow3, one_pow, one_mul]
        have hmem_z := ((Int.natCast_dvd_natCast.mpr (by decide : 7 ∣ 14 * 167)).trans hmem.2)
        have hz : ((2 : ZMod 7) ^ (14 * 167) - 18) = 0 := by
          have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).2 hmem_z
          rw [Int.cast_sub, Int.cast_pow] at h0
          exact h0
        rw [hexp] at hz
        revert hz; decide
  · refine no_adjoin_prime_of_two_pow_sub_eq (by decide) fun p hp hpn hdvd hmem => ?_
    have h32715 : p ∣ 32715 :=
      Int.natCast_dvd.mp (by simpa [show (2 : ℤ) ^ 15 - 53 = 32715 by norm_num] using hdvd)
    rw [show (32715 : ℕ) = 3 ^ 2 * (5 * 727) by norm_num] at h32715
    rcases hp.dvd_mul.mp h32715 with h3 | hrest
    · have hp3 : p = 3 :=
        (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)
      exact absurd (hp3 ▸ (by decide : 3 ∣ 15)) hpn
    · rcases hp.dvd_mul.mp hrest with h5 | h727
      · have hp5 : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h5
        exact absurd (hp5 ▸ (by decide : 5 ∣ 15)) hpn
      · have hp727 : p = 727 :=
          (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 727)).mp h727
        subst hp727
        have hpow4 : (2 : ZMod 5) ^ 4 = 1 := by decide
        have hexp : (2 : ZMod 5) ^ (15 * 727) = (2 : ZMod 5) ^ 1 := by
          rw [show 15 * 727 = 4 * 2726 + 1 by norm_num, pow_add, pow_mul, hpow4, one_pow, one_mul]
        have hmem_z := ((Int.natCast_dvd_natCast.mpr (by decide : 5 ∣ 15 * 727)).trans hmem.2)
        have hz : ((2 : ZMod 5) ^ (15 * 727) - 53) = 0 := by
          have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).2 hmem_z
          rw [Int.cast_sub, Int.cast_pow] at h0
          exact h0
        rw [hexp] at hz
        revert hz; decide

/-! ## 2. Track C: Order-Equality Legendre & Odd-Exponent Criteria -/

/-- **Smaller-Prime Order Collapse in Reciprocal Pairs:**
For odd prime `p` and ANY prime `q > p`, `(p : ℤ) ∣ 2 ^ q - k` forces
`orderOf (k : ZMod p) = orderOf (2 : ZMod p)`. -/
theorem reciprocal_smaller_prime_orderOf_eq {k : ℤ} {p q : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (hpq : p < q)
    (hpdvd : (p : ℤ) ∣ (2 : ℤ) ^ q - k) :
    orderOf (k : ZMod p) = orderOf (2 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne0 : (2 : ZMod p) ≠ 0 := fun hz => hp2 (by
    have hh := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using hz)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh)
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hpdvd
  push_cast at hz
  have h2q : (2 : ZMod p) ^ q = (k : ZMod p) := sub_eq_zero.mp hz
  have hord_dvd_p1 : orderOf (2 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
  have hord_lt_q : orderOf (2 : ZMod p) < q :=
    lt_of_le_of_lt (Nat.le_of_dvd (by have := hp.two_le; omega) hord_dvd_p1)
      (by have := hp.two_le; omega)
  have hnot_q : ¬ q ∣ orderOf (2 : ZMod p) := fun hd =>
    absurd (Nat.le_of_dvd (orderOf_two_mod_prime_pos_p8 hp hp2) hd) (not_le_of_gt hord_lt_q)
  have hcop : Nat.Coprime (orderOf (2 : ZMod p)) q :=
    (hq.coprime_iff_not_dvd.mpr hnot_q).symm
  rw [← h2q, orderOf_pow' (2 : ZMod p) hq.ne_zero, hcop, Nat.div_one]

/-- **Order-Equality Legendre Theorem:**
If `p` is an odd prime, `¬ (p : ℤ) ∣ k`, and `orderOf (k : ZMod p) = orderOf (2 : ZMod p)`,
then `((2 * k : ℤ) : ZMod p) ^ ((p - 1) / 2) = 1` (Legendre symbol `(2k/p) = +1`). -/
theorem legendre_two_mul_k_eq_one_of_orderOf_eq {k : ℤ} {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hpk : ¬ (p : ℤ) ∣ k)
    (heq : orderOf (k : ZMod p) = orderOf (2 : ZMod p)) :
    ((2 * k : ℤ) : ZMod p) ^ ((p - 1) / 2) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne0 : (2 : ZMod p) ≠ 0 := fun hz => hp2 (by
    have hh := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using hz)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh)
  have hkne0 : (k : ZMod p) ≠ 0 := fun hz =>
    hpk ((ZMod.intCast_zmod_eq_zero_iff_dvd k p).1 hz)
  set d := orderOf (2 : ZMod p) with hd_def
  have hd_pos : 0 < d := orderOf_two_mod_prime_pos_p8 hp hp2
  have hd_dvd : d ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
  have hprod_eq : ((2 * k : ℤ) : ZMod p) ^ ((p - 1) / 2) =
      (2 : ZMod p) ^ ((p - 1) / 2) * (k : ZMod p) ^ ((p - 1) / 2) := by
    push_cast; rw [mul_pow]
  rw [hprod_eq]
  rcases Nat.even_or_odd d with hd_even | hd_odd
  · obtain ⟨m, hm⟩ := hd_even
    have hm_pos : 0 < m := by omega
    have h2m_sq : ((2 : ZMod p) ^ m) ^ 2 = 1 := by
      rw [← pow_mul, show m * 2 = d by omega, hd_def, pow_orderOf_eq_one]
    have hkd : (k : ZMod p) ^ d = 1 := by
      rw [← heq, pow_orderOf_eq_one]
    have hkm_sq : ((k : ZMod p) ^ m) ^ 2 = 1 := by
      rw [← pow_mul, show m * 2 = d by omega, hkd]
    have h2m_ne1 : (2 : ZMod p) ^ m ≠ 1 := pow_ne_one_of_lt_orderOf hm_pos.ne' (by omega)
    have hkm_ne1 : (k : ZMod p) ^ m ≠ 1 := by
      apply pow_ne_one_of_lt_orderOf hm_pos.ne'
      rw [heq]; omega
    have h2m_neg1 : (2 : ZMod p) ^ m = -1 := (sq_eq_one_iff.mp h2m_sq).resolve_left h2m_ne1
    have hkm_neg1 : (k : ZMod p) ^ m = -1 := (sq_eq_one_iff.mp hkm_sq).resolve_left hkm_ne1
    obtain ⟨r, hr⟩ := hd_dvd
    obtain ⟨t, ht_odd⟩ := hp.odd_of_ne_two hp2
    have hp1 : p - 1 = 2 * t := by omega
    have hhalf : (p - 1) / 2 = t := by rw [hp1]; omega
    have htr : t = m * r := by
      have h2t : 2 * t = 2 * (m * r) := by
        calc 2 * t = p - 1 := hp1.symm
          _ = d * r := hr
          _ = (m + m) * r := by rw [hm]
          _ = 2 * (m * r) := by ring
      omega
    rw [hhalf, htr, pow_mul, pow_mul, h2m_neg1, hkm_neg1, ← mul_pow, neg_mul_neg, one_mul, one_pow]
  · obtain ⟨u, hu⟩ := hp.odd_of_ne_two hp2
    have hp1 : p - 1 = 2 * u := by omega
    have hhalf : (p - 1) / 2 = u := by rw [hp1]; omega
    have hd_dvd_2u : d ∣ 2 * u := hp1 ▸ hd_dvd
    have hcop2d : Nat.Coprime d 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 => by
        obtain ⟨v, hv⟩ := hd_odd; omega).symm
    have hd_dvd_u : d ∣ u := hcop2d.dvd_of_dvd_mul_left hd_dvd_2u
    obtain ⟨t, ht⟩ := hd_dvd_u
    have h2_half : (2 : ZMod p) ^ ((p - 1) / 2) = 1 := by
      rw [hhalf, ht, pow_mul, hd_def, pow_orderOf_eq_one, one_pow]
    have hkd : (k : ZMod p) ^ d = 1 := by
      rw [← heq, pow_orderOf_eq_one]
    have hk_half : (k : ZMod p) ^ ((p - 1) / 2) = 1 := by
      rw [hhalf, ht, pow_mul, hkd, one_pow]
    rw [h2_half, hk_half, mul_one]

/-- **Exact Odd-Exponent Order Criterion (Track C):**
For an odd prime `p` (`¬ (p : ℤ) ∣ k`), there exists odd `q` with `(p : ℤ) ∣ 2 ^ q - k`
if and only if `orderOf (k : ZMod p) ∣ orderOf (2 : ZMod p)` and
`Odd (orderOf (2 : ZMod p) / orderOf (k : ZMod p))`. -/
theorem odd_exp_dvd_prime_iff_orderOf_quot_odd {k : ℤ} {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hpk : ¬ (p : ℤ) ∣ k) :
    (∃ q : ℕ, Odd q ∧ (p : ℤ) ∣ (2 : ℤ) ^ q - k) ↔
      orderOf (k : ZMod p) ∣ orderOf (2 : ZMod p) ∧
        Odd (orderOf (2 : ZMod p) / orderOf (k : ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne0 : (2 : ZMod p) ≠ 0 := fun hz => hp2 (by
    have hh := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using hz)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh)
  have hkne0 : (k : ZMod p) ≠ 0 := fun hz =>
    hpk ((ZMod.intCast_zmod_eq_zero_iff_dvd k p).1 hz)
  set d := orderOf (2 : ZMod p) with hd_def
  set e := orderOf (k : ZMod p) with he_def
  have hd_pos : 0 < d := orderOf_two_mod_prime_pos_p8 hp hp2
  have he_pos : 0 < e := by
    obtain ⟨u, hu⟩ := Ne.isUnit hkne0
    simpa [he_def, ← hu, orderOf_units] using orderOf_pos u
  constructor
  · rintro ⟨q, hq_odd, hpdvd⟩
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hpdvd
    push_cast at hz
    have h2q : (2 : ZMod p) ^ q = (k : ZMod p) := sub_eq_zero.mp hz
    have he_eq : e = d / Nat.gcd d q := by
      rw [he_def, hd_def, ← h2q]
      exact orderOf_pow' (2 : ZMod p) hq_odd.pos.ne'
    have hg_dvd : Nat.gcd d q ∣ d := Nat.gcd_dvd_left d q
    have hg_odd : Odd (Nat.gcd d q) := by
      have hgq : Nat.gcd d q ∣ q := Nat.gcd_dvd_right d q
      obtain ⟨m, hm⟩ := hgq
      rw [hm] at hq_odd
      exact (Nat.odd_mul.mp hq_odd).1
    have he_dvd_d : e ∣ d := by
      rw [he_eq]
      exact Nat.div_dvd_of_dvd hg_dvd
    have hquot : d / e = Nat.gcd d q := by
      rw [he_eq]
      have hmul : Nat.gcd d q * (d / Nat.gcd d q) = d := Nat.mul_div_cancel' hg_dvd
      have hdiv_pos : 0 < d / Nat.gcd d q :=
        Nat.div_pos (Nat.le_of_dvd hd_pos hg_dvd) (Nat.gcd_pos_of_pos_left q hd_pos)
      exact Nat.div_eq_of_eq_mul_left hdiv_pos hmul.symm
    exact ⟨he_dvd_d, hquot ▸ hg_odd⟩
  · rintro ⟨he_dvd, hquot_odd⟩
    have hpow_d : (k : ZMod p) ^ d = 1 := by
      obtain ⟨t, ht⟩ := he_dvd
      rw [ht, pow_mul, he_def, pow_orderOf_eq_one, one_pow]
    have hq0 : ∃ q : ℕ, (2 : ZMod p) ^ q = (k : ZMod p) := by
      let u2 : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) h2ne0
      let uk : (ZMod p)ˣ := Units.mk0 (k : ZMod p) hkne0
      have hu2_ord : orderOf u2 = d := by
        rw [hd_def, ← orderOf_units]; rfl
      have huk_d : uk ^ d = 1 := by
        ext; simpa [uk] using hpow_d
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
      have hg_pos : 0 < orderOf g := orderOf_pos g
      have hmem_nat : ∀ x : (ZMod p)ˣ, ∃ a : ℕ, g ^ a = x := by
        intro x
        obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
        refine ⟨Int.toNat (z % orderOf g), ?_⟩
        have hposZ : (0 : ℤ) < orderOf g := Int.natCast_pos.mpr hg_pos
        have hmod : g ^ (z % orderOf g) = g ^ z := by
          have hdiv : g ^ ((orderOf g : ℤ) * (z / orderOf g) + z % orderOf g) = g ^ z := by
            rw [Int.mul_ediv_add_emod]
          rw [zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul] at hdiv
          exact hdiv
        have hnonneg : 0 ≤ z % orderOf g := Int.emod_nonneg z hposZ.ne'
        rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg, hmod, hz]
      obtain ⟨a, ha⟩ := hmem_nat u2
      obtain ⟨b, hb⟩ := hmem_nat uk
      have hd_dvd_g : d ∣ orderOf g := by
        rw [← hu2_ord, ← ha]
        exact orderOf_pow_dvd (n := a)
      let m := orderOf g / d
      have hmd : m * d = orderOf g := Nat.div_mul_cancel hd_dvd_g
      have ha_pos : a ≠ 0 := by
        rintro rfl
        have : u2 = 1 := by simpa using ha.symm
        have hd1 : d = 1 := by rw [← hu2_ord, this, orderOf_one]
        have h21 : (2 : ZMod p) = 1 := by
          have := pow_orderOf_eq_one (2 : ZMod p)
          rwa [← hd_def, hd1, pow_one] at this
        have hsub : ((1 : ℕ) : ZMod p) = 0 := by
          have h := sub_eq_zero.mpr h21
          norm_num at h
        exact hp.not_dvd_one ((ZMod.natCast_eq_zero_iff 1 p).1 hsub)
      have hm_eq_gcd : Nat.gcd (orderOf g) a = m := by
        have hord_a : d = orderOf g / Nat.gcd (orderOf g) a := by
          rw [← hu2_ord, ← ha]
          exact orderOf_pow' g ha_pos
        have hg_dvd : Nat.gcd (orderOf g) a ∣ orderOf g := Nat.gcd_dvd_left _ _
        have hmul : Nat.gcd (orderOf g) a * d = orderOf g := by
          rw [hord_a]; exact Nat.mul_div_cancel' hg_dvd
        exact Nat.div_eq_of_eq_mul_left hd_pos hmul.symm |>.symm
      have hm_dvd_a : m ∣ a := hm_eq_gcd ▸ Nat.gcd_dvd_right (orderOf g) a
      have hm_dvd_b : m ∣ b := by
        have hg_dvd_bd : orderOf g ∣ b * d := by
          rw [orderOf_dvd_iff_pow_eq_one, pow_mul, hb]
          exact huk_d
        rw [← hmd] at hg_dvd_bd
        exact (Nat.mul_dvd_mul_iff_right hd_pos).mp hg_dvd_bd
      obtain ⟨a', ha'⟩ := hm_dvd_a
      obtain ⟨b', hb'⟩ := hm_dvd_b
      have hcop_da' : Nat.Coprime d a' := by
        have hg1 : m * Nat.gcd d a' = m * 1 := by
          calc m * Nat.gcd d a' = Nat.gcd (m * d) (m * a') := (Nat.gcd_mul_left m d a').symm
            _ = Nat.gcd (orderOf g) a := by rw [hmd, ← ha']
            _ = m * 1 := by rw [hm_eq_gcd, mul_one]
        have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hg_pos hd_dvd_g) hd_pos
        exact (Nat.mul_left_cancel hm_pos hg1).symm.symm
      have : NeZero d := ⟨hd_pos.ne'⟩
      have ha'_inv : ((a' : ZMod d) * (a' : ZMod d)⁻¹) = 1 := by
        have hunit : IsUnit (a' : ZMod d) := (ZMod.isUnit_iff_coprime a' d).mpr hcop_da'.symm
        exact ZMod.mul_inv_of_unit _ hunit
      let q := ((a' : ZMod d)⁻¹ * (b' : ZMod d)).val
      have hq_mod : (a' * q) % d = b' % d := by
        have hz : ((a' * q : ℕ) : ZMod d) = ((b' : ℕ) : ZMod d) := by
          push_cast
          dsimp [q]
          rw [ZMod.natCast_zmod_val, ← mul_assoc, ha'_inv, one_mul]
        exact (ZMod.natCast_eq_natCast_iff _ _ d).1 hz
      have hbmod : d ∣ Int.natAbs ((a' * q : ℤ) - b') := by
        change a' * q ≡ b' [MOD d] at hq_mod
        rw [← Int.natCast_modEq_iff] at hq_mod
        have hsub : (d : ℤ) ∣ (a' * q : ℤ) - b' := (Int.modEq_iff_dvd.mp hq_mod.symm)
        exact Int.natCast_dvd.mp (by simpa using hsub.trans Int.dvd_natAbs_self)
      have hpow_g : g ^ (a * q) = g ^ b := by
        have hdiff : ((a * q : ℤ) - b : ℤ) = (m : ℤ) * ((a' * q : ℤ) - b') := by
          rw [ha', hb']; push_cast; ring
        have hdvd_g : (orderOf g : ℤ) ∣ (a * q : ℤ) - b := by
          have h1 : ((m * d : ℕ) : ℤ) ∣ (m : ℤ) * ((a' * q : ℤ) - b') := by
            push_cast
            refine mul_dvd_mul_left (m : ℤ) ?_
            have h2 : (d : ℤ) ∣ (Int.natAbs ((a' * q : ℤ) - b') : ℤ) :=
              Int.natCast_dvd_natCast.mpr hbmod
            exact h2.trans (Int.natAbs_dvd.mpr (dvd_refl _))
          rwa [hmd, ← hdiff] at h1
        have hmodeq : a * q ≡ b [MOD orderOf g] :=
          Int.natCast_modEq_iff.mp (Int.ModEq.symm (Int.modEq_iff_dvd.mpr hdvd_g))
        have : (g : (ZMod p)ˣ) ^ (a * q) = g ^ ((a * q) % orderOf g) := by
          conv_lhs =>
            rw [← Nat.div_add_mod (a * q) (orderOf g), pow_add, pow_mul,
              pow_orderOf_eq_one, one_pow, one_mul]
        have h2 : (g : (ZMod p)ˣ) ^ b = g ^ (b % orderOf g) := by
          conv_lhs =>
            rw [← Nat.div_add_mod b (orderOf g), pow_add, pow_mul,
              pow_orderOf_eq_one, one_pow, one_mul]
        rw [this, h2, hmodeq]
      refine ⟨q, ?_⟩
      have hu : u2 ^ q = uk := by
        rw [← ha, ← pow_mul, hpow_g, hb]
      exact congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) hu
    obtain ⟨q₀, hq₀⟩ := hq0
    have he_eq : e = d / Nat.gcd d q₀ := by
      rw [he_def, hd_def, ← hq₀]
      by_cases h0 : q₀ = 0
      · subst h0
        rw [pow_zero, orderOf_one, Nat.gcd_zero_right, Nat.div_self hd_pos]
      · exact orderOf_pow' (2 : ZMod p) h0
    have hg_odd : Odd (Nat.gcd d q₀) := by
      by_cases h0 : q₀ = 0
      · subst h0
        have he1 : e = 1 := by rw [he_def, ← hq₀, pow_zero, orderOf_one]
        rw [he1, Nat.div_one] at hquot_odd
        simpa using hquot_odd
      · have hg_dvd : Nat.gcd d q₀ ∣ d := Nat.gcd_dvd_left d q₀
        have hquot : d / e = Nat.gcd d q₀ := by
          rw [he_eq]
          have hmul : Nat.gcd d q₀ * (d / Nat.gcd d q₀) = d := Nat.mul_div_cancel' hg_dvd
          have hdiv_pos : 0 < d / Nat.gcd d q₀ :=
            Nat.div_pos (Nat.le_of_dvd hd_pos hg_dvd) (Nat.gcd_pos_of_pos_left q₀ hd_pos)
          exact Nat.div_eq_of_eq_mul_left hdiv_pos hmul.symm
        rwa [← hquot]
    rcases Nat.even_or_odd q₀ with hq0_even | hq0_odd
    · have hd_odd : Odd d := by
        have h2q : 2 ∣ q₀ := hq0_even.two_dvd
        by_contra hd_not_odd
        have h2d : 2 ∣ d := (Nat.not_odd_iff_even.mp hd_not_odd).two_dvd
        have h2g : 2 ∣ Nat.gcd d q₀ := Nat.dvd_gcd h2d h2q
        obtain ⟨u, hu⟩ := hg_odd
        omega
      refine ⟨q₀ + d, hq0_even.add_odd hd_odd, ?_⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [pow_add, hd_def, pow_orderOf_eq_one, mul_one, hq₀, sub_self]
    · refine ⟨q₀, hq0_odd, ?_⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hq₀, sub_self]

/-- Even-`n` / `a ≥ 1` companion to `legendre_two_mul_k_eq_one_of_odd_dvd_mem_A`:
if `2 ∣ n`, `n ∈ A k`, `p` is an odd prime with `p ∣ n`,
then `((k : ℤ) : ZMod p) ^ ((p - 1) / 2) = 1`. -/
theorem even_mem_A_legendre_k_eq_one {k : ℤ} {n p : ℕ}
    (h2n : 2 ∣ n) (hn : n ∈ A k) (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n) :
    ((k : ℤ) : ZMod p) ^ ((p - 1) / 2) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, rfl⟩ := h2n
  have hpdvd : (p : ℤ) ∣ (2 : ℤ) ^ (2 * m) - k := (Int.natCast_dvd_natCast.mpr hpn).trans hn.2
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hpdvd
  push_cast at hz
  have hk_sq : (k : ZMod p) = ((2 : ZMod p) ^ m) ^ 2 := by
    rw [← pow_mul, mul_comm m 2]
    exact (sub_eq_zero.mp hz).symm
  have h2ne0 : (2 : ZMod p) ≠ 0 := fun h0 => hp2 (by
    have hh := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h0)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh)
  have hbase_ne0 : (2 : ZMod p) ^ m ≠ 0 := pow_ne_zero m h2ne0
  have hp_sub : 2 * ((p - 1) / 2) = p - 1 := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two hp2
    omega
  rw [hk_sq, ← pow_mul, hp_sub]
  exact ZMod.pow_card_sub_one_eq_one hbase_ne0

/-! ## 3. Track D: Carmichael Generalization & Anti-Circularity Equivalence -/

/-- Generalization of `finite_carmichael_alignment_s_one` to EVERY fixed `s : ℕ` with `k ≠ 2^s`. -/
theorem finite_carmichael_alignment_fixed_s {k : ℤ} {s : ℕ} (hk : k ≠ (2 : ℤ) ^ s) :
    { n : ℕ | Odd n ∧ (n : ℤ) ∣ (2 : ℤ) ^ s - k }.Finite := by
  refine (Set.finite_Iic ((2 : ℤ) ^ s - k).natAbs).subset ?_
  intro n ⟨_, hdvd⟩
  change n ≤ ((2 : ℤ) ^ s - k).natAbs
  have hne : (2 : ℤ) ^ s - k ≠ 0 := sub_ne_zero.mpr hk.symm
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natCast_dvd.mp (by simpa using hdvd))

/-- Existential Carmichael alignment over `s` collapses exactly to `n ∈ A k` for odd `n`. -/
theorem exists_aligned_s_iff_mem_A {k : ℤ} {n : ℕ} (hn_odd : Odd n) :
    (∃ s : ℕ, (n : ℤ) ∣ (2 : ℤ) ^ s - k ∧
      ∀ p e : ℕ, p.Prime → p ≠ 2 → 1 ≤ e → p ^ e ∣ n →
        orderOf (2 : ZMod (p ^ e)) ∣ Int.natAbs ((n : ℤ) - s)) ↔ n ∈ A k := by
  constructor
  · rintro ⟨s, hdvd, hcar⟩
    exact carmichael_alignment_mem_A hn_odd hdvd hcar
  · intro hnA
    refine ⟨n, by simpa using hnA.2, fun p e _ _ _ _ => ?_⟩
    simp

/-! ## 4. Track F: Independent `p`-adic Teichmüller Cap & Gap Witness `k = 21` -/

/-- **Independent `p`-adic Teichmüller Valuation Cap (Track F):**
Derived directly from `φ(p^e) = p^{e-1}(p - 1)` without `outsideOrderIndex` or `A k`:
if `p` is an odd prime, `1 ≤ e`, `p ^ e ∣ n`, and `p ^ e ∣ 2 ^ n - k`, then
`p ^ e ∣ k ^ (p - 1) - 1`. -/
theorem padic_teichmuller_prime_pow_cap {k : ℤ} {n p e : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) (hpen : p ^ e ∣ n)
    (hpek : ((p ^ e : ℕ) : ℤ) ∣ (2 : ℤ) ^ n - k) :
    ((p ^ e : ℕ) : ℤ) ∣ k ^ (p - 1) - 1 := by
  obtain ⟨m, rfl⟩ := hpen
  have hcop : Nat.Coprime 2 (p ^ e) := by
    refine Nat.Coprime.pow_right e ?_
    exact Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  have heul : 2 ^ (p ^ (e - 1) * (p - 1)) ≡ 1 [MOD p ^ e] := by
    have h := Nat.ModEq.pow_totient hcop
    rwa [Nat.totient_prime_pow hp he] at h
  have heulZ : (2 : ℤ) ^ (p ^ (e - 1) * (p - 1)) ≡ 1 [ZMOD ((p ^ e : ℕ) : ℤ)] := by
    exact_mod_cast heul
  have h2n_k : (2 : ℤ) ^ (p ^ e * m) ≡ k [ZMOD ((p ^ e : ℕ) : ℤ)] :=
    (Int.modEq_iff_dvd.mpr hpek).symm
  have hk_pow : k ^ (p - 1) ≡ ((2 : ℤ) ^ (p ^ e * m)) ^ (p - 1) [ZMOD ((p ^ e : ℕ) : ℤ)] :=
    h2n_k.symm.pow (p - 1)
  have hexp : p ^ e * m * (p - 1) = (p ^ (e - 1) * (p - 1)) * (p * m) := by
    have hpe_split : p ^ e = p ^ (e - 1) * p := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
    rw [hpe_split]
    ring
  have h2_pow_one : ((2 : ℤ) ^ (p ^ e * m)) ^ (p - 1) ≡ 1 [ZMOD ((p ^ e : ℕ) : ℤ)] := by
    rw [← pow_mul, hexp, pow_mul]
    simpa using heulZ.pow (p * m)
  exact (hk_pow.trans h2_pow_one).symm.dvd

/-- **Second Nontrivial Witness in Gap Case `k = 21`:**
Discovered via Phase 8 reciprocal-pair search (`1069 * 2971 = 3175999 ∈ A 21`),
upgrading `k = 21` (`2 - 21 = -19`) beyond its single witness `19 ≤ 300,000`. -/
theorem gap_twenty_one_second_witness :
    19 ∈ A 21 ∧ 3175999 ∈ A 21 ∧ (19 : ℕ) ≠ 3175999 := by
  refine ⟨⟨by decide, by decide⟩, ?_, by decide⟩
  have hp : Nat.Prime 1069 := by norm_num
  have hq : Nat.Prime 2971 := by norm_num
  have hne : (1069 : ℕ) ≠ 2971 := by decide
  have hqdvd : ((2971 : ℕ) : ℤ) ∣ (2 : ℤ) ^ 1069 - 21 := by
    have p8 : (2 : ZMod 2971) ^ 8 = 256 := by decide
    have p16 : (2 : ZMod 2971) ^ 16 = 174 := by
      rw [show (16 : ℕ) = 8 * 2 by norm_num, pow_mul, p8]; decide
    have p32 : (2 : ZMod 2971) ^ 32 = 566 := by
      rw [show (32 : ℕ) = 16 * 2 by norm_num, pow_mul, p16]; decide
    have p64 : (2 : ZMod 2971) ^ 64 = 2459 := by
      rw [show (64 : ℕ) = 32 * 2 by norm_num, pow_mul, p32]; decide
    have p128 : (2 : ZMod 2971) ^ 128 = 696 := by
      rw [show (128 : ℕ) = 64 * 2 by norm_num, pow_mul, p64]; decide
    have p256 : (2 : ZMod 2971) ^ 256 = 143 := by
      rw [show (256 : ℕ) = 128 * 2 by norm_num, pow_mul, p128]; decide
    have p512 : (2 : ZMod 2971) ^ 512 = 2623 := by
      rw [show (512 : ℕ) = 256 * 2 by norm_num, pow_mul, p256]; decide
    have p1024 : (2 : ZMod 2971) ^ 1024 = 2264 := by
      rw [show (1024 : ℕ) = 512 * 2 by norm_num, pow_mul, p512]; decide
    have hpow : (2 : ZMod 2971) ^ 1069 = 21 := by
      rw [show (1069 : ℕ) = 1024 + (32 + (8 + (4 + 1))) by norm_num,
        pow_add, pow_add, pow_add, pow_add, p1024, p32, p8]
      decide
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]
    simpa [sub_eq_zero] using hpow
  have hpdvd : ((1069 : ℕ) : ℤ) ∣ (2 : ℤ) ^ 2971 - 21 := by
    have p8 : (2 : ZMod 1069) ^ 8 = 256 := by decide
    have p16 : (2 : ZMod 1069) ^ 16 = 327 := by
      rw [show (16 : ℕ) = 8 * 2 by norm_num, pow_mul, p8]; decide
    have p32 : (2 : ZMod 1069) ^ 32 = 29 := by
      rw [show (32 : ℕ) = 16 * 2 by norm_num, pow_mul, p16]; decide
    have p64 : (2 : ZMod 1069) ^ 64 = 841 := by
      rw [show (64 : ℕ) = 32 * 2 by norm_num, pow_mul, p32]; decide
    have p128 : (2 : ZMod 1069) ^ 128 = 672 := by
      rw [show (128 : ℕ) = 64 * 2 by norm_num, pow_mul, p64]; decide
    have p256 : (2 : ZMod 1069) ^ 256 = 466 := by
      rw [show (256 : ℕ) = 128 * 2 by norm_num, pow_mul, p128]; decide
    have p512 : (2 : ZMod 1069) ^ 512 = 149 := by
      rw [show (512 : ℕ) = 256 * 2 by norm_num, pow_mul, p256]; decide
    have p1024 : (2 : ZMod 1069) ^ 1024 = 821 := by
      rw [show (1024 : ℕ) = 512 * 2 by norm_num, pow_mul, p512]; decide
    have p2048 : (2 : ZMod 1069) ^ 2048 = 571 := by
      rw [show (2048 : ℕ) = 1024 * 2 by norm_num, pow_mul, p1024]; decide
    have hpow : (2 : ZMod 1069) ^ 2971 = 21 := by
      rw [show (2971 : ℕ) = 2048 + (512 + (256 + (128 + (16 + (8 + (2 + 1)))))) by norm_num,
        pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add,
        p2048, p512, p256, p128, p16, p8]
      decide
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]
    simpa [sub_eq_zero] using hpow
  simpa [show 1069 * 2971 = 3175999 by norm_num] using
    trackF_pair_mem_A hp hq hne hqdvd hpdvd

end ProofGen.Erdos479
