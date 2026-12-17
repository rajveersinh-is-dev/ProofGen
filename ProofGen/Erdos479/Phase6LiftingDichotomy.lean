module

public import ProofGen.Erdos479.OrderLiftingAndShift
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Erdős Problem 479: Phase 6 — Lifting Dichotomy Collapse & Local Obstructions

This module formalizes Phase 6 Research Tracks A & E theorems:

1. **Exact Collapse of the Phase 5 Lifting Dichotomy:**
   - `lcm_div_gcd_eq`: exact primewise valuation identity
     `s.lcm (fun i => a i / gcd (a i) n) = s.lcm a / gcd (s.lcm a) n`.
   - `orderOf_k_mod_oddPart_eq_outsideOrderIndex`: for EVERY `n ∈ A k`,
     `orderOf (k : ZMod (oddPart n)) = outsideOrderIndex n`.
   - `oddPart_dvd_k_pow_outsideOrderIndex_sub_one`: `((oddPart n : ℕ) : ℤ) ∣ k ^ outsideOrderIndex n - 1`.
   - `finite_mem_A_of_outsideOrderIndex_le`: for `k ∉ {-1, 0, 1}` and any `B`,
     `{n ∈ A k | outsideOrderIndex n ≤ B}.Finite`.
   - `infinite_A_iff_unbounded_outsideOrderIndex`: for `k ∉ {-1, 0, 1}`,
     `(A k).Infinite ↔ ∀ B, ∃ n ∈ A k, B < outsideOrderIndex n`, eliminating the
     `wieferichOrderPrimes` disjunct from Phase 5's dichotomy.
2. **Exact Prime-Power Order Formula & `W_k^*` Counterexample:**
   - `orderOf_two_mod_prime_pow`: exact LTE order formula for `2` modulo `p ^ e`.
   - `wieferichOrderPrimes_487_mem_and_not_dvd_mem_A_ten`: `487 ∈ W_{10}^*` yet `∀ n ∈ A 10, ¬ 487 ∣ n`.
3. **Single-Prime Boosting Termination, Odd-`k` Parity Exclusion & Prime-Power `X(n)` Formula:**
   - `single_prime_exponent_le_factorization`: `q ^ e ∣ n ∈ A k → e ≤ v_q(k^(ord_q k) - 1)`.
   - `odd_prime_not_dvd_mem_A_of_v2_ord_ne`: for odd `k`, `v_2(ord_p k) ≠ v_2(ord_p 2) → ∀ n ∈ A k, ¬ p ∣ n`.
   - `prime_pow_outsideOrderIndex_eq`: exact reparameterization of `outsideOrderIndex n` for `k = ℓ ^ a`.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. Exact Identity `orderOf (k : ZMod (oddPart n)) = outsideOrderIndex n` -/

private lemma nat_factorization_lcm_eq_sup {a b p : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hp : p.Prime) :
    (Nat.lcm a b).factorization p = max (a.factorization p) (b.factorization p) := by
  apply le_antisymm
  · let m := max (a.factorization p) (b.factorization p)
    let a' := a / p ^ a.factorization p
    let b' := b / p ^ b.factorization p
    have ha_eq : p ^ a.factorization p * a' = a := Nat.mul_div_cancel' (Nat.ordProj_dvd a p)
    have hb_eq : p ^ b.factorization p * b' = b := Nat.mul_div_cancel' (Nat.ordProj_dvd b p)
    have ha'_not : ¬ p ∣ a' := Nat.not_dvd_ordCompl hp ha
    have hb'_not : ¬ p ∣ b' := Nat.not_dvd_ordCompl hp hb
    have ha_dvd : a ∣ p ^ m * (a' * b') := by
      have h1 : p ^ a.factorization p ∣ p ^ m := Nat.pow_dvd_pow p (le_max_left _ _)
      have h2 : a' ∣ a' * b' := dvd_mul_right a' b'
      rw [← ha_eq]
      exact mul_dvd_mul h1 h2
    have hb_dvd : b ∣ p ^ m * (a' * b') := by
      have h1 : p ^ b.factorization p ∣ p ^ m := Nat.pow_dvd_pow p (le_max_right _ _)
      have h2 : b' ∣ a' * b' := dvd_mul_left b' a'
      rw [← hb_eq]
      exact mul_dvd_mul h1 h2
    have hlcm_dvd : Nat.lcm a b ∣ p ^ m * (a' * b') := Nat.lcm_dvd ha_dvd hb_dvd
    have ha'_pos : 0 < a' := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ha) (Nat.ordProj_dvd a p))
      (pow_pos hp.pos _)
    have hb'_pos : 0 < b' := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hb) (Nat.ordProj_dvd b p))
      (pow_pos hp.pos _)
    have hab'_not : ¬ p ∣ a' * b' := fun h => by
      rcases hp.dvd_mul.mp h with h1 | h2
      · exact ha'_not h1
      · exact hb'_not h2
    have hfac_ab' : (a' * b').factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hab'_not
    have hpm_ne0 : p ^ m ≠ 0 := pow_ne_zero m hp.ne_zero
    have hle := (Nat.factorization_le_iff_dvd (Nat.lcm_ne_zero ha hb)
      (Nat.mul_ne_zero hpm_ne0 (Nat.mul_ne_zero ha'_pos.ne' hb'_pos.ne'))).mpr hlcm_dvd p
    rw [Nat.factorization_mul hpm_ne0 (Nat.mul_ne_zero ha'_pos.ne' hb'_pos.ne'),
      Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      hp.factorization_self, mul_one, hfac_ab', add_zero] at hle
    exact hle
  · refine max_le ?_ ?_
    · exact (Nat.factorization_le_iff_dvd ha (Nat.lcm_ne_zero ha hb)).mpr (Nat.dvd_lcm_left a b) p
    · exact (Nat.factorization_le_iff_dvd hb (Nat.lcm_ne_zero ha hb)).mpr (Nat.dvd_lcm_right a b) p

private lemma nat_factorization_gcd_eq_inf {a b p : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hp : p.Prime) :
    (Nat.gcd a b).factorization p = min (a.factorization p) (b.factorization p) := by
  have hg : Nat.gcd a b ≠ 0 := Nat.gcd_ne_zero_left ha
  apply le_antisymm
  · refine le_min ?_ ?_
    · exact (Nat.factorization_le_iff_dvd hg ha).mpr (Nat.gcd_dvd_left a b) p
    · exact (Nat.factorization_le_iff_dvd hg hb).mpr (Nat.gcd_dvd_right a b) p
  · rw [← Nat.Prime.pow_dvd_iff_le_factorization hp hg]
    exact Nat.dvd_gcd
      ((Nat.pow_dvd_pow p (min_le_left _ _)).trans (Nat.ordProj_dvd a p))
      ((Nat.pow_dvd_pow p (min_le_right _ _)).trans (Nat.ordProj_dvd b p))

private lemma nat_factorization_div_gcd {a n p : ℕ} (ha : a ≠ 0) (hn : n ≠ 0) (hp : p.Prime) :
    (a / Nat.gcd a n).factorization p = a.factorization p - min (a.factorization p) (n.factorization p) := by
  have hg : Nat.gcd a n ≠ 0 := Nat.gcd_ne_zero_left ha
  have hdvd : Nat.gcd a n ∣ a := Nat.gcd_dvd_left a n
  have hdiv_ne : a / Nat.gcd a n ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hdvd)
    (Nat.pos_of_ne_zero hg)).ne'
  have hmul : (a / Nat.gcd a n) * Nat.gcd a n = a := Nat.div_mul_cancel hdvd
  have hfac : a.factorization p = (a / Nat.gcd a n).factorization p + (Nat.gcd a n).factorization p := by
    conv_lhs => rw [← hmul]
    rw [Nat.factorization_mul hdiv_ne hg, Finsupp.add_apply]
  rw [nat_factorization_gcd_eq_inf ha hn hp] at hfac
  omega

private lemma nat_lcm_div_gcd_pair {a b n : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hn : n ≠ 0) :
    Nat.lcm (a / Nat.gcd a n) (b / Nat.gcd b n) = Nat.lcm a b / Nat.gcd (Nat.lcm a b) n := by
  have ha' : a / Nat.gcd a n ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ha) (Nat.gcd_dvd_left a n))
      (Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero ha))).ne'
  have hb' : b / Nat.gcd b n ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hb) (Nat.gcd_dvd_left b n))
      (Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero hb))).ne'
  have hab : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
  have hab' : Nat.lcm a b / Nat.gcd (Nat.lcm a b) n ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hab) (Nat.gcd_dvd_left _ n))
      (Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero hab))).ne'
  apply Nat.eq_of_factorization_eq (Nat.lcm_ne_zero ha' hb') hab'
  intro p
  by_cases hp : p.Prime
  · rw [nat_factorization_lcm_eq_sup ha' hb' hp, nat_factorization_div_gcd ha hn hp,
      nat_factorization_div_gcd hb hn hp, nat_factorization_div_gcd hab hn hp,
      nat_factorization_lcm_eq_sup ha hb hp]
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Exact LCM/GCD distribution identity:
`s.lcm (fun i => a i / Nat.gcd (a i) n) = s.lcm a / Nat.gcd (s.lcm a) n`. -/
theorem lcm_div_gcd_eq {ι : Type*} (s : Finset ι) (a : ι → ℕ) (n : ℕ)
    (hn : n ≠ 0) (ha : ∀ i ∈ s, a i ≠ 0) :
    s.lcm (fun i => a i / Nat.gcd (a i) n) = s.lcm a / Nat.gcd (s.lcm a) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    have hx0 : a x ≠ 0 := ha x (Finset.mem_insert_self x t)
    have ht0 : ∀ i ∈ t, a i ≠ 0 := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hlcm_t : t.lcm a ≠ 0 := by
      intro h0
      rw [Finset.lcm_eq_zero_iff] at h0
      rcases h0 with ⟨i, hi, hi0⟩
      exact ht0 i hi hi0
    rw [Finset.lcm_insert, Finset.lcm_insert, ih ht0]
    exact nat_lcm_div_gcd_pair hx0 hlcm_t hn

/-- Per-prime order-of-`k` formula for every odd prime `p ∣ n ∈ A k`. -/
theorem orderOf_k_mod_prime_of_mem_A {k : ℤ} {n p : ℕ}
    (hn : n ∈ A k) (hp : p.Prime) (_hp2 : p ≠ 2) (hpn : p ∣ n) :
    orderOf (k : ZMod p) = orderOf (2 : ZMod p) / Nat.gcd (orderOf (2 : ZMod p)) n := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_dvd : (p : ℤ) ∣ (2 : ℤ) ^ n - k := (Int.natCast_dvd_natCast.mpr hpn).trans hn.2
  have h2n_k : (2 : ZMod p) ^ n = (k : ZMod p) := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hp_dvd
    push_cast at hz
    exact sub_eq_zero.mp hz
  rw [← h2n_k]
  exact orderOf_pow' (2 : ZMod p) hn.1.ne'

private lemma orderOf_two_mod_prime_pos {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    0 < orderOf (2 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne0 : (2 : ZMod p) ≠ 0 := fun h0 => hp2 (by
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h0)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  obtain ⟨u, hu⟩ := Ne.isUnit h2ne0
  simpa [← hu, orderOf_units] using orderOf_pos u

/-- **Exact Collapse Identity (Track A):**
For EVERY `k : ℤ` and EVERY `n ∈ A k`,
`orderOf (k : ZMod (oddPart n)) = outsideOrderIndex n`. -/
theorem orderOf_k_mod_oddPart_eq_outsideOrderIndex {k : ℤ} {n : ℕ} (hn : n ∈ A k) :
    orderOf (k : ZMod (oddPart n)) = outsideOrderIndex n := by
  have ho_pos : 0 < oddPart n := oddPart_pos hn.1
  have : NeZero (oddPart n) := ⟨ho_pos.ne'⟩
  by_cases ho1 : oddPart n = 1
  · have hemp : oddPrimeSupport n = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hp_pf := (mem_oddPrimeSupport.mp hp).1
      have hp_pr := Nat.prime_of_mem_primeFactors hp_pf
      have hp2 := (mem_oddPrimeSupport.mp hp).2
      have hcop : Nat.Coprime (2 ^ n.factorization 2) p :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
          hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_pr).mp h).symm).pow_left _
      have hpo : p ∣ oddPart n :=
        hcop.symm.dvd_of_dvd_mul_left (by rw [two_pow_mul_oddPart]; exact Nat.dvd_of_mem_primeFactors hp_pf)
      rw [ho1] at hpo
      exact hp_pr.not_dvd_one hpo
    have hsub : Subsingleton (ZMod (oddPart n)) := by
      rw [ho1]; infer_instance
    have h1 : (k : ZMod (oddPart n)) = 1 := Subsingleton.elim _ _
    simp [outsideOrderIndex, oddPrimeOrderLcm, hemp, h1]
  · let L := (oddPrimeSupport n).lcm (fun p => orderOf (k : ZMod p))
    have hord_eq_L : orderOf (k : ZMod (oddPart n)) = L := by
      apply Nat.dvd_antisymm
      · rw [orderOf_dvd_iff_pow_eq_one]
        have hdvd_Z : ((oddPart n : ℕ) : ℤ) ∣ k ^ L - 1 := by
          have ho_pf : (oddPart n).primeFactors = oddPrimeSupport n := by
            ext p
            rw [mem_oddPrimeSupport, Nat.mem_primeFactors, Nat.mem_primeFactors]
            constructor
            · rintro ⟨hp, hpo, _⟩
              exact ⟨⟨hp, hpo.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2)), hn.1.ne'⟩,
                fun h => not_two_dvd_oddPart hn.1.ne' (h ▸ hpo)⟩
            · rintro ⟨⟨hp, hpn, _⟩, hp2⟩
              have hcop2p : Nat.Coprime (2 ^ n.factorization 2) p :=
                (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
                  hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm).pow_left _
              exact ⟨hp, hcop2p.symm.dvd_of_dvd_mul_left (by rw [two_pow_mul_oddPart]; exact hpn),
                ho_pos.ne'⟩
          have ho_prod : oddPart n =
              ∏ p ∈ oddPrimeSupport n, p ^ (oddPart n).factorization p := by
            rw [← ho_pf]
            exact Nat.prod_primeFactors_pow_factorization ho_pos.ne'
          have hprod_dvd : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
              (∀ p ∈ P, ((p ^ (oddPart n).factorization p : ℕ) : ℤ) ∣ k ^ L - 1) →
              ((∏ p ∈ P, p ^ (oddPart n).factorization p : ℕ) : ℤ) ∣ k ^ L - 1 := by
            intro P
            induction P using Finset.induction_on with
            | empty => intro _ _; simp
            | @insert r s hrs ih =>
              intro hPr hall
              have hr := hPr r (Finset.mem_insert_self r s)
              have hs : ∀ p ∈ s, p.Prime := fun p hp => hPr p (Finset.mem_insert_of_mem hp)
              have hcop : Nat.Coprime (r ^ (oddPart n).factorization r)
                  (∏ p ∈ s, p ^ (oddPart n).factorization p) := by
                refine Nat.Coprime.prod_right fun p hp => ?_
                have hne : r ≠ p := by rintro rfl; exact hrs hp
                exact ((Nat.coprime_primes hr (hs p hp)).mpr hne).pow _ _
              rw [Finset.prod_insert hrs, Nat.cast_mul]
              exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd
                (hall r (Finset.mem_insert_self r s))
                (ih hs fun p hp => hall p (Finset.mem_insert_of_mem hp))
          rw [ho_prod]
          refine hprod_dvd (oddPrimeSupport n)
            (fun p hp => Nat.prime_of_mem_primeFactors (mem_oddPrimeSupport.mp hp).1) fun p hp => ?_
          have hp_pf := (mem_oddPrimeSupport.mp hp).1
          have hp_pr := Nat.prime_of_mem_primeFactors hp_pf
          have hp2 := (mem_oddPrimeSupport.mp hp).2
          have hfac_eq : (oddPart n).factorization p = n.factorization p := by
            have hmul := two_pow_mul_oddPart (n := n)
            conv_rhs => rw [← hmul]
            rw [Nat.factorization_mul (by positivity) ho_pos.ne', Finsupp.add_apply,
              Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
              Nat.Prime.factorization Nat.prime_two]
            simp [hp2]
          have he_pos : 1 ≤ n.factorization p :=
            Nat.Prime.factorization_pos_of_dvd hp_pr hn.1.ne' (Nat.dvd_of_mem_primeFactors hp_pf)
          have hpe_n : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
          have hpe_dvd_k := odd_prime_pow_dvd_k_pow_orderOf_sub_one hp_pr hp2 he_pos hpe_n hn
          have hord_dvd_L : orderOf (k : ZMod p) ∣ L := Finset.dvd_lcm hp
          obtain ⟨t, ht⟩ := hord_dvd_L
          have hpow_dvd : ((p ^ n.factorization p : ℕ) : ℤ) ∣ k ^ L - 1 := by
            have hmod : k ^ orderOf (k : ZMod p) ≡ 1 [ZMOD ((p ^ n.factorization p : ℕ) : ℤ)] :=
              Int.ModEq.symm (Int.modEq_iff_dvd.mpr hpe_dvd_k)
            have hpow := hmod.pow t
            rw [one_pow, ← pow_mul, ← ht] at hpow
            exact hpow.symm.dvd
          rw [hfac_eq]
          exact hpow_dvd
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (oddPart n)).2 hdvd_Z
        push_cast at hz
        exact sub_eq_zero.mp hz
      · refine Finset.lcm_dvd fun p hp => ?_
        have hp_pf := (mem_oddPrimeSupport.mp hp).1
        have hp_pr := Nat.prime_of_mem_primeFactors hp_pf
        have hp2 := (mem_oddPrimeSupport.mp hp).2
        have hcop2p : Nat.Coprime (2 ^ n.factorization 2) p :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
            hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_pr).mp h).symm).pow_left _
        have hpo : p ∣ oddPart n :=
          hcop2p.symm.dvd_of_dvd_mul_left (by rw [two_pow_mul_oddPart]; exact Nat.dvd_of_mem_primeFactors hp_pf)
        have : Fact p.Prime := ⟨hp_pr⟩
        let φ := ZMod.castHom hpo (ZMod p)
        rw [orderOf_dvd_iff_pow_eq_one]
        have h1 : (k : ZMod (oddPart n)) ^ orderOf (k : ZMod (oddPart n)) = 1 := pow_orderOf_eq_one _
        have h2 : φ ((k : ZMod (oddPart n)) ^ orderOf (k : ZMod (oddPart n))) = φ 1 := by rw [h1]
        rw [map_pow, map_one, map_intCast] at h2
        exact h2
    have hL_eq : L = outsideOrderIndex n := by
      have hcon : ∀ p ∈ oddPrimeSupport n,
          orderOf (k : ZMod p) = orderOf (2 : ZMod p) / Nat.gcd (orderOf (2 : ZMod p)) n := by
        intro p hp
        have hp_pf := (mem_oddPrimeSupport.mp hp).1
        exact orderOf_k_mod_prime_of_mem_A hn (Nat.prime_of_mem_primeFactors hp_pf)
          (mem_oddPrimeSupport.mp hp).2 (Nat.dvd_of_mem_primeFactors hp_pf)
      rw [show L = (oddPrimeSupport n).lcm (fun p => orderOf (k : ZMod p)) from rfl,
        Finset.lcm_congr rfl hcon]
      unfold outsideOrderIndex oddPrimeOrderLcm
      exact lcm_div_gcd_eq (oddPrimeSupport n) (fun p => orderOf (2 : ZMod p)) n hn.1.ne'
        fun p hp => (orderOf_two_mod_prime_pos
          (Nat.prime_of_mem_primeFactors (mem_oddPrimeSupport.mp hp).1)
          (mem_oddPrimeSupport.mp hp).2).ne'
    exact hord_eq_L.trans hL_eq

/-- For every `n ∈ A k`, `((oddPart n : ℕ) : ℤ) ∣ k ^ outsideOrderIndex n - 1`. -/
theorem oddPart_dvd_k_pow_outsideOrderIndex_sub_one {k : ℤ} {n : ℕ} (hn : n ∈ A k) :
    ((oddPart n : ℕ) : ℤ) ∣ k ^ outsideOrderIndex n - 1 := by
  have ho_pos : 0 < oddPart n := oddPart_pos hn.1
  have : NeZero (oddPart n) := ⟨ho_pos.ne'⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [← orderOf_k_mod_oddPart_eq_outsideOrderIndex hn, pow_orderOf_eq_one, sub_self]

/-- For `k ∉ {-1, 0, 1}` and ANY `B : ℕ`, `{n ∈ A k | outsideOrderIndex n ≤ B}` is finite. -/
theorem finite_mem_A_of_outsideOrderIndex_le {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (B : ℕ) :
    { n : ℕ | n ∈ A k ∧ outsideOrderIndex n ≤ B }.Finite := by
  have hX_pos : ∀ n : ℕ, n ∈ A k → 0 < outsideOrderIndex n := by
    intro n hn
    have hL_pos := oddPrimeOrderLcm_pos hn.1
    exact Nat.div_pos (Nat.le_of_dvd hL_pos (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left n hL_pos)
  have hkC_ne : ∀ C : ℕ, 1 ≤ C → k ^ C - 1 ≠ 0 := by
    intro C hC h0
    have h1 : k ^ C = 1 := sub_eq_zero.mp h0
    have habs : k.natAbs ^ C = 1 := by rw [← Int.natAbs_pow, h1]; rfl
    have habs1 : k.natAbs = 1 := (Nat.pow_eq_one.mp habs).resolve_right (by omega)
    rcases Int.natAbs_eq k with hpos | hneg
    · exact hk1 (by omega)
    · exact hkm1 (by omega)
  let Mmax : ℕ := ∏ C ∈ Finset.Icc 1 B, (k ^ C - 1).natAbs
  have hMmax_pos : 0 < Mmax := Finset.prod_pos fun C hC =>
    Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (hkC_ne C (Finset.mem_Icc.mp hC).1))
  refine (Set.finite_Iic (k.natAbs * Mmax)).subset ?_
  intro n ⟨hn, hXB⟩
  change n ≤ k.natAbs * Mmax
  have h2_dvd_k : ((2 ^ n.factorization 2 : ℕ) : ℤ) ∣ k :=
    two_pow_dvd_k_of_mem_A hn (Nat.ordProj_dvd n 2)
  have h2_le : 2 ^ n.factorization 2 ≤ k.natAbs :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk0))
      (Int.natCast_dvd.mp (by simpa using h2_dvd_k))
  have ho_dvd : oddPart n ∣ (k ^ outsideOrderIndex n - 1).natAbs :=
    Int.natCast_dvd.mp (by simpa using oddPart_dvd_k_pow_outsideOrderIndex_sub_one hn)
  have hX_mem : outsideOrderIndex n ∈ Finset.Icc 1 B :=
    Finset.mem_Icc.mpr ⟨hX_pos n hn, hXB⟩
  have ho_dvd_M : oddPart n ∣ Mmax := ho_dvd.trans (Finset.dvd_prod_of_mem _ hX_mem)
  have ho_le : oddPart n ≤ Mmax := Nat.le_of_dvd hMmax_pos ho_dvd_M
  rw [← two_pow_mul_oddPart (n := n)]
  exact Nat.mul_le_mul h2_le ho_le

/-- **Collapsed Lifting Dichotomy (Track A):**
For `k ∉ {-1, 0, 1}`, `(A k).Infinite ↔ ∀ B : ℕ, ∃ n ∈ A k, B < outsideOrderIndex n`.
The `wieferichOrderPrimes` alternative of Phase 5 is completely eliminated. -/
theorem infinite_A_iff_unbounded_outsideOrderIndex {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) :
    (A k).Infinite ↔ ∀ B : ℕ, ∃ n ∈ A k, B < outsideOrderIndex n := by
  constructor
  · intro hinf B
    by_contra hno
    push Not at hno
    have hsub : A k ⊆ { n : ℕ | n ∈ A k ∧ outsideOrderIndex n ≤ B } :=
      fun n hn => ⟨hn, hno n hn⟩
    exact hinf ((finite_mem_A_of_outsideOrderIndex_le hk0 hk1 hkm1 B).subset hsub)
  · intro hunb
    refine Set.infinite_of_forall_exists_gt fun M => ?_
    let B := (Finset.Iic M).sup outsideOrderIndex
    obtain ⟨n, hn, hgt⟩ := hunb B
    refine ⟨n, hn, ?_⟩
    by_contra hle
    have hnM : n ∈ Finset.Iic M := Finset.mem_Iic.mpr (by omega)
    have hleB : outsideOrderIndex n ≤ B := Finset.le_sup hnM
    omega

/-! ## 2. Exact Prime-Power Order Formula & `487 ∈ W_{10}^*` Counterexample -/

private lemma two_pow_orderOf_fac_pos {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    1 ≤ (2 ^ orderOf (2 : ZMod p) - 1).factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  have hd_pos : 0 < orderOf (2 : ZMod p) := orderOf_two_mod_prime_pos hp hp2
  have hpow_ge2 : 2 ≤ 2 ^ orderOf (2 : ZMod p) := Nat.le_self_pow hd_pos.ne' 2
  have hsub_pos : 0 < 2 ^ orderOf (2 : ZMod p) - 1 := by omega
  have hpdvd : p ∣ 2 ^ orderOf (2 : ZMod p) - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega)]
    push_cast
    rw [pow_orderOf_eq_one, sub_self]
  exact Nat.Prime.factorization_pos_of_dvd hp hsub_pos.ne' hpdvd

private lemma int_modEq_prime_pow_of_lt {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    {a : ℤ} (h : a ≡ 1 [ZMOD ((p ^ k : ℕ) : ℤ)]) (hnot : ¬ a ≡ 1 [ZMOD ((p ^ (k + 1) : ℕ) : ℤ)]) :
    ∀ t : ℕ, a ^ (p ^ t) ≡ 1 [ZMOD ((p ^ (k + t) : ℕ) : ℤ)] ∧
      ¬ a ^ (p ^ t) ≡ 1 [ZMOD ((p ^ (k + t + 1) : ℕ) : ℤ)] := by
  intro t
  induction t with
  | zero => simpa using ⟨h, hnot⟩
  | succ t ih =>
    rcases ih with ⟨ih1, ihnot⟩
    have hdvd : ((p ^ (k + t) : ℕ) : ℤ) ∣ a ^ (p ^ t) - 1 := ih1.symm.dvd
    have hndvd : ¬ ((p ^ (k + t + 1) : ℕ) : ℤ) ∣ a ^ (p ^ t) - 1 := fun hd =>
      ihnot (Int.ModEq.symm (Int.modEq_iff_dvd.mpr hd))
    obtain ⟨c, hc⟩ := hdvd
    have hc_not_p : ¬ (p : ℤ) ∣ c := by
      rintro ⟨r, rfl⟩
      apply hndvd
      refine ⟨r, ?_⟩
      rw [hc, pow_succ]
      push_cast
      ring
    have ha_eq : a ^ (p ^ t) = 1 + ((p ^ (k + t) : ℕ) : ℤ) * c := by linarith
    have hexp : p ^ (t + 1) = p ^ t * p := pow_succ p t
    rw [hexp, pow_mul, ha_eq]
    have hsum : (1 + ((p ^ (k + t) : ℕ) : ℤ) * c) ^ p - 1 =
        (∑ i ∈ Finset.range p, (((p ^ (k + t) : ℕ) : ℤ) * c) ^ (p - i) * ↑(p.choose i)) := by
      rw [add_pow, Finset.sum_range_succ]
      simp only [one_pow, one_mul, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero]
      ring
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hsplit_top : ∑ i ∈ Finset.range p, (((p ^ (k + t) : ℕ) : ℤ) * c) ^ (p - i) * ↑(p.choose i) =
        (((p ^ (k + t) : ℕ) : ℤ) * c) * (p : ℤ) +
          ∑ i ∈ Finset.range (p - 1), (((p ^ (k + t) : ℕ) : ℤ) * c) ^ (p - i) * ↑(p.choose i) := by
      have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
      have hrange := Finset.sum_range_succ
        (fun i => (((p ^ (k + t) : ℕ) : ℤ) * c) ^ (p - i) * ↑(p.choose i)) (p - 1)
      rw [← hp1] at hrange
      rw [hrange]
      have hsub1 : p - (p - 1) = 1 := by omega
      have hch1 : p.choose (p - 1) = p := by
        conv_lhs => rw [hp1]
        simpa [Nat.sub_add_cancel hp.one_le] using Nat.choose_succ_self_right (p - 1)
      rw [hsub1, pow_one, hch1]
      ring
    have hrest_dvd : ((p ^ (k + (t + 1) + 1) : ℕ) : ℤ) ∣
        ∑ i ∈ Finset.range (p - 1), (((p ^ (k + t) : ℕ) : ℤ) * c) ^ (p - i) * ↑(p.choose i) := by
      refine Finset.dvd_sum fun i hi => ?_
      have hi_lt : i < p - 1 := Finset.mem_range.mp hi
      have h2_le : 2 ≤ p - i := by omega
      by_cases hi0 : i = 0
      · subst hi0
        simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, mul_pow]
        refine dvd_mul_of_dvd_left ?_ _
        have hkt_ge1 : 1 ≤ k + t := by omega
        have hmul_le : (k + t) * 3 ≤ (k + t) * p := Nat.mul_le_mul_left (k + t) hp3
        have hp_le : k + (t + 1) + 1 ≤ (k + t) * p := by omega
        rw [← Nat.cast_pow]
        exact Int.natCast_dvd_natCast.mpr (by rw [← pow_mul]; exact Nat.pow_dvd_pow p hp_le)
      · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
        have hch : p ∣ p.choose i := hp.dvd_choose_self hi_pos.ne' (by omega)
        have hterm1 : ((p ^ (2 * (k + t)) : ℕ) : ℤ) ∣ (((p ^ (k + t) : ℕ) : ℤ) * c) ^ (p - i) := by
          rw [mul_pow]
          refine dvd_mul_of_dvd_left ?_ _
          rw [← Nat.cast_pow]
          exact Int.natCast_dvd_natCast.mpr (by
            rw [← pow_mul]
            exact Nat.pow_dvd_pow p (by nlinarith))
        have hmul_dvd : ((p ^ (2 * (k + t) + 1) : ℕ) : ℤ) ∣
            (((p ^ (k + t) : ℕ) : ℤ) * c) ^ (p - i) * ↑(p.choose i) := by
          rw [pow_succ, Nat.cast_mul]
          exact mul_dvd_mul hterm1 (Int.natCast_dvd_natCast.mpr hch)
        have hle_exp : k + (t + 1) + 1 ≤ 2 * (k + t) + 1 := by omega
        exact (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hle_exp)).trans hmul_dvd
    have hmain_dvd : ((p ^ (k + (t + 1)) : ℕ) : ℤ) ∣ (((p ^ (k + t) : ℕ) : ℤ) * c) * (p : ℤ) := by
      rw [show k + (t + 1) = (k + t) + 1 by omega, pow_succ, Nat.cast_mul]
      refine ⟨c, ?_⟩
      ring
    have hkt2_dvd : ((p ^ (k + (t + 1)) : ℕ) : ℤ) ∣ ((p ^ (k + (t + 1) + 1) : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p (by omega))
    constructor
    · refine Int.ModEq.symm (Int.modEq_iff_dvd.mpr ?_)
      rw [hsum, hsplit_top]
      exact dvd_add hmain_dvd (hkt2_dvd.trans hrest_dvd)
    · intro hbad
      have hbad_dvd : ((p ^ (k + (t + 1) + 1) : ℕ) : ℤ) ∣
          (1 + ((p ^ (k + t) : ℕ) : ℤ) * c) ^ p - 1 := hbad.symm.dvd
      rw [hsum, hsplit_top] at hbad_dvd
      have htop_dvd : ((p ^ (k + (t + 1) + 1) : ℕ) : ℤ) ∣ (((p ^ (k + t) : ℕ) : ℤ) * c) * (p : ℤ) :=
        (dvd_add_left hrest_dvd).mp hbad_dvd
      rw [show k + (t + 1) + 1 = (k + t + 1) + 1 by omega, pow_succ, pow_succ] at htop_dvd
      have hmul_eq : (((p ^ (k + t) : ℕ) : ℤ) * c) * (p : ℤ) =
          (((p ^ (k + t) * p : ℕ) : ℤ) * c) := by push_cast; ring
      rw [hmul_eq, Nat.cast_mul, show p ^ (k + t) * p = p ^ (k + t + 1) by rw [pow_succ]] at htop_dvd
      have hp_posZ : ((p ^ (k + t + 1) : ℕ) : ℤ) ≠ 0 := by positivity
      have hsub := Int.dvd_of_mul_dvd_mul_left hp_posZ (by
        simpa [Nat.cast_mul, mul_assoc] using htop_dvd)
      exact hc_not_p hsub

private lemma int_modEq_two_pow_orderOf_exact {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    let β := (2 ^ orderOf (2 : ZMod p) - 1).factorization p
    ∀ t : ℕ, (2 : ℤ) ^ (orderOf (2 : ZMod p) * p ^ t) ≡ 1 [ZMOD ((p ^ (β + t) : ℕ) : ℤ)] ∧
      ¬ (2 : ℤ) ^ (orderOf (2 : ZMod p) * p ^ t) ≡ 1 [ZMOD ((p ^ (β + t + 1) : ℕ) : ℤ)] := by
  intro β t
  have : Fact p.Prime := ⟨hp⟩
  let d := orderOf (2 : ZMod p)
  have hd_pos : 0 < d := orderOf_two_mod_prime_pos hp hp2
  have h2d_ge2 : 2 ≤ 2 ^ d := Nat.le_self_pow hd_pos.ne' 2
  have hsub_pos : 0 < 2 ^ d - 1 := by omega
  have hβ1 : 1 ≤ β := two_pow_orderOf_fac_pos hp hp2
  have hβ_dvd : p ^ β ∣ 2 ^ d - 1 := Nat.ordProj_dvd (2 ^ d - 1) p
  have hβ_ndvd : ¬ p ^ (β + 1) ∣ 2 ^ d - 1 := by
    intro h
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp hsub_pos.ne').mp h
    change β + 1 ≤ β at hle
    omega
  have hmod1 : (2 : ℤ) ^ d ≡ 1 [ZMOD ((p ^ β : ℕ) : ℤ)] := by
    refine Int.ModEq.symm (Int.modEq_iff_dvd.mpr ?_)
    have h1 := Int.natCast_dvd_natCast.mpr hβ_dvd
    rw [Nat.cast_sub (by omega)] at h1
    simpa using h1
  have hmod_not : ¬ (2 : ℤ) ^ d ≡ 1 [ZMOD ((p ^ (β + 1) : ℕ) : ℤ)] := by
    intro h
    apply hβ_ndvd
    have h1 : ((p ^ (β + 1) : ℕ) : ℤ) ∣ (2 : ℤ) ^ d - 1 := h.symm.dvd
    have h2 : ((p ^ (β + 1) : ℕ) : ℤ) ∣ ((2 ^ d - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega)]
      simpa using h1
    exact Int.natCast_dvd.mp h2
  simpa [pow_mul] using int_modEq_prime_pow_of_lt hp hp2 hβ1 hmod1 hmod_not t

/-- Exact LTE prime-power order formula for `2` modulo `p ^ e` (`p` odd prime, `1 ≤ e`):
`orderOf (2 : ZMod (p ^ e)) = orderOf (2 : ZMod p) * p ^ (e - (2 ^ orderOf (2 : ZMod p) - 1).factorization p)`. -/
theorem orderOf_two_mod_prime_pow {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    orderOf (2 : ZMod (p ^ e)) =
      orderOf (2 : ZMod p) * p ^ (e - (2 ^ orderOf (2 : ZMod p) - 1).factorization p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have : NeZero (p ^ e) := ⟨hpe_pos.ne'⟩
  let d := orderOf (2 : ZMod p)
  let β := (2 ^ d - 1).factorization p
  have hβ1 : 1 ≤ β := two_pow_orderOf_fac_pos hp hp2
  have hddvd : d ∣ orderOf (2 : ZMod (p ^ e)) := by
    rw [orderOf_dvd_iff_pow_eq_one]
    let φ := ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)
    have h1 : (2 : ZMod (p ^ e)) ^ orderOf (2 : ZMod (p ^ e)) = 1 := pow_orderOf_eq_one _
    have h2 : φ ((2 : ZMod (p ^ e)) ^ orderOf (2 : ZMod (p ^ e))) = φ 1 := by rw [h1]
    rw [map_pow, map_one, map_ofNat] at h2
    exact h2
  have hord_dvd_pe : orderOf (2 : ZMod (p ^ e)) ∣ d * p ^ (e - β) := by
    rw [orderOf_dvd_iff_pow_eq_one]
    have hmod := (int_modEq_two_pow_orderOf_exact hp hp2 (e - β)).1
    have hle : e ≤ β + (e - β) := by omega
    have hdvd_pe : ((p ^ e : ℕ) : ℤ) ∣ ((p ^ (β + (e - β)) : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hle)
    have hmod_e := hmod.of_dvd hdvd_pe
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ e)).2 hmod_e.symm.dvd
    push_cast at hz
    exact sub_eq_zero.mp hz
  by_cases heβ : e ≤ β
  · rw [Nat.sub_eq_zero_of_le heβ, pow_zero, mul_one] at hord_dvd_pe ⊢
    exact Nat.dvd_antisymm hord_dvd_pe hddvd
  · have hlt : β < e := by omega
    have hcop_d_p : Nat.Coprime d p :=
      (hp.coprime_iff_not_dvd.mpr fun hpd => by
        have h2ne0 : (2 : ZMod p) ≠ 0 := fun h0 => hp2 (by
          have := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h0)
          exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
        have hle := Nat.le_of_dvd (by have := hp.two_le; omega)
          (hpd.trans (ZMod.orderOf_dvd_card_sub_one h2ne0))
        have := hp.two_le
        omega).symm
    have hpe_dvd_ord : p ^ (e - β) ∣ orderOf (2 : ZMod (p ^ e)) := by
      by_contra hndvd
      obtain ⟨m, hm⟩ := hddvd
      have hm_dvd : m ∣ p ^ (e - β) := by
        have hd_pos : 0 < d := orderOf_two_mod_prime_pos hp hp2
        have hmul_dvd : d * m ∣ d * p ^ (e - β) := hm ▸ hord_dvd_pe
        exact (Nat.mul_dvd_mul_iff_left hd_pos).mp hmul_dvd
      obtain ⟨s, hs_le, hs_eq⟩ := (Nat.dvd_prime_pow hp).mp hm_dvd
      have hs_lt : s < e - β := by
        by_contra hge
        have heq : s = e - β := by omega
        apply hndvd
        rw [hm, hs_eq, heq]
        exact dvd_mul_left _ _
      have hmod_bad : (2 : ℤ) ^ (d * p ^ s) ≡ 1 [ZMOD ((p ^ e : ℕ) : ℤ)] := by
        refine Int.ModEq.symm (Int.modEq_iff_dvd.mpr ?_)
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [← hs_eq, ← hm, pow_orderOf_eq_one, sub_self]
      have hβs_le : β + s + 1 ≤ e := by omega
      have hmod_bad2 := hmod_bad.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hβs_le))
      exact (int_modEq_two_pow_orderOf_exact hp hp2 s).2 hmod_bad2
    have hcop_dp : Nat.Coprime d (p ^ (e - β)) := hcop_d_p.pow_right _
    exact Nat.dvd_antisymm hord_dvd_pe (hcop_dp.mul_dvd_of_dvd_of_dvd hddvd hpe_dvd_ord)

/-- Explicit `W_k^*` non-lifting witness (`p = 487`):
`487 ∈ wieferichOrderPrimes 10`, yet `487` divides NO element of `A 10` (because
`orderOf (2 : ZMod 487) = 243` while `(10 : ZMod 487) ^ 243 ≠ 1`). -/
theorem wieferichOrderPrimes_487_mem_and_not_dvd_mem_A_ten :
    487 ∈ wieferichOrderPrimes 10 ∧ ∀ n : ℕ, n ∈ A 10 → ¬ 487 ∣ n := by
  have h243 : (2 : ZMod 487) ^ 243 = 1 := by decide
  have hbad : (10 : ZMod 487) ^ 243 ≠ 1 := by decide
  have h162 : (10 : ZMod 487) ^ 162 ≠ 1 := by decide
  have hpow486 : (10 : ZMod 487) ^ 486 = 1 := by
    rw [show (486 : ℕ) = 243 + 243 by decide, pow_add]
    have h243_10 : (10 : ZMod 487) ^ 243 = -1 := by decide
    rw [h243_10]; norm_num
  have hpow486_sq : (((10 : ℤ) ^ 486 - 1 : ℤ) : ZMod (487 ^ 2)) = 0 := by
    have zmod_sq : ∀ (a b c : ℕ), (a * b) % (487 ^ 2) = c →
        ((a : ZMod (487 ^ 2)) * (b : ZMod (487 ^ 2))) = (c : ZMod (487 ^ 2)) := by
      intro a b c h
      calc ((a : ZMod (487 ^ 2)) * (b : ZMod (487 ^ 2)))
          = (((a * b : ℕ) : ZMod (487 ^ 2))) := by push_cast; rfl
        _ = (((a * b) % (487 ^ 2) : ℕ) : ZMod (487 ^ 2)) := by rw [ZMod.natCast_mod]
        _ = (c : ZMod (487 ^ 2)) := by rw [h]
    have p2 : (10 : ZMod (487 ^ 2)) ^ 2 = 100 := by norm_num
    have p4 : (10 : ZMod (487 ^ 2)) ^ 4 = 10000 := by
      change (10 : ZMod (487 ^ 2)) ^ (2 + 2) = 10000
      rw [pow_add, p2]
      simpa using zmod_sq 100 100 10000 (by norm_num)
    have p8 : (10 : ZMod (487 ^ 2)) ^ 8 = 151851 := by
      change (10 : ZMod (487 ^ 2)) ^ (4 + 4) = 151851
      rw [pow_add, p4]
      simpa using zmod_sq 10000 10000 151851 (by norm_num)
    have p16 : (10 : ZMod (487 ^ 2)) ^ 16 = 207345 := by
      change (10 : ZMod (487 ^ 2)) ^ (8 + 8) = 207345
      rw [pow_add, p8]
      simpa using zmod_sq 151851 151851 207345 (by norm_num)
    have p32 : (10 : ZMod (487 ^ 2)) ^ 32 = 87226 := by
      change (10 : ZMod (487 ^ 2)) ^ (16 + 16) = 87226
      rw [pow_add, p16]
      simpa using zmod_sq 207345 207345 87226 (by norm_num)
    have p64 : (10 : ZMod (487 ^ 2)) ^ 64 = 230725 := by
      change (10 : ZMod (487 ^ 2)) ^ (32 + 32) = 230725
      rw [pow_add, p32]
      simpa using zmod_sq 87226 87226 230725 (by norm_num)
    have p128 : (10 : ZMod (487 ^ 2)) ^ 128 = 20561 := by
      change (10 : ZMod (487 ^ 2)) ^ (64 + 64) = 20561
      rw [pow_add, p64]
      simpa using zmod_sq 230725 230725 20561 (by norm_num)
    have p256 : (10 : ZMod (487 ^ 2)) ^ 256 = 119563 := by
      change (10 : ZMod (487 ^ 2)) ^ (128 + 128) = 119563
      rw [pow_add, p128]
      simpa using zmod_sq 20561 20561 119563 (by norm_num)
    have p384 : (10 : ZMod (487 ^ 2)) ^ 384 = 78158 := by
      change (10 : ZMod (487 ^ 2)) ^ (256 + 128) = 78158
      rw [pow_add, p256, p128]
      simpa using zmod_sq 119563 20561 78158 (by norm_num)
    have p448 : (10 : ZMod (487 ^ 2)) ^ 448 = 96804 := by
      change (10 : ZMod (487 ^ 2)) ^ (384 + 64) = 96804
      rw [pow_add, p384, p64]
      simpa using zmod_sq 78158 230725 96804 (by norm_num)
    have p480 : (10 : ZMod (487 ^ 2)) ^ 480 = 134966 := by
      change (10 : ZMod (487 ^ 2)) ^ (448 + 32) = 134966
      rw [pow_add, p448, p32]
      simpa using zmod_sq 96804 87226 134966 (by norm_num)
    have p484 : (10 : ZMod (487 ^ 2)) ^ 484 = 168390 := by
      change (10 : ZMod (487 ^ 2)) ^ (480 + 4) = 168390
      rw [pow_add, p480, p4]
      simpa using zmod_sq 134966 10000 168390 (by norm_num)
    have h3 : (10 : ZMod (487 ^ 2)) ^ 486 = 1 := by
      change (10 : ZMod (487 ^ 2)) ^ (484 + 2) = 1
      rw [pow_add, p484, p2]
      simpa using zmod_sq 168390 100 1 (by norm_num)
    rw [Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_one, h3, sub_self]
  have hp : Nat.Prime 487 := by norm_num
  have hord10 : orderOf (10 : ZMod 487) = 486 := by
    have hdvd : orderOf (10 : ZMod 487) ∣ 486 := orderOf_dvd_iff_pow_eq_one.mpr hpow486
    have h486_eq : 486 = 2 * 3 ^ 5 := by norm_num
    by_contra hne
    obtain ⟨m, hm⟩ := hdvd
    have hm0 : m ≠ 0 := by
      intro hm0'
      rw [hm0', mul_zero] at hm
      exact absurd hm (by decide)
    have hm_ne1 : m ≠ 1 := by
      intro hm1'
      rw [hm1', mul_one] at hm
      exact hne hm.symm
    have hm1 : 1 < m := by omega
    let q := m.minFac
    have hq : q.Prime := Nat.minFac_prime hm1.ne'
    have hqm : q ∣ m := Nat.minFac_dvd m
    have hq486 : q ∣ 2 * 3 ^ 5 := hqm.trans ⟨orderOf (10 : ZMod 487), by rw [← h486_eq, mul_comm, hm]⟩
    have hq486' : q ∣ 486 := by simpa [h486_eq] using hq486
    have hq23 : q = 2 ∨ q = 3 := by
      rcases hq.dvd_mul.mp hq486 with hq2 | hq3
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow hq3))
    have hord_div : orderOf (10 : ZMod 487) ∣ 486 / q := by
      obtain ⟨r, hr⟩ := hqm
      refine ⟨r, ?_⟩
      have hmul : q * (486 / q) = q * (orderOf (10 : ZMod 487) * r) := by
        calc q * (486 / q) = 486 := Nat.mul_div_cancel' hq486'
          _ = orderOf (10 : ZMod 487) * (q * r) := by rw [← hr, ← hm]
          _ = q * (orderOf (10 : ZMod 487) * r) := by ring
      exact Nat.mul_left_cancel hq.pos hmul
    rcases hq23 with hq2_eq | hq3_eq
    · rw [hq2_eq] at hord_div
      exact hbad (orderOf_dvd_iff_pow_eq_one.mp hord_div)
    · rw [hq3_eq] at hord_div
      exact h162 (orderOf_dvd_iff_pow_eq_one.mp hord_div)
  have hw : 487 ∈ wieferichOrderPrimes 10 := by
    refine ⟨hp, by decide, by decide, ?_⟩
    change ((487 ^ 2 : ℕ) : ℤ) ∣ (10 : ℤ) ^ orderOf (10 : ZMod 487) - 1
    rw [hord10, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hpow486_sq
  refine ⟨hw, fun n hn h487 => ?_⟩
  have hdvd : (487 : ℤ) ∣ (2 : ℤ) ^ n - 10 :=
    (Int.natCast_dvd_natCast.mpr h487).trans hn.2
  have h2n_10 : (2 : ZMod 487) ^ n = 10 := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 487).2 hdvd
    push_cast at hz
    exact sub_eq_zero.mp hz
  have h10_243 : (10 : ZMod 487) ^ 243 = 1 := by
    rw [← h2n_10, ← pow_mul, mul_comm, pow_mul, h243, one_pow]
  exact hbad h10_243

/-! ## 3. Single-Prime Termination, Odd-`k` Parity Exclusion & Prime-Power `X(n)` Formula -/

/-- Single-prime boosting always terminates: if `k ∉ {-1, 0, 1}` and `q` is an odd prime
with `q ^ e ∣ n ∈ A k` (`1 ≤ e`), then `¬ (q : ℤ) ∣ k` and
`e ≤ (k ^ orderOf (k : ZMod q) - 1).natAbs.factorization q`. -/
theorem single_prime_exponent_le_factorization {k : ℤ} (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    {n q e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (he : 1 ≤ e) (hqe : q ^ e ∣ n) (hn : n ∈ A k) :
    ¬ (q : ℤ) ∣ k ∧ e ≤ (k ^ orderOf (k : ZMod q) - 1).natAbs.factorization q := by
  have hq_dvd_n : q ∣ n := (dvd_pow_self q (by omega)).trans hqe
  have hqk : ¬ (q : ℤ) ∣ k := fun h => not_dvd_of_mem_A_of_odd_prime_dvd_k hq hq2 h hn hq_dvd_n
  have : Fact q.Prime := ⟨hq⟩
  have hkne0 : (k : ZMod q) ≠ 0 := fun h0 => hqk ((ZMod.intCast_zmod_eq_zero_iff_dvd k q).1 h0)
  have hord_pos : 0 < orderOf (k : ZMod q) := by
    obtain ⟨u, hu⟩ := Ne.isUnit hkne0
    simpa [← hu, orderOf_units] using orderOf_pos u
  have hk_ne0 : k ^ orderOf (k : ZMod q) - 1 ≠ 0 := by
    intro h0
    have h1 : k ^ orderOf (k : ZMod q) = 1 := sub_eq_zero.mp h0
    have habs : k.natAbs ^ orderOf (k : ZMod q) = 1 := by rw [← Int.natAbs_pow, h1]; rfl
    have habs1 : k.natAbs = 1 := (Nat.pow_eq_one.mp habs).resolve_right hord_pos.ne'
    rcases Int.natAbs_eq k with hpos | hneg
    · exact hk1 (by omega)
    · exact hkm1 (by omega)
  have hdvd := odd_prime_pow_dvd_k_pow_orderOf_sub_one hq hq2 he hqe hn
  have hnat : q ^ e ∣ (k ^ orderOf (k : ZMod q) - 1).natAbs :=
    Int.natCast_dvd.mp (by simpa using hdvd)
  exact ⟨hqk, (Nat.Prime.pow_dvd_iff_le_factorization hq (Int.natAbs_ne_zero.mpr hk_ne0)).mp hnat⟩

/-- **Odd-`k` Parity Exclusion (Track F/E):**
If `k` is odd (`k % 2 = 1`) and `p` is an odd prime with
`(orderOf (k : ZMod p)).factorization 2 ≠ (orderOf (2 : ZMod p)).factorization 2`,
then `p` divides NO element of `A k` (generalizing `three_not_dvd_mem_A_of_mod_six_eq_one`). -/
theorem odd_prime_not_dvd_mem_A_of_v2_ord_ne {k : ℤ} (hkodd : k % 2 = 1) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2)
    (hv2 : (orderOf (k : ZMod p)).factorization 2 ≠ (orderOf (2 : ZMod p)).factorization 2) :
    ∀ n : ℕ, n ∈ A k → ¬ p ∣ n := by
  intro n hn hpn
  have hn_odd : Odd n := odd_of_mem_A_of_odd hkodd hn
  have hord := orderOf_k_mod_prime_of_mem_A hn hp hp2 hpn
  have hd_pos : 0 < orderOf (2 : ZMod p) := orderOf_two_mod_prime_pos hp hp2
  have hg_odd : ¬ 2 ∣ Nat.gcd (orderOf (2 : ZMod p)) n := by
    intro h2g
    have h2n : 2 ∣ n := h2g.trans (Nat.gcd_dvd_right _ _)
    obtain ⟨t, ht⟩ := hn_odd
    omega
  have hg_fac2 : (Nat.gcd (orderOf (2 : ZMod p)) n).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hg_odd
  have hg_pos : 0 < Nat.gcd (orderOf (2 : ZMod p)) n := Nat.gcd_pos_of_pos_left n hd_pos
  have he_pos : 0 < orderOf (k : ZMod p) := by
    rw [hord]
    exact Nat.div_pos (Nat.le_of_dvd hd_pos (Nat.gcd_dvd_left _ _)) hg_pos
  have hmul : orderOf (k : ZMod p) * Nat.gcd (orderOf (2 : ZMod p)) n = orderOf (2 : ZMod p) := by
    rw [hord]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hfac : (orderOf (2 : ZMod p)).factorization 2 =
      (orderOf (k : ZMod p)).factorization 2 +
        (Nat.gcd (orderOf (2 : ZMod p)) n).factorization 2 := by
    conv_lhs => rw [← hmul]
    rw [Nat.factorization_mul he_pos.ne' hg_pos.ne', Finsupp.add_apply]
  rw [hg_fac2, add_zero] at hfac
  exact hv2 hfac.symm

/-- Reparameterization of `outsideOrderIndex n` for positive prime-power parameter `k = ℓ ^ a`:
`outsideOrderIndex n = L_ℓ / gcd L_ℓ a` where `L_ℓ = (oddPrimeSupport n).lcm (fun q => orderOf (ℓ : ZMod q))`. -/
theorem prime_pow_outsideOrderIndex_eq {ℓ a n : ℕ} (hℓ : ℓ.Prime) (ha : 1 ≤ a)
    (hn : n ∈ A ((ℓ : ℤ) ^ a)) :
    outsideOrderIndex n =
      ((oddPrimeSupport n).lcm (fun q => orderOf ((ℓ : ℤ) : ZMod q))) /
        Nat.gcd ((oddPrimeSupport n).lcm (fun q => orderOf ((ℓ : ℤ) : ZMod q))) a := by
  rw [← orderOf_k_mod_oddPart_eq_outsideOrderIndex hn]
  let M := oddPart n
  have hM_pos : 0 < M := oddPart_pos hn.1
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hcop_ℓM : Nat.Coprime ℓ M := by
    refine hℓ.coprime_iff_not_dvd.mpr fun hℓM => ?_
    have hℓn : ℓ ∣ n := hℓM.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2))
    by_cases hℓ2 : ℓ = 2
    · subst hℓ2
      exact not_two_dvd_oddPart hn.1.ne' hℓM
    · exact not_dvd_of_mem_A_of_odd_prime_dvd_k hℓ hℓ2 (dvd_pow_self _ (by omega)) hn hℓn
  have hord_eq_lcm : orderOf (((ℓ : ℤ) ^ a : ℤ) : ZMod M) =
      (oddPrimeSupport n).lcm (fun q => orderOf (((ℓ : ℤ) ^ a : ℤ) : ZMod q)) := by
    let L := (oddPrimeSupport n).lcm (fun q => orderOf (((ℓ : ℤ) ^ a : ℤ) : ZMod q))
    apply Nat.dvd_antisymm
    · rw [orderOf_dvd_iff_pow_eq_one]
      have ho_pf : M.primeFactors = oddPrimeSupport n := by
        ext p
        rw [mem_oddPrimeSupport, Nat.mem_primeFactors, Nat.mem_primeFactors]
        constructor
        · rintro ⟨hp, hpo, _⟩
          exact ⟨⟨hp, hpo.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2)), hn.1.ne'⟩,
            fun h => not_two_dvd_oddPart hn.1.ne' (h ▸ hpo)⟩
        · rintro ⟨⟨hp, hpn, _⟩, hp2⟩
          have hcop2p : Nat.Coprime (2 ^ n.factorization 2) p :=
            (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
              hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm).pow_left _
          exact ⟨hp, hcop2p.symm.dvd_of_dvd_mul_left (by rw [two_pow_mul_oddPart]; exact hpn),
            hM_pos.ne'⟩
      have ho_prod : M = ∏ p ∈ oddPrimeSupport n, p ^ M.factorization p := by
        rw [← ho_pf]
        exact Nat.prod_primeFactors_pow_factorization hM_pos.ne'
      have hdvd_Z : ((M : ℕ) : ℤ) ∣ ((ℓ : ℤ) ^ a) ^ L - 1 := by
        have hprod_dvd : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
            (∀ p ∈ P, ((p ^ M.factorization p : ℕ) : ℤ) ∣ ((ℓ : ℤ) ^ a) ^ L - 1) →
            ((∏ p ∈ P, p ^ M.factorization p : ℕ) : ℤ) ∣ ((ℓ : ℤ) ^ a) ^ L - 1 := by
          intro P
          induction P using Finset.induction_on with
          | empty => intro _ _; simp
          | @insert r s hrs ih =>
            intro hPr hall
            have hr := hPr r (Finset.mem_insert_self r s)
            have hs : ∀ p ∈ s, p.Prime := fun p hp => hPr p (Finset.mem_insert_of_mem hp)
            have hcop : Nat.Coprime (r ^ M.factorization r) (∏ p ∈ s, p ^ M.factorization p) := by
              refine Nat.Coprime.prod_right fun p hp => ?_
              have hne : r ≠ p := by rintro rfl; exact hrs hp
              exact ((Nat.coprime_primes hr (hs p hp)).mpr hne).pow _ _
            rw [Finset.prod_insert hrs, Nat.cast_mul]
            exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd
              (hall r (Finset.mem_insert_self r s))
              (ih hs fun p hp => hall p (Finset.mem_insert_of_mem hp))
        rw [ho_prod]
        refine hprod_dvd (oddPrimeSupport n)
          (fun p hp => Nat.prime_of_mem_primeFactors (mem_oddPrimeSupport.mp hp).1) fun p hp => ?_
        have hp_pf := (mem_oddPrimeSupport.mp hp).1
        have hp_pr := Nat.prime_of_mem_primeFactors hp_pf
        have hp2 := (mem_oddPrimeSupport.mp hp).2
        have hfac_eq : M.factorization p = n.factorization p := by
          have hmul := two_pow_mul_oddPart (n := n)
          conv_rhs => rw [← hmul]
          rw [Nat.factorization_mul (by positivity) hM_pos.ne', Finsupp.add_apply,
            Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            Nat.Prime.factorization Nat.prime_two]
          simp [hp2]
        have he_pos : 1 ≤ n.factorization p :=
          Nat.Prime.factorization_pos_of_dvd hp_pr hn.1.ne' (Nat.dvd_of_mem_primeFactors hp_pf)
        have hpe_dvd_k := odd_prime_pow_dvd_k_pow_orderOf_sub_one hp_pr hp2 he_pos
          (Nat.ordProj_dvd n p) hn
        have hord_dvd_L : orderOf (((ℓ : ℤ) ^ a : ℤ) : ZMod p) ∣ L := Finset.dvd_lcm hp
        obtain ⟨t, ht⟩ := hord_dvd_L
        have hpow_dvd : ((p ^ n.factorization p : ℕ) : ℤ) ∣ ((ℓ : ℤ) ^ a) ^ L - 1 := by
          have hmod : ((ℓ : ℤ) ^ a) ^ orderOf (((ℓ : ℤ) ^ a : ℤ) : ZMod p) ≡ 1
              [ZMOD ((p ^ n.factorization p : ℕ) : ℤ)] :=
            Int.ModEq.symm (Int.modEq_iff_dvd.mpr hpe_dvd_k)
          have hpow := hmod.pow t
          rw [one_pow, ← pow_mul, ← ht] at hpow
          exact hpow.symm.dvd
        rw [hfac_eq]
        exact hpow_dvd
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).2 hdvd_Z
      push_cast at hz
      have hpow1 : (((ℓ : ℤ) ^ a : ℤ) : ZMod M) ^ L = 1 := by
        have hsub := sub_eq_zero.mp hz
        push_cast
        exact hsub
      exact hpow1
    · refine Finset.lcm_dvd fun p hp => ?_
      have hp_pf := (mem_oddPrimeSupport.mp hp).1
      have hp_pr := Nat.prime_of_mem_primeFactors hp_pf
      have hp2 := (mem_oddPrimeSupport.mp hp).2
      have hcop2p : Nat.Coprime (2 ^ n.factorization 2) p :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
          hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_pr).mp h).symm).pow_left _
      have hpo : p ∣ M :=
        hcop2p.symm.dvd_of_dvd_mul_left (by rw [two_pow_mul_oddPart]; exact Nat.dvd_of_mem_primeFactors hp_pf)
      have : Fact p.Prime := ⟨hp_pr⟩
      let φ := ZMod.castHom hpo (ZMod p)
      rw [orderOf_dvd_iff_pow_eq_one]
      have h1 : (((ℓ : ℤ) ^ a : ℤ) : ZMod M) ^ orderOf (((ℓ : ℤ) ^ a : ℤ) : ZMod M) = 1 :=
        pow_orderOf_eq_one _
      have h2 : φ ((((ℓ : ℤ) ^ a : ℤ) : ZMod M) ^ orderOf (((ℓ : ℤ) ^ a : ℤ) : ZMod M)) = φ 1 := by
        rw [h1]
      rw [map_pow, map_one, map_intCast] at h2
      exact h2
  have hcon : ∀ q ∈ oddPrimeSupport n,
      orderOf (((ℓ : ℤ) ^ a : ℤ) : ZMod q) =
        orderOf ((ℓ : ℤ) : ZMod q) / Nat.gcd (orderOf ((ℓ : ℤ) : ZMod q)) a := by
    intro q hq
    have hpow_cast : (((ℓ : ℤ) ^ a : ℤ) : ZMod q) = ((ℓ : ℤ) : ZMod q) ^ a := by push_cast; rfl
    rw [hpow_cast]
    exact orderOf_pow' ((ℓ : ℤ) : ZMod q) (by omega)
  have hord_pos : ∀ q ∈ oddPrimeSupport n, orderOf ((ℓ : ℤ) : ZMod q) ≠ 0 := by
    intro q hq
    have hq_pf := (mem_oddPrimeSupport.mp hq).1
    have hq_pr := Nat.prime_of_mem_primeFactors hq_pf
    have hq2 := (mem_oddPrimeSupport.mp hq).2
    have hq_ndvd_ℓ : ¬ (q : ℤ) ∣ (ℓ : ℤ) := by
      intro hqℓ
      have hqk : (q : ℤ) ∣ (ℓ : ℤ) ^ a := hqℓ.trans (dvd_pow_self _ (by omega))
      exact not_dvd_of_mem_A_of_odd_prime_dvd_k hq_pr hq2 hqk hn (Nat.dvd_of_mem_primeFactors hq_pf)
    have : Fact q.Prime := ⟨hq_pr⟩
    have hne0 : ((ℓ : ℤ) : ZMod q) ≠ 0 := fun h0 =>
      hq_ndvd_ℓ ((ZMod.intCast_zmod_eq_zero_iff_dvd (ℓ : ℤ) q).1 h0)
    obtain ⟨u, hu⟩ := Ne.isUnit hne0
    have hpos_u : 0 < orderOf u := orderOf_pos_iff.mpr (isOfFinOrder_of_finite u)
    have hpos_ℓ : 0 < orderOf ((ℓ : ℤ) : ZMod q) := by
      rw [← hu, orderOf_units]
      exact hpos_u
    exact hpos_ℓ.ne'
  rw [hord_eq_lcm, Finset.lcm_congr rfl hcon]
  exact lcm_div_gcd_eq (oddPrimeSupport n) (fun q => orderOf ((ℓ : ℤ) : ZMod q)) a (by omega) hord_pos

end ProofGen.Erdos479
