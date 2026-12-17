module

public import ProofGen.Erdos479.CyclotomicObstructions
public import ProofGen.Erdos479.SubclassClassification

/-!
# Erdős Problem 479: Phase 5 — Order-Power Cap, Lifting Dichotomy, Triangularity & Shift Threshold

This module formalizes Phase 5 Research Groups D & E theorems:

1. **Exact Odd-Exponent Cap via `orderOf (k : ZMod p)` (N2):**
   - `orderOf_k_prime_pow_eq_of_mem_A`: for `p` odd prime, `1 ≤ e`, `p ^ e ∣ n`, `n ∈ A k`,
     `orderOf (k : ZMod (p ^ e)) = orderOf (k : ZMod p)`.
   - `odd_prime_pow_dvd_k_pow_orderOf_sub_one`: `((p ^ e : ℕ) : ℤ) ∣ k ^ orderOf (k : ZMod p) - 1`.
2. **Prime-Order vs. Prime-Power Lifting Dichotomy (N3):**
   - `oddPrimeOrderLcm`, `outsideOrderIndex`, `liftingExcess`, `wieferichOrderPrimes`.
   - `infinite_imp_unbounded_outsideOrderIndex_or_infinite_wieferichOrderPrimes`:
     for `k ∉ {-1, 0, 1}`, if `(A k).Infinite`, then either `outsideOrderIndex n` is unbounded
     on `A k` or infinitely many `p ∈ wieferichOrderPrimes k` satisfy `p ^ 2 ∣ n` for some `n ∈ A k`.
3. **Monomial Triangularity, Full-Defect Bound & Unconditional Per-Prime `d = 1` Finiteness (N4):**
   - `mem_A_prime_dvd_sub_one_of_orderOf_dvd`: `p ∣ n ∈ A k ∧ orderOf (2 : ZMod p) ∣ n → (p : ℤ) ∣ k - 1`.
   - `monomial_triangular_order_primeFactors`: prime triangularity under `orderOf (2 : ZMod (oddPart n)) ∣ C * n ^ d`.
   - `finite_mem_A_of_forall_prime_orderOf_two_dvd_mul_n`: finiteness of
     `{n ∈ A k | ∀ p ∈ (oddPart n).primeFactors, orderOf (2 : ZMod p) ∣ C * n}` without `ω_o ≤ R`.
4. **NGW Coupled-Shift Sharp Threshold & Bang/Alekseyev Obstructions (Group E):**
   - `shift_step_mem_A_iff` and `shift_order_dvd_u_pow_bound`.
   - `finite_ngw_linear_shift_of_not_two_pow`: finiteness of `orderOf (2 : ZMod M) ∣ L * (n - s)`
     for `k = 2^s * u` (`|u| > 1`).
   - `alekseyev_no_nontrivial_power_cycle` and `bang_adjoin_index_bound`.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. Exact Odd-Exponent Cap via `orderOf (k : ZMod p)` (N2) -/

/-- If `p` is an odd prime, `1 ≤ e`, `p ^ e ∣ n`, and `n ∈ A k`, then
`orderOf (k : ZMod (p ^ e)) = orderOf (k : ZMod p)`. -/
theorem orderOf_k_prime_pow_eq_of_mem_A {k : ℤ} {n p e : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) (hpe : p ^ e ∣ n) (hn : n ∈ A k) :
    orderOf (k : ZMod (p ^ e)) = orderOf (k : ZMod p) := by
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have : NeZero (p ^ e) := ⟨hpe_pos.ne'⟩
  have : Fact p.Prime := ⟨hp⟩
  have hpe_dvd_k : ((p ^ e : ℕ) : ℤ) ∣ k ^ (p - 1) - 1 :=
    odd_prime_pow_dvd_k_pow_pred_sub_one hn hp hp2 hpe
  have hord_dvd_p1 : orderOf (k : ZMod (p ^ e)) ∣ p - 1 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ e)).2 hpe_dvd_k
    push_cast at hz
    exact sub_eq_zero.mp hz
  let d := orderOf (k : ZMod p)
  have hk_d_mod : k ^ d ≡ 1 [ZMOD (p : ℤ)] := by
    rw [Int.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [pow_orderOf_eq_one, sub_self]
  have hk_lift : (k ^ d) ^ (p ^ (e - 1)) ≡ 1 ^ (p ^ (e - 1)) [ZMOD ((p ^ e : ℕ) : ℤ)] := by
    have h := modEq_pow_prime_pow hp hk_d_mod (e - 1)
    rwa [show e - 1 + 1 = e by omega] at h
  rw [one_pow, ← pow_mul] at hk_lift
  have hord_dvd_dp : orderOf (k : ZMod (p ^ e)) ∣ d * p ^ (e - 1) := by
    rw [orderOf_dvd_iff_pow_eq_one]
    have hdvd := hk_lift.symm.dvd
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ e)).2 hdvd
    push_cast at hz
    exact sub_eq_zero.mp hz
  have hcop_p1_p : Nat.Coprime (p - 1) (p ^ (e - 1)) := by
    refine (Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr fun h => ?_)).pow_right _
    have := Nat.le_of_dvd (by have := hp.two_le; omega) h
    have := hp.two_le
    omega
  have hcop_ord_p : Nat.Coprime (orderOf (k : ZMod (p ^ e))) (p ^ (e - 1)) :=
    hcop_p1_p.coprime_dvd_left hord_dvd_p1
  have hle_d : orderOf (k : ZMod (p ^ e)) ∣ d :=
    hcop_ord_p.dvd_of_dvd_mul_right hord_dvd_dp
  have hd_le : d ∣ orderOf (k : ZMod (p ^ e)) := by
    rw [orderOf_dvd_iff_pow_eq_one]
    let φ := ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)
    have h1 : (k : ZMod (p ^ e)) ^ orderOf (k : ZMod (p ^ e)) = 1 := pow_orderOf_eq_one _
    have h2 : φ ((k : ZMod (p ^ e)) ^ orderOf (k : ZMod (p ^ e))) = φ 1 := by rw [h1]
    rw [map_pow, map_one, map_intCast] at h2
    exact h2
  exact Nat.dvd_antisymm hle_d hd_le

/-- Sharpening of `odd_prime_pow_dvd_k_pow_pred_sub_one`:
`((p ^ e : ℕ) : ℤ) ∣ k ^ orderOf (k : ZMod p) - 1`. -/
theorem odd_prime_pow_dvd_k_pow_orderOf_sub_one {k : ℤ} {n p e : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) (hpe : p ^ e ∣ n) (hn : n ∈ A k) :
    ((p ^ e : ℕ) : ℤ) ∣ k ^ orderOf (k : ZMod p) - 1 := by
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have : NeZero (p ^ e) := ⟨hpe_pos.ne'⟩
  have hord := orderOf_k_prime_pow_eq_of_mem_A hp hp2 he hpe hn
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [← hord, pow_orderOf_eq_one, sub_self]

/-! ## 2. Prime-Order vs. Prime-Power Lifting Dichotomy (N3) -/

/-- `Λ(n) := lcm_{p ∈ oddPrimeSupport n} orderOf (2 : ZMod p)`. -/
noncomputable def oddPrimeOrderLcm (n : ℕ) : ℕ :=
  (oddPrimeSupport n).lcm (fun p => orderOf (2 : ZMod p))

/-- `U(n) := orderOf (2 : ZMod (oddPart n)) / Λ(n)`. -/
noncomputable def liftingExcess (n : ℕ) : ℕ :=
  orderOf (2 : ZMod (oddPart n)) / oddPrimeOrderLcm n

/-- `X(n) := Λ(n) / gcd(Λ(n), n)`. -/
noncomputable def outsideOrderIndex (n : ℕ) : ℕ :=
  oddPrimeOrderLcm n / Nat.gcd (oddPrimeOrderLcm n) n

/-- Odd primes `p ∤ k` with `p^2 ∣ k ^ orderOf (k : ZMod p) - 1` (`W_k^*`). -/
def wieferichOrderPrimes (k : ℤ) : Set ℕ :=
  { p : ℕ | p.Prime ∧ p ≠ 2 ∧ ¬ (p : ℤ) ∣ k ∧
    ((p ^ 2 : ℕ) : ℤ) ∣ k ^ orderOf (k : ZMod p) - 1 }

private lemma orderOf_two_zmod_pos {m : ℕ} (hm_pos : 0 < m) (hm_odd : ¬ 2 ∣ m) :
    0 < orderOf (2 : ZMod m) := by
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hcop : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr hm_odd
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime 2 m).mpr hcop
  have hu2 : (u : ZMod m) = 2 := by simpa using hu
  rw [← hu2, orderOf_units]
  exact orderOf_pos_iff.mpr (isOfFinOrder_of_finite u)

lemma oddPrimeOrderLcm_pos {n : ℕ} (_hn : 0 < n) : 0 < oddPrimeOrderLcm n := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  rw [oddPrimeOrderLcm, Finset.lcm_eq_zero_iff] at h0
  rcases h0 with ⟨p, hp, hp0⟩
  have hp_pr := Nat.prime_of_mem_primeFactors (mem_oddPrimeSupport.mp hp).1
  have hp2 := (mem_oddPrimeSupport.mp hp).2
  have hndvd : ¬ 2 ∣ p := fun h2 =>
    hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_pr).mp h2).symm
  exact (orderOf_two_zmod_pos hp_pr.pos hndvd).ne' hp0

lemma oddPrimeOrderLcm_dvd_orderOf {n : ℕ} (hn : 0 < n) :
    oddPrimeOrderLcm n ∣ orderOf (2 : ZMod (oddPart n)) := by
  unfold oddPrimeOrderLcm
  refine Finset.lcm_dvd fun p hp => ?_
  have hp_pf := (mem_oddPrimeSupport.mp hp).1
  have hp_pr := Nat.prime_of_mem_primeFactors hp_pf
  have hp2 := (mem_oddPrimeSupport.mp hp).2
  have hcop2p : Nat.Coprime (2 ^ n.factorization 2) p :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_pr).mp h).symm).pow_left _
  have hpo : p ∣ oddPart n :=
    hcop2p.symm.dvd_of_dvd_mul_left (by rw [two_pow_mul_oddPart]; exact Nat.dvd_of_mem_primeFactors hp_pf)
  have : NeZero (oddPart n) := ⟨(oddPart_pos hn).ne'⟩
  have : Fact p.Prime := ⟨hp_pr⟩
  let φ := ZMod.castHom hpo (ZMod p)
  rw [orderOf_dvd_iff_pow_eq_one]
  have h1 : (2 : ZMod (oddPart n)) ^ orderOf (2 : ZMod (oddPart n)) = 1 := pow_orderOf_eq_one _
  have h2 : φ ((2 : ZMod (oddPart n)) ^ orderOf (2 : ZMod (oddPart n))) = φ 1 := by rw [h1]
  rw [map_pow, map_one, map_ofNat] at h2
  exact h2

theorem orderOf_k_dvd_outsideOrderIndex_mul_liftingExcess {k : ℤ} {n : ℕ} (hn : n ∈ A k) :
    orderOf (k : ZMod (oddPart n)) ∣ outsideOrderIndex n * liftingExcess n := by
  rw [orderOf_k_eq_orderOf_two_div_gcd_of_mem_A hn]
  let d := orderOf (2 : ZMod (oddPart n))
  let L := oddPrimeOrderLcm n
  let U := liftingExcess n
  have hL_dvd_d : L ∣ d := oddPrimeOrderLcm_dvd_orderOf hn.1
  have hd_eq : d = L * U := (Nat.mul_div_cancel' hL_dvd_d).symm
  have hgcd_dvd : Nat.gcd L n ∣ Nat.gcd d n :=
    Nat.dvd_gcd ((Nat.gcd_dvd_left L n).trans hL_dvd_d) (Nat.gcd_dvd_right L n)
  have hL_pos : 0 < L := oddPrimeOrderLcm_pos hn.1
  have hg_pos : 0 < Nat.gcd L n := Nat.gcd_pos_of_pos_left n hL_pos
  have hL_eq : L = outsideOrderIndex n * Nat.gcd L n :=
    (Nat.div_mul_cancel (Nat.gcd_dvd_left L n)).symm
  have hdiv_eq : d / Nat.gcd L n = outsideOrderIndex n * U := by
    calc d / Nat.gcd L n = (L * U) / Nat.gcd L n := by rw [hd_eq]
      _ = (outsideOrderIndex n * Nat.gcd L n * U) / Nat.gcd L n := by rw [← hL_eq]
      _ = (Nat.gcd L n * (outsideOrderIndex n * U)) / Nat.gcd L n := by ring_nf
      _ = outsideOrderIndex n * U := Nat.mul_div_right _ hg_pos
  rw [← hdiv_eq]
  obtain ⟨t, ht⟩ := hgcd_dvd
  have hmul : (d / Nat.gcd d n * t) * Nat.gcd L n = d := by
    calc (d / Nat.gcd d n * t) * Nat.gcd L n
        = (d / Nat.gcd d n) * (Nat.gcd L n * t) := by ring
      _ = (d / Nat.gcd d n) * Nat.gcd d n := by rw [← ht]
      _ = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d n)
  exact ⟨t, by calc d / Nat.gcd L n = ((d / Nat.gcd d n * t) * Nat.gcd L n) / Nat.gcd L n := by rw [hmul]
    _ = d / Nat.gcd d n * t := Nat.mul_div_cancel _ hg_pos⟩

private lemma orderOf_two_prime_pow_dvd {p e : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2) (he : 1 ≤ e) :
    orderOf (2 : ZMod (p ^ e)) ∣ p ^ (e - 1) * orderOf (2 : ZMod p) := by
  have : NeZero (p ^ e) := ⟨(pow_pos hp.pos e).ne'⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [orderOf_dvd_iff_pow_eq_one]
  have h2_mod : (2 : ℤ) ^ orderOf (2 : ZMod p) ≡ 1 [ZMOD (p : ℤ)] := by
    rw [Int.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [pow_orderOf_eq_one, sub_self]
  have hlift : ((2 : ℤ) ^ orderOf (2 : ZMod p)) ^ (p ^ (e - 1)) ≡
      1 ^ (p ^ (e - 1)) [ZMOD ((p ^ e : ℕ) : ℤ)] := by
    have h := modEq_pow_prime_pow hp h2_mod (e - 1)
    rwa [show e - 1 + 1 = e by omega] at h
  rw [one_pow, ← pow_mul] at hlift
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ e)).2 hlift.symm.dvd
  push_cast at hz
  rw [mul_comm]
  exact sub_eq_zero.mp hz

private lemma liftingExcess_dvd_prod_pred {n : ℕ} (hn : 0 < n) :
    liftingExcess n ∣ ∏ p ∈ oddPrimeSupport n, p ^ (n.factorization p - 1) := by
  let L := oddPrimeOrderLcm n
  let R := ∏ p ∈ oddPrimeSupport n, p ^ (n.factorization p - 1)
  have hL_dvd_d : L ∣ orderOf (2 : ZMod (oddPart n)) := oddPrimeOrderLcm_dvd_orderOf hn
  have hL_pos : 0 < L := oddPrimeOrderLcm_pos hn
  have hd_dvd : orderOf (2 : ZMod (oddPart n)) ∣ L * R := by
    have : NeZero (oddPart n) := ⟨(oddPart_pos hn).ne'⟩
    rw [orderOf_dvd_iff_pow_eq_one]
    have hsub : ((oddPart n : ℕ) : ℤ) ∣ (2 : ℤ) ^ (L * R) - 1 := by
      have ho_pf : (oddPart n).primeFactors = oddPrimeSupport n := by
        ext p
        rw [mem_oddPrimeSupport, Nat.mem_primeFactors, Nat.mem_primeFactors]
        constructor
        · rintro ⟨hp, hpo, _⟩
          exact ⟨⟨hp, hpo.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2)), hn.ne'⟩,
            fun h => not_two_dvd_oddPart hn.ne' (h ▸ hpo)⟩
        · rintro ⟨⟨hp, hpn, _⟩, hp2⟩
          have hcop2p : Nat.Coprime (2 ^ n.factorization 2) p :=
            (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
              hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm).pow_left _
          exact ⟨hp, hcop2p.symm.dvd_of_dvd_mul_left (by rw [two_pow_mul_oddPart]; exact hpn),
            (oddPart_pos hn).ne'⟩
      have ho_prod : oddPart n =
          ∏ p ∈ oddPrimeSupport n, p ^ (oddPart n).factorization p := by
        rw [← ho_pf]
        exact Nat.prod_primeFactors_pow_factorization (oddPart_pos hn).ne'
      have hprod_dvd : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
          (∀ p ∈ P, ((p ^ (oddPart n).factorization p : ℕ) : ℤ) ∣ (2 : ℤ) ^ (L * R) - 1) →
          ((∏ p ∈ P, p ^ (oddPart n).factorization p : ℕ) : ℤ) ∣ (2 : ℤ) ^ (L * R) - 1 := by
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
        rw [Nat.factorization_mul (by positivity) (oddPart_pos hn).ne', Finsupp.add_apply,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          Nat.Prime.factorization Nat.prime_two]
        simp [hp2]
      have he_pos : 1 ≤ n.factorization p :=
        Nat.Prime.factorization_pos_of_dvd hp_pr hn.ne' (Nat.dvd_of_mem_primeFactors hp_pf)
      have hpe_dvd_LR : orderOf (2 : ZMod (p ^ n.factorization p)) ∣ L * R := by
        have h1 := orderOf_two_prime_pow_dvd hp_pr hp2 he_pos
        have h2 : orderOf (2 : ZMod p) ∣ L := Finset.dvd_lcm hp
        have h3 : p ^ (n.factorization p - 1) ∣ R := Finset.dvd_prod_of_mem _ hp
        exact h1.trans (by rw [mul_comm L R]; exact mul_dvd_mul h3 h2)
      have : NeZero (p ^ n.factorization p) := ⟨(pow_pos hp_pr.pos _).ne'⟩
      rw [hfac_eq, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [orderOf_dvd_iff_pow_eq_one.mp hpe_dvd_LR, sub_self]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hsub
    push_cast at hsub
    exact sub_eq_zero.mp hsub
  obtain ⟨t, ht⟩ := hd_dvd
  have hd_eq : orderOf (2 : ZMod (oddPart n)) = L * liftingExcess n :=
    (Nat.mul_div_cancel' hL_dvd_d).symm
  rw [hd_eq] at ht
  have hmul : L * R = L * (liftingExcess n * t) := by linarith
  exact ⟨t, Nat.mul_left_cancel hL_pos hmul⟩

/-- Every prime divisor of `liftingExcess n` (for `n ∈ A k`) satisfies `p ^ 2 ∣ n` and lies in
`wieferichOrderPrimes k`. -/
theorem prime_dvd_liftingExcess_imp_mem_wieferichOrderPrimes {k : ℤ} {n p : ℕ}
    (hn : n ∈ A k) (hp : p.Prime) (hpdvd : p ∣ liftingExcess n) :
    p ^ 2 ∣ n ∧ p ∈ wieferichOrderPrimes k := by
  have hdvd_prod := hpdvd.trans (liftingExcess_dvd_prod_pred hn.1)
  have hex_mem : ∀ S : Finset ℕ,
      p ∣ (∏ q ∈ S, q ^ (n.factorization q - 1)) → ∃ q ∈ S, p ∣ q ^ (n.factorization q - 1) := by
    intro S hprod
    induction S using Finset.induction_on with
    | empty => simp at hprod; exact absurd hprod hp.ne_one
    | @insert r s hrs ih =>
      rw [Finset.prod_insert hrs] at hprod
      rcases hp.dvd_mul.mp hprod with hr | hs
      · exact ⟨r, Finset.mem_insert_self r s, hr⟩
      · obtain ⟨q, hqs, hqd⟩ := ih hs
        exact ⟨q, Finset.mem_insert_of_mem hqs, hqd⟩
  obtain ⟨q, hq_mem, hq_dvd⟩ := hex_mem (oddPrimeSupport n) hdvd_prod
  have hq_pf := (mem_oddPrimeSupport.mp hq_mem).1
  have hq_pr := Nat.prime_of_mem_primeFactors hq_pf
  have hq2 := (mem_oddPrimeSupport.mp hq_mem).2
  have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_pr).mp (hp.dvd_of_dvd_pow hq_dvd)
  subst hpq
  have he_ge2 : 2 ≤ n.factorization p := by
    by_contra hlt
    have he1 : n.factorization p ≤ 1 := by omega
    rw [show n.factorization p - 1 = 0 by omega, pow_zero] at hq_dvd
    exact hp.not_dvd_one hq_dvd
  have hp2_dvd_n : p ^ 2 ∣ n := (Nat.pow_dvd_pow p he_ge2).trans (Nat.ordProj_dvd n p)
  have hpk : ¬ (p : ℤ) ∣ k := fun hpk =>
    not_dvd_of_mem_A_of_odd_prime_dvd_k hp hq2 hpk hn (Nat.dvd_of_mem_primeFactors hq_pf)
  exact ⟨hp2_dvd_n, hp, hq2, hpk,
    odd_prime_pow_dvd_k_pow_orderOf_sub_one hp hq2 (by decide) hp2_dvd_n hn⟩

/-- **Prime-Order vs. Prime-Power Lifting Dichotomy (N3):**
For `k ∉ {-1, 0, 1}`, if `(A k).Infinite`, then EITHER `outsideOrderIndex n` is unbounded
on `A k` OR infinitely many primes `p ∈ wieferichOrderPrimes k` divide `n` to at least square
power for some `n ∈ A k`. -/
theorem infinite_imp_unbounded_outsideOrderIndex_or_infinite_wieferichOrderPrimes {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hinf : (A k).Infinite) :
    (∀ B : ℕ, ∃ n ∈ A k, B < outsideOrderIndex n) ∨
      { p : ℕ | p ∈ wieferichOrderPrimes k ∧ ∃ n ∈ A k, p ^ 2 ∣ n }.Infinite := by
  by_contra hno
  push Not at hno
  rcases hno with ⟨⟨B, hB⟩, hWfin⟩
  let S : Finset ℕ := hWfin.toFinset
  have hk_ord_ne0 : ∀ p : ℕ, p ∈ wieferichOrderPrimes k → k ^ orderOf (k : ZMod p) - 1 ≠ 0 := by
    rintro p ⟨hp, _, hpk, _⟩ h0
    have : Fact p.Prime := ⟨hp⟩
    have hkne0 : (k : ZMod p) ≠ 0 := fun hz =>
      hpk ((ZMod.intCast_zmod_eq_zero_iff_dvd k p).1 hz)
    have hord_pos : 0 < orderOf (k : ZMod p) := by
      obtain ⟨u, hu⟩ := Ne.isUnit hkne0
      have huk : (u : ZMod p) = k := hu
      rw [← huk, orderOf_units]
      exact orderOf_pos_iff.mpr (isOfFinOrder_of_finite u)
    have h1 : k ^ orderOf (k : ZMod p) = 1 := sub_eq_zero.mp h0
    have habs : k.natAbs ^ orderOf (k : ZMod p) = 1 := by rw [← Int.natAbs_pow, h1]; rfl
    have habs1 : k.natAbs = 1 := (Nat.pow_eq_one.mp habs).resolve_right hord_pos.ne'
    rcases Int.natAbs_eq k with hpos | hneg
    · exact hk1 (by omega)
    · exact hkm1 (by omega)
  let Umax : ℕ := ∏ p ∈ S, (k ^ orderOf (k : ZMod p) - 1).natAbs
  have hUmax_pos : 0 < Umax := Finset.prod_pos fun p hpS => by
    have hpW : p ∈ wieferichOrderPrimes k := (hWfin.mem_toFinset.mp hpS).1
    exact Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (hk_ord_ne0 p hpW))
  have hU_le : ∀ n ∈ A k, liftingExcess n ≤ Umax := by
    intro n hn
    have hU_pos : 0 < liftingExcess n := by
      have hd_pos := orderOf_two_zmod_pos (oddPart_pos hn.1) (not_two_dvd_oddPart hn.1.ne')
      exact Nat.div_pos (Nat.le_of_dvd hd_pos (oddPrimeOrderLcm_dvd_orderOf hn.1))
        (oddPrimeOrderLcm_pos hn.1)
    have hU_dvd : liftingExcess n ∣ Umax := by
      have hU_prod := Nat.prod_primeFactors_pow_factorization hU_pos.ne'
      conv_lhs => rw [hU_prod]
      have hprod_dvd : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
          (∀ p ∈ P, p ^ (liftingExcess n).factorization p ∣ Umax) →
          (∏ p ∈ P, p ^ (liftingExcess n).factorization p) ∣ Umax := by
        intro P
        induction P using Finset.induction_on with
        | empty => intro _ _; simp
        | @insert r s hrs ih =>
          intro hPr hall
          have hr := hPr r (Finset.mem_insert_self r s)
          have hs : ∀ p ∈ s, p.Prime := fun p hp => hPr p (Finset.mem_insert_of_mem hp)
          have hcop : Nat.Coprime (r ^ (liftingExcess n).factorization r)
              (∏ p ∈ s, p ^ (liftingExcess n).factorization p) := by
            refine Nat.Coprime.prod_right fun p hp => ?_
            have hne : r ≠ p := by rintro rfl; exact hrs hp
            exact ((Nat.coprime_primes hr (hs p hp)).mpr hne).pow _ _
          rw [Finset.prod_insert hrs]
          exact hcop.mul_dvd_of_dvd_of_dvd (hall r (Finset.mem_insert_self r s))
            (ih hs fun p hp => hall p (Finset.mem_insert_of_mem hp))
      refine hprod_dvd (liftingExcess n).primeFactors
        (fun p hp => Nat.prime_of_mem_primeFactors hp) fun p hp => ?_
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpdvd := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨hp2_n, hpW⟩ := prime_dvd_liftingExcess_imp_mem_wieferichOrderPrimes hn hpr hpdvd
      have hpS : p ∈ S := hWfin.mem_toFinset.mpr ⟨hpW, n, hn, hp2_n⟩
      have hpe_dvd_pred : p ^ (liftingExcess n).factorization p ∣ p ^ (n.factorization p - 1) := by
        have hpred := liftingExcess_dvd_prod_pred hn.1
        have hle_fac : (liftingExcess n).factorization p ≤
            (∏ q ∈ oddPrimeSupport n, q ^ (n.factorization q - 1)).factorization p :=
          (Nat.factorization_le_iff_dvd hU_pos.ne' (Finset.prod_pos fun q hq =>
            pow_pos (Nat.prime_of_mem_primeFactors (mem_oddPrimeSupport.mp hq).1).pos _).ne').mpr
            hpred p
        have hpe_U : p ^ (liftingExcess n).factorization p ∣
            ∏ q ∈ oddPrimeSupport n, q ^ (n.factorization q - 1) :=
          (Nat.ordProj_dvd (liftingExcess n) p).trans hpred
        have hcop_rest : Nat.Coprime (p ^ (liftingExcess n).factorization p)
            (∏ q ∈ (oddPrimeSupport n).erase p, q ^ (n.factorization q - 1)) := by
          refine Nat.Coprime.prod_right fun q hq => ?_
          have hne : p ≠ q := (Finset.mem_erase.mp hq).1.symm
          have hq_pr := Nat.prime_of_mem_primeFactors (mem_oddPrimeSupport.mp (Finset.mem_erase.mp hq).2).1
          exact ((Nat.coprime_primes hpr hq_pr).mpr hne).pow _ _
        have hpmem : p ∈ oddPrimeSupport n :=
          mem_oddPrimeSupport.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, (dvd_pow_self p (by decide)).trans hp2_n,
            hn.1.ne'⟩, hpW.2.1⟩
        have hsplit : ∏ q ∈ oddPrimeSupport n, q ^ (n.factorization q - 1) =
            p ^ (n.factorization p - 1) *
              ∏ q ∈ (oddPrimeSupport n).erase p, q ^ (n.factorization q - 1) :=
          (Finset.mul_prod_erase (oddPrimeSupport n) (fun q => q ^ (n.factorization q - 1)) hpmem).symm
        rw [hsplit] at hpe_U
        exact hcop_rest.dvd_of_dvd_mul_right hpe_U
      have hpe_dvd_n : p ^ (liftingExcess n).factorization p ∣ n :=
        hpe_dvd_pred.trans ((Nat.pow_dvd_pow p (Nat.sub_le _ 1)).trans (Nat.ordProj_dvd n p))
      have hpe_dvd_k : p ^ (liftingExcess n).factorization p ∣
          (k ^ orderOf (k : ZMod p) - 1).natAbs := by
        rcases Nat.eq_zero_or_pos ((liftingExcess n).factorization p) with h0 | hpos
        · rw [h0, pow_zero]; exact one_dvd _
        · exact Int.natCast_dvd.mp (by
            simpa using odd_prime_pow_dvd_k_pow_orderOf_sub_one hpr hpW.2.1 hpos hpe_dvd_n hn)
      exact hpe_dvd_k.trans (Finset.dvd_prod_of_mem _ hpS)
    exact Nat.le_of_dvd hUmax_pos hU_dvd
  obtain ⟨n, hn, hord_gt⟩ :=
    unbounded_orderOf_k_mod_oddPart_of_infinite hk0 hk1 hkm1 Set.Subset.rfl hinf (B * Umax)
  have hX_le := hB n hn
  have hU_le_n := hU_le n hn
  have hdvd := orderOf_k_dvd_outsideOrderIndex_mul_liftingExcess hn
  have hX_pos : 0 < outsideOrderIndex n := by
    have hL_pos := oddPrimeOrderLcm_pos hn.1
    exact Nat.div_pos (Nat.le_of_dvd hL_pos (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left n hL_pos)
  have hU_pos : 0 < liftingExcess n := by
    have hd_pos := orderOf_two_zmod_pos (oddPart_pos hn.1) (not_two_dvd_oddPart hn.1.ne')
    exact Nat.div_pos (Nat.le_of_dvd hd_pos (oddPrimeOrderLcm_dvd_orderOf hn.1))
      (oddPrimeOrderLcm_pos hn.1)
  have hle_prod : orderOf (k : ZMod (oddPart n)) ≤ outsideOrderIndex n * liftingExcess n :=
    Nat.le_of_dvd (Nat.mul_pos hX_pos hU_pos) hdvd
  have hle_BU : outsideOrderIndex n * liftingExcess n ≤ B * Umax :=
    Nat.mul_le_mul hX_le hU_le_n
  omega

/-! ## 3. Monomial Triangularity, Full-Defect Bound & Unconditional Per-Prime `d = 1` (N4) -/

/-- If `p` is an odd prime dividing `n ∈ A k` and `orderOf (2 : ZMod p) ∣ n`, then `(p : ℤ) ∣ k - 1`. -/
theorem mem_A_prime_dvd_sub_one_of_orderOf_dvd {k : ℤ} {p n : ℕ}
    (hp : p.Prime) (_hp2 : p ≠ 2) (hpn : p ∣ n) (hn : n ∈ A k)
    (hord : orderOf (2 : ZMod p) ∣ n) : (p : ℤ) ∣ k - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_dvd_n : (p : ℤ) ∣ (2 : ℤ) ^ n - k :=
    (Int.natCast_dvd_natCast.mpr hpn).trans hn.2
  have h2n_1 : (2 : ZMod p) ^ n = 1 := orderOf_dvd_iff_pow_eq_one.mp hord
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hp_dvd_n
  push_cast at hz
  rw [h2n_1] at hz
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  linear_combination -hz

/-- Monomial prime triangularity (N4): if `p ∈ (oddPart n).primeFactors`,
`orderOf (2 : ZMod (oddPart n)) ∣ C * n ^ d` (`C ≥ 1`), and `q` is a prime dividing
`orderOf (2 : ZMod p)`, then `q ∣ C`, `q = 2 ∧ 2 ∣ n`, or `(q ∈ (oddPart n).primeFactors ∧ q < p)`. -/
theorem monomial_triangular_order_primeFactors {C d n p q : ℕ}
    (_hC : 0 < C) (hn : 0 < n) (hp : p ∈ (oddPart n).primeFactors)
    (hord : orderOf (2 : ZMod (oddPart n)) ∣ C * n ^ d)
    (hq : q.Prime) (hqdvd : q ∣ orderOf (2 : ZMod p)) :
    q ∣ C ∨ (q = 2 ∧ 2 ∣ n) ∨ (q ∈ (oddPart n).primeFactors ∧ q < p) := by
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpo : p ∣ oddPart n := Nat.dvd_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := fun h => not_two_dvd_oddPart hn.ne' (h ▸ hpo)
  have : NeZero (oddPart n) := ⟨(oddPart_pos hn).ne'⟩
  have : Fact p.Prime := ⟨hp_pr⟩
  have hord_p_dvd_o : orderOf (2 : ZMod p) ∣ orderOf (2 : ZMod (oddPart n)) := by
    let φ := ZMod.castHom hpo (ZMod p)
    rw [orderOf_dvd_iff_pow_eq_one]
    have h1 : (2 : ZMod (oddPart n)) ^ orderOf (2 : ZMod (oddPart n)) = 1 := pow_orderOf_eq_one _
    have h2 : φ ((2 : ZMod (oddPart n)) ^ orderOf (2 : ZMod (oddPart n))) = φ 1 := by rw [h1]
    rw [map_pow, map_one, map_ofNat] at h2
    exact h2
  have hq_Cnd : q ∣ C * n ^ d := hqdvd.trans (hord_p_dvd_o.trans hord)
  rcases hq.dvd_mul.mp hq_Cnd with hqC | hqnd
  · exact Or.inl hqC
  · right
    have hqn : q ∣ n := hq.dvd_of_dvd_pow hqnd
    by_cases hq2 : q = 2
    · exact Or.inl ⟨hq2, hq2 ▸ hqn⟩
    · right
      have h2ne0 : (2 : ZMod p) ≠ 0 := fun h => hp2 (by
        have := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)
        exact (Nat.prime_dvd_prime_iff_eq hp_pr Nat.prime_two).mp this)
      have hord_p1 : orderOf (2 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
      have hq_lt_p : q < p := by
        have h1 : q ≤ p - 1 := Nat.le_of_dvd (by have := hp_pr.two_le; omega) (hqdvd.trans hord_p1)
        have := hp_pr.two_le
        omega
      have hcop2q : Nat.Coprime (2 ^ n.factorization 2) q :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
          hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm).pow_left _
      have hqo : q ∣ oddPart n :=
        hcop2q.symm.dvd_of_dvd_mul_left (by rw [two_pow_mul_oddPart]; exact hqn)
      exact ⟨Nat.mem_primeFactors.mpr ⟨hq, hqo, (oddPart_pos hn).ne'⟩, hq_lt_p⟩

/-- Removing `ω_o ≤ R` for `d = 1` per-prime divisibility (`N4`):
For `k ∉ {-1, 0, 1}` and fixed `C ≥ 1`, `{n ∈ A k | ∀ p ∈ (oddPart n).primeFactors, orderOf (2 : ZMod p) ∣ C * n}`
is finite (every odd prime `p ∣ n` must satisfy `(p : ℤ) ∣ k ^ C - 1`). -/
theorem finite_mem_A_of_forall_prime_orderOf_two_dvd_mul_n {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) {C : ℕ} (hC : 0 < C) :
    { n : ℕ | n ∈ A k ∧ ∀ p ∈ (oddPart n).primeFactors, orderOf (2 : ZMod p) ∣ C * n }.Finite := by
  have hkC_ne : k ^ C - 1 ≠ 0 := by
    intro h0
    have h1 : k ^ C = 1 := sub_eq_zero.mp h0
    have habs : k.natAbs ^ C = 1 := by rw [← Int.natAbs_pow, h1]; rfl
    have habs1 : k.natAbs = 1 := (Nat.pow_eq_one.mp habs).resolve_right hC.ne'
    rcases Int.natAbs_eq k with hpos | hneg
    · exact hk1 (by omega)
    · exact hkm1 (by omega)
  let S : Finset ℕ := insert 2 (k ^ C - 1).natAbs.primeFactors
  refine (finite_mem_A_of_primeFactors_subset hk0 hk1 hkm1 S).subset ?_
  rintro n ⟨hn, hall⟩
  refine ⟨hn, fun p hp_pf => ?_⟩
  have hp_pr := Nat.prime_of_mem_primeFactors hp_pf
  by_cases hp2 : p = 2
  · exact hp2 ▸ Finset.mem_insert_self 2 _
  · refine Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hp_pr, ?_, Int.natAbs_ne_zero.mpr hkC_ne⟩)
    have hcop2p : Nat.Coprime (2 ^ n.factorization 2) p :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
        hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_pr).mp h).symm).pow_left _
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp_pf
    have hpo : p ∣ oddPart n :=
      hcop2p.symm.dvd_of_dvd_mul_left (by rw [two_pow_mul_oddPart]; exact hpn)
    have hp_odd : p ∈ (oddPart n).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_pr, hpo, (oddPart_pos hn.1).ne'⟩
    have hord := hall p hp_odd
    have : Fact p.Prime := ⟨hp_pr⟩
    have h2n_k : (2 : ZMod p) ^ n = (k : ZMod p) := by
      have hp_dvd : (p : ℤ) ∣ (2 : ℤ) ^ n - k :=
        (Int.natCast_dvd_natCast.mpr hpn).trans hn.2
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hp_dvd
      push_cast at hz
      exact sub_eq_zero.mp hz
    have hkC_1 : (k : ZMod p) ^ C = 1 := by
      calc (k : ZMod p) ^ C = ((2 : ZMod p) ^ n) ^ C := by rw [h2n_k]
        _ = (2 : ZMod p) ^ (C * n) := by rw [← pow_mul, mul_comm]
        _ = 1 := orderOf_dvd_iff_pow_eq_one.mp hord
    have hz : (((k ^ C - 1 : ℤ) : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [hkC_1, sub_self]
    exact Int.natCast_dvd.mp (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hz)

/-! ## 4. NGW Coupled-Shift Sharp Threshold & Bang / Alekseyev Obstructions (Group E) -/

/-- Exact shift-map equivalence for an odd divisor `M` when `s ≤ n` and `k = 2^s * u`:
`(M : ℤ) ∣ 2^n - 2^s * u ↔ (2 : ZMod M) ^ (n - s) = (u : ZMod M)`. -/
theorem shift_step_mem_A_iff {M s n : ℕ} (hM : 0 < M) (hModd : Odd M) (hsn : s ≤ n) (u : ℤ) :
    (M : ℤ) ∣ (2 : ℤ) ^ n - (2 : ℤ) ^ s * u ↔ (2 : ZMod M) ^ (n - s) = (u : ZMod M) := by
  have : NeZero M := ⟨hM.ne'⟩
  have hcop2M : Nat.Coprime 2 M :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
      obtain ⟨t, ht⟩ := hModd; omega
  have h2s_unit : IsUnit ((2 : ZMod M) ^ s) :=
    ((ZMod.isUnit_iff_coprime 2 M).mpr hcop2M).pow s
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have hsplit : n = s + (n - s) := (Nat.add_sub_cancel' hsn).symm
  conv_lhs => lhs; rw [hsplit, pow_add]
  have hfac : (2 : ZMod M) ^ s * (2 : ZMod M) ^ (n - s) - (2 : ZMod M) ^ s * (u : ZMod M) =
      (2 : ZMod M) ^ s * ((2 : ZMod M) ^ (n - s) - (u : ZMod M)) := by ring
  rw [hfac, h2s_unit.mul_right_eq_zero, sub_eq_zero]

/-- Sharp shift threshold: if `2^n ≡ 2^s * u (mod M)` with `Odd M`, `M > 0`, `s ≤ n`,
and `D = orderOf (2 : ZMod M)`, then `(M : ℤ) ∣ u ^ (D / Nat.gcd D (n - s)) - 1`. -/
theorem shift_order_dvd_u_pow_bound {M s n : ℕ} (hM : 0 < M) (hModd : Odd M) (hsn : s ≤ n)
    (u : ℤ) (hdiv : (M : ℤ) ∣ (2 : ℤ) ^ n - (2 : ℤ) ^ s * u) :
    (M : ℤ) ∣ u ^ (orderOf (2 : ZMod M) / Nat.gcd (orderOf (2 : ZMod M)) (n - s)) - 1 := by
  have : NeZero M := ⟨hM.ne'⟩
  have h2eq : (2 : ZMod M) ^ (n - s) = (u : ZMod M) :=
    (shift_step_mem_A_iff hM hModd hsn u).mp hdiv
  let D := orderOf (2 : ZMod M)
  let g := Nat.gcd D (n - s)
  have hD_dvd : D = g * (D / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left D (n - s))).symm
  have hns_dvd : n - s = g * ((n - s) / g) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right D (n - s))).symm
  have hu_pow : (u : ZMod M) ^ (D / g) = 1 := by
    rw [← h2eq, ← pow_mul]
    have hexp : (n - s) * (D / g) = D * ((n - s) / g) := by
      conv_lhs => rw [hns_dvd]
      conv_rhs => rw [hD_dvd]
      ring
    rw [hexp, pow_mul, pow_orderOf_eq_one, one_pow]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [hu_pow, sub_self]

/-- Unconditional finiteness of the NGW linear-shift locus `orderOf (2 : ZMod (oddPart n)) ∣ L * (n - s)`
for `k = 2 ^ s * u` when `1 < u.natAbs` (`k` not zero and not `±2^i`). -/
theorem finite_ngw_linear_shift_of_not_two_pow {s L : ℕ} {u : ℤ}
    (hL : 0 < L) (hu_gt : 1 < u.natAbs) :
    { n : ℕ | n ∈ A ((2 : ℤ) ^ s * u) ∧
      orderOf (2 : ZMod (oddPart n)) ∣ L * (n - s) }.Finite := by
  have huL_ne : u ^ L - 1 ≠ 0 := by
    intro h0
    have h1 : u ^ L = 1 := sub_eq_zero.mp h0
    have habs : u.natAbs ^ L = 1 := by rw [← Int.natAbs_pow, h1]; rfl
    have habs1 : u.natAbs = 1 := (Nat.pow_eq_one.mp habs).resolve_right hL.ne'
    omega
  have hu_ne0 : u ≠ 0 := by intro h0; simp [h0] at hu_gt
  have hk_ne0 : (2 : ℤ) ^ s * u ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hu_ne0
  let B := ((2 : ℤ) ^ s * u).natAbs * (u ^ L - 1).natAbs + s
  refine (Set.finite_Iic B).subset ?_
  rintro n ⟨hn, hord⟩
  change n ≤ B
  by_cases hsn : s ≤ n
  · have hM_pos : 0 < oddPart n := oddPart_pos hn.1
    have hM_odd : Odd (oddPart n) :=
      Nat.not_even_iff_odd.mp fun ⟨t, ht⟩ => not_two_dvd_oddPart hn.1.ne' ⟨t, by omega⟩
    have hM_dvd_n : oddPart n ∣ n := ⟨2 ^ n.factorization 2, by rw [mul_comm, two_pow_mul_oddPart]⟩
    have hM_dvd : (oddPart n : ℤ) ∣ (2 : ℤ) ^ n - (2 : ℤ) ^ s * u :=
      (Int.natCast_dvd_natCast.mpr hM_dvd_n).trans hn.2
    have h2ns : (2 : ZMod (oddPart n)) ^ (n - s) = (u : ZMod (oddPart n)) :=
      (shift_step_mem_A_iff hM_pos hM_odd hsn u).mp hM_dvd
    have : NeZero (oddPart n) := ⟨hM_pos.ne'⟩
    have huL_1 : (u : ZMod (oddPart n)) ^ L = 1 := by
      calc (u : ZMod (oddPart n)) ^ L = ((2 : ZMod (oddPart n)) ^ (n - s)) ^ L := by rw [h2ns]
        _ = (2 : ZMod (oddPart n)) ^ (L * (n - s)) := by rw [← pow_mul, mul_comm]
        _ = 1 := orderOf_dvd_iff_pow_eq_one.mp hord
    have hM_dvd_uL : (oddPart n : ℤ) ∣ u ^ L - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [huL_1, sub_self]
    have hM_le : oddPart n ≤ (u ^ L - 1).natAbs :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr huL_ne))
        (Int.natCast_dvd.mp (by simpa using hM_dvd_uL))
    have h2_dvd : 2 ^ n.factorization 2 ∣ ((2 : ℤ) ^ s * u).natAbs :=
      Int.natCast_dvd.mp (by simpa using two_pow_dvd_k_of_mem_A hn (Nat.ordProj_dvd n 2))
    have h2_le : 2 ^ n.factorization 2 ≤ ((2 : ℤ) ^ s * u).natAbs :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk_ne0)) h2_dvd
    have hn_eq : n = 2 ^ n.factorization 2 * oddPart n := (two_pow_mul_oddPart (n := n)).symm
    have hmul : 2 ^ n.factorization 2 * oddPart n ≤
        ((2 : ℤ) ^ s * u).natAbs * (u ^ L - 1).natAbs := Nat.mul_le_mul h2_le hM_le
    omega
  · omega

/-- The NGW shift map `n ↦ Int.toNat (2^n - k)`. -/
def ngwShift (k : ℤ) (n : ℕ) : ℕ :=
  Int.toNat ((2 : ℤ) ^ n - k)

private lemma nat_two_mul_lt_two_pow : ∀ m : ℕ, 3 ≤ m → 2 * m < 2 ^ m
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by norm_num
  | m + 4, _ => by
    have ih := nat_two_mul_lt_two_pow (m + 3) (by omega)
    rw [pow_succ']
    omega

private lemma ngwShift_step {k : ℤ} {n : ℕ} (hn2 : 2 ≤ n) (hlt : n + k.natAbs < 2 ^ n) :
    n < ngwShift k n ∧ 2 ≤ ngwShift k n ∧ ngwShift k n + k.natAbs < 2 ^ ngwShift k n := by
  let m := ngwShift k n
  have hnonneg : 0 ≤ (2 : ℤ) ^ n - k := by
    have : (k.natAbs : ℤ) ≤ 2 ^ n := by exact_mod_cast (show k.natAbs ≤ 2 ^ n by omega)
    have hle : k ≤ (k.natAbs : ℤ) := by rcases Int.natAbs_eq k with h | h <;> omega
    linarith
  have hm_cast : (m : ℤ) = (2 : ℤ) ^ n - k := Int.toNat_of_nonneg hnonneg
  have hnm : n < m := by
    have hle : k ≤ (k.natAbs : ℤ) := by rcases Int.natAbs_eq k with h | h <;> omega
    have h1 : (n : ℤ) + (k.natAbs : ℤ) < (2 : ℤ) ^ n := by
      exact_mod_cast hlt
    have h2 : (n : ℤ) < (m : ℤ) := by linarith
    exact_mod_cast h2
  have hm2 : 2 ≤ m := by omega
  have hm_pow : m + k.natAbs < 2 ^ m := by
    by_cases hk0 : 0 ≤ k
    · have hk_eq : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk0
      have hsum : ((m + k.natAbs : ℕ) : ℤ) = (2 : ℤ) ^ n := by
        rw [Nat.cast_add, hm_cast, hk_eq]; ring
      have hsum_nat : m + k.natAbs = 2 ^ n := by exact_mod_cast hsum
      rw [hsum_nat]
      exact Nat.pow_lt_pow_right (by norm_num) hnm
    · have hk_lt : k < 0 := lt_of_not_ge hk0
      have hk_eq : -(k.natAbs : ℤ) = k := by
        have := Int.natAbs_of_nonneg (by omega : 0 ≤ -k)
        omega
      have hm_gt_k : k.natAbs < m := by
        have h1 : (m : ℤ) = (2 : ℤ) ^ n + (k.natAbs : ℤ) := by linarith
        have hm_nat : m = 2 ^ n + k.natAbs := by exact_mod_cast h1
        have h2n_pos : 0 < 2 ^ n := by positivity
        omega
      have hm3 : 3 ≤ m := by omega
      have h2m := nat_two_mul_lt_two_pow m hm3
      omega
  exact ⟨hnm, hm2, hm_pow⟩

/-- **Alekseyev-type no-cycle bound:** once `2 ≤ n` and `n + |k| < 2^n`, iterates `(ngwShift k)^[t] n`
(`t ≥ 1`) are strictly larger than `n`, so no cycle exists in this super-threshold region. -/
theorem alekseyev_no_nontrivial_power_cycle {k : ℤ} {n t : ℕ}
    (hn2 : 2 ≤ n) (hlt : n + k.natAbs < 2 ^ n) (ht : 1 ≤ t) :
    n < (ngwShift k)^[t] n := by
  have hinv : ∀ u : ℕ, 1 ≤ u →
      n < (ngwShift k)^[u] n ∧ 2 ≤ (ngwShift k)^[u] n ∧
        (ngwShift k)^[u] n + k.natAbs < 2 ^ ((ngwShift k)^[u] n) := by
    intro u
    induction u with
    | zero => intro h0; omega
    | succ u ih =>
      intro _
      rcases Nat.eq_zero_or_pos u with rfl | hu
      · simpa using ngwShift_step hn2 hlt
      · obtain ⟨hnu, hu2, hult⟩ := ih hu
        rw [Function.iterate_succ_apply']
        obtain ⟨h1, h2, h3⟩ := ngwShift_step hu2 hult
        exact ⟨lt_trans hnu h1, h2, h3⟩
  exact (hinv t ht).1

/-- **Bang-index order bound:** for `k ∉ {-1, 0, 1}`, `n ∈ A k`, and `p ∈ (oddPart n).primeFactors`,
setting `d := orderOf (2 : ZMod p)` and `r := d / Nat.gcd d n` (`= orderOf (k : ZMod p)`),
we have `d < p` and `p ≤ (k ^ r - 1).natAbs`. -/
theorem bang_adjoin_index_bound {k : ℤ} (hk1 : k ≠ 1) (hkm1 : k ≠ -1) {n p : ℕ}
    (hn : n ∈ A k) (hp : p ∈ (oddPart n).primeFactors) :
    orderOf (2 : ZMod p) < p ∧
      p ≤ (k ^ (orderOf (2 : ZMod p) / Nat.gcd (orderOf (2 : ZMod p)) n) - 1).natAbs := by
  have hp_pr := Nat.prime_of_mem_primeFactors hp
  have hpo : p ∣ oddPart n := Nat.dvd_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := fun h => not_two_dvd_oddPart hn.1.ne' (h ▸ hpo)
  have hcop2p : Nat.Coprime (2 ^ n.factorization 2) p :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_pr).mp h).symm).pow_left _
  have hpn : p ∣ n := hpo.trans ⟨2 ^ n.factorization 2, by rw [mul_comm, two_pow_mul_oddPart]⟩
  have : Fact p.Prime := ⟨hp_pr⟩
  have h2ne0 : (2 : ZMod p) ≠ 0 := fun h => hp2 (by
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)
    exact (Nat.prime_dvd_prime_iff_eq hp_pr Nat.prime_two).mp this)
  let d := orderOf (2 : ZMod p)
  let g := Nat.gcd d n
  let r := d / g
  have hd_lt_p : d < p := by
    have h1 := Nat.le_of_dvd (by have := hp_pr.two_le; omega) (ZMod.orderOf_dvd_card_sub_one h2ne0)
    have := hp_pr.two_le
    omega
  have hr_pos : 0 < r := by
    have hd_pos := orderOf_two_zmod_pos hp_pr.pos (fun h2 =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_pr).mp h2).symm)
    exact Nat.div_pos (Nat.le_of_dvd hd_pos (Nat.gcd_dvd_left d n))
      (Nat.gcd_pos_of_pos_left n hd_pos)
  have hkr_ne : k ^ r - 1 ≠ 0 := by
    intro h0
    have h1 : k ^ r = 1 := sub_eq_zero.mp h0
    have habs : k.natAbs ^ r = 1 := by rw [← Int.natAbs_pow, h1]; rfl
    have habs1 : k.natAbs = 1 := (Nat.pow_eq_one.mp habs).resolve_right hr_pos.ne'
    rcases Int.natAbs_eq k with hpos | hneg
    · exact hk1 (by omega)
    · exact hkm1 (by omega)
  have hp_dvd_kr : (p : ℤ) ∣ k ^ r - 1 := by
    have h2n_k : (2 : ZMod p) ^ n = (k : ZMod p) := by
      have hp_dvd : (p : ℤ) ∣ (2 : ℤ) ^ n - k :=
        (Int.natCast_dvd_natCast.mpr hpn).trans hn.2
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hp_dvd
      push_cast at hz
      exact sub_eq_zero.mp hz
    have hkr_1 : (k : ZMod p) ^ r = 1 := by
      rw [← h2n_k, ← pow_mul]
      have hd_eq : d = g * r := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d n)).symm
      have hn_eq : n = g * (n / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d n)).symm
      have hexp : n * r = d * (n / g) := by
        conv_lhs => rw [hn_eq]
        conv_rhs => rw [hd_eq]
        ring
      rw [hexp, pow_mul, pow_orderOf_eq_one, one_pow]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hkr_1, sub_self]
  have hp_le : p ≤ (k ^ r - 1).natAbs :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hkr_ne))
      (Int.natCast_dvd.mp (by simpa using hp_dvd_kr))
  exact ⟨hd_lt_p, hp_le⟩

end ProofGen.Erdos479
