module

public import ProofGen.Erdos479.ClosingReductions

/-!
# Erdős Problem 479: Phase 4 — Weakened Criteria, `H_adjoin` Refutations & `T_3` Obstruction

This module formalizes the Phase 4 Priority 1 & Analytic Reduction results:

1. **Refutations of `H_adjoin` and `H_pair` on Solved Cases:**
   - `two_pow_mul_odd_gt_one_not_mem_neg_two_pow`: General 2-adic descent across ALL
     odd `m > 1` (arbitrary `ω_o(m)`), showing `2^a * m ∉ A (-2^(2^a))`.
   - `not_H_adjoin_neg_two_pow_pow`: `H_adjoin (-2^(2^a))` is FALSE for every `a ≥ 1`.
   - `not_H_adjoin_zero` & `not_H_pair_zero`: `H_adjoin 0` and `H_pair 0` are FALSE.
2. **Weakened Sufficient Criteria & Equivalences:**
   - **(C1) 2-Adic Odd-Part Partition:** `two_pow_oddPart_infinite_implies_solutionSet_infinite`,
     `A_infinite_iff_exists_two_pow_oddPart_infinite`, `odd_k_solutionSet_infinite_iff`.
   - **(C2) Seeded Inductive Adjoining:** `H_seeded_coprime_adjoin`, `H_seeded_noncoprime_adjoin`,
     `H_seeded_coprime_adjoin_implies_infinite`, `H_seeded_noncoprime_adjoin_implies_infinite`,
     plus non-coprime boosting iff lemmas `adjoin_odd_prime_pow_boost_iff` and
     `adjoin_two_pow_boost_iff`.
   - **(C3) Arbitrary-Support Multi-Prime & Anchored Pair:** `H_multi_pair`,
     `H_multi_pair_iff_solutionSet_infinite`, `H_anchor_pair`, `H_anchor_pair_implies_infinite`.
   - **(C4) Exact Modular CRT System:** `two_pow_mul_prod_prime_pow_mem_A_iff` and
     `two_pow_mul_prod_prime_pow_mem_A_iff_orderOf`.
3. **Analytic Reduction & Refutation of Phase 3 `T_3`:**
   - `not_T3_of_two_pow_gt_natAbs`: no prime `p ∣ 2^n - k` has `orderOf (2 : ZMod p) = 2^n`
     once `k.natAbs < 2^n` (for `k ∉ {-1, 0, 1}`).
   - `H_analytic`, `H_analytic_anchored`, `H_analytic_iff_H_pair`,
     `H_analytic_implies_solutionSet_infinite`, `H_analytic_implies_anchored`,
     `H_analytic_anchored_implies_solutionSet_infinite`.
4. **Unified Weakened Closing Reduction:** `erdos_479_reduced_to_weakened`.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. General 2-Adic Descent & Refutations of `H_adjoin` / `H_pair` -/

private lemma factorization_two_eq_succ_of_dvd_two_mul_not_dvd_aux {d x : ℕ}
    (hd : 0 < d) (hx : 0 < x) (h2 : d ∣ 2 * x) (hnot : ¬ d ∣ x) :
    d.factorization 2 = x.factorization 2 + 1 := by
  have hle_mul : d.factorization 2 ≤ (2 * x).factorization 2 :=
    (Nat.factorization_le_iff_dvd hd.ne' (by omega)).mpr h2 2
  have h2_fac : (2 * x).factorization 2 = x.factorization 2 + 1 := by
    rw [Nat.factorization_mul (by decide) hx.ne', Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two]
    ring
  rw [h2_fac] at hle_mul
  by_contra hne
  have hle_x : d.factorization 2 ≤ x.factorization 2 := by omega
  apply hnot
  refine (Nat.factorization_le_iff_dvd hd.ne' hx.ne').mp fun r => ?_
  by_cases hr2 : r = 2
  · subst hr2; exact hle_x
  · have hle_r := (Nat.factorization_le_iff_dvd hd.ne' (by omega)).mpr h2 r
    rw [Nat.factorization_mul (by decide) hx.ne', Finsupp.add_apply,
      Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_of_ne hr2, zero_add] at hle_r
    exact hle_r

/-- **General 2-Adic Descent Theorem:**
For every `a ≥ 0` and every odd `m > 1` (of arbitrary `ω_o(m) ≥ 1`),
`2 ^ a * m ∉ A (-2 ^ (2 ^ a))`. -/
theorem two_pow_mul_odd_gt_one_not_mem_neg_two_pow {a m : ℕ}
    (hm_odd : Odd m) (hm_gt : 1 < m) :
    2 ^ a * m ∉ A (-((2 : ℤ) ^ (2 ^ a))) := by
  intro hn
  have hm_sub_pos : 0 < m - 1 := by omega
  have hm_sub_even : 2 ∣ m - 1 := by
    obtain ⟨t, ht⟩ := hm_odd
    exact ⟨t, by omega⟩
  let v := (m - 1).factorization 2
  have hv_ge : 1 ≤ v := by
    have hpow2 : 2 ^ 1 ∣ m - 1 := by simpa using hm_sub_even
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm_sub_pos.ne').mp hpow2
  have hmod_all : ∀ p ∈ m.primeFactors,
      p ^ m.factorization p ≡ 1 [MOD 2 ^ (v + 1)] := by
    intro p hp_pf
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have hp2 : p ≠ 2 := by
      rintro rfl
      have h2m : 2 ∣ m := Nat.dvd_of_mem_primeFactors hp_pf
      obtain ⟨t, ht⟩ := hm_odd
      omega
    have : Fact p.Prime := ⟨hp⟩
    have h2ne0 : (2 : ZMod p) ≠ 0 := fun h => hp2 (by
      have := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
    have hp_dvd : (p : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * m) - (-((2 : ℤ) ^ (2 ^ a))) :=
      (Int.natCast_dvd_natCast.mpr ((Nat.dvd_of_mem_primeFactors hp_pf).trans
        (dvd_mul_left m (2 ^ a)))).trans hn.2
    have hz : (2 : ZMod p) ^ (2 ^ a * m) + (2 : ZMod p) ^ (2 ^ a) = 0 := by
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hp_dvd
      push_cast at h0
      rwa [sub_neg_eq_add] at h0
    have hsplit : 2 ^ a * m = 2 ^ a + 2 ^ a * (m - 1) := by
      calc 2 ^ a * m = 2 ^ a * (1 + (m - 1)) := by congr 1; omega
        _ = 2 ^ a + 2 ^ a * (m - 1) := by ring
    have h2a_unit : IsUnit ((2 : ZMod p) ^ (2 ^ a)) := (Ne.isUnit h2ne0).pow (2 ^ a)
    have hneg1 : (2 : ZMod p) ^ (2 ^ a * (m - 1)) = -1 := by
      rw [hsplit, pow_add] at hz
      have hfac : ((2 : ZMod p) ^ (2 ^ a * (m - 1)) + 1) * (2 : ZMod p) ^ (2 ^ a) = 0 := by
        calc ((2 : ZMod p) ^ (2 ^ a * (m - 1)) + 1) * (2 : ZMod p) ^ (2 ^ a)
            = (2 : ZMod p) ^ (2 ^ a) * (2 : ZMod p) ^ (2 ^ a * (m - 1)) +
                (2 : ZMod p) ^ (2 ^ a) := by ring
          _ = 0 := hz
      exact eq_neg_of_add_eq_zero_left (h2a_unit.mul_left_eq_zero.mp hfac)
    have h1 : (2 : ZMod p) ^ (2 * (2 ^ a * (m - 1))) = 1 := by
      rw [mul_comm, pow_mul, hneg1]; norm_num
    have hord_dvd : orderOf (2 : ZMod p) ∣ 2 * (2 ^ a * (m - 1)) :=
      orderOf_dvd_iff_pow_eq_one.mpr h1
    have hord_ndvd : ¬ orderOf (2 : ZMod p) ∣ 2 ^ a * (m - 1) := by
      intro h
      have hp1 := orderOf_dvd_iff_pow_eq_one.mp h
      rw [hneg1] at hp1
      have h20 : (2 : ZMod p) = 0 := by linear_combination -hp1
      exact hp2 (by
        have := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h20)
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
    have hx_pos : 0 < 2 ^ a * (m - 1) := Nat.mul_pos (by positivity) hm_sub_pos
    have hord_pos : 0 < orderOf (2 : ZMod p) :=
      Nat.pos_of_dvd_of_pos hord_dvd (Nat.mul_pos (by decide) hx_pos)
    have hfac2 := factorization_two_eq_succ_of_dvd_two_mul_not_dvd_aux
      hord_pos hx_pos hord_dvd hord_ndvd
    have hx_fac2 : (2 ^ a * (m - 1)).factorization 2 = a + v := by
      rw [Nat.factorization_mul (by positivity) hm_sub_pos.ne', Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.Prime.factorization_self Nat.prime_two, mul_one]
    have hv_le_ord : v + 1 ≤ (orderOf (2 : ZMod p)).factorization 2 := by omega
    have he_pos : 1 ≤ m.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hp (by omega) (Nat.dvd_of_mem_primeFactors hp_pf)
    have hdp_dvd := (orderOf_two_dvd_pred_and_pow_sub_one hp hp2 he_pos).2
    have hpe_pos : 0 < p ^ m.factorization p - 1 := by
      have : 3 ≤ p := by have := hp.two_le; omega
      have : p ≤ p ^ m.factorization p := Nat.le_self_pow (by omega) p
      omega
    have hv_le_pe : v + 1 ≤ (p ^ m.factorization p - 1).factorization 2 :=
      hv_le_ord.trans
        ((Nat.factorization_le_iff_dvd hord_pos.ne' hpe_pos.ne').mpr hdp_dvd 2)
    have h2v_dvd : 2 ^ (v + 1) ∣ p ^ m.factorization p - 1 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hpe_pos.ne').mpr hv_le_pe
    have hpe_ge1 : 1 ≤ p ^ m.factorization p := pow_pos hp.pos _
    exact ((Nat.modEq_iff_dvd' hpe_ge1).mpr h2v_dvd).symm
  have hm_prod_mod : m ≡ 1 [MOD 2 ^ (v + 1)] := by
    have hm_eq := Nat.prod_primeFactors_pow_factorization (by omega : m ≠ 0)
    conv_lhs => rw [hm_eq]
    exact Finset.prod_induction (fun p => p ^ m.factorization p)
      (fun x => x ≡ 1 [MOD 2 ^ (v + 1)])
      (fun x y hx hy => by simpa [one_mul] using hx.mul hy)
      (by simp [Nat.ModEq])
      hmod_all
  have hm_dvd_sub : 2 ^ (v + 1) ∣ m - 1 :=
    (Nat.modEq_iff_dvd' (by omega : 1 ≤ m)).mp hm_prod_mod.symm
  have hv_le : v + 1 ≤ v :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm_sub_pos.ne').mp hm_dvd_sub
  omega

/-- `H_adjoin(-(2^(2^a)))` is FALSE for EVERY `a ≥ 1`, witnessed by `n = 2^a ∈ A(-(2^(2^a)))`. -/
theorem not_H_adjoin_neg_two_pow_pow {a : ℕ} (ha : 1 ≤ a) :
    ¬ (∀ n ∈ A (-((2 : ℤ) ^ (2 ^ a))), ∃ Q : ℕ, 1 < Q ∧ Nat.Coprime n Q ∧
      (-((2 : ℤ) ^ (2 ^ a))) ^ Q ≡ -((2 : ℤ) ^ (2 ^ a)) [ZMOD (n : ℤ)] ∧
      (Q : ℤ) ∣ (2 : ℤ) ^ (n * Q) - (-((2 : ℤ) ^ (2 ^ a)))) := by
  intro h
  have h2a_mem : 2 ^ a ∈ A (-((2 : ℤ) ^ (2 ^ a))) := by
    refine ⟨by positivity, ?_⟩
    push_cast
    rw [sub_neg_eq_add]
    exact dvd_add (pow_dvd_pow (2 : ℤ) Nat.lt_two_pow_self.le)
      (pow_dvd_pow (2 : ℤ) Nat.lt_two_pow_self.le)
  obtain ⟨Q, hQ1, hcop, hkQ, hQdvd⟩ := h (2 ^ a) h2a_mem
  have hmem : 2 ^ a * Q ∈ A (-((2 : ℤ) ^ (2 ^ a))) :=
    adjoin_coprime_of_dvd h2a_mem (by omega) hcop hQdvd hkQ
  have hQ_odd : Odd Q := by
    have h2dvd : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    have hndvd : ¬ 2 ∣ Q := fun h2Q => by
      have : 2 ∣ Nat.gcd (2 ^ a) Q := Nat.dvd_gcd h2dvd h2Q
      rw [hcop] at this
      omega
    exact Nat.odd_iff.mpr (by omega)
  exact two_pow_mul_odd_gt_one_not_mem_neg_two_pow hQ_odd hQ1 hmem

/-- `H_adjoin 0` is FALSE, witnessed by `n = 2 ∈ A 0`. -/
theorem not_H_adjoin_zero :
    ¬ (∀ n ∈ A 0, ∃ Q : ℕ, 1 < Q ∧ Nat.Coprime n Q ∧
      (0 : ℤ) ^ Q ≡ 0 [ZMOD (n : ℤ)] ∧ (Q : ℤ) ∣ (2 : ℤ) ^ (n * Q) - 0) := by
  intro h
  have h2_mem : 2 ∈ A 0 := ⟨by norm_num, by norm_num⟩
  obtain ⟨Q, hQ1, hcop, _, hQdvd⟩ := h 2 h2_mem
  have h2ndvdQ : ¬ 2 ∣ Q := fun h2Q => by
    have : 2 ∣ Nat.gcd 2 Q := Nat.dvd_gcd dvd_rfl h2Q
    rw [hcop] at this
    omega
  have hQ_nat : Q ∣ 2 ^ (2 * Q) := Int.natCast_dvd_natCast.mp (by simpa using hQdvd)
  have hmin_pr : Q.minFac.Prime := Nat.minFac_prime (by omega)
  have hmin_dvd : Q.minFac ∣ 2 ^ (2 * Q) := (Nat.minFac_dvd Q).trans hQ_nat
  have hmin_eq2 : Q.minFac = 2 :=
    (Nat.prime_dvd_prime_iff_eq hmin_pr Nat.prime_two).mp (hmin_pr.dvd_of_dvd_pow hmin_dvd)
  exact h2ndvdQ (hmin_eq2 ▸ Nat.minFac_dvd Q)

/-- `H_pair 0` is FALSE. -/
theorem not_H_pair_zero :
    ¬ (∀ B : ℕ, ∃ a p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧
      B < p ∧ B < q ∧ ((2 ^ a : ℕ) : ℤ) ∣ (0 : ℤ) ∧
      (p : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * q) - 0 ∧
      (q : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * p) - 0) := by
  intro h
  obtain ⟨a, p, q, hp, _, hp2, _, _, _, _, _, hp_dvd, _⟩ := h 0
  have hp_nat : p ∣ 2 ^ (2 ^ a * q) := Int.natCast_dvd_natCast.mp (by simpa using hp_dvd)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp_nat))

/-! ## 2. Criterion C1: 2-Adic Odd-Part Partition Equivalence -/

/-- Unconditional 2-adic odd-part sufficiency (for all `k ≠ 1`). -/
theorem two_pow_oddPart_infinite_implies_solutionSet_infinite {k : ℤ} (hk : k ≠ 1)
    (h : ∃ a : ℕ, ((2 ^ a : ℕ) : ℤ) ∣ k ∧
      { m : ℕ | Odd m ∧ (m : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * m) - k }.Infinite) :
    (solutionSet k).Infinite := by
  rw [solutionSet_eq_A hk]
  obtain ⟨a, h2ak, hSinf⟩ := h
  let f : ℕ → ℕ := fun m => 2 ^ a * m
  have hf_inj : Set.InjOn f { m : ℕ | Odd m ∧ (m : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * m) - k } := by
    intro x _ y _ hxy
    exact Nat.mul_left_cancel (by positivity) hxy
  refine (hSinf.image hf_inj).mono ?_
  rintro _ ⟨m, ⟨hm_odd, hm_dvd⟩, rfl⟩
  have hm_pos : 0 < m := hm_odd.pos
  have ha_le : a ≤ 2 ^ a * m :=
    Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hm_pos)
  have hcop : Nat.Coprime (2 ^ a) m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2m => by
      obtain ⟨t, ht⟩ := hm_odd
      omega).pow_left a
  have hcopZ : IsCoprime ((2 ^ a : ℕ) : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  refine ⟨Nat.mul_pos (by positivity) hm_pos, ?_⟩
  refine hcopZ.mul_dvd ?_ hm_dvd
  have h2pow : ((2 ^ a : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * m) := by
    change ((2 : ℤ) ^ a) ∣ (2 : ℤ) ^ (2 ^ a * m)
    exact pow_dvd_pow (2 : ℤ) ha_le
  exact dvd_sub h2pow h2ak

/-- Exact 2-adic odd-part partition equivalence for every `k ≠ 0`. -/
theorem A_infinite_iff_exists_two_pow_oddPart_infinite {k : ℤ} (hk0 : k ≠ 0) :
    (A k).Infinite ↔ ∃ a : ℕ, ((2 ^ a : ℕ) : ℤ) ∣ k ∧
      { m : ℕ | Odd m ∧ (m : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * m) - k }.Infinite := by
  constructor
  · intro hAinf
    by_contra hno
    push Not at hno
    let I_k : Finset ℕ := (Finset.Iic k.natAbs).filter (fun a => ((2 ^ a : ℕ) : ℤ) ∣ k)
    have hsub : A k ⊆ ⋃ a ∈ I_k,
        (fun m => 2 ^ a * m) '' { m : ℕ | Odd m ∧ (m : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * m) - k } := by
      intro n hn
      simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_Iic,
        Set.mem_image, Set.mem_ofPred_eq, exists_prop, I_k]
      let a := n.factorization 2
      let m := oddPart n
      have h2a_dvd_n : 2 ^ a ∣ n := Nat.ordProj_dvd n 2
      have h2ak : ((2 ^ a : ℕ) : ℤ) ∣ k := two_pow_dvd_k_of_mem_A hn h2a_dvd_n
      have ha_le : a ≤ k.natAbs := by
        have hnat : 2 ^ a ∣ k.natAbs := Int.natCast_dvd.mp (by simpa using h2ak)
        have hle : 2 ^ a ≤ k.natAbs :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk0)) hnat
        exact Nat.lt_two_pow_self.le.trans hle
      have hm_odd : Odd m := by
        have hndvd := not_two_dvd_oddPart hn.1.ne'
        exact Nat.odd_iff.mpr (by omega)
      have hm_dvd_n : m ∣ n := Nat.div_dvd_of_dvd h2a_dvd_n
      have hmn_eq : 2 ^ a * m = n := two_pow_mul_oddPart
      have hm_dvd : (m : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * m) - k := by
        rw [hmn_eq]
        exact (Int.natCast_dvd_natCast.mpr hm_dvd_n).trans hn.2
      exact ⟨a, ⟨ha_le, h2ak⟩, m, ⟨hm_odd, hm_dvd⟩, hmn_eq⟩
    have hUfin : (⋃ a ∈ I_k,
        (fun m => 2 ^ a * m) ''
          { m : ℕ | Odd m ∧ (m : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * m) - k }).Finite := by
      refine Set.Finite.biUnion (Finset.finite_toSet I_k) fun a ha => ?_
      have h2ak : ((2 ^ a : ℕ) : ℤ) ∣ k := (Finset.mem_filter.mp ha).2
      exact (hno a h2ak).image _
    exact hAinf (hUfin.subset hsub)
  · rintro ⟨a, h2ak, hSinf⟩
    have hsub : (fun m => 2 ^ a * m) ''
        { m : ℕ | Odd m ∧ (m : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * m) - k } ⊆ A k := by
      rintro _ ⟨m, ⟨hm_odd, hm_dvd⟩, rfl⟩
      have hm_pos : 0 < m := hm_odd.pos
      have ha_le : a ≤ 2 ^ a * m :=
        Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hm_pos)
      have hcop : Nat.Coprime (2 ^ a) m :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2m => by
          obtain ⟨t, ht⟩ := hm_odd; omega).pow_left a
      refine ⟨Nat.mul_pos (by positivity) hm_pos, ?_⟩
      push_cast
      exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd
        (dvd_sub (by push_cast; exact pow_dvd_pow (2 : ℤ) ha_le) h2ak) hm_dvd
    have hf_inj : Set.InjOn (fun m => 2 ^ a * m)
        { m : ℕ | Odd m ∧ (m : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * m) - k } :=
      fun x _ y _ hxy => Nat.mul_left_cancel (by positivity) hxy
    exact (hSinf.image hf_inj).mono hsub

/-- Odd-`k` specialization of C1. -/
theorem odd_k_solutionSet_infinite_iff {k : ℤ} (hk1 : k ≠ 1) (hkodd : k % 2 = 1) :
    (solutionSet k).Infinite ↔ { m : ℕ | Odd m ∧ (m : ℤ) ∣ (2 : ℤ) ^ m - k }.Infinite := by
  have hk0 : k ≠ 0 := by omega
  rw [solutionSet_eq_A hk1, A_infinite_iff_exists_two_pow_oddPart_infinite hk0]
  constructor
  · rintro ⟨a, h2ak, hinf⟩
    have ha0 : a = 0 := by
      by_contra ha_ne
      have h2_dvd : (2 : ℤ) ∣ ((2 ^ a : ℕ) : ℤ) := by
        exact_mod_cast dvd_pow_self 2 ha_ne
      have h2k : (2 : ℤ) ∣ k := h2_dvd.trans h2ak
      omega
    subst ha0
    simpa using hinf
  · intro hinf
    exact ⟨0, by norm_num, by simpa using hinf⟩

/-! ## 3. Criterion C2: Seeded Inductive Adjoining & Non-Coprime Boosting -/

/-- Seeded coprime inductive adjoining (drops universal `∀ n ∈ A k`). -/
def H_seeded_coprime_adjoin (k : ℤ) : Prop :=
  ∃ P : Set ℕ, P.Nonempty ∧ P ⊆ A k ∧
    ∀ n ∈ P, ∃ Q : ℕ, 1 < Q ∧ Nat.Coprime n Q ∧
      k ^ Q ≡ k [ZMOD (n : ℤ)] ∧ (Q : ℤ) ∣ (2 : ℤ) ^ (n * Q) - k ∧ n * Q ∈ P

/-- Seeded non-coprime inductive adjoining (drops both `∀ n ∈ A k` and coprimality). -/
def H_seeded_noncoprime_adjoin (k : ℤ) : Prop :=
  ∃ P : Set ℕ, P.Nonempty ∧ P ⊆ A k ∧
    ∀ n ∈ P, ∃ Q : ℕ, 1 < Q ∧ n * Q ∈ P

theorem H_adjoin_implies_seeded_coprime {k : ℤ} (hk : k ≠ 1)
    (hstep : ∀ n ∈ A k, ∃ Q : ℕ, 1 < Q ∧ Nat.Coprime n Q ∧
      k ^ Q ≡ k [ZMOD (n : ℤ)] ∧ (Q : ℤ) ∣ (2 : ℤ) ^ (n * Q) - k) :
    H_seeded_coprime_adjoin k := by
  refine ⟨A k, ?_, Set.Subset.rfl, fun n hn => ?_⟩
  · obtain ⟨n₀, _, hn₀⟩ := exists_gt_one_mem_A hk
    exact ⟨n₀, hn₀⟩
  · obtain ⟨Q, hQ1, hcop, hkQ, hQdvd⟩ := hstep n hn
    exact ⟨Q, hQ1, hcop, hkQ, hQdvd, adjoin_coprime_of_dvd hn (by omega) hcop hQdvd hkQ⟩

theorem H_seeded_coprime_implies_noncoprime {k : ℤ}
    (h : H_seeded_coprime_adjoin k) : H_seeded_noncoprime_adjoin k := by
  rcases h with ⟨P, hPne, hPA, hstep⟩
  refine ⟨P, hPne, hPA, fun n hn => ?_⟩
  obtain ⟨Q, hQ1, _, _, _, hnQP⟩ := hstep n hn
  exact ⟨Q, hQ1, hnQP⟩

theorem H_seeded_noncoprime_adjoin_implies_infinite {k : ℤ} (hk : k ≠ 1)
    (h : H_seeded_noncoprime_adjoin k) : (solutionSet k).Infinite := by
  rw [solutionSet_eq_A hk]
  rcases h with ⟨P, ⟨n₀, hn₀P⟩, hPA, hstep⟩
  refine Set.infinite_of_forall_exists_gt fun M => ?_
  have hex : ∀ m : ℕ, ∃ n ∈ P, m < n := by
    intro m
    induction m with
    | zero => exact ⟨n₀, hn₀P, (hPA hn₀P).1⟩
    | succ m ih =>
      obtain ⟨n, hnP, hmn⟩ := ih
      obtain ⟨Q, hQ1, hnQP⟩ := hstep n hnP
      have hlt : n < n * Q := lt_mul_of_one_lt_right (hPA hnP).1 hQ1
      exact ⟨n * Q, hnQP, by omega⟩
  obtain ⟨n, hnP, hMn⟩ := hex M
  exact ⟨n, hPA hnP, hMn⟩

theorem H_seeded_coprime_adjoin_implies_infinite {k : ℤ} (hk : k ≠ 1)
    (h : H_seeded_coprime_adjoin k) : (solutionSet k).Infinite :=
  H_seeded_noncoprime_adjoin_implies_infinite hk (H_seeded_coprime_implies_noncoprime h)

/-- Exact odd prime-power non-coprime boosting equivalence:
`(M * p^a) * p^e ∈ A k ↔ k^(p^e) ≡ k [ZMOD M] ∧ (p^(a+e) : ℤ) ∣ k^(p-1) - 1`. -/
theorem adjoin_odd_prime_pow_boost_iff {k : ℤ} {M p a e : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a) (he : 1 ≤ e) (hpM : ¬ p ∣ M)
    (hn : M * p ^ a ∈ A k) :
    (M * p ^ a) * p ^ e ∈ A k ↔
      k ^ (p ^ e) ≡ k [ZMOD (M : ℤ)] ∧ ((p ^ (a + e) : ℕ) : ℤ) ∣ k ^ (p - 1) - 1 := by
  have hM_pos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    rw [hM0, zero_mul] at hn
    exact hn.1.ne' rfl
  have hcop_M_pae : Nat.Coprime M (p ^ (a + e)) :=
    (hp.coprime_iff_not_dvd.mpr hpM).symm.pow_right (a + e)
  have hcop_Z : IsCoprime (M : ℤ) ((p ^ (a + e) : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr hcop_M_pae
  have hp_dvd_Mpa : (p ^ a : ℕ) ∣ M * p ^ a := dvd_mul_left _ _
  have hpa_dvd : ((p ^ a : ℕ) : ℤ) ∣ (2 : ℤ) ^ (M * p ^ a) - k :=
    (Int.natCast_dvd_natCast.mpr hp_dvd_Mpa).trans hn.2
  have hp_2M : (p : ℤ) ∣ (2 : ℤ) ^ M - k :=
    ((odd_prime_pow_dvd_two_pow_mul_sub_iff hp hp2 ha).mp hpa_dvd).1
  have hmul_assoc : (M * p ^ a) * p ^ e = M * p ^ (a + e) := by
    rw [mul_assoc, ← pow_add]
  have hpos : 0 < (M * p ^ a) * p ^ e :=
    Nat.mul_pos hn.1 (pow_pos hp.pos e)
  have hM_dvd_n : (M : ℤ) ∣ (2 : ℤ) ^ (M * p ^ a) - k :=
    (Int.natCast_dvd_natCast.mpr (dvd_mul_right M (p ^ a))).trans hn.2
  have h2n_mod_M : (2 : ℤ) ^ (M * p ^ a) ≡ k [ZMOD (M : ℤ)] :=
    Int.ModEq.symm (Int.modEq_iff_dvd.mpr hM_dvd_n)
  have hM_iff : (M : ℤ) ∣ (2 : ℤ) ^ ((M * p ^ a) * p ^ e) - k ↔
      k ^ (p ^ e) ≡ k [ZMOD (M : ℤ)] := by
    have hpow := h2n_mod_M.pow (p ^ e)
    rw [← pow_mul] at hpow
    constructor
    · intro hdiv
      have h2 := Int.ModEq.symm (Int.modEq_iff_dvd.mpr hdiv)
      exact hpow.symm.trans h2
    · intro hkpe
      exact (hpow.trans hkpe).symm.dvd
  have hpe_iff : ((p ^ (a + e) : ℕ) : ℤ) ∣ (2 : ℤ) ^ ((M * p ^ a) * p ^ e) - k ↔
      ((p ^ (a + e) : ℕ) : ℤ) ∣ k ^ (p - 1) - 1 := by
    rw [hmul_assoc, odd_prime_pow_dvd_two_pow_mul_sub_iff hp hp2 (by omega)]
    exact ⟨fun h => h.2, fun h => ⟨hp_2M, h⟩⟩
  constructor
  · intro hmem
    have hM_div : (M : ℤ) ∣ (2 : ℤ) ^ ((M * p ^ a) * p ^ e) - k :=
      (Int.natCast_dvd_natCast.mpr ((dvd_mul_right M (p ^ a)).trans (dvd_mul_right _ _))).trans hmem.2
    have hpe_div : ((p ^ (a + e) : ℕ) : ℤ) ∣ (2 : ℤ) ^ ((M * p ^ a) * p ^ e) - k := by
      have hnat : p ^ (a + e) ∣ (M * p ^ a) * p ^ e := by
        rw [hmul_assoc]; exact dvd_mul_left _ _
      exact (Int.natCast_dvd_natCast.mpr hnat).trans hmem.2
    exact ⟨hM_iff.mp hM_div, hpe_iff.mp hpe_div⟩
  · rintro ⟨hkpe, hwie⟩
    refine ⟨hpos, ?_⟩
    have hcast : (((M * p ^ a) * p ^ e : ℕ) : ℤ) = (M : ℤ) * ((p ^ (a + e) : ℕ) : ℤ) := by
      rw [hmul_assoc]; push_cast; rfl
    rw [hcast]
    exact hcop_Z.mul_dvd (hM_iff.mpr hkpe) (hpe_iff.mpr hwie)

/-- Exact 2-power non-coprime boosting equivalence:
`(2^a * m) * 2^e ∈ A k ↔ (2^(a+e) : ℤ) ∣ k ∧ k^(2^e) ≡ k [ZMOD m]`. -/
theorem adjoin_two_pow_boost_iff {k : ℤ} {a m e : ℕ}
    (hm : Odd m) (hn : 2 ^ a * m ∈ A k) :
    (2 ^ a * m) * 2 ^ e ∈ A k ↔
      ((2 ^ (a + e) : ℕ) : ℤ) ∣ k ∧ k ^ (2 ^ e) ≡ k [ZMOD (m : ℤ)] := by
  have hm_pos : 0 < m := hm.pos
  have hmul_eq : (2 ^ a * m) * 2 ^ e = 2 ^ (a + e) * m := by
    rw [pow_add]; ring
  have hcop : Nat.Coprime (2 ^ (a + e)) m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2m => by
      obtain ⟨t, ht⟩ := hm; omega).pow_left (a + e)
  have hcopZ : IsCoprime ((2 ^ (a + e) : ℕ) : ℤ) (m : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr hcop
  have hpos : 0 < (2 ^ a * m) * 2 ^ e := Nat.mul_pos hn.1 (by positivity)
  have hm_dvd_n : (m : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * m) - k :=
    (Int.natCast_dvd_natCast.mpr (dvd_mul_left m (2 ^ a))).trans hn.2
  have h2n_mod_m : (2 : ℤ) ^ (2 ^ a * m) ≡ k [ZMOD (m : ℤ)] :=
    Int.ModEq.symm (Int.modEq_iff_dvd.mpr hm_dvd_n)
  have hm_iff : (m : ℤ) ∣ (2 : ℤ) ^ ((2 ^ a * m) * 2 ^ e) - k ↔
      k ^ (2 ^ e) ≡ k [ZMOD (m : ℤ)] := by
    have hpow := h2n_mod_m.pow (2 ^ e)
    rw [← pow_mul] at hpow
    constructor
    · intro hdiv
      exact hpow.symm.trans (Int.ModEq.symm (Int.modEq_iff_dvd.mpr hdiv))
    · intro hke
      exact (hpow.trans hke).symm.dvd
  have h2_le_exp : a + e ≤ (2 ^ a * m) * 2 ^ e := by
    rw [hmul_eq]
    exact Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hm_pos)
  have h2_iff : ((2 ^ (a + e) : ℕ) : ℤ) ∣ (2 : ℤ) ^ ((2 ^ a * m) * 2 ^ e) - k ↔
      ((2 ^ (a + e) : ℕ) : ℤ) ∣ k := by
    have hpow2 : ((2 ^ (a + e) : ℕ) : ℤ) ∣ (2 : ℤ) ^ ((2 ^ a * m) * 2 ^ e) := by
      push_cast; exact pow_dvd_pow (2 : ℤ) h2_le_exp
    constructor
    · intro hdiv
      have := dvd_sub hpow2 hdiv
      simpa using this
    · intro hk2
      exact dvd_sub hpow2 hk2
  constructor
  · intro hmem
    have h2_div : ((2 ^ (a + e) : ℕ) : ℤ) ∣ (2 : ℤ) ^ ((2 ^ a * m) * 2 ^ e) - k := by
      have hnat : 2 ^ (a + e) ∣ (2 ^ a * m) * 2 ^ e := by rw [hmul_eq]; exact dvd_mul_right _ _
      exact (Int.natCast_dvd_natCast.mpr hnat).trans hmem.2
    have hm_div : (m : ℤ) ∣ (2 : ℤ) ^ ((2 ^ a * m) * 2 ^ e) - k :=
      (Int.natCast_dvd_natCast.mpr ((dvd_mul_left m (2 ^ a)).trans (dvd_mul_right _ _))).trans hmem.2
    exact ⟨h2_iff.mp h2_div, hm_iff.mp hm_div⟩
  · rintro ⟨hk2, hke⟩
    refine ⟨hpos, ?_⟩
    have hcast : (((2 ^ a * m) * 2 ^ e : ℕ) : ℤ) = ((2 ^ (a + e) : ℕ) : ℤ) * (m : ℤ) := by
      rw [hmul_eq]; push_cast; rfl
    rw [hcast]
    exact hcopZ.mul_dvd (h2_iff.mpr hk2) (hm_iff.mpr hke)

/-! ## 4. Criterion C3 & C4: Arbitrary-Support Multi-Prime & CRT Self-Consistency -/

/-- Arbitrary-support multi-prime existence criterion `H_multi_pair`. -/
def H_multi_pair (k : ℤ) : Prop :=
  ∀ B : ℕ, ∃ (a : ℕ) (P : Finset ℕ) (e : ℕ → ℕ),
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ 1 ≤ e p) ∧
    B < 2 ^ a * (∏ p ∈ P, p ^ e p) ∧
    ((2 ^ a : ℕ) : ℤ) ∣ k ∧
    ∀ p ∈ P,
      (p : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * ((∏ q ∈ P, q ^ e q) / p ^ e p)) - k ∧
      ((p ^ e p : ℕ) : ℤ) ∣ k ^ (p - 1) - 1

/-- Exact modular CRT self-consistency equivalence for `2^a * ∏ p ∈ P, p ^ e p ∈ A k`. -/
theorem two_pow_mul_prod_prime_pow_mem_A_iff {k : ℤ} {a : ℕ} {P : Finset ℕ} {e : ℕ → ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ 1 ≤ e p) :
    2 ^ a * (∏ p ∈ P, p ^ e p) ∈ A k ↔
      ((2 ^ a : ℕ) : ℤ) ∣ k ∧
      ∀ p ∈ P,
        ((p ^ e p : ℕ) : ℤ) ∣ k ^ (p - 1) - 1 ∧
        (2 : ZMod p) ^ (2 ^ a * ((∏ q ∈ P, q ^ e q) / p ^ e p)) = (k : ZMod p) := by
  set Q := ∏ p ∈ P, p ^ e p
  have hQ_pos : 0 < Q := Finset.prod_pos fun p hp => pow_pos (hP p hp).1.pos _
  have hcop2Q : Nat.Coprime (2 ^ a) Q := by
    refine Nat.Coprime.pow_left a (Nat.Coprime.prod_right fun p hp => ?_)
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 =>
      (hP p hp).2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp h2).symm).pow_right
      (e p)
  have hcop2QZ : IsCoprime ((2 ^ a : ℕ) : ℤ) (Q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop2Q
  have hprod_dvd_iff : ∀ z : ℤ, (Q : ℤ) ∣ z ↔ ∀ p ∈ P, ((p ^ e p : ℕ) : ℤ) ∣ z := by
    intro z
    rw [Int.natCast_dvd]
    have hiff : Q ∣ z.natAbs ↔ ∀ p ∈ P, p ^ e p ∣ z.natAbs := by
      constructor
      · intro hQ p hp; exact (Finset.dvd_prod_of_mem _ hp).trans hQ
      · intro hall
        change (∏ p ∈ P, p ^ e p) ∣ z.natAbs
        clear hQ_pos hcop2Q hcop2QZ
        induction P using Finset.induction_on with
        | empty => simp
        | @insert r s hrs ih =>
          have hr : r.Prime := (hP r (Finset.mem_insert_self r s)).1
          have hs : ∀ p ∈ s, p.Prime ∧ p ≠ 2 ∧ 1 ≤ e p := fun p hp =>
            hP p (Finset.mem_insert_of_mem hp)
          have hcop : Nat.Coprime (r ^ e r) (∏ p ∈ s, p ^ e p) := by
            refine Nat.Coprime.prod_right fun p hp => ?_
            have hne : r ≠ p := by rintro rfl; exact hrs hp
            exact ((Nat.coprime_primes hr (hs p hp).1).mpr hne).pow (e r) (e p)
          rw [Finset.prod_insert hrs]
          exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop
            (hall r (Finset.mem_insert_self r s))
            (ih hs (fun p hp => hall p (Finset.mem_insert_of_mem hp)))
    simpa only [Int.natCast_dvd] using hiff
  have ha_le : a ≤ 2 ^ a * Q :=
    Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hQ_pos)
  have h2pow : ((2 ^ a : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * Q) := by
    push_cast; exact pow_dvd_pow (2 : ℤ) ha_le
  have hpos : 0 < 2 ^ a * Q := Nat.mul_pos (by positivity) hQ_pos
  have hstep : ∀ p ∈ P,
      (((p ^ e p : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * Q) - k ↔
        ((p ^ e p : ℕ) : ℤ) ∣ k ^ (p - 1) - 1 ∧
        (2 : ZMod p) ^ (2 ^ a * (Q / p ^ e p)) = (k : ZMod p)) := by
    intro p hp
    have hpQ : p ^ e p ∣ Q := Finset.dvd_prod_of_mem _ hp
    have hQ_eq : Q / p ^ e p * p ^ e p = Q := Nat.div_mul_cancel hpQ
    have hexp : 2 ^ a * Q = (2 ^ a * (Q / p ^ e p)) * p ^ e p := by
      calc 2 ^ a * Q = 2 ^ a * (Q / p ^ e p * p ^ e p) := by rw [hQ_eq]
        _ = (2 ^ a * (Q / p ^ e p)) * p ^ e p := by ring
    rw [hexp, odd_prime_pow_dvd_two_pow_mul_sub_iff (hP p hp).1 (hP p hp).2.1 (hP p hp).2.2,
      and_comm]
    refine and_congr_right fun _ => ?_
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero
  constructor
  · intro hmem
    have h2_div : ((2 ^ a : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * Q) - k :=
      (Int.natCast_dvd_natCast.mpr (dvd_mul_right _ Q)).trans hmem.2
    have hQ_div : (Q : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * Q) - k :=
      (Int.natCast_dvd_natCast.mpr (dvd_mul_left Q _)).trans hmem.2
    refine ⟨?_, fun p hp => (hstep p hp).mp ((hprod_dvd_iff _).mp hQ_div p hp)⟩
    have := dvd_sub h2pow h2_div
    simpa using this
  · rintro ⟨h2ak, hall⟩
    refine ⟨hpos, ?_⟩
    push_cast
    refine hcop2QZ.mul_dvd (dvd_sub h2pow h2ak) ?_
    exact (hprod_dvd_iff _).mpr fun p hp => (hstep p hp).mpr (hall p hp)

/-- Discrete-log / `orderOf` CRT reformulation of C4. -/
theorem two_pow_mul_prod_prime_pow_mem_A_iff_orderOf {k : ℤ} {a : ℕ} {P : Finset ℕ} {e : ℕ → ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ 1 ≤ e p) :
    2 ^ a * (∏ p ∈ P, p ^ e p) ∈ A k ↔
      ((2 ^ a : ℕ) : ℤ) ∣ k ∧
      ∀ p ∈ P,
        ((p ^ e p : ℕ) : ℤ) ∣ k ^ (p - 1) - 1 ∧
        ∃ t : ℕ, (2 : ZMod p) ^ t = (k : ZMod p) ∧
          2 ^ a * ((∏ q ∈ P, q ^ e q) / p ^ e p) ≡ t [MOD orderOf (2 : ZMod p)] := by
  rw [two_pow_mul_prod_prime_pow_mem_A_iff hP]
  refine and_congr_right fun _ => forall₂_congr fun p hp => and_congr_right fun _ => ?_
  have : Fact p.Prime := ⟨(hP p hp).1⟩
  let d := orderOf (2 : ZMod p)
  constructor
  · intro heq
    exact ⟨2 ^ a * ((∏ q ∈ P, q ^ e q) / p ^ e p), heq, Nat.ModEq.rfl⟩
  · rintro ⟨t, ht, hmod⟩
    have hd_pos : 0 < d := by
      have h2ne0 : (2 : ZMod p) ≠ 0 := fun h => (hP p hp).2.1 (by
        have := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)
        exact (Nat.prime_dvd_prime_iff_eq (hP p hp).1 Nat.prime_two).mp this)
      exact Nat.pos_of_dvd_of_pos (ZMod.orderOf_dvd_card_sub_one h2ne0)
        (Nat.sub_pos_of_lt (hP p hp).1.one_lt)
    have hpow_d : (2 : ZMod p) ^ d = 1 := pow_orderOf_eq_one _
    have hred : ∀ m : ℕ, (2 : ZMod p) ^ m = (2 : ZMod p) ^ (m % d) := by
      intro m
      conv_lhs => rw [← Nat.div_add_mod m d, pow_add, pow_mul, hpow_d, one_pow, one_mul]
    rw [hred, show (2 ^ a * ((∏ q ∈ P, q ^ e q) / p ^ e p)) % d = t % d from hmod, ← hred, ht]

/-- Exact equivalence `H_multi_pair k ↔ (solutionSet k).Infinite` for ALL `k ≠ 1`. -/
theorem H_multi_pair_iff_solutionSet_infinite {k : ℤ} (hk : k ≠ 1) :
    H_multi_pair k ↔ (solutionSet k).Infinite := by
  rw [solutionSet_eq_A hk]
  constructor
  · intro hmp
    refine Set.infinite_of_forall_exists_gt fun B => ?_
    obtain ⟨a, P, e, hP, hB, h2ak, hall⟩ := hmp B
    refine ⟨2 ^ a * (∏ p ∈ P, p ^ e p), ?_, hB⟩
    rw [two_pow_mul_prod_prime_pow_mem_A_iff hP]
    refine ⟨h2ak, fun p hp => ⟨(hall p hp).2, ?_⟩⟩
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 (hall p hp).1
    push_cast at hz
    exact sub_eq_zero.mp hz
  · intro hAinf B
    obtain ⟨n, hnA, hBn⟩ := hAinf.exists_gt B
    let a := n.factorization 2
    let P := oddPrimeSupport n
    let e : ℕ → ℕ := n.factorization
    have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ 1 ≤ e p := by
      intro p hp
      rw [mem_oddPrimeSupport] at hp
      have hpr := Nat.prime_of_mem_primeFactors hp.1
      exact ⟨hpr, hp.2, Nat.Prime.factorization_pos_of_dvd hpr hnA.1.ne'
        (Nat.dvd_of_mem_primeFactors hp.1)⟩
    have hn_eq : 2 ^ a * (∏ p ∈ P, p ^ e p) = n := by
      have hdisj : Disjoint (n.primeFactors ∩ {2}) P := by
        rw [Finset.disjoint_left]
        intro x hx hxP
        have hx2 : x = 2 := Finset.mem_singleton.mp (Finset.mem_inter.mp hx).2
        exact (mem_oddPrimeSupport.mp hxP).2 hx2
      have hunion : (n.primeFactors ∩ {2}) ∪ P = n.primeFactors := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro (⟨hx, _⟩ | hxP)
          · exact hx
          · exact (mem_oddPrimeSupport.mp hxP).1
        · intro hx
          by_cases hx2 : x = 2
          · exact Or.inl ⟨hx, hx2⟩
          · exact Or.inr (mem_oddPrimeSupport.mpr ⟨hx, hx2⟩)
      have h2part : ∏ p ∈ n.primeFactors ∩ {2}, p ^ e p = 2 ^ a := by
        by_cases h2 : 2 ∈ n.primeFactors
        · have heq : n.primeFactors ∩ {2} = {2} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun hx => ⟨hx ▸ h2, hx⟩⟩
          rw [heq, Finset.prod_singleton]
        · have heq : n.primeFactors ∩ {2} = ∅ := by
            ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
            rintro ⟨hx, rfl⟩; exact h2 hx
          have ha0 : a = 0 := Nat.factorization_eq_zero_of_not_dvd fun h2dvd =>
            h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hnA.1.ne'⟩)
          rw [heq, Finset.prod_empty, ha0, pow_zero]
      calc 2 ^ a * (∏ p ∈ P, p ^ e p)
          = (∏ p ∈ n.primeFactors ∩ {2}, p ^ e p) * (∏ p ∈ P, p ^ e p) := by rw [h2part]
        _ = ∏ p ∈ (n.primeFactors ∩ {2}) ∪ P, p ^ e p := (Finset.prod_union hdisj).symm
        _ = ∏ p ∈ n.primeFactors, p ^ e p := by rw [hunion]
        _ = n := (Nat.prod_primeFactors_pow_factorization hnA.1.ne').symm
    rw [← hn_eq] at hnA hBn
    obtain ⟨h2ak, hall⟩ := (two_pow_mul_prod_prime_pow_mem_A_iff hP).mp hnA
    refine ⟨a, P, e, hP, hBn, h2ak, fun p hp => ?_⟩
    refine ⟨?_, (hall p hp).1⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr (hall p hp).2

/-- Fixed-anchor two-prime criterion `H_anchor_pair`. -/
def H_anchor_pair (k : ℤ) : Prop :=
  ∃ n₀ ∈ A k, ∀ B : ℕ, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
    B < p ∧ B < q ∧ ¬ p ∣ n₀ ∧ ¬ q ∣ n₀ ∧ n₀ * (p * q) ∈ A k

theorem H_anchor_pair_implies_infinite {k : ℤ} (hk : k ≠ 1)
    (h : H_anchor_pair k) : (solutionSet k).Infinite := by
  rw [solutionSet_eq_A hk]
  rcases h with ⟨n₀, hn₀, hstep⟩
  refine Set.infinite_of_forall_exists_gt fun M => ?_
  obtain ⟨p, q, hp, hq, _, hMp, _, _, _, hmem⟩ := hstep M
  have hlt : M < n₀ * (p * q) := by
    have h1 : p ≤ n₀ * (p * q) := by
      calc p ≤ p * q := Nat.le_mul_of_pos_right p hq.pos
        _ = 1 * (p * q) := (one_mul _).symm
        _ ≤ n₀ * (p * q) := Nat.mul_le_mul_right _ hn₀.1
    exact lt_of_lt_of_le hMp h1
  exact ⟨n₀ * (p * q), hmem, hlt⟩

/-! ## 5. Analytic Reduction (`H_analytic`) & Refutation of Phase 3 `T_3` -/

/-- **Refutation of Phase 3 `T_3`:** For any `k ∉ {-1, 0, 1}` and `n` with `k.natAbs < 2^n`,
there is NO prime `p` dividing `2^n - k` with `orderOf (2 : ZMod p) = 2^n`. -/
theorem not_T3_of_two_pow_gt_natAbs {k : ℤ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    {n p : ℕ} (hgt : k.natAbs < 2 ^ n) (hp : p.Prime)
    (hord : orderOf (2 : ZMod p) = 2 ^ n) :
    ¬ ((p : ℤ) ∣ (2 : ℤ) ^ n - k) := by
  intro hdvd
  have : Fact p.Prime := ⟨hp⟩
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h0))
    subst hp2
    have h1 := pow_orderOf_eq_one (2 : ZMod 2)
    rw [hord] at h1
    have h0' : (2 : ZMod 2) = 0 := rfl
    rw [h0', zero_pow (by positivity)] at h1
    exact zero_ne_one h1
  have hord_dvd_p1 : 2 ^ n ∣ p - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one h2ne0
  have hp_ge : 2 ^ n + 1 ≤ p := by
    have := Nat.le_of_dvd (by have := hp.two_le; omega) hord_dvd_p1
    omega
  have hdiff_ne0 : (2 : ℤ) ^ n - k ≠ 0 := by
    intro h0
    have heq : (2 : ℤ) ^ n = k := sub_eq_zero.mp h0
    have habs : 2 ^ n = k.natAbs := by
      have := congrArg Int.natAbs heq
      simpa using this
    omega
  have hp_le : p ≤ ((2 : ℤ) ^ n - k).natAbs :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hdiff_ne0))
      (Int.natCast_dvd.mp (by simpa using hdvd))
  have hgt_z : (k.natAbs : ℤ) < (2 : ℤ) ^ n := by exact_mod_cast hgt
  rcases le_or_gt 0 k with hk_nonneg | hk_neg
  · have hknat : k = (k.natAbs : ℤ) := (Int.natAbs_of_nonneg hk_nonneg).symm
    have hdiff_pos : 0 < (2 : ℤ) ^ n - k := by linarith
    have hk_ge2 : (2 : ℤ) ≤ k := by omega
    have htri : ((2 : ℤ) ^ n - k).natAbs < 2 ^ n := by
      have h1 : (((2 : ℤ) ^ n - k).natAbs : ℤ) = (2 : ℤ) ^ n - k :=
        Int.natAbs_of_nonneg hdiff_pos.le
      have h2 : (((2 : ℤ) ^ n - k).natAbs : ℤ) < ((2 ^ n : ℕ) : ℤ) := by
        rw [h1]; push_cast; linarith
      exact_mod_cast h2
    have : 2 ^ n + 1 ≤ ((2 : ℤ) ^ n - k).natAbs := hp_ge.trans hp_le
    omega
  · have hknat : k = -((k.natAbs : ℤ)) := by
      have := Int.natAbs_of_nonneg (by omega : 0 ≤ -k)
      omega
    have h2n_1_dvd_p1 : 2 ^ n ∣ p - 1 := hord_dvd_p1
    obtain ⟨m, hm⟩ := h2n_1_dvd_p1
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have hm0' : m = 0 := by omega
      rw [hm0', mul_zero] at hm
      have := hp.two_le
      omega
    have hm1 : m = 1 := by
      by_contra hm_ne
      have hm_ge2 : 2 ≤ m := by omega
      have hp_ge2 : 2 * 2 ^ n + 1 ≤ p := by
        have := Nat.mul_le_mul_left (2 ^ n) hm_ge2
        omega
      have hdiff_pos : 0 < (2 : ℤ) ^ n - k := by linarith
      have h2_le_p : 2 * 2 ^ n + 1 ≤ ((2 : ℤ) ^ n - k).natAbs := hp_ge2.trans hp_le
      have htri : ((2 : ℤ) ^ n - k).natAbs < 2 * 2 ^ n := by
        have h1 : (((2 : ℤ) ^ n - k).natAbs : ℤ) = (2 : ℤ) ^ n - k :=
          Int.natAbs_of_nonneg hdiff_pos.le
        have h2 : (((2 : ℤ) ^ n - k).natAbs : ℤ) < ((2 * 2 ^ n : ℕ) : ℤ) := by
          rw [h1]; push_cast; linarith
        exact_mod_cast h2
      omega
    have hp_eq : p = 2 ^ n + 1 := by
      rw [hm1, mul_one] at hm
      have hp2 := hp.two_le
      omega
    have hsub_k : (2 : ℤ) ^ n - k = ((p : ℕ) : ℤ) - (k + 1) := by
      rw [hp_eq]; push_cast; ring
    rw [hsub_k] at hdvd
    have hp_dvd_k1 : (p : ℤ) ∣ k + 1 := dvd_sub_self_left.mp hdvd
    have hk1_ne0 : k + 1 ≠ 0 := by omega
    have hp_le_k1 : p ≤ (k + 1).natAbs :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk1_ne0))
        (Int.natCast_dvd.mp (by simpa using hp_dvd_k1))
    omega

/-- Non-circular weak analytic conjecture for shifted exponentials `2^(2^a * p) - k`. -/
def H_analytic (k : ℤ) : Prop :=
  ∀ B : ℕ, ∃ a p r q : ℕ,
    p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧ B < p ∧ B < q ∧
    ((2 ^ a : ℕ) : ℤ) ∣ k ∧
    Nat.Coprime r (orderOf ((2 : ZMod p) ^ (2 ^ a))) ∧
    (2 : ZMod p) ^ (2 ^ a * r) = (k : ZMod p) ∧
    (q : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * p) - k ∧
    q ≡ r [MOD orderOf ((2 : ZMod p) ^ (2 ^ a))]

/-- Strictly weaker anchored variant using a single fixed seed `n₀ ∈ A k`. -/
def H_analytic_anchored (k : ℤ) : Prop :=
  ∃ n₀ ∈ A k, ∀ B : ℕ, ∃ p r q : ℕ,
    p.Prime ∧ q.Prime ∧ ¬ p ∣ 2 * n₀ ∧ ¬ q ∣ 2 * n₀ ∧ p ≠ q ∧ B < p ∧ B < q ∧
    Nat.Coprime r (orderOf ((2 : ZMod p) ^ n₀)) ∧
    (2 : ZMod p) ^ (n₀ * r) = (k : ZMod p) ∧
    (q : ℤ) ∣ (2 : ℤ) ^ (n₀ * p) - k ∧
    q ≡ r [MOD orderOf ((2 : ZMod p) ^ n₀)] ∧
    p * q ≡ 1 [MOD orderOf (k : ZMod (oddPart n₀))]

theorem H_analytic_iff_H_pair {k : ℤ} :
    H_analytic k ↔
      (∀ B : ℕ, ∃ a p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧
        B < p ∧ B < q ∧ ((2 ^ a : ℕ) : ℤ) ∣ k ∧
        (p : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * q) - k ∧
        (q : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * p) - k) := by
  constructor
  · intro han B
    obtain ⟨a, p, r, q, hp, hq, hp2, hq2, hpq, hBp, hBq, h2ak, _, h2ar, hqdvd, hqr⟩ := han B
    refine ⟨a, p, q, hp, hq, hp2, hq2, hpq, hBp, hBq, h2ak, ?_, hqdvd⟩
    let d := orderOf ((2 : ZMod p) ^ (2 ^ a))
    have hpow_d : ((2 : ZMod p) ^ (2 ^ a)) ^ d = 1 := pow_orderOf_eq_one _
    have hred : ∀ m : ℕ, ((2 : ZMod p) ^ (2 ^ a)) ^ m = ((2 : ZMod p) ^ (2 ^ a)) ^ (m % d) := by
      intro m
      conv_lhs => rw [← Nat.div_add_mod m d, pow_add, pow_mul, hpow_d, one_pow, one_mul]
    have h2aq : (2 : ZMod p) ^ (2 ^ a * q) = (k : ZMod p) := by
      rw [pow_mul, hred, show q % d = r % d from hqr, ← hred, ← pow_mul, h2ar]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr h2aq
  · intro hpair B
    obtain ⟨a, p₀, q₀, hp₀, hq₀, hp₀2, hq₀2, hp₀q₀, hBp₀, hBq₀, h2ak, hp₀_dvd, hq₀_dvd⟩ := hpair B
    rcases lt_trichotomy p₀ q₀ with hlt | heq | hgt
    · have : Fact p₀.Prime := ⟨hp₀⟩
      have h2ne0 : ((2 : ZMod p₀) ^ (2 ^ a)) ≠ 0 := by
        apply pow_ne_zero
        intro h0
        have hp2 := (Nat.prime_dvd_prime_iff_eq hp₀ Nat.prime_two).mp
          ((ZMod.natCast_eq_zero_iff 2 p₀).1 (by simpa using h0))
        exact hp₀2 hp2
      let d := orderOf ((2 : ZMod p₀) ^ (2 ^ a))
      have hd_dvd : d ∣ p₀ - 1 := by
        have hflt : ((2 : ZMod p₀) ^ (2 ^ a)) ^ (p₀ - 1) = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, ZMod.pow_card_sub_one_eq_one]
          · simp
          · intro h0
            have hp2 := (Nat.prime_dvd_prime_iff_eq hp₀ Nat.prime_two).mp
              ((ZMod.natCast_eq_zero_iff 2 p₀).1 (by simpa using h0))
            exact hp₀2 hp2
        exact orderOf_dvd_iff_pow_eq_one.mpr hflt
      have hd_pos : 0 < d := by
        have h2a_ne0 : ((2 : ZMod p₀) ^ (2 ^ a)) ≠ 0 := by
          apply pow_ne_zero
          intro h0
          have hp2 := (Nat.prime_dvd_prime_iff_eq hp₀ Nat.prime_two).mp
            ((ZMod.natCast_eq_zero_iff 2 p₀).1 (by simpa using h0))
          exact hp₀2 hp2
        exact Nat.pos_of_dvd_of_pos (ZMod.orderOf_dvd_card_sub_one h2a_ne0)
          (Nat.sub_pos_of_lt hp₀.one_lt)
      have hd_lt : d < q₀ := lt_of_le_of_lt
        ((Nat.le_of_dvd (by have := hp₀.two_le; omega) hd_dvd).trans (by omega)) hlt
      have hcop : Nat.Coprime q₀ d := hq₀.coprime_iff_not_dvd.mpr fun h => by
        have := Nat.le_of_dvd hd_pos h; omega
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p₀).2 hp₀_dvd
      push_cast at hz
      exact ⟨a, p₀, q₀, q₀, hp₀, hq₀, hp₀2, hq₀2, hp₀q₀, hBp₀, hBq₀, h2ak,
        hcop, sub_eq_zero.mp hz, hq₀_dvd, Nat.ModEq.rfl⟩
    · exact absurd heq hp₀q₀
    · have : Fact q₀.Prime := ⟨hq₀⟩
      let d := orderOf ((2 : ZMod q₀) ^ (2 ^ a))
      have hd_dvd : d ∣ q₀ - 1 := by
        have hflt : ((2 : ZMod q₀) ^ (2 ^ a)) ^ (q₀ - 1) = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, ZMod.pow_card_sub_one_eq_one]
          · simp
          · intro h0
            have hq2 := (Nat.prime_dvd_prime_iff_eq hq₀ Nat.prime_two).mp
              ((ZMod.natCast_eq_zero_iff 2 q₀).1 (by simpa using h0))
            exact hq₀2 hq2
        exact orderOf_dvd_iff_pow_eq_one.mpr hflt
      have hd_pos : 0 < d := by
        have h2a_ne0 : ((2 : ZMod q₀) ^ (2 ^ a)) ≠ 0 := by
          apply pow_ne_zero
          intro h0
          have hq2 := (Nat.prime_dvd_prime_iff_eq hq₀ Nat.prime_two).mp
            ((ZMod.natCast_eq_zero_iff 2 q₀).1 (by simpa using h0))
          exact hq₀2 hq2
        exact Nat.pos_of_dvd_of_pos (ZMod.orderOf_dvd_card_sub_one h2a_ne0)
          (Nat.sub_pos_of_lt hq₀.one_lt)
      have hd_lt : d < p₀ := lt_of_le_of_lt
        ((Nat.le_of_dvd (by have := hq₀.two_le; omega) hd_dvd).trans (by omega)) hgt
      have hcop : Nat.Coprime p₀ d := hp₀.coprime_iff_not_dvd.mpr fun h => by
        have := Nat.le_of_dvd hd_pos h; omega
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q₀).2 hq₀_dvd
      push_cast at hz
      exact ⟨a, q₀, p₀, p₀, hq₀, hp₀, hq₀2, hp₀2, hp₀q₀.symm, hBq₀, hBp₀, h2ak,
        hcop, sub_eq_zero.mp hz, hp₀_dvd, Nat.ModEq.rfl⟩

theorem H_analytic_implies_solutionSet_infinite {k : ℤ} (hk : k ≠ 1)
    (h : H_analytic k) : (solutionSet k).Infinite :=
  H_pair_implies_infinite hk (H_analytic_iff_H_pair.mp h)

theorem H_analytic_implies_anchored {k : ℤ} (h : H_analytic k) :
    H_analytic_anchored k := by
  by_cases hk0 : k = 0
  · exfalso
    subst hk0
    obtain ⟨a, p, r, q, hp, hq, hp2, hq2, _, _, _, _, _, _, hqdvd, _⟩ := h 0
    have hq_nat : q ∣ 2 ^ (2 ^ a * p) := Int.natCast_dvd_natCast.mp (by simpa using hqdvd)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hq_nat))
  have hex_a : ∃ a : ℕ, ((2 ^ a : ℕ) : ℤ) ∣ k ∧
      ∀ B : ℕ, ∃ p r q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧ B < p ∧ B < q ∧
        Nat.Coprime r (orderOf ((2 : ZMod p) ^ (2 ^ a))) ∧
        (2 : ZMod p) ^ (2 ^ a * r) = (k : ZMod p) ∧
        (q : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * p) - k ∧
        q ≡ r [MOD orderOf ((2 : ZMod p) ^ (2 ^ a))] := by
    by_contra hno
    push Not at hno
    have hbound : ∀ a ∈ (Finset.Iic k.natAbs).filter (fun a => ((2 ^ a : ℕ) : ℤ) ∣ k),
        ∃ Ba : ℕ, ∀ p r q : ℕ, p.Prime → q.Prime → p ≠ 2 → q ≠ 2 → p ≠ q →
          Ba < p → Ba < q → Nat.Coprime r (orderOf ((2 : ZMod p) ^ (2 ^ a))) →
          (2 : ZMod p) ^ (2 ^ a * r) = (k : ZMod p) →
          (q : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * p) - k →
          ¬ q ≡ r [MOD orderOf ((2 : ZMod p) ^ (2 ^ a))] := by
      intro a ha
      exact hno a (Finset.mem_filter.mp ha).2
    choose Ba hBa using fun a : { a : ℕ // a ∈ (Finset.Iic k.natAbs).filter
        (fun a => ((2 ^ a : ℕ) : ℤ) ∣ k) } => hbound a.1 a.2
    let I := (Finset.Iic k.natAbs).filter (fun a => ((2 ^ a : ℕ) : ℤ) ∣ k)
    let Bmax := I.attach.sup Ba
    obtain ⟨a, p, r, q, hp, hq, hp2, hq2, hpq, hBp, hBq, h2ak, hcop, h2ar, hqdvd, hqr⟩ :=
      h Bmax
    have ha_le : a ≤ k.natAbs := by
      have hnat : 2 ^ a ∣ k.natAbs := Int.natCast_dvd.mp (by simpa using h2ak)
      have hle : 2 ^ a ≤ k.natAbs :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk0)) hnat
      exact Nat.lt_two_pow_self.le.trans hle
    have haI : a ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr ha_le, h2ak⟩
    have hBa_le : Ba ⟨a, haI⟩ ≤ Bmax := Finset.le_sup (Finset.mem_attach I ⟨a, haI⟩)
    exact hBa ⟨a, haI⟩ p r q hp hq hp2 hq2 hpq (lt_of_le_of_lt hBa_le hBp)
      (lt_of_le_of_lt hBa_le hBq) hcop h2ar hqdvd hqr
  obtain ⟨a, h2ak, hall⟩ := hex_a
  have h2a_mem : 2 ^ a ∈ A k := by
    refine ⟨by positivity, ?_⟩
    have ha_le : a ≤ 2 ^ a := Nat.lt_two_pow_self.le
    have h2pow : ((2 ^ a : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 ^ a) := by
      push_cast; exact pow_dvd_pow (2 : ℤ) ha_le
    exact dvd_sub h2pow h2ak
  refine ⟨2 ^ a, h2a_mem, fun B => ?_⟩
  obtain ⟨p, r, q, hp, hq, hp2, hq2, hpq, hBp, hBq, hcop, h2ar, hqdvd, hqr⟩ := hall B
  have hndvd_2n0 : ∀ s : ℕ, s.Prime → s ≠ 2 → ¬ s ∣ 2 * 2 ^ a := by
    intro s hs hs2 hdvd
    have h2s : s ∣ 2 ^ (a + 1) := by simpa [pow_succ'] using hdvd
    exact hs2 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp (hs.dvd_of_dvd_pow h2s))
  have hodd1 : oddPart (2 ^ a) = 1 := by
    have hmul := two_pow_mul_oddPart (n := 2 ^ a)
    have hfac2 : (2 ^ a).factorization 2 = a := by
      rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
    rw [hfac2] at hmul
    exact Nat.mul_left_cancel (by positivity : 0 < 2 ^ a) (by simpa using hmul)
  have hord1 : orderOf (k : ZMod (oddPart (2 ^ a))) = 1 := by
    rw [hodd1]
    simp [Subsingleton.elim (k : ZMod 1) 1]
  refine ⟨p, r, q, hp, hq, hndvd_2n0 p hp hp2, hndvd_2n0 q hq hq2, hpq, hBp, hBq,
    hcop, h2ar, hqdvd, hqr, ?_⟩
  rw [hord1]
  exact Nat.modEq_one

theorem H_analytic_anchored_implies_solutionSet_infinite {k : ℤ} (hk : k ≠ 1)
    (h : H_analytic_anchored k) : (solutionSet k).Infinite := by
  rw [solutionSet_eq_A hk]
  rcases h with ⟨n₀, hn₀, hall⟩
  refine Set.infinite_of_forall_exists_gt fun B => ?_
  obtain ⟨p, r, q, hp, hq, hp2n, hq2n, hpq, hBp, hBq, _, h2nr, hqdvd, hqr, hpq_mod⟩ := hall B
  have hp_ndvd : ¬ p ∣ n₀ := fun hpn => hp2n (hpn.trans (dvd_mul_left n₀ 2))
  have hq_ndvd : ¬ q ∣ n₀ := fun hqn => hq2n (hqn.trans (dvd_mul_left n₀ 2))
  let d := orderOf ((2 : ZMod p) ^ n₀)
  have hpow_d : ((2 : ZMod p) ^ n₀) ^ d = 1 := pow_orderOf_eq_one _
  have hred : ∀ m : ℕ, ((2 : ZMod p) ^ n₀) ^ m = ((2 : ZMod p) ^ n₀) ^ (m % d) := by
    intro m
    conv_lhs => rw [← Nat.div_add_mod m d, pow_add, pow_mul, hpow_d, one_pow, one_mul]
  have h2nq : (2 : ZMod p) ^ (n₀ * q) = (k : ZMod p) := by
    rw [pow_mul, hred, show q % d = r % d from hqr, ← hred, ← pow_mul, h2nr]
  have hp_dvd : (p : ℤ) ∣ (2 : ℤ) ^ (n₀ * q) - k := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr h2nq
  have hord_dvd : orderOf (k : ZMod (oddPart n₀)) ∣ p * q - 1 :=
    (Nat.modEq_iff_dvd' (Nat.mul_pos hp.pos hq.pos)).mp hpq_mod.symm
  have hmem : n₀ * (p * q) ∈ A k :=
    (adjoin_two_primes_iff hn₀ hp hq hpq hp_ndvd hq_ndvd).mpr ⟨hord_dvd, hp_dvd, hqdvd⟩
  have hlt : B < n₀ * (p * q) := by
    have h1 : p ≤ n₀ * (p * q) :=
      (Nat.le_mul_of_pos_right p hq.pos).trans (Nat.le_mul_of_pos_left (p * q) hn₀.1)
    exact lt_of_lt_of_le hBp h1
  exact ⟨n₀ * (p * q), hmem, hlt⟩

/-! ## 6. Unified Weakened Closing Reduction -/

/-- Weakened closing reduction for `Erdos479Statement`, strictly weaker than
`erdos_479_reduced_to_remaining`. -/
theorem erdos_479_reduced_to_weakened
    (hrem : ∀ k : ℤ, k ≠ 0 → k ≠ 1 → k ≠ -1 →
      (∀ i : ℕ, 1 ≤ i → k ≠ (2 : ℤ) ^ i) →
      (∀ i : ℕ, 1 ≤ i → k ≠ -((2 : ℤ) ^ i)) →
      H_seeded_noncoprime_adjoin k ∨ H_multi_pair k ∨ H_analytic_anchored k) :
    Erdos479Statement := by
  rw [erdos479Statement_iff]
  intro k hk1
  by_cases hk0 : k = 0
  · subst hk0; exact erdos_479_zero
  by_cases hkm1 : k = -1
  · subst hkm1; exact erdos_479_neg_one
  by_cases hk2p : ∃ i : ℕ, 1 ≤ i ∧ k = (2 : ℤ) ^ i
  · obtain ⟨i, hi, rfl⟩ := hk2p; exact erdos_479_two_pow hi
  by_cases hk2n : ∃ i : ℕ, 1 ≤ i ∧ k = -((2 : ℤ) ^ i)
  · obtain ⟨i, hi, rfl⟩ := hk2n; exact erdos_479_neg_two_pow hi
  push Not at hk2p hk2n
  rcases hrem k hk0 hk1 hkm1 hk2p hk2n with hseed | hmulti | han
  · exact H_seeded_noncoprime_adjoin_implies_infinite hk1 hseed
  · exact (H_multi_pair_iff_solutionSet_infinite hk1).mp hmulti
  · exact H_analytic_anchored_implies_solutionSet_infinite hk1 han

end ProofGen.Erdos479
