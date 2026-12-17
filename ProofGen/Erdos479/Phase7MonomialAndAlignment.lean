module

public import ProofGen.Erdos479.Phase6MonomialAndAlignment

/-!
# Erdős Problem 479: Phase 7 — Excess-Chain Ordering & Alignment Anti-Circularity

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

This module formalizes Phase 7 Track C and Track D theorems:

1. **Exact Track C × Track A Structural Link (`ExcessChain` vs. `outsideOrderIndex`):**
   - `excessEdge_lt_and_dvd_outsideOrderIndex`: for `n ∈ A k`, every `ExcessEdge C n q p`
     forces `q < p`, `q ∣ p - 1`, and `q ∣ outsideOrderIndex n`.
   - `excessChain_pairwise_lt`: every `ExcessChain C n l` (for `n ∈ A k`) is strictly
     increasing (`List.Pairwise (· < ·) l`), hence acyclic and `Nodup`.
   - `excessChain_length_bound_of_mem_A`: for `n ∈ A k` and any `ExcessChain C n l`,
     `3 ^ (l.length - 1) ≤ outsideOrderIndex n` and
     `l.length ≤ (outsideOrderIndex n).primeFactors.card + 1` (unconditional `ExcessChainBound`).
2. **Track D Anti-Circularity Refutations & Scope Theorems:**
   - `mem_A_neg_two_of_odd_eq_one`, `not_NAPUnbounded_neg_two`, `not_ExpFamSeq_neg_two`:
     every odd `n ∈ A (-2)` equals `1`, proving neither `NAPUnbounded` nor `ExpFamSeq` is
     necessary for `(solutionSet k).Infinite`.
   - `odd_k_NAPUnbounded_iff_infinite`: for EVERY odd `k : ℤ` (`k % 2 = 1`),
     `NAPUnbounded k ↔ (solutionSet k).Infinite`, exposing the hidden circularity of
     `NAPUnbounded` on odd `k` (due to `s = Q` being unconstrained).
   - `odd_gt_one_exists_lt_aligned`: even adding `s < Q` does not break this equivalence for
     odd `k`, because `s := Q % orderOf (2 : ZMod Q)` unconditionally satisfies `0 < s < Q`
     and `Q ≡ s [MOD orderOf (2 : ZMod (p ^ e))]` for all `p^e ∣ Q`.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. Track C Excess-Chain Ordering & Outside-Order-Index Bounds -/

private lemma orderOf_two_mod_prime_pos_p7 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    0 < orderOf (2 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne0 : (2 : ZMod p) ≠ 0 := fun h0 => hp2 (by
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h0)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  obtain ⟨u, hu⟩ := Ne.isUnit h2ne0
  simpa [← hu, orderOf_units] using orderOf_pos u

/-- Any `ExcessEdge C n q p` (`q → p`) in `n ∈ A k` forces `q < p`, `q ∣ p - 1`, and
`q ∣ outsideOrderIndex n`. -/
theorem excessEdge_lt_and_dvd_outsideOrderIndex {k : ℤ} {C n q p : ℕ}
    (hn : n ∈ A k) (hedge : ExcessEdge C n q p) :
    q < p ∧ q ∣ p - 1 ∧ q ∣ outsideOrderIndex n := by
  rcases hedge with ⟨hq_pf, hp_pf, hlt⟩
  have hq_pr := Nat.prime_of_mem_primeFactors hq_pf
  have hp_pr := Nat.prime_of_mem_primeFactors hp_pf
  have hqo := Nat.dvd_of_mem_primeFactors hq_pf
  have hpo := Nat.dvd_of_mem_primeFactors hp_pf
  have hq2 : q ≠ 2 := fun h2 => not_two_dvd_oddPart hn.1.ne' (h2 ▸ hqo)
  have hp2 : p ≠ 2 := fun h2 => not_two_dvd_oddPart hn.1.ne' (h2 ▸ hpo)
  have hq_fac_pos : 1 ≤ (orderOf (2 : ZMod p)).factorization q := by omega
  have hq_dvd_ord : q ∣ orderOf (2 : ZMod p) :=
    (dvd_pow_self q (by omega : (orderOf (2 : ZMod p)).factorization q ≠ 0)).trans
      (Nat.ordProj_dvd _ q)
  have : Fact p.Prime := ⟨hp_pr⟩
  have h2ne0 : (2 : ZMod p) ≠ 0 := fun h0 => hp2 (by
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h0)
    exact (Nat.prime_dvd_prime_iff_eq hp_pr Nat.prime_two).mp this)
  have hord_dvd_p1 : orderOf (2 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
  have hq_dvd_p1 : q ∣ p - 1 := hq_dvd_ord.trans hord_dvd_p1
  have hq_lt_p : q < p := by
    have hle := Nat.le_of_dvd (by have := hp_pr.two_le; omega) hq_dvd_p1
    have := hp_pr.two_le
    omega
  have hp_supp : p ∈ oddPrimeSupport n :=
    mem_oddPrimeSupport.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hp_pr, hpo.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2)), hn.1.ne'⟩, hp2⟩
  have hord_dvd_L : orderOf (2 : ZMod p) ∣ oddPrimeOrderLcm n := Finset.dvd_lcm hp_supp
  have hL_pos : 0 < oddPrimeOrderLcm n := oddPrimeOrderLcm_pos hn.1
  have hord_pos : 0 < orderOf (2 : ZMod p) := orderOf_two_mod_prime_pos_p7 hp_pr hp2
  have hord_fac_le_L : (orderOf (2 : ZMod p)).factorization q ≤
      (oddPrimeOrderLcm n).factorization q :=
    (Nat.factorization_le_iff_dvd hord_pos.ne' hL_pos.ne').mpr hord_dvd_L q
  have hn_lt_L : n.factorization q < (oddPrimeOrderLcm n).factorization q := by omega
  have hgcd_dvd_L : Nat.gcd (oddPrimeOrderLcm n) n ∣ oddPrimeOrderLcm n := Nat.gcd_dvd_left _ _
  have hgcd_pos : 0 < Nat.gcd (oddPrimeOrderLcm n) n := Nat.gcd_pos_of_pos_left n hL_pos
  have hX_pos : 0 < outsideOrderIndex n :=
    Nat.div_pos (Nat.le_of_dvd hL_pos hgcd_dvd_L) hgcd_pos
  have hX_mul : outsideOrderIndex n * Nat.gcd (oddPrimeOrderLcm n) n = oddPrimeOrderLcm n :=
    Nat.div_mul_cancel hgcd_dvd_L
  have hL_fac : (oddPrimeOrderLcm n).factorization q =
      (outsideOrderIndex n).factorization q +
        (Nat.gcd (oddPrimeOrderLcm n) n).factorization q := by
    conv_lhs => rw [← hX_mul]
    rw [Nat.factorization_mul hX_pos.ne' hgcd_pos.ne', Finsupp.add_apply]
  have hgcd_fac_le : (Nat.gcd (oddPrimeOrderLcm n) n).factorization q ≤ n.factorization q :=
    (Nat.factorization_le_iff_dvd hgcd_pos.ne' hn.1.ne').mpr (Nat.gcd_dvd_right _ _) q
  have hX_fac_pos : 1 ≤ (outsideOrderIndex n).factorization q := by omega
  have hq_dvd_X : q ∣ outsideOrderIndex n :=
    (dvd_pow_self q (by omega : (outsideOrderIndex n).factorization q ≠ 0)).trans
      (Nat.ordProj_dvd _ q)
  exact ⟨hq_lt_p, hq_dvd_p1, hq_dvd_X⟩

/-- Every `ExcessChain C n l` inside `n ∈ A k` is strictly increasing. -/
theorem excessChain_pairwise_lt {k : ℤ} {C n : ℕ} (hn : n ∈ A k)
    {l : List ℕ} (hl : ExcessChain C n l) : l.Pairwise (· < ·) := by
  induction hl with
  | nil => simp
  | singleton a => simp
  | @cons a b rest hab hrest ih =>
    have hlt_ab : a < b := (excessEdge_lt_and_dvd_outsideOrderIndex hn hab).1
    refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih⟩
    rcases List.mem_cons.mp hx with rfl | hx_rest
    · exact hlt_ab
    · exact lt_trans hlt_ab ((List.pairwise_cons.mp ih).1 x hx_rest)

/-- Every element in `l.dropLast` of an `ExcessChain C n l` (`n ∈ A k`) is an odd prime
dividing `outsideOrderIndex n`, giving `3 ^ (l.length - 1) ≤ outsideOrderIndex n` and
unconditional `ExcessChainBound C n ((outsideOrderIndex n).primeFactors.card + 1)`. -/
theorem excessChain_length_bound_of_mem_A {k : ℤ} {C n : ℕ} (hn : n ∈ A k)
    {l : List ℕ} (hl : ExcessChain C n l) :
    (∀ q ∈ l.dropLast, q.Prime ∧ 3 ≤ q ∧ q ∣ outsideOrderIndex n) ∧
      3 ^ (l.length - 1) ≤ outsideOrderIndex n ∧
      l.length ≤ (outsideOrderIndex n).primeFactors.card + 1 := by
  have hL_pos : 0 < oddPrimeOrderLcm n := oddPrimeOrderLcm_pos hn.1
  have hX_pos : 0 < outsideOrderIndex n :=
    Nat.div_pos (Nat.le_of_dvd hL_pos (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left n hL_pos)
  have hdrop : ∀ q ∈ l.dropLast, q.Prime ∧ 3 ≤ q ∧ q ∣ outsideOrderIndex n := by
    induction hl with
    | nil => intro q hq; simp at hq
    | singleton a => intro q hq; simp at hq
    | @cons a b rest hab hrest ih =>
      intro q hq
      have hdrop_eq : (a :: b :: rest).dropLast = a :: (b :: rest).dropLast := by
        simp [List.dropLast]
      rw [hdrop_eq, List.mem_cons] at hq
      rcases hq with rfl | hq_rest
      · obtain ⟨_, _, hqdvdX⟩ := excessEdge_lt_and_dvd_outsideOrderIndex hn hab
        have hq_pf := hab.1
        have hq_pr := Nat.prime_of_mem_primeFactors hq_pf
        have hq2 : q ≠ 2 := fun h2 =>
          not_two_dvd_oddPart hn.1.ne' (h2 ▸ Nat.dvd_of_mem_primeFactors hq_pf)
        have hq3 : 3 ≤ q := by have := hq_pr.two_le; omega
        exact ⟨hq_pr, hq3, hqdvdX⟩
      · exact ih q hq_rest
  have hnodup : l.dropLast.Nodup :=
    ((excessChain_pairwise_lt hn hl).sublist (List.dropLast_sublist l)).nodup
  have hprod_dvd : l.dropLast.prod ∣ outsideOrderIndex n := by
    have hcop_all : ∀ s : List ℕ, s.Nodup → (∀ q ∈ s, q.Prime ∧ q ∣ outsideOrderIndex n) →
        s.prod ∣ outsideOrderIndex n := by
      intro s hs_nd hs_all
      induction s with
      | nil => simp
      | cons r t ih_s =>
        rw [List.prod_cons]
        have hr := hs_all r List.mem_cons_self
        have ht_nd : t.Nodup := (List.nodup_cons.mp hs_nd).2
        have hr_not_t : r ∉ t := (List.nodup_cons.mp hs_nd).1
        have ht_all : ∀ q ∈ t, q.Prime ∧ q ∣ outsideOrderIndex n :=
          fun q hq => hs_all q (List.mem_cons_of_mem r hq)
        have hcop : Nat.Coprime r t.prod := by
          have haux_cop : ∀ u : List ℕ, r ∉ u → (∀ q ∈ u, q.Prime) → Nat.Coprime r u.prod := by
            intro u hru hu_pr
            induction u with
            | nil => simp
            | cons x xs ih_x =>
              rw [List.prod_cons]
              have hrx : r ≠ x := fun heq => hru (heq ▸ List.mem_cons_self)
              refine Nat.Coprime.mul_right
                ((Nat.coprime_primes hr.1 (hu_pr x List.mem_cons_self)).mpr hrx) ?_
              exact ih_x (fun h => hru (List.mem_cons_of_mem x h))
                (fun q hq => hu_pr q (List.mem_cons_of_mem x hq))
          exact haux_cop t hr_not_t fun q hq => (ht_all q hq).1
        exact hcop.mul_dvd_of_dvd_of_dvd hr.2 (ih_s ht_nd ht_all)
    exact hcop_all l.dropLast hnodup fun q hq =>
      ⟨(hdrop q hq).1, (hdrop q hq).2.2⟩
  have h3pow_le_prod : 3 ^ l.dropLast.length ≤ l.dropLast.prod := by
    have haux : ∀ s : List ℕ, (∀ q ∈ s, 3 ≤ q) → 3 ^ s.length ≤ s.prod := by
      intro s hs
      induction s with
      | nil => simp
      | cons r t ih_p =>
        simp only [List.length_cons, List.prod_cons, pow_succ']
        exact Nat.mul_le_mul (hs r List.mem_cons_self)
          (ih_p fun q hq => hs q (List.mem_cons_of_mem r hq))
    exact haux l.dropLast fun q hq => (hdrop q hq).2.1
  have hdrop_len : l.dropLast.length = l.length - 1 := List.length_dropLast
  have h3pow_le_X : 3 ^ (l.length - 1) ≤ outsideOrderIndex n := by
    rw [← hdrop_len]
    exact h3pow_le_prod.trans (Nat.le_of_dvd hX_pos hprod_dvd)
  have hsub_fin : l.dropLast.toFinset ⊆ (outsideOrderIndex n).primeFactors := by
    intro q hq
    rw [List.mem_toFinset] at hq
    exact Nat.mem_primeFactors.mpr ⟨(hdrop q hq).1, (hdrop q hq).2.2, hX_pos.ne'⟩
  have hcard_le : l.length - 1 ≤ (outsideOrderIndex n).primeFactors.card := by
    rw [← hdrop_len, ← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_card hsub_fin
  exact ⟨hdrop, h3pow_le_X, by omega⟩

theorem excessChainBound_outsideOrderIndex_of_mem_A {k : ℤ} {C n : ℕ} (hn : n ∈ A k) :
    ExcessChainBound C n ((outsideOrderIndex n).primeFactors.card + 1) :=
  fun _ hl => (excessChain_length_bound_of_mem_A hn hl).2.2

/-! ## 2. Track D Anti-Circularity Refutations & Scope Theorems -/

/-- Every odd solution in `A (-2)` equals `1` (direct reuse of Phase 4 `a = 0`). -/
theorem mem_A_neg_two_of_odd_eq_one {n : ℕ} (hn : n ∈ A (-2)) (hn_odd : Odd n) : n = 1 := by
  by_contra hne
  have hgt : 1 < n := by have := hn.1; omega
  have hmem : 2 ^ 0 * n ∈ A (-((2 : ℤ) ^ (2 ^ 0))) := by simpa using hn
  exact two_pow_mul_odd_gt_one_not_mem_neg_two_pow hn_odd hgt hmem

/-- `NAPUnbounded (-2)` is FALSE even though `(solutionSet (-2)).Infinite` is TRUE. -/
theorem not_NAPUnbounded_neg_two : ¬ NAPUnbounded (-2) := by
  intro h
  obtain ⟨s, Q, hQodd, h1Q, hQdvd, halign⟩ := h 1
  have hQA : Q ∈ A (-2) := mem_A_of_dvd_and_orderAlign hQodd hQdvd halign
  have hQ1 : Q = 1 := mem_A_neg_two_of_odd_eq_one hQA hQodd
  omega

/-- `ExpFamSeq (-2) s` is FALSE for every prescribed exponent sequence `s`. -/
theorem not_ExpFamSeq_neg_two (s : ℕ → ℕ) : ¬ ExpFamSeq (-2) s := by
  intro h
  obtain ⟨Q, hQodd, h2Q, hQdvd, halign⟩ := h 0
  have hQA : Q ∈ A (-2) := mem_A_of_dvd_and_orderAlign hQodd hQdvd halign
  have hQ1 : Q = 1 := mem_A_neg_two_of_odd_eq_one hQA hQodd
  omega

/-- **Hidden Circularity of `NAPUnbounded` on Odd `k`:**
For EVERY odd `k : ℤ` (`k % 2 = 1`), `NAPUnbounded k ↔ (solutionSet k).Infinite`
(including `k = 1`, where both sides are false). -/
theorem odd_k_NAPUnbounded_iff_infinite {k : ℤ} (hkodd : k % 2 = 1) :
    NAPUnbounded k ↔ (solutionSet k).Infinite := by
  constructor
  · intro hnap
    have hk1 : k ≠ 1 := by
      rintro rfl
      obtain ⟨s, Q, hQodd, h1Q, hQdvd, halign⟩ := hnap 1
      have hQ1 := mem_A_one_iff.mp (mem_A_of_dvd_and_orderAlign hQodd hQdvd halign)
      omega
    exact NAPUnbounded_implies_infinite hk1 hnap
  · intro hinf
    have hk1 : k ≠ 1 := by
      rintro rfl
      have hsub : solutionSet 1 ⊆ {0, 1} := by
        intro n hn
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · simp
        · have hnA : n ∈ A 1 := ⟨hpos, Int.ModEq.dvd hn.symm⟩
          have := mem_A_one_iff.mp hnA
          simp [this]
      exact hinf (Set.Finite.subset (by simp) hsub)
    rw [solutionSet_eq_A hk1] at hinf
    intro B
    obtain ⟨n, hnA, hBn⟩ := hinf.exists_gt B
    have hn_odd : Odd n := odd_of_mem_A_of_odd hkodd hnA
    refine ⟨n, n, hn_odd, hBn, ?_, fun _ _ _ _ _ _ => Nat.ModEq.refl n⟩
    simpa using hnA.2

/-- Even imposing `0 < s < Q` does not break circularity for odd `k`:
for ANY odd `Q > 1` with `Q ∈ A k`, `s := Q % orderOf (2 : ZMod Q)` satisfies
`0 < s < Q`, `(Q : ℤ) ∣ 2 ^ s - k`, and alignment modulo every odd `p^e ∣ Q`. -/
theorem odd_gt_one_exists_lt_aligned {k : ℤ} {Q : ℕ} (hQodd : Odd Q) (hQ1 : 1 < Q)
    (hQA : Q ∈ A k) :
    ∃ s : ℕ, 0 < s ∧ s < Q ∧ (Q : ℤ) ∣ (2 : ℤ) ^ s - k ∧
      ∀ p e : ℕ, p.Prime → p ≠ 2 → 1 ≤ e → p ^ e ∣ Q →
        Q ≡ s [MOD orderOf (2 : ZMod (p ^ e))] := by
  have hQ_pos : 0 < Q := hQodd.pos
  have : NeZero Q := ⟨hQ_pos.ne'⟩
  let d := orderOf (2 : ZMod Q)
  have hcop2Q : Nat.Coprime 2 Q :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 => by obtain ⟨u, hu⟩ := hQodd; omega
  have hd_pos : 0 < d := by
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime 2 Q).mpr hcop2Q
    have hu2 : (u : ZMod Q) = 2 := by simpa using hu
    dsimp [d]
    rw [← hu2, orderOf_units]
    exact orderOf_pos_iff.mpr (isOfFinOrder_of_finite u)
  have hd_lt_Q : d < Q := by
    have hd_dvd_tot : d ∣ Q.totient := by
      have hpow_tot : (2 : ZMod Q) ^ Q.totient = 1 := by
        have hmod_tot : (2 : ℕ) ^ Q.totient ≡ 1 [MOD Q] := Nat.ModEq.pow_totient hcop2Q
        rw [← ZMod.natCast_eq_natCast_iff] at hmod_tot
        simpa using hmod_tot
      exact orderOf_dvd_iff_pow_eq_one.mpr hpow_tot
    have htot_lt : Q.totient < Q := Nat.totient_lt Q hQ1
    exact lt_of_le_of_lt (Nat.le_of_dvd (Nat.totient_pos.2 hQ_pos) hd_dvd_tot) htot_lt
  have hd_not_dvd_Q : ¬ d ∣ Q := by
    intro hdQ
    let p := Q.minFac
    have hp : p.Prime := Nat.minFac_prime hQ1.ne'
    have hpQ : p ∣ Q := Nat.minFac_dvd Q
    have hp2 : p ≠ 2 := fun h2 => by
      have h2Q : 2 ∣ Q := h2 ▸ hpQ
      obtain ⟨u, hu⟩ := hQodd
      omega
    have hdp_dvd_d : orderOf (2 : ZMod p) ∣ d := orderOf_two_zmod_dvd_of_dvd hpQ
    have hdp_dvd_Q : orderOf (2 : ZMod p) ∣ Q := hdp_dvd_d.trans hdQ
    have : Fact p.Prime := ⟨hp⟩
    have h2ne0 : (2 : ZMod p) ≠ 0 := fun h0 => hp2 (by
      have := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h0)
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
    have hdp_dvd_p1 : orderOf (2 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
    have hdp_gt1 : 1 < orderOf (2 : ZMod p) := by
      have hdp_pos : 0 < orderOf (2 : ZMod p) := orderOf_two_mod_prime_pos_p7 hp hp2
      by_contra hle
      have hdp1 : orderOf (2 : ZMod p) = 1 := by omega
      have h21 : (2 : ZMod p) = 1 := by
        have hpow := pow_orderOf_eq_one (2 : ZMod p)
        rwa [hdp1, pow_one] at hpow
      have hp1 : ((1 : ℕ) : ZMod p) = 0 := by
        have hsub : (2 : ZMod p) - 1 = 0 := sub_eq_zero.mpr h21
        rw [Nat.cast_one]
        norm_num at hsub
      exact hp.not_dvd_one ((ZMod.natCast_eq_zero_iff 1 p).1 hp1)
    have hdp_lt_p : orderOf (2 : ZMod p) < p := by
      have := Nat.le_of_dvd (by have := hp.two_le; omega) hdp_dvd_p1
      have := hp.two_le
      omega
    have hmin := Nat.minFac_le_of_dvd hdp_gt1 hdp_dvd_Q
    change p ≤ orderOf (2 : ZMod p) at hmin
    omega
  refine ⟨Q % d, Nat.pos_of_ne_zero fun h0 => hd_not_dvd_Q (Nat.dvd_of_mod_eq_zero h0),
    (Nat.mod_lt Q hd_pos).trans hd_lt_Q, ?_, ?_⟩
  · have h2_eq : (2 : ZMod Q) ^ (Q % d) = (2 : ZMod Q) ^ Q := by
      have hexp : Q = d * (Q / d) + Q % d := (Nat.div_add_mod Q d).symm
      calc (2 : ZMod Q) ^ (Q % d)
          = ((2 : ZMod Q) ^ d) ^ (Q / d) * (2 : ZMod Q) ^ (Q % d) := by
            rw [pow_orderOf_eq_one, one_pow, one_mul]
        _ = (2 : ZMod Q) ^ (d * (Q / d) + Q % d) := by rw [← pow_mul, ← pow_add]
        _ = (2 : ZMod Q) ^ Q := congrArg ((2 : ZMod Q) ^ ·) hexp.symm
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ Q).2 hQA.2
    push_cast at hz ⊢
    rwa [h2_eq]
  · intro p e hp hp2 he hpe
    have : NeZero (p ^ e) := ⟨(pow_pos hp.pos e).ne'⟩
    have hmod_d : Q ≡ Q % d [MOD d] := by
      change Q % d = (Q % d) % d
      rw [Nat.mod_mod]
    exact hmod_d.of_dvd (orderOf_two_zmod_dvd_of_dvd hpe)

end ProofGen.Erdos479
