module

public import ProofGen.Erdos479.WeakenedReductions
public import ProofGen.Erdos479.SubclassClassification

/-!
# Erdős Problem 479: Phase 5 — Reduction Audit, `H_alt`, `ExpFamAP`, and FLT Divisor-Pair Steps

This module formalizes the Phase 5 Section 3 audit and Research Groups A–C theorems:

1. **Audit of `erdos_479_reduced_to_weakened` & `H_seeded_noncoprime_adjoin`:**
   - `weakened_disjunction_iff_infinite`: proves formally that the three-way Phase 4
     disjunction `H_seeded_noncoprime_adjoin k ∨ H_multi_pair k ∨ H_analytic_anchored k`
     is logically equivalent to `(solutionSet k).Infinite` for every `k ≠ 1`.
   - `H_seeded_noncoprime_adjoin_iff_chain`: exact equivalence with an infinite strict
     divisibility chain `f 0 ∣ f 1 ∣ ...` inside `A k`.
   - `H_seeded_neg_two_pow`: `H_seeded_coprime_adjoin (-2^i)` (and hence
     `H_seeded_noncoprime_adjoin (-2^i)`) holds for EVERY `i ≥ 1`, even when `i = 2^a`.
   - `neg_two_pow_chain_two_val_tail`: 2-adic tail restriction on `A (-2^(2^a))`.
2. **Genuinely Non-Tautological Reductions (`H_fs1`, `H_fs2`, `H_alt`, `ExpFamAP`):**
   - `H_fs1_implies_H_seeded`: finite-seed `≤ 1`-new-odd-prime reachability implies
     `H_seeded_noncoprime_adjoin` when `k ∉ {-1, 0} ∪ {2^i : i ≥ 0}`.
   - `H_fs2_implies_infinite`, `H_alt_implies_infinite`, `ExpFamAP_implies_infinite`.
   - `erdos_479_reduced_to_H_alt_or_ExpFamAP`: non-tautological closing reduction replacing
     `H_multi_pair` with `H_fs2 k ∨ ExpFamAP k`.
3. **FLT Divisor-Finset Adjoining & Repaired Twisted Cyclotomic Criterion:**
   - `flt_divisor_finset_mem_A_iff` and `flt_divisor_pair_mem_A_iff`.
   - `twisted_cyclotomic_mem_iff` and `twisted_cyclotomic_prime_not_dvd`.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. Audit of Phase 4 Reduction & `H_seeded` Structure -/

/-- The Phase 4 three-way disjunction is logically equivalent to `(solutionSet k).Infinite`
for every `k ≠ 1`, because `H_multi_pair k ↔ (solutionSet k).Infinite`. -/
theorem weakened_disjunction_iff_infinite {k : ℤ} (hk : k ≠ 1) :
    (H_seeded_noncoprime_adjoin k ∨ H_multi_pair k ∨ H_analytic_anchored k) ↔
      (solutionSet k).Infinite := by
  constructor
  · rintro (hseed | hmulti | han)
    · exact H_seeded_noncoprime_adjoin_implies_infinite hk hseed
    · exact (H_multi_pair_iff_solutionSet_infinite hk).mp hmulti
    · exact H_analytic_anchored_implies_solutionSet_infinite hk han
  · intro hinf
    exact Or.inr (Or.inl ((H_multi_pair_iff_solutionSet_infinite hk).mpr hinf))

/-- `H_seeded_noncoprime_adjoin k` is equivalent to the existence of an infinite strict
divisibility chain `f 0 ∣ f 1 ∣ ...` inside `A k`. -/
theorem H_seeded_noncoprime_adjoin_iff_chain {k : ℤ} :
    H_seeded_noncoprime_adjoin k ↔
      ∃ f : ℕ → ℕ, (∀ i : ℕ, f i ∈ A k) ∧ (∀ i : ℕ, f i ∣ f (i + 1)) ∧
        (∀ i : ℕ, f i < f (i + 1)) := by
  constructor
  · rintro ⟨P, ⟨n₀, hn₀P⟩, hPA, hstep⟩
    choose Q hQ1 hQP using fun n : { x : ℕ // x ∈ P } => hstep n.1 n.2
    let seq : ℕ → { x : ℕ // x ∈ P } :=
      Nat.rec ⟨n₀, hn₀P⟩ (fun _ x => ⟨x.1 * Q x, hQP x⟩)
    refine ⟨fun i => (seq i).1, fun i => hPA (seq i).2, fun i => ?_, fun i => ?_⟩
    · exact dvd_mul_right (seq i).1 (Q (seq i))
    · exact lt_mul_of_one_lt_right (hPA (seq i).2).1 (hQ1 (seq i))
  · rintro ⟨f, hfA, hfdvd, hflt⟩
    refine ⟨Set.range f, ⟨f 0, 0, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩; exact hfA i
    · rintro _ ⟨i, rfl⟩
      obtain ⟨Q, hQ⟩ := hfdvd i
      have hQ1 : 1 < Q := by
        have hpos : 0 < f i := (hfA i).1
        have hlt : f i < f (i + 1) := hflt i
        nlinarith
      exact ⟨Q, hQ1, ⟨i + 1, hQ⟩⟩

/-- For every `i ≥ 1` (including `i = 2^a` where `H_adjoin` fails), `H_seeded_coprime_adjoin`
and `H_seeded_noncoprime_adjoin` HOLD for `k = -2^i`, witnessed by the `NegTwoPow` chain
starting at `2^i`. -/
theorem H_seeded_neg_two_pow {i : ℕ} (hi : 1 ≤ i) :
    H_seeded_coprime_adjoin (-((2 : ℤ) ^ i)) ∧
      H_seeded_noncoprime_adjoin (-((2 : ℤ) ^ i)) := by
  let k : ℤ := -((2 : ℤ) ^ i)
  let good : ℕ → Prop := fun n => (n : ℤ) ∣ 2 ^ n + 2 ^ i ∧ 2 * i ≤ n ∧ 0 < n ∧ n ≠ i + 3
  have hgood_A : ∀ n, good n → n ∈ A k := by
    rintro n ⟨hdvd, _, hn0, _⟩
    refine ⟨hn0, ?_⟩
    simpa [k, sub_neg_eq_add] using hdvd
  have hcop : H_seeded_coprime_adjoin k := by
    refine ⟨{ n | good n }, ?_, hgood_A, fun n hn => ?_⟩
    · obtain ⟨h1, h2⟩ := two_pow_bounds i
      refine ⟨2 ^ i, ?_, h1, by positivity, h2⟩
      push_cast
      exact dvd_add (pow_dvd_pow 2 Nat.lt_two_pow_self.le) dvd_rfl
    · rcases hn with ⟨hdvd, h2i, hn0, hn3⟩
      obtain ⟨p, hp, hpX, hX⟩ :=
        exists_prime_dvd_two_pow_add_one (X := n - i) (by omega) (by omega)
      have hp3 : 3 ≤ p := by
        have := Nat.le_of_dvd (by have := hp.two_le; omega) hX
        omega
      have hpn_lt : n < p := by
        have := Nat.le_of_dvd (by have := hp.two_le; omega) hX
        omega
      have hcop_np : Nat.Coprime n p :=
        (hp.coprime_iff_not_dvd.mpr fun h =>
          absurd (Nat.le_of_dvd hn0 h) (by omega)).symm
      have hnp_good : good (n * p) := by
        have h2np : 2 * i ≤ n * p := le_trans h2i (Nat.le_mul_of_pos_right n hp.pos)
        have h3n : n * 3 ≤ n * p := Nat.mul_le_mul_left n hp3
        refine ⟨neg_two_pow_lift hdvd h2i hn0 hp hpX hX, h2np, Nat.mul_pos hn0 hp.pos, by omega⟩
      have hnp_A : n * p ∈ A k := hgood_A (n * p) hnp_good
      obtain ⟨hkQ, hQdvd⟩ :=
        (adjoin_coprime_iff (hgood_A n ⟨hdvd, h2i, hn0, hn3⟩) hp.pos hcop_np).mp hnp_A
      exact ⟨p, by omega, hcop_np, hkQ, hQdvd, hnp_good⟩
  exact ⟨hcop, H_seeded_coprime_implies_noncoprime hcop⟩

private lemma two_dvd_sub_of_odd_modEq {b m : ℕ}
    (hm_odd : Odd m) (hdiv_all : ∀ q ∈ m.primeFactors, 2 ^ (b + 1) ∣ q ^ m.factorization q - 1) :
    2 ^ (b + 1) ∣ m - 1 := by
  have hm_mod : m ≡ 1 [MOD 2 ^ (b + 1)] := by
    have hm_eq := Nat.prod_primeFactors_pow_factorization hm_odd.pos.ne'
    conv_lhs => rw [hm_eq]
    exact Finset.prod_induction (fun q => q ^ m.factorization q)
      (fun x => x ≡ 1 [MOD 2 ^ (b + 1)])
      (fun x y hx hy => by simpa [one_mul] using hx.mul hy)
      (by simp [Nat.ModEq])
      fun q hq => ((Nat.modEq_iff_dvd' (pow_pos (Nat.prime_of_mem_primeFactors hq).pos _)).mpr
        (hdiv_all q hq)).symm
  exact (Nat.modEq_iff_dvd' hm_odd.pos).mp hm_mod.symm

private lemma ord_two_dvd_pred_pow_of_neg_pow {a b m v q : ℕ}
    (hq_pf : q ∈ m.primeFactors) (hm_odd : Odd m)
    (hn : 2 ^ b * m ∈ A (-((2 : ℤ) ^ (2 ^ a))))
    (hdiff_ne : 2 ^ b * m ≠ 2 ^ a)
    (hv_diff : Int.natAbs ((2 ^ b * m : ℤ) - 2 ^ a) |> fun d => d.factorization 2 = v) :
    2 ^ (v + 1) ∣ q ^ m.factorization q - 1 := by
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
  have hq2 : q ≠ 2 := by
    intro hq2_eq
    have h2m : 2 ∣ m := hq2_eq ▸ Nat.dvd_of_mem_primeFactors hq_pf
    obtain ⟨t, ht⟩ := hm_odd; omega
  have : Fact q.Prime := ⟨hq⟩
  have h2ne0 : (2 : ZMod q) ≠ 0 := fun h0 => hq2 (by
    have := (ZMod.natCast_eq_zero_iff 2 q).1 (by simpa using h0)
    exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this)
  have hq_dvd : (q : ℤ) ∣ (2 : ℤ) ^ (2 ^ b * m) - (-((2 : ℤ) ^ (2 ^ a))) :=
    (Int.natCast_dvd_natCast.mpr ((Nat.dvd_of_mem_primeFactors hq_pf).trans
      (dvd_mul_left m (2 ^ b)))).trans hn.2
  have hz : (2 : ZMod q) ^ (2 ^ b * m) + (2 : ZMod q) ^ (2 ^ a) = 0 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 hq_dvd
    push_cast at h0
    rwa [sub_neg_eq_add] at h0
  let d := Int.natAbs ((2 ^ b * m : ℤ) - 2 ^ a)
  have hd_pos : 0 < d := Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hdiff_ne))
  have hneg1 : (2 : ZMod q) ^ d = -1 := by
    rcases lt_or_gt_of_ne hdiff_ne with hlt | hgt
    · have hd_eq : d = 2 ^ a - 2 ^ b * m := by
        dsimp [d]
        have hcast : (2 : ℤ) ^ b * m - 2 ^ a = -((2 ^ a - 2 ^ b * m : ℕ) : ℤ) := by
          rw [Nat.cast_sub hlt.le]; push_cast; ring
        rw [hcast, Int.natAbs_neg, Int.natAbs_natCast]
      have hsplit : 2 ^ a = 2 ^ b * m + d := by rw [hd_eq, Nat.add_sub_cancel' hlt.le]
      rw [hsplit, pow_add] at hz
      have hfac : (1 + (2 : ZMod q) ^ d) * (2 : ZMod q) ^ (2 ^ b * m) = 0 := by
        linear_combination hz
      have hunit : IsUnit ((2 : ZMod q) ^ (2 ^ b * m)) := (Ne.isUnit h2ne0).pow _
      exact eq_neg_of_add_eq_zero_right (hunit.mul_left_eq_zero.mp hfac)
    · have hd_eq : d = 2 ^ b * m - 2 ^ a := by
        dsimp [d]
        have hcast : (2 : ℤ) ^ b * m - 2 ^ a = ((2 ^ b * m - 2 ^ a : ℕ) : ℤ) := by
          rw [Nat.cast_sub hgt.le]; push_cast; ring
        rw [hcast, Int.natAbs_natCast]
      have hsplit : 2 ^ b * m = 2 ^ a + d := by rw [hd_eq, Nat.add_sub_cancel' hgt.le]
      rw [hsplit, pow_add] at hz
      have hfac : ((2 : ZMod q) ^ d + 1) * (2 : ZMod q) ^ (2 ^ a) = 0 := by
        linear_combination hz
      have hunit : IsUnit ((2 : ZMod q) ^ (2 ^ a)) := (Ne.isUnit h2ne0).pow _
      exact eq_neg_of_add_eq_zero_left (hunit.mul_left_eq_zero.mp hfac)
  have hord_dvd : orderOf (2 : ZMod q) ∣ 2 * d := by
    rw [orderOf_dvd_iff_pow_eq_one, mul_comm, pow_mul, hneg1]; norm_num
  have hord_ndvd : ¬ orderOf (2 : ZMod q) ∣ d := by
    intro h
    have h1 := orderOf_dvd_iff_pow_eq_one.mp h
    rw [hneg1] at h1
    exact h2ne0 (by linear_combination -h1)
  have hord_pos : 0 < orderOf (2 : ZMod q) :=
    Nat.pos_of_dvd_of_pos hord_dvd (Nat.mul_pos (by decide) hd_pos)
  have hv_le : ¬ (orderOf (2 : ZMod q)).factorization 2 ≤ d.factorization 2 := by
    intro hle
    apply hord_ndvd
    refine (Nat.factorization_le_iff_dvd hord_pos.ne' hd_pos.ne').mp fun r => ?_
    by_cases hr2 : r = 2
    · subst hr2; exact hle
    · have hle_r := (Nat.factorization_le_iff_dvd hord_pos.ne' (by omega)).mpr hord_dvd r
      rw [Nat.factorization_mul (by decide) hd_pos.ne', Finsupp.add_apply,
        Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_of_ne hr2, zero_add] at hle_r
      exact hle_r
  have hv_ord : v + 1 ≤ (orderOf (2 : ZMod q)).factorization 2 := by
    have hv' : d.factorization 2 = v := hv_diff
    omega
  have he_pos : 1 ≤ m.factorization q :=
    Nat.Prime.factorization_pos_of_dvd hq hm_odd.pos.ne' (Nat.dvd_of_mem_primeFactors hq_pf)
  have hord_q : orderOf (2 : ZMod q) ∣ q ^ m.factorization q - 1 :=
    (orderOf_two_dvd_pred_and_pow_sub_one hq hq2 he_pos).2
  have hq_pos : 0 < q ^ m.factorization q - 1 := by
    have : 3 ≤ q := by have := hq.two_le; omega
    have : q ≤ q ^ m.factorization q := Nat.le_self_pow (by omega) q
    omega
  have hv_q : v + 1 ≤ (q ^ m.factorization q - 1).factorization 2 :=
    hv_ord.trans ((Nat.factorization_le_iff_dvd hord_pos.ne' hq_pos.ne').mpr hord_q 2)
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hq_pos.ne').mpr hv_q

/-- Tail 2-adic valuation restriction for `k = -2^(2^a)`: any `n = 2^b * m ∈ A (-2^(2^a))`
with odd `m > 1` satisfies `b ≠ a`, and forces `2^(b+1) ∣ m - 1` when `b < a` or
`2^(a+1) ∣ m - 1` when `a < b`. -/
theorem neg_two_pow_chain_two_val_tail {a b m : ℕ} (hm_odd : Odd m) (hm_gt : 1 < m)
    (hn : 2 ^ b * m ∈ A (-((2 : ℤ) ^ (2 ^ a)))) :
    b ≠ a ∧ (b < a → 2 ^ (b + 1) ∣ m - 1) ∧ (a < b → 2 ^ (a + 1) ∣ m - 1) := by
  have hne : b ≠ a := by
    rintro rfl
    exact two_pow_mul_odd_gt_one_not_mem_neg_two_pow hm_odd hm_gt hn
  have hdiff_ne : 2 ^ b * m ≠ 2 ^ a := by
    intro heq
    have hm_dvd : m ∣ 2 ^ a := ⟨2 ^ b, by rw [mul_comm, heq]⟩
    let p := m.minFac
    have hp := Nat.minFac_prime hm_gt.ne'
    have hp2 : p ≠ 2 := by
      intro hp2_eq
      have h2m : 2 ∣ m := hp2_eq ▸ Nat.minFac_dvd m
      obtain ⟨t, ht⟩ := hm_odd; omega
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow ((Nat.minFac_dvd m).trans hm_dvd)))
  refine ⟨hne, ?_, ?_⟩
  · intro hba
    have h2a_div : 2 ^ a = 2 ^ b * 2 ^ (a - b) := by
      rw [← pow_add, Nat.add_sub_cancel' hba.le]
    have hodd_pow_sub : ∀ x y : ℕ, x < y → Odd (y - x) → (2 ^ b * (y - x)).factorization 2 = b := by
      intro x y hxy hodd_yx
      rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.Prime.factorization_self Nat.prime_two, mul_one,
        Nat.factorization_eq_zero_of_not_dvd (fun h2 => by obtain ⟨t, ht⟩ := hodd_yx; omega),
        add_zero]
    have hv_diff : (Int.natAbs ((2 ^ b * m : ℤ) - 2 ^ a)).factorization 2 = b := by
      have heven_pow : Even (2 ^ (a - b)) := by
        refine ⟨2 ^ (a - b - 1), ?_⟩
        conv_lhs => rw [show a - b = (a - b - 1) + 1 by omega, pow_succ']
        ring
      rcases lt_or_gt_of_ne hdiff_ne with hlt | hgt
      · have hlt_m : m < 2 ^ (a - b) := by
          have : 2 ^ b * m < 2 ^ b * 2 ^ (a - b) := by rwa [← h2a_div]
          exact Nat.lt_of_mul_lt_mul_left this
        have hd_eq : Int.natAbs ((2 ^ b * m : ℤ) - 2 ^ a) = 2 ^ b * (2 ^ (a - b) - m) := by
          have hle : 2 ^ b * m ≤ 2 ^ a := by rw [h2a_div]; exact Nat.mul_le_mul_left _ hlt_m.le
          have hcast : (2 : ℤ) ^ b * m - 2 ^ a = -((2 ^ a - 2 ^ b * m : ℕ) : ℤ) := by
            rw [Nat.cast_sub hle]; push_cast; ring
          rw [hcast, Int.natAbs_neg, Int.natAbs_natCast, h2a_div, Nat.mul_sub_left_distrib]
        rw [hd_eq]
        have hodd_sub : Odd (2 ^ (a - b) - m) := by
          obtain ⟨t1, ht1⟩ := heven_pow
          obtain ⟨t2, ht2⟩ := hm_odd
          exact ⟨t1 - t2 - 1, by omega⟩
        exact hodd_pow_sub m (2 ^ (a - b)) hlt_m hodd_sub
      · have hgt_m : 2 ^ (a - b) < m := by
          have : 2 ^ b * 2 ^ (a - b) < 2 ^ b * m := by rwa [← h2a_div]
          exact Nat.lt_of_mul_lt_mul_left this
        have hd_eq : Int.natAbs ((2 ^ b * m : ℤ) - 2 ^ a) = 2 ^ b * (m - 2 ^ (a - b)) := by
          have hle : 2 ^ a ≤ 2 ^ b * m := by rw [h2a_div]; exact Nat.mul_le_mul_left _ hgt_m.le
          have hcast : (2 : ℤ) ^ b * m - 2 ^ a = ((2 ^ b * m - 2 ^ a : ℕ) : ℤ) := by
            rw [Nat.cast_sub hle]; push_cast; ring
          rw [hcast, Int.natAbs_natCast, h2a_div, Nat.mul_sub_left_distrib]
        rw [hd_eq]
        have hodd_sub : Odd (m - 2 ^ (a - b)) := by
          obtain ⟨t1, ht1⟩ := hm_odd
          obtain ⟨t2, ht2⟩ := heven_pow
          exact ⟨t1 - t2, by omega⟩
        exact hodd_pow_sub (2 ^ (a - b)) m hgt_m hodd_sub
    exact two_dvd_sub_of_odd_modEq hm_odd fun q hq =>
      ord_two_dvd_pred_pow_of_neg_pow hq hm_odd hn hdiff_ne hv_diff
  · intro hab
    have h2b_lt_2a : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hab
    have hbm_gt_2a : 2 ^ a < 2 ^ b * m :=
      lt_of_lt_of_le h2b_lt_2a (Nat.le_mul_of_pos_right _ hm_odd.pos)
    have h2b_div : 2 ^ b = 2 ^ a * 2 ^ (b - a) := by
      rw [← pow_add, Nat.add_sub_cancel' hab.le]
    have hv_diff : (Int.natAbs ((2 ^ b * m : ℤ) - 2 ^ a)).factorization 2 = a := by
      have hd_eq : Int.natAbs ((2 ^ b * m : ℤ) - 2 ^ a) = 2 ^ a * (2 ^ (b - a) * m - 1) := by
        have hcast : (2 : ℤ) ^ b * m - 2 ^ a = ((2 ^ b * m - 2 ^ a : ℕ) : ℤ) := by
          rw [Nat.cast_sub hbm_gt_2a.le]; push_cast; ring
        rw [hcast, Int.natAbs_natCast, h2b_div, mul_assoc,
          Nat.mul_sub_left_distrib, mul_one]
      have h2bm_even : 2 ∣ 2 ^ (b - a) * m :=
        dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) m
      have hodd_sub : Odd (2 ^ (b - a) * m - 1) := by
        obtain ⟨t, ht⟩ := h2bm_even
        have hpos : 1 ≤ 2 ^ (b - a) * m := Nat.mul_pos (by positivity) hm_odd.pos
        exact ⟨t - 1, by omega⟩
      rw [hd_eq, Nat.factorization_mul (by positivity) hodd_sub.pos.ne', Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.Prime.factorization_self Nat.prime_two, mul_one,
        Nat.factorization_eq_zero_of_not_dvd (fun h2 => by obtain ⟨t, ht⟩ := hodd_sub; omega),
        add_zero]
    exact two_dvd_sub_of_odd_modEq hm_odd fun q hq =>
      ord_two_dvd_pred_pow_of_neg_pow hq hm_odd hn hdiff_ne hv_diff

/-! ## 2. Non-Tautological Reductions: `H_fs1`, `H_fs2`, `H_alt`, `ExpFamAP` -/

/-- One-step reachability with at most `r` new odd prime factors outside `n`. -/
def AdjoinStepLe (k : ℤ) (r n m : ℕ) : Prop :=
  n ∈ A k ∧ m ∈ A k ∧ ∃ Q : ℕ, 1 < Q ∧ m = n * Q ∧
    ((Q.primeFactors \ n.primeFactors).erase 2).card ≤ r

/-- Inductive reachability closure from a finite seed set `F` using `AdjoinStepLe k r`. -/
inductive ReachLe (k : ℤ) (r : ℕ) (F : Finset ℕ) : ℕ → Prop
  | base {n : ℕ} (hn : n ∈ F) : ReachLe k r F n
  | step {n m : ℕ} (hn : ReachLe k r F n) (hstep : AdjoinStepLe k r n m) : ReachLe k r F m

/-- Finite-seed reachability with at most `1` new odd prime per step. -/
def H_fs1 (k : ℤ) : Prop :=
  ∃ F : Finset ℕ, F.Nonempty ∧ (∀ n ∈ F, n ∈ A k) ∧ { m : ℕ | ReachLe k 1 F m }.Infinite

/-- Finite-seed reachability with at most `2` new odd primes per step. -/
def H_fs2 (k : ℤ) : Prop :=
  ∃ F : Finset ℕ, F.Nonempty ∧ (∀ n ∈ F, n ∈ A k) ∧ { m : ℕ | ReachLe k 2 F m }.Infinite

/-- Non-tautological seeded/two-prime replacement for `H_seeded ∨ H_multi_pair`. -/
def H_alt (k : ℤ) : Prop :=
  H_seeded_noncoprime_adjoin k ∨ H_fs2 k

/-- Non-circular arithmetic-progression exponent-first family `ExpFamAP`. -/
def ExpFamAP (k : ℤ) : Prop :=
  ∃ D s₀ : ℕ, 0 < D ∧ ∀ t : ℕ, ∃ Q : ℕ,
    Odd Q ∧ 2 ^ t < Q ∧ (Q : ℤ) ∣ (2 : ℤ) ^ (s₀ + D * t) - k ∧
    ∀ p e : ℕ, p.Prime → p ≠ 2 → 1 ≤ e → p ^ e ∣ Q →
      Q ≡ s₀ + D * t [MOD orderOf (2 : ZMod (p ^ e))]

lemma reachLe_mem_A {k : ℤ} {r : ℕ} {F : Finset ℕ} (hFA : ∀ n ∈ F, n ∈ A k)
    {m : ℕ} (hm : ReachLe k r F m) : m ∈ A k := by
  induction hm with
  | base hn => exact hFA _ hn
  | step _ hstep => exact hstep.2.1

private lemma adjoinStepLe_one_finite {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hk2pow : ∀ t : ℕ, k ≠ (2 : ℤ) ^ t)
    {n : ℕ} (hn : n ∈ A k) :
    { m : ℕ | AdjoinStepLe k 1 n m }.Finite := by
  let B : ℕ → ℕ := fun r =>
    if r = 2 then k.natAbs
    else if r.Prime then (k ^ (r - 1) - 1).natAbs
    else 1
  have hB_pos : ∀ r, 1 ≤ B r := by
    intro r
    dsimp [B]
    split_ifs with h2 hr
    · exact Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk0)
    · have hne0 : k ^ (r - 1) - 1 ≠ 0 := by
        intro h0
        have h1 : k ^ (r - 1) = 1 := sub_eq_zero.mp h0
        have habs : k.natAbs ^ (r - 1) = 1 := by rw [← Int.natAbs_pow, h1]; rfl
        have hr1 : r - 1 ≠ 0 := by have := hr.two_le; omega
        have habs1 : k.natAbs = 1 := (Nat.pow_eq_one.mp habs).resolve_right hr1
        rcases Int.natAbs_eq k with hpos | hneg
        · exact hk1 (by omega)
        · exact hkm1 (by omega)
      exact Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne0)
    · exact le_rfl
  let Mmax : ℕ := ∏ r ∈ insert 2 n.primeFactors, B r
  have hMmax_pos : 0 < Mmax := Finset.prod_pos fun r _ => hB_pos r
  let Pbound : ℕ := 2 ^ Mmax + k.natAbs
  let S : Finset ℕ := insert 2 (n.primeFactors ∪ Finset.range (Pbound + 1))
  refine (finite_mem_A_of_primeFactors_subset hk0 hk1 hkm1 S).subset ?_
  rintro m ⟨_, hmA, Q, hQ1, rfl, hcard⟩
  refine ⟨hmA, fun p hp_pf => ?_⟩
  by_cases hp2 : p = 2
  · subst hp2; simp [S]
  by_cases hpn : p ∈ n.primeFactors
  · simp [S, hpn]
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
  have hp_dvd_nQ : p ∣ n * Q := Nat.dvd_of_mem_primeFactors hp_pf
  have hp_not_n : ¬ p ∣ n := fun hdvd =>
    hpn (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn.1.ne'⟩)
  have hp_dvd_Q : p ∣ Q := (hp.coprime_iff_not_dvd.mpr hp_not_n).dvd_of_dvd_mul_left hp_dvd_nQ
  have hp_mem_diff : p ∈ (Q.primeFactors \ n.primeFactors).erase 2 := by
    rw [Finset.mem_erase, Finset.mem_sdiff]
    exact ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_Q, by omega⟩, hpn⟩
  have hsing : ((Q.primeFactors \ n.primeFactors).erase 2) = {p} := by
    have hcard_pos : 0 < ((Q.primeFactors \ n.primeFactors).erase 2).card :=
      Finset.card_pos.mpr ⟨p, hp_mem_diff⟩
    have hcard_eq : ((Q.primeFactors \ n.primeFactors).erase 2).card = 1 := by omega
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard_eq
    have hpq : p = q := Finset.mem_singleton.mp (hq ▸ hp_mem_diff)
    rw [hq, hpq]
  have hpf_sub : (n * Q).primeFactors \ {p} ⊆ insert 2 n.primeFactors := by
    intro r hr
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hr
    rcases hr with ⟨hr_pf, hrp⟩
    by_cases hr2 : r = 2
    · subst hr2; simp
    by_cases hrn : r ∈ n.primeFactors
    · simp [hrn]
    exfalso
    have hrr := Nat.prime_of_mem_primeFactors hr_pf
    have hrd := Nat.dvd_of_mem_primeFactors hr_pf
    have hr_not_n : ¬ r ∣ n := fun h => hrn (Nat.mem_primeFactors.mpr ⟨hrr, h, hn.1.ne'⟩)
    have hr_dvd_Q : r ∣ Q := (hrr.coprime_iff_not_dvd.mpr hr_not_n).dvd_of_dvd_mul_left hrd
    have hr_mem : r ∈ (Q.primeFactors \ n.primeFactors).erase 2 := by
      rw [Finset.mem_erase, Finset.mem_sdiff]
      exact ⟨hr2, Nat.mem_primeFactors.mpr ⟨hrr, hr_dvd_Q, by omega⟩, hrn⟩
    rw [hsing, Finset.mem_singleton] at hr_mem
    exact hrp hr_mem
  let e := (n * Q).factorization p
  have he_pos : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp hmA.1.ne' hp_dvd_nQ
  let M := (n * Q) / p ^ e
  have hpe_dvd : p ^ e ∣ n * Q := Nat.ordProj_dvd (n * Q) p
  have hM_mul : M * p ^ e = n * Q := Nat.div_mul_cancel hpe_dvd
  have hM_pos : 0 < M := Nat.div_pos (Nat.le_of_dvd hmA.1 hpe_dvd) (pow_pos hp.pos e)
  have hp_not_M : ¬ p ∣ M := Nat.not_dvd_ordCompl hp hmA.1.ne'
  have hM_le : M ≤ Mmax := by
    have hprod : M = ∏ r ∈ M.primeFactors, r ^ M.factorization r :=
      Nat.prod_primeFactors_pow_factorization hM_pos.ne'
    have hM_pf_sub : M.primeFactors ⊆ insert 2 n.primeFactors := by
      intro r hr
      have hrr := Nat.prime_of_mem_primeFactors hr
      have hrM := Nat.dvd_of_mem_primeFactors hr
      have hr_nQ : r ∣ n * Q := hrM.trans ⟨p ^ e, by rw [← hM_mul]⟩
      have hr_ne_p : r ≠ p := by rintro rfl; exact hp_not_M hrM
      exact hpf_sub (Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hrr, hr_nQ, hmA.1.ne'⟩,
        Finset.mem_singleton.not.mpr hr_ne_p⟩)
    have hterm : ∀ r ∈ M.primeFactors, r ^ M.factorization r ≤ B r := by
      intro r hr
      have hrr := Nat.prime_of_mem_primeFactors hr
      have hr_pow_M : r ^ M.factorization r ∣ M := Nat.ordProj_dvd M r
      have hr_pow_nQ : r ^ M.factorization r ∣ n * Q := hr_pow_M.trans ⟨p ^ e, by rw [← hM_mul]⟩
      dsimp [B]
      by_cases hr2 : r = 2
      · subst hr2
        simp only [↓reduceIte]
        have hdvd_k := two_pow_dvd_k_of_mem_A hmA hr_pow_nQ
        exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk0))
          (Int.natCast_dvd.mp (by simpa using hdvd_k))
      · simp only [hr2, ↓reduceIte, hrr]
        have hdvd_k := odd_prime_pow_dvd_k_pow_pred_sub_one hmA hrr hr2 hr_pow_nQ
        have hne0 : k ^ (r - 1) - 1 ≠ 0 := by
          intro h0
          have h1 : k ^ (r - 1) = 1 := sub_eq_zero.mp h0
          have habs : k.natAbs ^ (r - 1) = 1 := by rw [← Int.natAbs_pow, h1]; rfl
          have hr1 : r - 1 ≠ 0 := by have := hrr.two_le; omega
          have habs1 : k.natAbs = 1 := (Nat.pow_eq_one.mp habs).resolve_right hr1
          rcases Int.natAbs_eq k with hpos | hneg
          · exact hk1 (by omega)
          · exact hkm1 (by omega)
        exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne0))
          (Int.natCast_dvd.mp (by simpa using hdvd_k))
    conv_lhs => rw [hprod]
    exact (Finset.prod_le_prod hterm).trans
      (Finset.prod_le_prod_of_subset_of_one_le hM_pf_sub fun r _ _ => hB_pos r)
  have hpe_dvd_A : ((p ^ e : ℕ) : ℤ) ∣ (2 : ℤ) ^ (M * p ^ e) - k := by
    rw [hM_mul]
    exact (Int.natCast_dvd_natCast.mpr (dvd_mul_left (p ^ e) M |>.trans (by rw [hM_mul]))).trans
      hmA.2
  have hp_dvd_2M : (p : ℤ) ∣ (2 : ℤ) ^ M - k :=
    ((odd_prime_pow_dvd_two_pow_mul_sub_iff hp hp2 he_pos).mp hpe_dvd_A).1
  have h2M_ne0 : (2 : ℤ) ^ M - k ≠ 0 := sub_ne_zero.mpr (hk2pow M).symm
  have hp_le_2M : p ≤ ((2 : ℤ) ^ M - k).natAbs :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr h2M_ne0))
      (Int.natCast_dvd.mp (by simpa using hp_dvd_2M))
  have hp_bound : p ≤ Pbound := by
    have htri : ((2 : ℤ) ^ M - k).natAbs ≤ ((2 : ℤ) ^ M).natAbs + k.natAbs := by
      simpa [sub_eq_add_neg, Int.natAbs_neg] using Int.natAbs_add_le ((2 : ℤ) ^ M) (-k)
    have h2M_abs : ((2 : ℤ) ^ M).natAbs = 2 ^ M := by rw [Int.natAbs_pow]; simp
    have h2_le : 2 ^ M ≤ 2 ^ Mmax := Nat.pow_le_pow_right (by norm_num) hM_le
    omega
  simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_range]
  exact Or.inr (Or.inr (Nat.lt_succ_of_le hp_bound))

/-- For `k ∉ {-1, 0} ∪ {2^i : i ≥ 0}`, finite-seed reachability with at most `1` new odd prime
per step (`H_fs1 k`) implies `H_seeded_noncoprime_adjoin k` (finite-branching König step). -/
theorem H_fs1_implies_H_seeded {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hk2pow : ∀ t : ℕ, k ≠ (2 : ℤ) ^ t)
    (hfs : H_fs1 k) : H_seeded_noncoprime_adjoin k := by
  rcases hfs with ⟨F, _, hFA, hFinf⟩
  let P : Set ℕ := { n : ℕ | n ∈ A k ∧ { m : ℕ | ReachLe k 1 {n} m }.Infinite }
  have hPA : P ⊆ A k := fun _ h => h.1
  have hF_sub : { m : ℕ | ReachLe k 1 F m } ⊆ ⋃ n ∈ F, { m : ℕ | ReachLe k 1 {n} m } := by
    intro m hm
    induction hm with
    | base hn =>
      exact Set.mem_biUnion hn (ReachLe.base (Finset.mem_singleton_self _))
    | @step x y _ hxy ih =>
      obtain ⟨n, hnF, hnx⟩ := Set.mem_iUnion₂.mp ih
      exact Set.mem_biUnion hnF (ReachLe.step hnx hxy)
  have hPne : P.Nonempty := by
    by_contra hno
    have hfin_all : ∀ n ∈ F, { m : ℕ | ReachLe k 1 {n} m }.Finite := by
      intro n hnF
      by_contra hinf
      exact hno ⟨n, hFA n hnF, hinf⟩
    have hUfin : (⋃ n ∈ F, { m : ℕ | ReachLe k 1 {n} m }).Finite :=
      (Finset.finite_toSet F).biUnion hfin_all
    exact hFinf (hUfin.subset hF_sub)
  refine ⟨P, hPne, hPA, fun m₀ ⟨hm₀A, hm₀Inf⟩ => ?_⟩
  have hstep_sub : { m : ℕ | ReachLe k 1 {m₀} m } ⊆
      insert m₀ (⋃ m ∈ { x : ℕ | AdjoinStepLe k 1 m₀ x }, { y : ℕ | ReachLe k 1 {m} y }) := by
    intro y hy
    induction hy with
    | base hx =>
      rw [Finset.mem_singleton.mp hx]
      exact Set.mem_insert m₀ _
    | @step x z hx hxz ih =>
      rcases ih with hx_eq | ih_u
      · rw [hx_eq] at hxz
        exact Set.mem_insert_of_mem m₀ (Set.mem_iUnion₂.mpr ⟨z, hxz, ReachLe.base (Finset.mem_singleton_self z)⟩)
      · obtain ⟨m, hmS, hmx⟩ := Set.mem_iUnion₂.mp ih_u
        exact Set.mem_insert_of_mem m₀ (Set.mem_iUnion₂.mpr ⟨m, hmS, ReachLe.step hmx hxz⟩)
  have hSfin : { x : ℕ | AdjoinStepLe k 1 m₀ x }.Finite :=
    adjoinStepLe_one_finite hk0 hk1 hkm1 hk2pow hm₀A
  have hex_m : ∃ m ∈ { x : ℕ | AdjoinStepLe k 1 m₀ x }, { y : ℕ | ReachLe k 1 {m} y }.Infinite := by
    by_contra hno
    push Not at hno
    have hUfin : (⋃ m ∈ { x : ℕ | AdjoinStepLe k 1 m₀ x },
        { y : ℕ | ReachLe k 1 {m} y }).Finite :=
      hSfin.biUnion fun m hm => hno m hm
    exact hm₀Inf ((hUfin.insert m₀).subset hstep_sub)
  obtain ⟨m, hmStep, hmInf⟩ := hex_m
  rcases hmStep with ⟨_, hmA, Q, hQ1, rfl, _⟩
  exact ⟨Q, hQ1, hmA, hmInf⟩

theorem H_fs2_implies_infinite {k : ℤ} (hk : k ≠ 1) (h : H_fs2 k) :
    (solutionSet k).Infinite := by
  rw [solutionSet_eq_A hk]
  rcases h with ⟨F, _, hFA, hInf⟩
  exact hInf.mono fun m hm => reachLe_mem_A hFA hm

theorem H_alt_implies_infinite {k : ℤ} (hk : k ≠ 1) (h : H_alt k) :
    (solutionSet k).Infinite := by
  rcases h with hseed | hfs2
  · exact H_seeded_noncoprime_adjoin_implies_infinite hk hseed
  · exact H_fs2_implies_infinite hk hfs2

theorem ExpFamAP_implies_infinite {k : ℤ} (hk : k ≠ 1) (h : ExpFamAP k) :
    (solutionSet k).Infinite := by
  rw [solutionSet_eq_A hk]
  rcases h with ⟨D, s₀, _, hstep⟩
  refine Set.infinite_of_forall_exists_gt fun B => ?_
  obtain ⟨Q, hQodd, hB_lt, hQdvd, halign⟩ := hstep B
  have hQ_gt : B < Q := lt_of_le_of_lt (Nat.lt_two_pow_self.le) hB_lt
  have hQ_pos : 0 < Q := hQodd.pos
  have hQ_mem : Q ∈ A k := by
    refine ⟨hQ_pos, ?_⟩
    have hprod_dvd : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
        (∀ p ∈ P, ((p ^ Q.factorization p : ℕ) : ℤ) ∣ (2 : ℤ) ^ Q - k) →
        ((∏ p ∈ P, p ^ Q.factorization p : ℕ) : ℤ) ∣ (2 : ℤ) ^ Q - k := by
      intro P
      induction P using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert r s hrs ih =>
        intro hPr hall
        have hr := hPr r (Finset.mem_insert_self r s)
        have hs : ∀ p ∈ s, p.Prime := fun p hp => hPr p (Finset.mem_insert_of_mem hp)
        have hcop : Nat.Coprime (r ^ Q.factorization r) (∏ p ∈ s, p ^ Q.factorization p) := by
          refine Nat.Coprime.prod_right fun p hp => ?_
          have hne : r ≠ p := by rintro rfl; exact hrs hp
          exact ((Nat.coprime_primes hr (hs p hp)).mpr hne).pow _ _
        rw [Finset.prod_insert hrs]
        exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd
          (hall r (Finset.mem_insert_self r s))
          (ih hs fun p hp => hall p (Finset.mem_insert_of_mem hp))
    have hQ_eq := Nat.prod_primeFactors_pow_factorization hQ_pos.ne'
    have hQ_cast : (Q : ℤ) = ((∏ p ∈ Q.primeFactors, p ^ Q.factorization p : ℕ) : ℤ) := by
      conv_lhs => rw [hQ_eq]
    rw [hQ_cast]
    refine hprod_dvd Q.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) fun p hp => ?_
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      have h2Q : 2 ∣ Q := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨u, hu⟩ := hQodd; omega
    have he_pos : 1 ≤ Q.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hpr hQ_pos.ne' (Nat.dvd_of_mem_primeFactors hp)
    have hpe_dvd : p ^ Q.factorization p ∣ Q := Nat.ordProj_dvd Q p
    have hmod := halign p (Q.factorization p) hpr hp2 he_pos hpe_dvd
    have : NeZero (p ^ Q.factorization p) := ⟨(pow_pos hpr.pos _).ne'⟩
    have hcop2p : Nat.Coprime 2 (p ^ Q.factorization p) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2p =>
        hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp h2p).symm).pow_right (Q.factorization p)
    have h2_eq : (2 : ZMod (p ^ Q.factorization p)) ^ Q =
        (2 : ZMod (p ^ Q.factorization p)) ^ (s₀ + D * B) := by
      let d := orderOf (2 : ZMod (p ^ Q.factorization p))
      have hd_pos : 0 < d := by
        obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime 2 (p ^ Q.factorization p)).mpr hcop2p
        have hu2 : (u : ZMod (p ^ Q.factorization p)) = 2 := by simpa using hu
        dsimp [d]
        rw [← hu2, orderOf_units]
        exact orderOf_pos_iff.mpr (isOfFinOrder_of_finite u)
      have hpow_d : (2 : ZMod (p ^ Q.factorization p)) ^ d = 1 := pow_orderOf_eq_one _
      have hred : ∀ m : ℕ, (2 : ZMod (p ^ Q.factorization p)) ^ m =
          (2 : ZMod (p ^ Q.factorization p)) ^ (m % d) := by
        intro m
        conv_lhs => rw [← Nat.div_add_mod m d, pow_add, pow_mul, hpow_d, one_pow, one_mul]
      rw [hred Q, show Q % d = (s₀ + D * B) % d from hmod, ← hred]
    have hpe_dvd_s : ((p ^ Q.factorization p : ℕ) : ℤ) ∣ (2 : ℤ) ^ (s₀ + D * B) - k :=
      (Int.natCast_dvd_natCast.mpr hpe_dvd).trans hQdvd
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ Q.factorization p)).2 hpe_dvd_s
    push_cast at hz
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rwa [h2_eq]
  exact ⟨Q, hQ_mem, hQ_gt⟩

/-! ## 2b. Track D: Sequence-Generalized Exponent Alignment & Prime-Witness Obstructions -/

/-- Core alignment criterion (extracted from `ExpFamAP_implies_infinite`): an odd
`Q` dividing `2 ^ s - k` whose residue agrees with `s` modulo `ord_{p ^ e} (2)` for
every odd prime-power divisor `p ^ e ∣ Q` lies in `A k`.  The exponent `s` is
arbitrary; no arithmetic-progression structure is used. -/
theorem mem_A_of_dvd_and_orderAlign {k : ℤ} {s Q : ℕ} (hQodd : Odd Q)
    (hQdvd : (Q : ℤ) ∣ (2 : ℤ) ^ s - k)
    (halign : ∀ p e : ℕ, p.Prime → p ≠ 2 → 1 ≤ e → p ^ e ∣ Q →
      Q ≡ s [MOD orderOf (2 : ZMod (p ^ e))]) :
    Q ∈ A k := by
  have hQ_pos : 0 < Q := hQodd.pos
  refine ⟨hQ_pos, ?_⟩
  have hprod_dvd : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, ((p ^ Q.factorization p : ℕ) : ℤ) ∣ (2 : ℤ) ^ Q - k) →
      ((∏ p ∈ P, p ^ Q.factorization p : ℕ) : ℤ) ∣ (2 : ℤ) ^ Q - k := by
    intro P
    induction P using Finset.induction_on with
    | empty => intro _ _; simp
    | @insert r s hrs ih =>
      intro hPr hall
      have hr := hPr r (Finset.mem_insert_self r s)
      have hs : ∀ p ∈ s, p.Prime := fun p hp => hPr p (Finset.mem_insert_of_mem hp)
      have hcop : Nat.Coprime (r ^ Q.factorization r) (∏ p ∈ s, p ^ Q.factorization p) := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hne : r ≠ p := by rintro rfl; exact hrs hp
        exact ((Nat.coprime_primes hr (hs p hp)).mpr hne).pow _ _
      rw [Finset.prod_insert hrs]
      exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd
        (hall r (Finset.mem_insert_self r s))
        (ih hs fun p hp => hall p (Finset.mem_insert_of_mem hp))
  have hQ_eq := Nat.prod_primeFactors_pow_factorization hQ_pos.ne'
  have hQ_cast : (Q : ℤ) = ((∏ p ∈ Q.primeFactors, p ^ Q.factorization p : ℕ) : ℤ) := by
    conv_lhs => rw [hQ_eq]
  rw [hQ_cast]
  refine hprod_dvd Q.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h2Q : 2 ∣ Q := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨u, hu⟩ := hQodd; omega
  have he_pos : 1 ≤ Q.factorization p :=
    Nat.Prime.factorization_pos_of_dvd hpr hQ_pos.ne' (Nat.dvd_of_mem_primeFactors hp)
  have hpe_dvd : p ^ Q.factorization p ∣ Q := Nat.ordProj_dvd Q p
  have hmod := halign p (Q.factorization p) hpr hp2 he_pos hpe_dvd
  have : NeZero (p ^ Q.factorization p) := ⟨(pow_pos hpr.pos _).ne'⟩
  have hcop2p : Nat.Coprime 2 (p ^ Q.factorization p) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2p =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp h2p).symm).pow_right
      (Q.factorization p)
  have h2_eq : (2 : ZMod (p ^ Q.factorization p)) ^ Q =
      (2 : ZMod (p ^ Q.factorization p)) ^ s := by
    let d := orderOf (2 : ZMod (p ^ Q.factorization p))
    have hd_pos : 0 < d := by
      obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime 2 (p ^ Q.factorization p)).mpr hcop2p
      have hu2 : (u : ZMod (p ^ Q.factorization p)) = 2 := by simpa using hu
      dsimp [d]
      rw [← hu2, orderOf_units]
      exact orderOf_pos_iff.mpr (isOfFinOrder_of_finite u)
    have hpow_d : (2 : ZMod (p ^ Q.factorization p)) ^ d = 1 := pow_orderOf_eq_one _
    have hred : ∀ m : ℕ, (2 : ZMod (p ^ Q.factorization p)) ^ m =
        (2 : ZMod (p ^ Q.factorization p)) ^ (m % d) := by
      intro m
      conv_lhs => rw [← Nat.div_add_mod m d, pow_add, pow_mul, hpow_d, one_pow, one_mul]
    rw [hred Q, show Q % d = s % d from hmod, ← hred]
  have hpe_dvd_s : ((p ^ Q.factorization p : ℕ) : ℤ) ∣ (2 : ℤ) ^ s - k :=
    (Int.natCast_dvd_natCast.mpr hpe_dvd).trans hQdvd
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ Q.factorization p)).2 hpe_dvd_s
  push_cast at hz
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rwa [h2_eq]

/-- Sequence-generalized exponent-first alignment `ExpFamSeq`: the AP `s₀ + D * t`
is replaced by an arbitrary prescribed exponent sequence `s`.  Non-circularity is
preserved exactly when `s` is specified independently of the chosen divisors
(e.g. by a finite-parameter formula), as for `ExpFamAP`. -/
def ExpFamSeq (k : ℤ) (s : ℕ → ℕ) : Prop :=
  ∀ t : ℕ, ∃ Q : ℕ,
    Odd Q ∧ 2 ^ t < Q ∧ (Q : ℤ) ∣ (2 : ℤ) ^ (s t) - k ∧
    ∀ p e : ℕ, p.Prime → p ≠ 2 → 1 ≤ e → p ^ e ∣ Q →
      Q ≡ s t [MOD orderOf (2 : ZMod (p ^ e))]

/-- Alignment along a prescribed infinite index set `T` for a prescribed exponent
sequence `s` still implies infinitude.  (If `T` and `s` were instead chosen
post hoc from `A k` itself, the condition would collapse to infinitude; the
non-circular content is in prescribing `s` and `T` in advance.) -/
def ExpFamSeqOn (k : ℤ) (s : ℕ → ℕ) (T : Set ℕ) : Prop :=
  ∀ t ∈ T, ∃ Q : ℕ,
    Odd Q ∧ 2 ^ t < Q ∧ (Q : ℤ) ∣ (2 : ℤ) ^ (s t) - k ∧
    ∀ p e : ℕ, p.Prime → p ≠ 2 → 1 ≤ e → p ^ e ∣ Q →
      Q ≡ s t [MOD orderOf (2 : ZMod (p ^ e))]

theorem ExpFamSeqOn_implies_infinite {k : ℤ} (hk : k ≠ 1) {s : ℕ → ℕ} {T : Set ℕ}
    (hT : T.Infinite) (h : ExpFamSeqOn k s T) :
    (solutionSet k).Infinite := by
  rw [solutionSet_eq_A hk]
  refine Set.infinite_of_forall_exists_gt fun B => ?_
  obtain ⟨t, htT, hBt⟩ := hT.exists_gt B
  obtain ⟨Q, hQodd, h2tQ, hQdvd, halign⟩ := h t htT
  exact ⟨Q, mem_A_of_dvd_and_orderAlign hQodd hQdvd halign,
    lt_trans (lt_trans hBt Nat.lt_two_pow_self) h2tQ⟩

theorem ExpFamSeq_implies_infinite {k : ℤ} (hk : k ≠ 1) {s : ℕ → ℕ}
    (h : ExpFamSeq k s) : (solutionSet k).Infinite :=
  ExpFamSeqOn_implies_infinite hk Set.infinite_univ (fun t _ => h t)

/-- `ExpFamAP` is the linear case of `ExpFamSeq`. -/
theorem ExpFamAP_implies_ExpFamSeq {k : ℤ} (h : ExpFamAP k) :
    ∃ s : ℕ → ℕ, ExpFamSeq k s := by
  obtain ⟨D, s₀, _, hstep⟩ := h
  exact ⟨fun t => s₀ + D * t, hstep⟩

/-- Polynomial-sequence weakening of `ExpFamAP` (degree `r ≥ 1`, all `t`):
strictly more general exponent sequences at the same proof cost. -/
def ExpFamPoly (k : ℤ) : Prop :=
  ∃ D s₀ r : ℕ, 0 < D ∧ 1 ≤ r ∧ ExpFamSeq k (fun t => s₀ + D * t ^ r)

theorem ExpFamPoly_implies_infinite {k : ℤ} (hk : k ≠ 1) (h : ExpFamPoly k) :
    (solutionSet k).Infinite := by
  obtain ⟨_, _, _, _, _, hseq⟩ := h
  exact ExpFamSeq_implies_infinite hk hseq

theorem ExpFamAP_implies_ExpFamPoly {k : ℤ} (h : ExpFamAP k) : ExpFamPoly k := by
  obtain ⟨D, s₀, hD, hstep⟩ := h
  refine ⟨D, s₀, 1, hD, le_refl 1, fun t => ?_⟩
  simpa using hstep t

/-- Order monotonicity under modulus divisibility: `m ∣ n` implies
`orderOf (2 : ZMod m) ∣ orderOf (2 : ZMod n)` (via `ZMod.castHom`). -/
theorem orderOf_two_zmod_dvd_of_dvd {m n : ℕ} (h : m ∣ n) :
    orderOf (2 : ZMod m) ∣ orderOf (2 : ZMod n) := by
  let φ := ZMod.castHom h (ZMod m)
  rw [orderOf_dvd_iff_pow_eq_one]
  have h1 : (2 : ZMod n) ^ orderOf (2 : ZMod n) = 1 := pow_orderOf_eq_one _
  have h2 : φ ((2 : ZMod n) ^ orderOf (2 : ZMod n)) = φ 1 := by rw [h1]
  rw [map_pow, map_one, map_ofNat] at h2
  exact h2

private lemma two_pow_eq_two_of_modEq_one {p s : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hs1 : s ≡ 1 [MOD orderOf (2 : ZMod p)]) :
    (2 : ZMod p) ^ s = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne0 : (2 : ZMod p) ≠ 0 := fun h => hp2 (by
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  set d := orderOf (2 : ZMod p) with hd
  have hd_pos : 0 < d :=
    Nat.pos_of_dvd_of_pos (ZMod.orderOf_dvd_card_sub_one h2ne0)
      (Nat.sub_pos_of_lt hp.one_lt)
  have hpow_d : (2 : ZMod p) ^ d = 1 := pow_orderOf_eq_one _
  have hred : ∀ m : ℕ, (2 : ZMod p) ^ m = (2 : ZMod p) ^ (m % d) := by
    intro m
    conv_lhs => rw [← Nat.div_add_mod m d, pow_add, pow_mul, hpow_d, one_pow, one_mul]
  rw [hred s, show s % d = 1 % d from hs1, ← hred 1, pow_one]

/-- **Prime-witness obstruction:** if a prime `p` satisfies the `ExpFamAP`
alignment `p ≡ s [MOD orderOf (2 : ZMod p)]` and `p ∣ 2 ^ s - k`, then
`p ∣ k - 2`.  Indeed `orderOf (2 : ZMod p) ∣ p - 1` forces `s ≡ 1` modulo the
order, hence `2 ^ s ≡ 2`, hence `k ≡ 2 [MOD p]`.  Consequently, for `k ≠ 2`,
prime witnesses are confined to the finitely many prime divisors of `k - 2`,
and `ExpFamAP` witnesses for `k ≠ 2` must be genuinely composite. -/
theorem prime_dvd_k_sub_two_of_prime_aligned {k : ℤ} {s p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hdvd : (p : ℤ) ∣ (2 : ℤ) ^ s - k)
    (halign : p ≡ s [MOD orderOf (2 : ZMod p)]) :
    (p : ℤ) ∣ k - 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne0 : (2 : ZMod p) ≠ 0 := fun h => hp2 (by
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  have hdvd_p1 : orderOf (2 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
  have hp1 : p ≡ 1 [MOD orderOf (2 : ZMod p)] :=
    ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr hdvd_p1).symm
  have hs1 : s ≡ 1 [MOD orderOf (2 : ZMod p)] := halign.symm.trans hp1
  have hpow := two_pow_eq_two_of_modEq_one hp hp2 hs1
  have h2s2 : (p : ℤ) ∣ (2 : ℤ) ^ s - 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hpow, sub_self]
  have hdiff := dvd_sub h2s2 hdvd
  have heq : ((2 : ℤ) ^ s - 2) - ((2 : ℤ) ^ s - k) = k - 2 := by ring
  rwa [heq] at hdiff

/-- **Prime-power-witness obstruction:** the same conclusion holds for a
prime-power witness `Q = p ^ e` (`e ≥ 1`): alignment modulo
`orderOf (2 : ZMod (p ^ e))` reduces modulo `orderOf (2 : ZMod p)`, where
`p ^ e ≡ 1`, forcing `s ≡ 1` modulo `orderOf (2 : ZMod p)` and hence
`p ∣ k - 2`. -/
theorem prime_dvd_k_sub_two_of_prime_pow_aligned {k : ℤ} {s p e : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (he : 1 ≤ e) (hdvd : ((p ^ e : ℕ) : ℤ) ∣ (2 : ℤ) ^ s - k)
    (halign : p ^ e ≡ s [MOD orderOf (2 : ZMod (p ^ e))]) :
    (p : ℤ) ∣ k - 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne0 : (2 : ZMod p) ≠ 0 := fun h => hp2 (by
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  have hdvd_p1 : orderOf (2 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
  have hp_dvd : (p : ℤ) ∣ (2 : ℤ) ^ s - k :=
    (Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by omega : e ≠ 0))).trans hdvd
  have hord_dvd : orderOf (2 : ZMod p) ∣ orderOf (2 : ZMod (p ^ e)) :=
    orderOf_two_zmod_dvd_of_dvd (dvd_pow_self p (by omega : e ≠ 0))
  have halign_p : p ^ e ≡ s [MOD orderOf (2 : ZMod p)] := halign.of_dvd hord_dvd
  have hp1 : p ≡ 1 [MOD orderOf (2 : ZMod p)] :=
    ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr hdvd_p1).symm
  have hpe1 : p ^ e ≡ 1 [MOD orderOf (2 : ZMod p)] := by
    simpa using hp1.pow e
  have hs1 : s ≡ 1 [MOD orderOf (2 : ZMod p)] := halign_p.symm.trans hpe1
  have hpow := two_pow_eq_two_of_modEq_one hp hp2 hs1
  have h2s2 : (p : ℤ) ∣ (2 : ℤ) ^ s - 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hpow, sub_self]
  have hdiff := dvd_sub h2s2 hp_dvd
  have heq : ((2 : ℤ) ^ s - 2) - ((2 : ℤ) ^ s - k) = k - 2 := by ring
  rwa [heq] at hdiff

/-- For `k ≠ 2`, only finitely many primes can occur as prime aligned witnesses
(at any exponent `s`): they all divide the fixed nonzero integer `k - 2`. -/
theorem finite_prime_aligned_dvd_k_sub_two {k : ℤ} (hk : k ≠ 2) :
    { p : ℕ | p.Prime ∧ p ≠ 2 ∧ ∃ s : ℕ, ((p : ℕ) : ℤ) ∣ (2 : ℤ) ^ s - k ∧
      p ≡ s [MOD orderOf (2 : ZMod p)] }.Finite := by
  refine ((k - 2).natAbs.primeFactors.finite_toSet).subset ?_
  rintro p ⟨hp, hp2, s, hdvd, halign⟩
  have hpdvd := prime_dvd_k_sub_two_of_prime_aligned hp hp2 hdvd halign
  exact Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp hpdvd,
    Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hk)⟩

private lemma three_pow_succ_dvd_two_pow_pow_add_one_nat {r j : ℕ} (hj : j ≤ r) :
    3 ^ (j + 1) ∣ 2 ^ (3 ^ r) + 1 := by
  have h1nat : 3 ^ (j + 1) ∣ 2 ^ (3 ^ j) + 1 := by
    have h1z := three_pow_succ_dvd_two_pow_three_pow_add_one j
    rw [← Int.natCast_dvd_natCast]
    push_cast
    exact_mod_cast h1z
  have h2nat : 2 ^ (3 ^ j) + 1 ∣ 2 ^ (3 ^ r) + 1 := by
    have hexp : (3 : ℕ) ^ r = 3 ^ j * 3 ^ (r - j) := by
      rw [← pow_add, Nat.add_sub_cancel' hj]
    have htodd : Odd (3 ^ (r - j)) := (by decide : Odd (3 : ℕ)).pow
    rw [hexp, pow_mul]
    simpa using htodd.nat_add_dvd_pow_add_pow (2 ^ (3 ^ j)) 1
  exact h1nat.trans h2nat

/-- **Geometric-sequence alignment for `k = -1`** (a solved case outside
`K_remaining`): with the recurrence/geometric exponents `s_r = 3 ^ r` and
`Q_r = 2 ^ (3 ^ r) + 1`, every aligned-divisor condition in `ExpFamSeq` holds.
Indeed, for `p ^ e ∣ Q_r` the order `d = orderOf (2 : ZMod (p ^ e))` divides
`2 * 3 ^ r` and is even, say `d = 2 * 3 ^ j` with `j ≤ r`; then both `Q_r` and
`3 ^ r` are `0` modulo `3 ^ j` (as `3 ^ (j + 1) ∣ Q_r`) and odd, hence agree
modulo `2 * 3 ^ j`.  This shows the fixed-AP restriction in `ExpFamAP` is
artificial: non-AP prescribed sequences can succeed where AP alignment is at
best sporadic (cf. computation in the Track D report). -/
theorem expFamSeq_neg_one_three_pow : ExpFamSeq (-1) (fun r => 3 ^ r) := by
  intro r
  have hoddQ : Odd (2 ^ (3 ^ r) + 1) := by
    obtain ⟨a, ha⟩ : ∃ a, 3 ^ r = a + 1 :=
      ⟨3 ^ r - 1, (Nat.sub_add_cancel (Nat.one_le_pow r 3 (by norm_num))).symm⟩
    rw [ha, pow_succ]
    exact ⟨2 ^ a, by ring⟩
  refine ⟨2 ^ (3 ^ r) + 1, hoddQ, ?_, ?_, ?_⟩
  · have h1 : r ≤ 3 ^ r :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by norm_num) r)
    have h2 : 2 ^ r ≤ 2 ^ (3 ^ r) := Nat.pow_le_pow_right (by norm_num) h1
    omega
  · have hcast : ((2 ^ (3 ^ r) + 1 : ℕ) : ℤ) = (2 : ℤ) ^ (3 ^ r) + 1 := by
      push_cast; ring
    rw [hcast, sub_neg_eq_add]
  · intro p e hp hp2 he hpe_dvd
    have hmpos : 0 < p ^ e := pow_pos hp.pos e
    haveI : NeZero (p ^ e) := ⟨hmpos.ne'⟩
    set d := orderOf (2 : ZMod (p ^ e)) with hd_def
    have hzpow : (2 : ZMod (p ^ e)) ^ (3 ^ r) = -1 := by
      have h0 : ((2 ^ (3 ^ r) + 1 : ℕ) : ZMod (p ^ e)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hpe_dvd
      push_cast at h0
      exact eq_neg_of_add_eq_zero_left h0
    have hd_dvd_two_mul : d ∣ 2 * 3 ^ r := by
      rw [hd_def, orderOf_dvd_iff_pow_eq_one, mul_comm 2 (3 ^ r), pow_mul, hzpow]
      norm_num
    have hd_not_dvd : ¬ d ∣ 3 ^ r := by
      intro hdvd3
      have h1 : (2 : ZMod (p ^ e)) ^ (3 ^ r) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp hdvd3
      rw [hzpow] at h1
      have hm3 : 3 ≤ p ^ e := by
        have hp3 : 3 ≤ p := by have h2le := hp.two_le; omega
        exact hp3.trans (Nat.le_self_pow (by omega : e ≠ 0) p)
      have htwo : (2 : ZMod (p ^ e)) = 0 := by linear_combination -h1
      have hm_dvd_two : p ^ e ∣ 2 :=
        (ZMod.natCast_eq_zero_iff 2 _).mp (by exact_mod_cast htwo)
      have hle := Nat.le_of_dvd (by norm_num) hm_dvd_two
      omega
    have hd_even : 2 ∣ d := by
      by_contra hnot
      have hcop : Nat.Coprime d 2 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr hnot).symm
      exact hd_not_dvd (hcop.dvd_of_dvd_mul_left hd_dvd_two_mul)
    obtain ⟨d', hd'⟩ := hd_even
    have hd'_dvd : d' ∣ 3 ^ r := by
      have h := hd_dvd_two_mul
      rw [hd'] at h
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h
    obtain ⟨j, hjr, hjd'⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd'_dvd
    have hQ_sub : d ∣ (2 ^ (3 ^ r) + 1) - 3 ^ r := by
      rw [hd', hjd']
      refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ ?_ ?_
      · exact Nat.Coprime.pow_right _
          ((Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by norm_num))
      · have hodd2 : Odd (3 ^ r) := (by decide : Odd (3 : ℕ)).pow
        obtain ⟨a, ha⟩ := hoddQ
        obtain ⟨b, hb⟩ := hodd2
        exact ⟨a - b, by omega⟩
      · refine Nat.dvd_sub ?_ (pow_dvd_pow 3 hjr)
        rcases j with _ | j
        · simp
        · exact three_pow_succ_dvd_two_pow_pow_add_one_nat (by omega)
    have hle : 3 ^ r ≤ 2 ^ (3 ^ r) + 1 := by
      have h3r := Nat.lt_two_pow_self (n := 3 ^ r)
      omega
    exact ((Nat.modEq_iff_dvd' hle).mpr hQ_sub).symm

/-- Genuinely non-tautological closing reduction replacing `H_multi_pair` with `H_fs2 ∨ ExpFamAP`. -/
theorem erdos_479_reduced_to_H_alt_or_ExpFamAP
    (hrem : ∀ k : ℤ, k ≠ 0 → k ≠ 1 → k ≠ -1 →
      (∀ i : ℕ, 1 ≤ i → k ≠ (2 : ℤ) ^ i) →
      (∀ i : ℕ, 1 ≤ i → k ≠ -((2 : ℤ) ^ i)) →
      H_alt k ∨ H_analytic_anchored k ∨ ExpFamAP k) :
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
  rcases hrem k hk0 hk1 hkm1 hk2p hk2n with halt | han | hexp
  · exact H_alt_implies_infinite hk1 halt
  · exact H_analytic_anchored_implies_solutionSet_infinite hk1 han
  · exact ExpFamAP_implies_infinite hk1 hexp

/-! ## 3. FLT Divisor-Finset Adjoining & Repaired Twisted Cyclotomic Criterion -/

/-- **FLT Divisor-Finset Adjoining:** When `n ∈ A k` and `P` is a finite set of primes not
dividing `n` with `∀ p ∈ P, (p : ℤ) ∣ 2 ^ n - k`, membership `n * (∏ p ∈ P, p) ∈ A k` is
equivalent solely to multiplicative-order conditions on `k` (no discrete log of `2` needed). -/
theorem flt_divisor_finset_mem_A_iff {k : ℤ} {n : ℕ} {P : Finset ℕ}
    (hn : n ∈ A k) (hP_prime : ∀ p ∈ P, p.Prime) (hP_odd : ∀ p ∈ P, p ≠ 2)
    (hP_disj : ∀ p ∈ P, ¬ p ∣ n) (hP_dvd : ∀ p ∈ P, (p : ℤ) ∣ (2 : ℤ) ^ n - k) :
    n * (∏ p ∈ P, p) ∈ A k ↔
      orderOf (k : ZMod (oddPart n)) ∣ (∏ p ∈ P, p) - 1 ∧
        ∀ p ∈ P, orderOf (k : ZMod p) ∣ (∏ q ∈ P, q) / p - 1 := by
  set Q := ∏ p ∈ P, p
  have hQ_pos : 0 < Q := Finset.prod_pos fun p hp => (hP_prime p hp).pos
  have hQ_ge1 : 1 ≤ Q := hQ_pos
  have hcop : Nat.Coprime n Q := by
    refine Nat.Coprime.prod_right fun p hp => ?_
    exact ((hP_prime p hp).coprime_iff_not_dvd.mpr (hP_disj p hp)).symm
  rw [adjoin_squarefree_finset_iff hn hP_prime hP_disj, pow_modEq_self_mem_A_iff_orderOf hn hQ_ge1]
  refine and_congr_right fun _ => ?_
  refine forall₂_congr fun p hp => ?_
  have hp_pr := hP_prime p hp
  have hp2 := hP_odd p hp
  have : Fact p.Prime := ⟨hp_pr⟩
  have hp_ndvd_k : ¬ (p : ℤ) ∣ k := by
    intro hpk
    have hp_2n : (p : ℤ) ∣ (2 : ℤ) ^ n := by
      have := dvd_add (hP_dvd p hp) hpk
      simpa using this
    have hp_2n_nat : p ∣ 2 ^ n := Int.natCast_dvd_natCast.mp (by simpa using hp_2n)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp_pr Nat.prime_two).mp (hp_pr.dvd_of_dvd_pow hp_2n_nat))
  have hk_ne0 : (k : ZMod p) ≠ 0 := fun h0 =>
    hp_ndvd_k ((ZMod.intCast_zmod_eq_zero_iff_dvd k p).1 h0)
  have h2n_k : (2 : ZMod p) ^ n = (k : ZMod p) := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 (hP_dvd p hp)
    push_cast at hz
    exact sub_eq_zero.mp hz
  have hQp_pos : 0 < Q / p := by
    have hpQ : p ∣ Q := Finset.dvd_prod_of_mem _ hp
    exact Nat.div_pos (Nat.le_of_dvd hQ_pos hpQ) hp_pr.pos
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [pow_mul, h2n_k, sub_eq_zero]
  have hsplit : Q / p = (Q / p - 1) + 1 := (Nat.sub_add_cancel hQp_pos).symm
  conv_lhs => rw [hsplit, pow_add, pow_one]
  constructor
  · intro h
    have h1 : (k : ZMod p) ^ (Q / p - 1) = 1 :=
      (Ne.isUnit hk_ne0).mul_right_cancel (by simpa using h)
    exact orderOf_dvd_iff_pow_eq_one.mpr h1
  · intro hord
    rw [orderOf_dvd_iff_pow_eq_one.mp hord, one_mul]

/-- Two-prime specialization of `flt_divisor_finset_mem_A_iff`. -/
theorem flt_divisor_pair_mem_A_iff {k : ℤ} {n p q : ℕ}
    (hn : n ∈ A k) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (hp_ndvd : ¬ p ∣ n) (hq_ndvd : ¬ q ∣ n)
    (hp_dvd : (p : ℤ) ∣ (2 : ℤ) ^ n - k) (hq_dvd : (q : ℤ) ∣ (2 : ℤ) ^ n - k) :
    n * (p * q) ∈ A k ↔
      orderOf (k : ZMod (oddPart n)) ∣ p * q - 1 ∧
        orderOf (k : ZMod p) ∣ q - 1 ∧
        orderOf (k : ZMod q) ∣ p - 1 := by
  let P : Finset ℕ := {p, q}
  have hP_prime : ∀ r ∈ P, r.Prime := by
    intro r hr; simp only [P, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> assumption
  have hP_odd : ∀ r ∈ P, r ≠ 2 := by
    intro r hr; simp only [P, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> assumption
  have hP_disj : ∀ r ∈ P, ¬ r ∣ n := by
    intro r hr; simp only [P, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> assumption
  have hP_dvd : ∀ r ∈ P, (r : ℤ) ∣ (2 : ℤ) ^ n - k := by
    intro r hr; simp only [P, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> assumption
  have hiff := flt_divisor_finset_mem_A_iff hn hP_prime hP_odd hP_disj hP_dvd
  have hprod : ∏ r ∈ P, r = p * q := Finset.prod_pair hpq
  rw [hprod] at hiff
  rw [hiff]
  refine and_congr_right fun _ => ?_
  have hdiv1 : p * q / p = q := Nat.mul_div_right q hp.pos
  have hdiv2 : p * q / q = p := Nat.mul_div_left p hq.pos
  constructor
  · intro hall
    exact ⟨hdiv1 ▸ hall p (by simp [P]), hdiv2 ▸ hall q (by simp [P])⟩
  · rintro ⟨h1, h2⟩ r hr
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · rwa [hdiv1]
    · rwa [hdiv2]

/-- **Repaired Twisted Cyclotomic Criterion:** If `2^n ≡ ζ * k (mod p)` with `p ∤ 2k`,
`ζ ^ D = 1`, `ζ ≠ 1`, `1 ≤ Q`, and `Q ≡ 1 [MOD D]`, then
`p ∣ 2^(n * Q) - k ↔ (k : ZMod p)^(Q - 1) = ζ⁻¹`. -/
theorem twisted_cyclotomic_mem_iff {k : ℤ} {n p D Q : ℕ} {ζ : ZMod p}
    (hp : p.Prime) (_hp2 : p ≠ 2) (hpk : ¬ (p : ℤ) ∣ k) (hQ : 1 ≤ Q)
    (hlink : (2 : ZMod p) ^ n = ζ * (k : ZMod p))
    (hζD : ζ ^ D = 1) (hQmod : Q ≡ 1 [MOD D]) :
    ((p : ℕ) : ℤ) ∣ (2 : ℤ) ^ (n * Q) - k ↔ (k : ZMod p) ^ (Q - 1) = ζ⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have hk_ne0 : (k : ZMod p) ≠ 0 := fun h0 =>
    hpk ((ZMod.intCast_zmod_eq_zero_iff_dvd k p).1 h0)
  have hζ_ne0 : ζ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hlink
    have h2ne0 : (2 : ZMod p) ≠ 0 := fun h => _hp2 (by
      have := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
    exact pow_ne_zero n h2ne0 hlink
  have hζQ : ζ ^ Q = ζ := by
    have hsplit : Q = (Q - 1) + 1 := (Nat.sub_add_cancel hQ).symm
    have hDdvd : D ∣ Q - 1 := (Nat.modEq_iff_dvd' hQ).mp hQmod.symm
    obtain ⟨t, ht⟩ := hDdvd
    rw [hsplit, pow_add, pow_one, ht, pow_mul, hζD, one_pow, one_mul]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [pow_mul, hlink, mul_pow, hζQ, sub_eq_zero]
  have hsplit : (k : ZMod p) ^ Q = (k : ZMod p) ^ (Q - 1) * (k : ZMod p) := by
    rw [← pow_succ, Nat.sub_add_cancel hQ]
  rw [hsplit]
  have hmul : ζ * ((k : ZMod p) ^ (Q - 1) * (k : ZMod p)) =
      (ζ * (k : ZMod p) ^ (Q - 1)) * (k : ZMod p) := by ring
  rw [hmul]
  constructor
  · intro h
    have h1 : ζ * (k : ZMod p) ^ (Q - 1) = 1 :=
      (Ne.isUnit hk_ne0).mul_right_cancel (by simpa [one_mul] using h)
    calc (k : ZMod p) ^ (Q - 1) = ζ⁻¹ * (ζ * (k : ZMod p) ^ (Q - 1)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hζ_ne0, one_mul]
      _ = ζ⁻¹ * 1 := by rw [h1]
      _ = ζ⁻¹ := mul_one _
  · intro hkQ
    rw [hkQ, mul_inv_cancel₀ hζ_ne0, one_mul]

/-- Special case `Q = p`: when `2^n ≡ ζ * k (mod p)` (`ζ ≠ 1`, `ζ ^ D = 1`, `p ≡ 1 [MOD D]`),
single-prime adjunction `p ∣ 2^(n * p) - k` is impossible. -/
theorem twisted_cyclotomic_prime_not_dvd {k : ℤ} {n p D : ℕ} {ζ : ZMod p}
    (hp : p.Prime) (hp2 : p ≠ 2) (hpk : ¬ (p : ℤ) ∣ k)
    (hlink : (2 : ZMod p) ^ n = ζ * (k : ZMod p))
    (hζD : ζ ^ D = 1) (hζ1 : ζ ≠ 1) (hpmod : p ≡ 1 [MOD D]) :
    ¬ (((p : ℕ) : ℤ) ∣ (2 : ℤ) ^ (n * p) - k) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [twisted_cyclotomic_mem_iff hp hp2 hpk hp.one_lt.le hlink hζD hpmod]
  have hk_ne0 : (k : ZMod p) ≠ 0 := fun h0 =>
    hpk ((ZMod.intCast_zmod_eq_zero_iff_dvd k p).1 h0)
  rw [ZMod.pow_card_sub_one_eq_one hk_ne0]
  intro h1
  apply hζ1
  have := congrArg Inv.inv h1
  simpa using this.symm

end ProofGen.Erdos479
