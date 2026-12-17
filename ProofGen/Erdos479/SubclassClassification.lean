module

public import ProofGen.Erdos479.WeakenedReductions
public import ProofGen.Erdos479.CyclotomicObstructions

/-!
# Erdős Problem 479: Phase 4 — Order Necessary Conditions, Transfers & Domain Classification

This module formalizes the Phase 4 Groups C/F, H, and Track 3 theorems:

1. **Exact Order-Divisibility & Necessary Conditions along Infinite Sequences:**
   - `orderOf_k_eq_orderOf_two_div_gcd_of_mem_A` & `orderOf_k_dvd_orderOf_two_of_mem_A`
   - `finite_mem_A_of_orderOf_k_le` & `finite_mem_A_of_orderOf_two_le`
   - `finite_mem_A_lt_two_large_order_primes` & `finite_mem_A_lt_two_large_order_two_primes`
2. **Non-Coprime Boosting, Valuation Ceiling, and Two-Stage CRT Repair:**
   - `non_coprime_two_pow_mul_mem_A_iff` & `non_coprime_odd_prime_pow_mul_mem_A_iff`
   - `finite_mem_A_of_primeFactors_eq_seed`
   - `two_stage_crt_repair_compat_iff` & `finite_single_prime_stage2_of_fixed_stage1`
3. **Domain Classification, `{3, 6}` Theorem, and Even-Base Power Transfers:**
   - `mem_A_omegaO_eq_zero_iff`
   - `three_not_dvd_mem_A_of_mod_six_eq_one` & `six_not_dvd_mem_A_of_mod_six_eq_two`
   - `A_inter_omegaO_eq_one_empty_iff` & `A_inter_omegaO_eq_one_empty_remaining_iff`
   - `even_base_two_pow_transfer_mem_A` & `even_base_two_pow_transfer_infinite`
   - `even_base_unified_power_transfer_mem_A` & `even_base_unified_power_transfer_infinite`
4. **Cycle 4 Mixed LTE Power Transfers & Unconditional Multiplicity Bounds:**
   - `even_or_odd_power_transfer_mem_A`, `odd_prime_pow_transfer_mem_A`, and `even_or_odd_power_transfer_infinite`
   - `even_ne_zero_exists_two_gt_one_mem_A` & `mod_six_eq_five_exists_two_gt_one_mem_A`
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. Order-Divisibility & Two-Large-Order-Primes Necessary Conditions -/

/-- Exact order-divisibility law for EVERY `n ∈ A k`:
`orderOf (k : ZMod (oddPart n)) = orderOf (2 : ZMod (oddPart n)) / gcd (orderOf (2 : ZMod (oddPart n))) n`. -/
theorem orderOf_k_eq_orderOf_two_div_gcd_of_mem_A {k : ℤ} {n : ℕ} (hn : n ∈ A k) :
    orderOf (k : ZMod (oddPart n)) =
      orderOf (2 : ZMod (oddPart n)) / Nat.gcd (orderOf (2 : ZMod (oddPart n))) n := by
  have ho_pos : 0 < oddPart n := oddPart_pos hn.1
  have : NeZero (oddPart n) := ⟨ho_pos.ne'⟩
  have ho_dvd : ((oddPart n : ℕ) : ℤ) ∣ (2 : ℤ) ^ n - k :=
    (Int.natCast_dvd_natCast.mpr (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2))).trans hn.2
  have h2n_k : (2 : ZMod (oddPart n)) ^ n = (k : ZMod (oddPart n)) := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (oddPart n)).2 ho_dvd
    push_cast at hz
    exact sub_eq_zero.mp hz
  rw [← h2n_k]
  exact orderOf_pow' (2 : ZMod (oddPart n)) hn.1.ne'

/-- `orderOf (k : ZMod (oddPart n)) ∣ orderOf (2 : ZMod (oddPart n))` for every `n ∈ A k`. -/
theorem orderOf_k_dvd_orderOf_two_of_mem_A {k : ℤ} {n : ℕ} (hn : n ∈ A k) :
    orderOf (k : ZMod (oddPart n)) ∣ orderOf (2 : ZMod (oddPart n)) := by
  rw [orderOf_k_eq_orderOf_two_div_gcd_of_mem_A hn]
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

/-- For `k ∉ {-1, 0, 1}` and any `L`, only finitely many `n ∈ A k` have
`orderOf (k : ZMod (oddPart n)) ≤ L`. -/
theorem finite_mem_A_of_orderOf_k_le {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (L : ℕ) :
    { n : ℕ | n ∈ A k ∧ orderOf (k : ZMod (oddPart n)) ≤ L }.Finite := by
  by_contra hinf
  have hInf : { n : ℕ | n ∈ A k ∧ orderOf (k : ZMod (oddPart n)) ≤ L }.Infinite := hinf
  have hTA : { n : ℕ | n ∈ A k ∧ orderOf (k : ZMod (oddPart n)) ≤ L } ⊆ A k := fun _ h => h.1
  obtain ⟨n, hn, hgt⟩ := unbounded_orderOf_k_mod_oddPart_of_infinite hk0 hk1 hkm1 hTA hInf L
  exact absurd hn.2 (not_le_of_gt hgt)

/-- For `k ∉ {-1, 0, 1}` and any `L`, only finitely many `n ∈ A k` have
`orderOf (2 : ZMod (oddPart n)) ≤ L`. -/
theorem finite_mem_A_of_orderOf_two_le {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (L : ℕ) :
    { n : ℕ | n ∈ A k ∧ orderOf (2 : ZMod (oddPart n)) ≤ L }.Finite := by
  refine (finite_mem_A_of_orderOf_k_le hk0 hk1 hkm1 L).subset ?_
  intro n ⟨hn, hle⟩
  refine ⟨hn, ?_⟩
  have ho_pos : 0 < oddPart n := oddPart_pos hn.1
  have : NeZero (oddPart n) := ⟨ho_pos.ne'⟩
  have hcop : Nat.Coprime 2 (oddPart n) :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (not_two_dvd_oddPart hn.1.ne')
  have h2unit : IsUnit (2 : ZMod (oddPart n)) :=
    (ZMod.isUnit_iff_coprime 2 (oddPart n)).mpr hcop
  have hd2_pos : 0 < orderOf (2 : ZMod (oddPart n)) := by
    obtain ⟨u, hu⟩ := h2unit
    simpa [← hu, orderOf_units] using orderOf_pos u
  exact (Nat.le_of_dvd hd2_pos (orderOf_k_dvd_orderOf_two_of_mem_A hn)).trans hle

/-- Two-large-order-primes law (`orderOf (k : ZMod p) > L`):
for `k ∉ {0, -1} ∪ {2^i : i ≥ 0}` and any `L`, only finitely many `n ∈ A k` have fewer than
two odd prime factors with `L < orderOf (k : ZMod p)`. -/
theorem finite_mem_A_lt_two_large_order_primes {k : ℤ}
    (hk0 : k ≠ 0) (hkm1 : k ≠ -1) (hk2pow : ∀ i : ℕ, k ≠ (2 : ℤ) ^ i) (L : ℕ) :
    { n : ℕ | n ∈ A k ∧
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ L < orderOf (k : ZMod p))).card < 2 }.Finite := by
  have hk1 : k ≠ 1 := by simpa using hk2pow 0
  have hk_pow_ne0 : ∀ d : ℕ, 1 ≤ d → k ^ d - 1 ≠ 0 := by
    intro d hd h0
    have h1 : k ^ d = 1 := sub_eq_zero.mp h0
    have habs : k.natAbs ^ d = 1 := by rw [← Int.natAbs_pow, h1]; rfl
    have habs1 : k.natAbs = 1 := (Nat.pow_eq_one.mp habs).resolve_right (by omega)
    rcases Int.natAbs_eq k with hpos | hneg
    · exact hk1 (by omega)
    · exact hkm1 (by omega)
  let S : Finset ℕ :=
    insert 2 ((Finset.Icc 1 L).biUnion fun d => (k ^ d - 1).natAbs.primeFactors)
  refine (finite_mem_A_of_primeFactors_sdiff_card_le_one hk0 hkm1 hk2pow S).subset ?_
  intro n ⟨hn, hcard⟩
  refine ⟨hn, ?_⟩
  have hsub : n.primeFactors \ S ⊆
      n.primeFactors.filter (fun p => p ≠ 2 ∧ L < orderOf (k : ZMod p)) := by
    intro p hp_diff
    rw [Finset.mem_sdiff] at hp_diff
    rcases hp_diff with ⟨hp_pf, hp_notS⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have hp2 : p ≠ 2 := fun h => hp_notS (by simp [S, h])
    rw [Finset.mem_filter]
    refine ⟨hp_pf, hp2, ?_⟩
    by_contra hle
    have hd_le : orderOf (k : ZMod p) ≤ L := by omega
    have hpk_ndvd : ¬ (p : ℤ) ∣ k := fun hpk =>
      not_dvd_of_mem_A_of_odd_prime_dvd_k hp hp2 hpk hn (Nat.dvd_of_mem_primeFactors hp_pf)
    have : Fact p.Prime := ⟨hp⟩
    have hkne0 : (k : ZMod p) ≠ 0 := fun h0 =>
      hpk_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd k p).1 h0)
    have hd_pos : 0 < orderOf (k : ZMod p) := by
      obtain ⟨u, hu⟩ := Ne.isUnit hkne0
      simpa [← hu, orderOf_units] using orderOf_pos u
    have hkd_1 : (k : ZMod p) ^ orderOf (k : ZMod p) = 1 := pow_orderOf_eq_one _
    have hpdvd : (p : ℤ) ∣ k ^ orderOf (k : ZMod p) - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hkd_1, sub_self]
    have hne0 := hk_pow_ne0 (orderOf (k : ZMod p)) hd_pos
    have hp_mem : p ∈ (k ^ orderOf (k : ZMod p) - 1).natAbs.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp (by simpa using hpdvd),
        Int.natAbs_ne_zero.mpr hne0⟩
    apply hp_notS
    simp only [S, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_Icc]
    exact Or.inr ⟨orderOf (k : ZMod p), ⟨hd_pos, hd_le⟩, hp_mem⟩
  have hle_card : (n.primeFactors \ S).card ≤
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ L < orderOf (k : ZMod p))).card :=
    Finset.card_le_card hsub
  omega

/-- Two-large-order-primes law (`orderOf (2 : ZMod p) > L`). -/
theorem finite_mem_A_lt_two_large_order_two_primes {k : ℤ}
    (hk0 : k ≠ 0) (hkm1 : k ≠ -1) (hk2pow : ∀ i : ℕ, k ≠ (2 : ℤ) ^ i) (L : ℕ) :
    { n : ℕ | n ∈ A k ∧
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ L < orderOf (2 : ZMod p))).card < 2 }.Finite := by
  refine (finite_mem_A_lt_two_large_order_primes hk0 hkm1 hk2pow L).subset ?_
  intro n ⟨hn, hcard⟩
  refine ⟨hn, ?_⟩
  have hsub : n.primeFactors.filter (fun p => p ≠ 2 ∧ L < orderOf (k : ZMod p)) ⊆
      n.primeFactors.filter (fun p => p ≠ 2 ∧ L < orderOf (2 : ZMod p)) := by
    intro p hp_mem
    rw [Finset.mem_filter] at hp_mem ⊢
    rcases hp_mem with ⟨hp_pf, hp2, hLk⟩
    refine ⟨hp_pf, hp2, ?_⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have : Fact p.Prime := ⟨hp⟩
    have h2ne0 : (2 : ZMod p) ≠ 0 := fun h => hp2 (by
      have := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
    have hd2_pos : 0 < orderOf (2 : ZMod p) :=
      Nat.pos_of_dvd_of_pos (ZMod.orderOf_dvd_card_sub_one h2ne0) (Nat.sub_pos_of_lt hp.one_lt)
    have hp_dvd : (p : ℤ) ∣ (2 : ℤ) ^ n - k :=
      (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp_pf)).trans hn.2
    have h2n_k : (2 : ZMod p) ^ n = (k : ZMod p) := by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hp_dvd
      push_cast at hz
      exact sub_eq_zero.mp hz
    have hord_dvd : orderOf (k : ZMod p) ∣ orderOf (2 : ZMod p) := by
      rw [← h2n_k, orderOf_pow' (2 : ZMod p) hn.1.ne']
      exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
    exact lt_of_lt_of_le hLk (Nat.le_of_dvd hd2_pos hord_dvd)
  have hle := Finset.card_le_card hsub
  omega

/-! ## 2. Non-Coprime Boosting, Valuation Ceiling, and Two-Stage CRT Repair -/

private lemma int_pow_modEq_self_iff_orderOf {k : ℤ} {m r : ℕ}
    (hm_pos : 0 < m) (hr : 1 ≤ r) (hcop_pr : ∀ p : ℕ, p.Prime → p ∣ m → ¬ (p : ℤ) ∣ k) :
    k ^ r ≡ k [ZMOD (m : ℤ)] ↔ orderOf (k : ZMod m) ∣ r - 1 := by
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hcop_nat : Nat.Coprime k.natAbs m :=
    Nat.coprime_of_dvd fun p hp hp_k hp_m =>
      hcop_pr p hp hp_m (Int.dvd_natAbs.mp (Int.natCast_dvd.mpr hp_k))
  have hcopZ_abs : IsCoprime (k.natAbs : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_nat
  have hcopZ : IsCoprime k (m : ℤ) := by
    rcases Int.natAbs_eq k with hpos | hneg
    · exact hpos ▸ hcopZ_abs
    · obtain ⟨a, b, hab⟩ := hcopZ_abs
      refine ⟨-a, b, ?_⟩
      have h' : -a * k + b * (m : ℤ) = a * (k.natAbs : ℤ) + b * (m : ℤ) := by
        conv_lhs => rw [hneg]
        ring
      exact h'.trans hab
  have hunit : IsUnit (k : ZMod m) := by
    obtain ⟨a, b, hab⟩ := hcopZ
    refine IsUnit.of_mul_eq_one (a : ZMod m) ?_
    have h1 : ((k * a + (m : ℤ) * b : ℤ) : ZMod m) = (1 : ZMod m) := by
      have : k * a + (m : ℤ) * b = 1 := by linarith
      rw [this]; norm_cast
    push_cast at h1
    simpa [ZMod.natCast_self] using h1
  have hmod_iff : k ^ r ≡ k [ZMOD (m : ℤ)] ↔ (k : ZMod m) ^ r = (k : ZMod m) := by
    rw [Int.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [sub_eq_zero, eq_comm]
  rw [hmod_iff, orderOf_dvd_iff_pow_eq_one]
  have hr_eq : r = (r - 1) + 1 := (Nat.sub_add_cancel hr).symm
  conv_lhs => rw [hr_eq, pow_succ]
  constructor
  · intro h
    have h' : (k : ZMod m) ^ (r - 1) * (k : ZMod m) = 1 * (k : ZMod m) := by simpa using h
    exact hunit.mul_right_cancel h'
  · intro h
    rw [h, one_mul]

theorem non_coprime_two_pow_mul_mem_A_iff {k : ℤ} {n b : ℕ}
    (hn : n ∈ A k) (_hb : 1 ≤ b) :
    2 ^ b * n ∈ A k ↔
      ((2 ^ (n.factorization 2 + b) : ℕ) : ℤ) ∣ k ∧
        orderOf (k : ZMod (oddPart n)) ∣ 2 ^ b - 1 := by
  have hn_eq : 2 ^ (n.factorization 2) * oddPart n = n := two_pow_mul_oddPart
  have hm_odd : Odd (oddPart n) := by
    have hndvd := not_two_dvd_oddPart hn.1.ne'
    exact Nat.odd_iff.mpr (by omega)
  have hn' : 2 ^ (n.factorization 2) * oddPart n ∈ A k := by rwa [hn_eq]
  have hmul : 2 ^ b * n = (2 ^ (n.factorization 2) * oddPart n) * 2 ^ b := by
    rw [hn_eq, mul_comm]
  rw [hmul, adjoin_two_pow_boost_iff hm_odd hn']
  refine and_congr_right fun _ => ?_
  have hcop_pr : ∀ p : ℕ, p.Prime → p ∣ oddPart n → ¬ (p : ℤ) ∣ k := by
    intro p hp hpo hpk
    have hp2 : p ≠ 2 := fun h => not_two_dvd_oddPart hn.1.ne' (h ▸ hpo)
    have hpn : p ∣ n := hpo.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2))
    exact not_dvd_of_mem_A_of_odd_prime_dvd_k hp hp2 hpk hn hpn
  exact int_pow_modEq_self_iff_orderOf (oddPart_pos hn.1) Nat.one_le_two_pow hcop_pr

theorem non_coprime_odd_prime_pow_mul_mem_A_iff {k : ℤ} {n p c : ℕ}
    (hn : n ∈ A k) (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n) (hc : 1 ≤ c) :
    p ^ c * n ∈ A k ↔
      ((p ^ (n.factorization p + c) : ℕ) : ℤ) ∣ k ^ (p - 1) - 1 ∧
        orderOf (k : ZMod (oddPart n / p ^ (n.factorization p))) ∣ p ^ c - 1 := by
  let e := n.factorization p
  have he : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp hn.1.ne' hpn
  let M := n / p ^ e
  have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
  have hM_mul : M * p ^ e = n := Nat.div_mul_cancel hpe_dvd
  have hpM : ¬ p ∣ M := by
    intro hdiv
    have hmul : p ^ (e + 1) ∣ n := by
      rw [pow_succ', ← hM_mul]
      exact mul_dvd_mul_right hdiv (p ^ e)
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp hn.1.ne').mp hmul
    omega
  have hn' : M * p ^ e ∈ A k := by rwa [hM_mul]
  have hmul : p ^ c * n = (M * p ^ e) * p ^ c := by rw [hM_mul, mul_comm]
  rw [hmul, adjoin_odd_prime_pow_boost_iff hp hp2 he hc hpM hn', and_comm]
  refine and_congr_right fun _ => ?_
  have hM_pos : 0 < M := Nat.div_pos (Nat.le_of_dvd hn.1 hpe_dvd) (pow_pos hp.pos e)
  have hcop2p : Nat.Coprime (2 ^ n.factorization 2) (p ^ e) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr fun h2p =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm).pow_left _).pow_right _
  have h2a_dvd_M : 2 ^ n.factorization 2 ∣ M := by
    have h2a_n : 2 ^ n.factorization 2 ∣ M * p ^ e := by rw [hM_mul]; exact Nat.ordProj_dvd n 2
    exact hcop2p.dvd_of_dvd_mul_right h2a_n
  let O := oddPart n / p ^ e
  have hpe_dvd_odd : p ^ e ∣ oddPart n := by
    have h1 : p ^ e ∣ 2 ^ n.factorization 2 * oddPart n := by
      rw [two_pow_mul_oddPart]; exact hpe_dvd
    exact hcop2p.symm.dvd_of_dvd_mul_left h1
  have hM_eq_2O : 2 ^ n.factorization 2 * O = M := by
    have h1 : 2 ^ n.factorization 2 * oddPart n = M * p ^ e := by rw [two_pow_mul_oddPart, hM_mul]
    calc 2 ^ n.factorization 2 * O
        = (2 ^ n.factorization 2 * oddPart n) / p ^ e := (Nat.mul_div_assoc _ hpe_dvd_odd).symm
      _ = (M * p ^ e) / p ^ e := by rw [h1]
      _ = M := Nat.mul_div_cancel _ (pow_pos hp.pos e)
  have hO_odd : ¬ 2 ∣ O := fun h2O =>
    not_two_dvd_oddPart hn.1.ne' (h2O.trans (Nat.div_dvd_of_dvd hpe_dvd_odd))
  have hcop_2O : Nat.Coprime (2 ^ n.factorization 2) O :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hO_odd).pow_left _
  have hcopZ_2O : IsCoprime ((2 ^ n.factorization 2 : ℕ) : ℤ) (O : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr hcop_2O
  have hpc_ge1 : 1 ≤ p ^ c := pow_pos hp.pos c
  have h2a_mod : k ^ (p ^ c) ≡ k [ZMOD ((2 ^ n.factorization 2 : ℕ) : ℤ)] := by
    have h2a_k : ((2 ^ n.factorization 2 : ℕ) : ℤ) ∣ k :=
      two_pow_dvd_k_of_mem_A hn (Nat.ordProj_dvd n 2)
    rw [Int.modEq_iff_dvd]
    have hdiff : k - k ^ (p ^ c) = k * (1 - k ^ (p ^ c - 1)) := by
      conv_lhs => rhs; rw [show p ^ c = (p ^ c - 1) + 1 from (Nat.sub_add_cancel hpc_ge1).symm, pow_succ]
      ring
    rw [hdiff]
    exact h2a_k.trans (dvd_mul_right _ _)
  have hmod_M_O : k ^ (p ^ c) ≡ k [ZMOD (M : ℤ)] ↔ k ^ (p ^ c) ≡ k [ZMOD (O : ℤ)] := by
    constructor
    · intro hM_mod
      have hO_dvd_M : (O : ℤ) ∣ (M : ℤ) :=
        Int.natCast_dvd_natCast.mpr ⟨2 ^ n.factorization 2, by rw [← hM_eq_2O, mul_comm]⟩
      exact hM_mod.of_dvd hO_dvd_M
    · intro hO_mod
      rw [← hM_eq_2O, Int.modEq_iff_dvd]
      push_cast
      exact hcopZ_2O.mul_dvd (Int.modEq_iff_dvd.mp h2a_mod) (Int.modEq_iff_dvd.mp hO_mod)
  have hO_pos : 0 < O := Nat.div_pos (Nat.le_of_dvd (oddPart_pos hn.1) hpe_dvd_odd) (pow_pos hp.pos e)
  have hcop_pr : ∀ q : ℕ, q.Prime → q ∣ O → ¬ (q : ℤ) ∣ k := by
    intro q hq hqO hqk
    have hqo : q ∣ oddPart n := hqO.trans (Nat.div_dvd_of_dvd hpe_dvd_odd)
    have hq2 : q ≠ 2 := fun h => not_two_dvd_oddPart hn.1.ne' (h ▸ hqo)
    have hqn : q ∣ n := hqo.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2))
    exact not_dvd_of_mem_A_of_odd_prime_dvd_k hq hq2 hqk hn hqn
  rw [hmod_M_O, int_pow_modEq_self_iff_orderOf hO_pos hpc_ge1 hcop_pr]

theorem finite_mem_A_of_primeFactors_eq_seed {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (n₀ : ℕ) :
    { n : ℕ | n ∈ A k ∧ n.primeFactors ⊆ n₀.primeFactors }.Finite :=
  finite_mem_A_of_primeFactors_subset hk0 hk1 hkm1 n₀.primeFactors

/-- Two-stage CRT repair compatibility criterion:
when `gcd(Q₁, d₀) = 1`, there exists `Q₂ > 0` with `Q₁ * Q₂ ≡ 1 [MOD d₀]` and
`Q₂ ≡ 1 [MOD D₁]` iff `Q₁ ≡ 1 [MOD gcd d₀ D₁]`. -/
theorem two_stage_crt_repair_compat_iff {Q₁ d₀ D₁ : ℕ}
    (hd₀ : 0 < d₀) (hD₁ : 0 < D₁) (hcop : Nat.Coprime Q₁ d₀) :
    (∃ Q₂ : ℕ, 0 < Q₂ ∧ Q₁ * Q₂ ≡ 1 [MOD d₀] ∧ Q₂ ≡ 1 [MOD D₁]) ↔
      Q₁ ≡ 1 [MOD Nat.gcd d₀ D₁] := by
  let g := Nat.gcd d₀ D₁
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left D₁ hd₀
  constructor
  · rintro ⟨Q₂, _, h1, h2⟩
    have hg_d0 : g ∣ d₀ := Nat.gcd_dvd_left d₀ D₁
    have hg_D1 : g ∣ D₁ := Nat.gcd_dvd_right d₀ D₁
    have h1g : Q₁ * Q₂ ≡ 1 [MOD g] := h1.of_dvd hg_d0
    have h2g : Q₂ ≡ 1 [MOD g] := h2.of_dvd hg_D1
    have hmul : Q₁ * 1 ≡ Q₁ * Q₂ [MOD g] := h2g.symm.mul_left Q₁
    simpa using hmul.trans h1g
  · intro hQ1_g
    by_cases hd1 : d₀ = 1
    · subst hd1
      exact ⟨D₁ + 1, by omega, Nat.modEq_one, by simp [Nat.ModEq]⟩
    have hd1_gt : 1 < d₀ := by omega
    obtain ⟨inv, _, hinv_mod⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hd1_gt
    have hinv : Q₁ * inv ≡ 1 [MOD d₀] := by
      change Q₁ * inv % d₀ = 1 % d₀
      rw [Nat.mod_eq_of_lt hd1_gt]
      exact hinv_mod
    -- `inv ≡ 1 [MOD g]` since `Q₁ * inv ≡ 1 [MOD g]` and `Q₁ ≡ 1 [MOD g]`
    have hg_d0 : g ∣ d₀ := Nat.gcd_dvd_left d₀ D₁
    have hinv_g : inv ≡ 1 [MOD g] := by
      have h1 : Q₁ * inv ≡ 1 [MOD g] := hinv.of_dvd hg_d0
      have h2 : 1 * inv ≡ Q₁ * inv [MOD g] := (hQ1_g.symm).mul_right inv
      simpa using h2.trans h1
    have hg_dvd_inv : (g : ℤ) ∣ (inv : ℤ) - 1 := hinv_g.symm.dvd
    -- Use Bézout `(g : ℤ) = d₀ * a + D₁ * b`
    have hbez := Nat.gcd_eq_gcd_ab d₀ D₁
    obtain ⟨t, ht⟩ := hg_dvd_inv
    let y₀ : ℤ := (inv : ℤ) - (d₀ : ℤ) * (Nat.gcdA d₀ D₁ * t)
    have hy₀_d0 : y₀ ≡ (inv : ℤ) [ZMOD (d₀ : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨Nat.gcdA d₀ D₁ * t, by dsimp [y₀]; ring⟩
    have hy₀_D1 : y₀ ≡ 1 [ZMOD (D₁ : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-(Nat.gcdB d₀ D₁ * t), ?_⟩
      have hdiff : (1 : ℤ) - y₀ = -((inv : ℤ) - 1) + (d₀ : ℤ) * Nat.gcdA d₀ D₁ * t := by
        simp [y₀]; ring
      rw [hdiff, ht]
      have hbez' : (g : ℤ) = (d₀ : ℤ) * Nat.gcdA d₀ D₁ + (D₁ : ℤ) * Nat.gcdB d₀ D₁ := hbez
      calc -((g : ℤ) * t) + (d₀ : ℤ) * Nat.gcdA d₀ D₁ * t
          = (-((d₀ : ℤ) * Nat.gcdA d₀ D₁ + (D₁ : ℤ) * Nat.gcdB d₀ D₁) +
              (d₀ : ℤ) * Nat.gcdA d₀ D₁) * t := by rw [← hbez']; ring
        _ = (D₁ : ℤ) * -(Nat.gcdB d₀ D₁ * t) := by ring
    let M := d₀ * D₁
    have hM_pos : 0 < M := Nat.mul_pos hd₀ hD₁
    let kZ : ℤ := (y₀.natAbs + 1 : ℕ)
    let Q₂ : ℕ := (y₀ + (M : ℤ) * kZ).toNat
    have hQ₂_pos_z : 0 < y₀ + (M : ℤ) * kZ := by
      have hM1 : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM_pos
      have hk1 : (y₀.natAbs : ℤ) + 1 ≤ kZ := by simp [kZ]
      have hy_le : -y₀ ≤ (y₀.natAbs : ℤ) := by omega
      nlinarith
    have hQ₂_cast : (Q₂ : ℤ) = y₀ + (M : ℤ) * kZ := Int.toNat_of_nonneg hQ₂_pos_z.le
    have hQ₂_pos : 0 < Q₂ := by omega
    have hQ₂_d0 : Q₂ ≡ inv [MOD d₀] := by
      rw [← Int.natCast_modEq_iff, hQ₂_cast]
      have hadd : y₀ + (M : ℤ) * kZ ≡ y₀ [ZMOD (d₀ : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨-(D₁ : ℤ) * kZ, by simp [M]; ring⟩
      exact hadd.trans hy₀_d0
    have hQ₂_D1 : Q₂ ≡ 1 [MOD D₁] := by
      rw [← Int.natCast_modEq_iff, hQ₂_cast]
      have hadd : y₀ + (M : ℤ) * kZ ≡ y₀ [ZMOD (D₁ : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨-(d₀ : ℤ) * kZ, by simp [M]; ring⟩
      simpa using hadd.trans hy₀_D1
    exact ⟨Q₂, hQ₂_pos, (hQ₂_d0.mul_left Q₁).trans hinv, hQ₂_D1⟩

theorem finite_single_prime_stage2_of_fixed_stage1 {k : ℤ} {n Q₁ : ℕ}
    (hk_ne : k ≠ (2 : ℤ) ^ (n * Q₁)) :
    { q : ℕ | q.Prime ∧ ¬ q ∣ n * Q₁ ∧ n * (Q₁ * q) ∈ A k }.Finite := by
  by_cases h0 : n * Q₁ = 0
  · refine Set.Finite.subset Set.finite_empty fun q ⟨_, hndvd, _⟩ => ?_
    rw [h0] at hndvd
    exact hndvd (dvd_zero q)
  have hpos : 0 < n * Q₁ := Nat.pos_of_ne_zero h0
  have hfin := finite_fixed_cofactor_prime_ne_two_pow_exp hpos hk_ne.symm
  refine hfin.subset fun q ⟨hq, hndvd, hmem⟩ => ⟨hq, hndvd, ?_⟩
  rwa [mul_assoc]

/-! ## 3. Domain Classification, `{3, 6}` Theorem, and Even-Base Power Transfers -/

/-- Exact characterization of `ω_o(n) = 0` in `A k`: powers `2^b` dividing `k`. -/
theorem mem_A_omegaO_eq_zero_iff {k : ℤ} {n : ℕ} :
    n ∈ A k ∧ omegaO n = 0 ↔ ∃ b : ℕ, n = 2 ^ b ∧ ((2 ^ b : ℕ) : ℤ) ∣ k := by
  constructor
  · rintro ⟨hn, hw0⟩
    have hodd_empty : oddPrimeSupport n = ∅ := by
      rwa [omegaO, Finset.card_eq_zero] at hw0
    have hpf_sub : n.primeFactors ⊆ {2} := by
      intro p hp
      by_contra hp2
      rw [Finset.mem_singleton] at hp2
      have hmem : p ∈ oddPrimeSupport n := mem_oddPrimeSupport.mpr ⟨hp, hp2⟩
      rw [hodd_empty] at hmem
      exact Finset.notMem_empty p hmem
    have hn_eq : n = 2 ^ n.factorization 2 := by
      have hprod := Nat.prod_primeFactors_pow_factorization hn.1.ne'
      by_cases h2 : 2 ∈ n.primeFactors
      · have heq : n.primeFactors = {2} := by
          refine Finset.Subset.antisymm hpf_sub fun x hx => ?_
          rw [Finset.mem_singleton.mp hx]; exact h2
        rw [heq, Finset.prod_singleton] at hprod
        exact hprod
      · have heq : n.primeFactors = ∅ := by
          refine Finset.Subset.antisymm (fun x hx => ?_) (Finset.empty_subset _)
          have hx2 := Finset.mem_singleton.mp (hpf_sub hx)
          subst hx2; exact absurd hx h2
        have ha0 : n.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd fun h2d =>
          h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hn.1.ne'⟩)
        rw [heq, Finset.prod_empty] at hprod
        rw [ha0, pow_zero]
        exact hprod
    have h2b_dvd : 2 ^ n.factorization 2 ∣ n := by rw [← hn_eq]
    exact ⟨n.factorization 2, hn_eq, two_pow_dvd_k_of_mem_A hn h2b_dvd⟩
  · rintro ⟨b, rfl, h2bk⟩
    refine ⟨⟨by positivity, ?_⟩, omegaO_two_pow b⟩
    have hb_le : b ≤ 2 ^ b := Nat.lt_two_pow_self.le
    have h2pow : ((2 ^ b : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 ^ b) := by
      push_cast; exact pow_dvd_pow (2 : ℤ) hb_le
    exact dvd_sub h2pow h2bk

/-- If `k ≡ 1 [ZMOD 6]`, then `3 ∤ n` for every `n ∈ A k` (even though `3 ∤ k`). -/
theorem three_not_dvd_mem_A_of_mod_six_eq_one {k : ℤ} (hk6 : k % 6 = 1)
    {n : ℕ} (hn : n ∈ A k) : ¬ 3 ∣ n := by
  intro h3n
  have hkodd : k % 2 = 1 := by omega
  have hn_odd : Odd n := odd_of_mem_A_of_odd hkodd hn
  have h3_dvd : (3 : ℤ) ∣ (2 : ℤ) ^ n - k :=
    (Int.natCast_dvd_natCast.mpr h3n).trans hn.2
  have hz : (2 : ZMod 3) ^ n = (k : ZMod 3) := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 h3_dvd
    push_cast at h
    exact sub_eq_zero.mp h
  obtain ⟨t, rfl⟩ := hn_odd
  have h2sq : (2 : ZMod 3) ^ 2 = 1 := by decide
  have h2pow : (2 : ZMod 3) ^ (2 * t + 1) = 2 := by
    rw [pow_add, pow_mul, h2sq, one_pow, one_mul, pow_one]
  have hk3 : (k : ZMod 3) = 1 := by
    have hdvd : (3 : ℤ) ∣ k - 1 := ⟨2 * (k / 6), by omega⟩
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 hdvd
    push_cast at h
    exact sub_eq_zero.mp h
  rw [h2pow, hk3] at hz
  revert hz
  decide

/-- If `k ≡ 2 [ZMOD 6]`, then `6 ∤ n` for every `n ∈ A k`. -/
theorem six_not_dvd_mem_A_of_mod_six_eq_two {k : ℤ} (hk6 : k % 6 = 2)
    {n : ℕ} (hn : n ∈ A k) : ¬ 6 ∣ n := by
  intro h6n
  obtain ⟨t, rfl⟩ := h6n
  have h3n : (3 : ℤ) ∣ (2 : ℤ) ^ (6 * t) - k :=
    (Int.natCast_dvd_natCast.mpr ⟨2 * t, by ring⟩).trans hn.2
  have hz : (2 : ZMod 3) ^ (6 * t) = (k : ZMod 3) := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 h3n
    push_cast at h
    exact sub_eq_zero.mp h
  have h2sq : (2 : ZMod 3) ^ 2 = 1 := by decide
  have h2pow : (2 : ZMod 3) ^ (6 * t) = 1 := by
    rw [show 6 * t = 2 * (3 * t) by ring, pow_mul, h2sq, one_pow]
  have hk3 : (k : ZMod 3) = 2 := by
    have hdvd : (3 : ℤ) ∣ k - 2 := ⟨2 * (k / 6), by omega⟩
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 hdvd
    push_cast at h
    exact sub_eq_zero.mp h
  rw [h2pow, hk3] at hz
  revert hz
  decide

/-- **The `{0, 1, 3, 6}` Theorem (across ALL `k : ℤ`):**
`A k ∩ { n | omegaO n = 1 } = ∅ ↔ k = 0 ∨ k = 1 ∨ k = 3 ∨ k = 6`. -/
theorem A_inter_omegaO_eq_one_empty_iff (k : ℤ) :
    A k ∩ { n : ℕ | omegaO n = 1 } = ∅ ↔ k = 0 ∨ k = 1 ∨ k = 3 ∨ k = 6 := by
  have single_odd_prime_mem : ∀ {b p e : ℕ}, p.Prime → p ≠ 2 → 1 ≤ e →
      (2 ^ b * p ^ e ∈ A k ↔
        ((2 ^ b : ℕ) : ℤ) ∣ k ∧ (p : ℤ) ∣ (2 : ℤ) ^ (2 ^ b) - k ∧
          ((p ^ e : ℕ) : ℤ) ∣ k ^ (p - 1) - 1) := by
    intro b p e hp hp2 he
    have hP : ∀ q ∈ ({p} : Finset ℕ), q.Prime ∧ q ≠ 2 ∧ 1 ≤ (fun _ => e) q := by
      intro q hq
      rw [Finset.mem_singleton.mp hq]
      exact ⟨hp, hp2, he⟩
    have hiff := two_pow_mul_prod_prime_pow_mem_A_iff (k := k) (a := b) (P := {p}) (e := fun _ => e) hP
    simp only [Finset.prod_singleton, Nat.div_self (pow_pos hp.pos e), mul_one,
      Finset.mem_singleton, forall_eq] at hiff
    rw [hiff]
    refine and_congr_right fun _ => ?_
    rw [and_comm]
    refine and_congr_left fun _ => ?_
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.symm
  have has_odd_prime_factor_of_not_two_pow : ∀ {m : ℤ}, m ≠ 0 →
      (∀ s : ℕ, m.natAbs ≠ 2 ^ s) → ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ (p : ℤ) ∣ m := by
    intro m hm0 hnot2
    have hm1 : 1 < m.natAbs := by
      by_contra hle
      have : m.natAbs = 1 := by
        have := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hm0); omega
      exact hnot2 0 (by simpa using this)
    have hodd_gt1 : 1 < oddPart m.natAbs := by
      by_contra hle
      have ho_pos := oddPart_pos (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hm0))
      have ho1 : oddPart m.natAbs = 1 := by omega
      have hmul := two_pow_mul_oddPart (n := m.natAbs)
      rw [ho1, mul_one] at hmul
      exact hnot2 (m.natAbs.factorization 2) hmul.symm
    let p := (oddPart m.natAbs).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpm : p ∣ oddPart m.natAbs := Nat.minFac_dvd _
    have hp2 : p ≠ 2 := fun h =>
      not_two_dvd_oddPart (Int.natAbs_ne_zero.mpr hm0) (h ▸ hpm)
    have hpdvd : p ∣ m.natAbs := hpm.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd m.natAbs 2))
    exact ⟨p, hp, hp2, Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpdvd)⟩
  constructor
  · intro hempty
    by_contra hnot
    have hk0 : k ≠ 0 := fun h => hnot (Or.inl h)
    have hk1 : k ≠ 1 := fun h => hnot (Or.inr (Or.inl h))
    have hk3 : k ≠ 3 := fun h => hnot (Or.inr (Or.inr (Or.inl h)))
    have hk6 : k ≠ 6 := fun h => hnot (Or.inr (Or.inr (Or.inr h)))
    have witness_fail : ∀ {b p : ℕ}, p.Prime → p ≠ 2 →
        ((2 ^ b : ℕ) : ℤ) ∣ k → (p : ℤ) ∣ (2 : ℤ) ^ (2 ^ b) - k → False := by
      intro b p hp hp2 h2b hpdvd
      have hpk_ndvd : ¬ (p : ℤ) ∣ k := by
        intro hpk
        have hp_2 : (p : ℤ) ∣ (2 : ℤ) ^ (2 ^ b) := by
          have := dvd_add hpdvd hpk
          simpa using this
        have hp_2_nat : p ∣ 2 ^ (2 ^ b) := Int.natCast_dvd_natCast.mp (by simpa using hp_2)
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp_2_nat))
      have : Fact p.Prime := ⟨hp⟩
      have hk_ne0 : (k : ZMod p) ≠ 0 := fun h0 =>
        hpk_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd k p).1 h0)
      have hflt : (p : ℤ) ∣ k ^ (p - 1) - 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.pow_card_sub_one_eq_one hk_ne0, sub_self]
      have hmem : 2 ^ b * p ^ 1 ∈ A k :=
        (single_odd_prime_mem hp hp2 (by decide)).mpr ⟨h2b, hpdvd, by simpa using hflt⟩
      have hw1 : omegaO (2 ^ b * p ^ 1) = 1 := by
        rw [pow_one]
        exact omegaO_two_pow_mul_prime hp hp2
      have hin : 2 ^ b * p ^ 1 ∈ (∅ : Set ℕ) := hempty ▸ ⟨hmem, hw1⟩
      exact hin
    by_cases h2k : (2 : ℤ) ∣ k
    · -- `k` even, `k ≠ 0, 6`
      by_cases h4k : (4 : ℤ) ∣ k
      · -- `4 ∣ k`: test `b = 0` (`2 - k = 2 * (1 - k/2)` has an odd prime factor unless `k = 0, 4`)
        by_cases hk4 : k = 4
        · subst hk4
          exact witness_fail Nat.prime_three (by decide) (by norm_num) (by norm_num : (3 : ℤ) ∣ 2 ^ (2 ^ 2) - 4)
        · have hne0 : (2 : ℤ) - k ≠ 0 := by omega
          have hnot2 : ∀ s : ℕ, ((2 : ℤ) - k).natAbs ≠ 2 ^ s := by
            intro s heq
            have hk_even2 : 2 ∣ ((2 : ℤ) - k).natAbs := by
              have : (2 : ℤ) ∣ 2 - k := by omega
              exact Int.natCast_dvd.mp (by simpa using this)
            have hs1 : 1 ≤ s := by
              by_contra hs0
              have hs0' : s = 0 := by omega
              rw [hs0', pow_zero] at heq
              omega
            have h2s_eq : (2 : ℤ) - k = (2 : ℤ) ^ s ∨ (2 : ℤ) - k = -((2 : ℤ) ^ s) := by
              rcases Int.natAbs_eq (2 - k) with h | h
              · left; rw [heq] at h; push_cast at h; exact h
              · right; rw [heq] at h; push_cast at h; exact h
            rcases h2s_eq with h | h
            · have hs_lt2 : s < 2 := by
                by_contra hs2
                have h4s : (4 : ℤ) ∣ (2 : ℤ) ^ s := by
                  exact_mod_cast (show 2 ^ 2 ∣ 2 ^ s from Nat.pow_dvd_pow 2 (by omega))
                have h4_2 : (4 : ℤ) ∣ (2 : ℤ) := by
                  have h4_2k : (4 : ℤ) ∣ 2 - k := by rw [h]; exact h4s
                  simpa using dvd_add h4_2k h4k
                omega
              have hs_eq1 : s = 1 := by omega
              rw [hs_eq1] at h
              exact hk0 (by omega)
            · have hs_lt2 : s < 2 := by
                by_contra hs2
                have h4s : (4 : ℤ) ∣ (2 : ℤ) ^ s := by
                  exact_mod_cast (show 2 ^ 2 ∣ 2 ^ s from Nat.pow_dvd_pow 2 (by omega))
                have h4_2 : (4 : ℤ) ∣ (2 : ℤ) := by
                  have h4_2k : (4 : ℤ) ∣ 2 - k := by rw [h]; exact dvd_neg.mpr h4s
                  simpa using dvd_add h4_2k h4k
                omega
              have hs_eq1 : s = 1 := by omega
              rw [hs_eq1] at h
              exact hk4 (by omega)
          obtain ⟨p, hp, hp2, hpdvd⟩ := has_odd_prime_factor_of_not_two_pow hne0 hnot2
          exact witness_fail (b := 0) hp hp2 (by norm_num) (by simpa using hpdvd)
      · -- `2 ∣ k`, `4 ∤ k`: check `k = 2` directly, else check both `b = 0` (`2 - k`) and `b = 1` (`4 - k`)
        by_cases hk2 : k = 2
        · subst hk2
          exact witness_fail (b := 0) Nat.prime_three (by decide) (by norm_num) (by norm_num)
        by_cases hnot2_0 : ∃ s : ℕ, ((2 : ℤ) - k).natAbs = 2 ^ s
        · obtain ⟨s, hs⟩ := hnot2_0
          have hs2 : 2 ≤ s := by
            by_contra hlt
            interval_cases s
            · omega
            · omega
          have h2s_eq : (2 : ℤ) - k = (2 : ℤ) ^ s ∨ (2 : ℤ) - k = -((2 : ℤ) ^ s) := by
            rcases Int.natAbs_eq (2 - k) with h | h
            · left; rw [hs] at h; push_cast at h; exact h
            · right; rw [hs] at h; push_cast at h; exact h
          rcases h2s_eq with h | h
          · -- `k = 2 - 2^s`, so `4 - k = 2 + 2^s = 2 * (1 + 2^(s-1))`
            have hne0 : (4 : ℤ) - k ≠ 0 := by
              have : (4 : ℤ) ≤ (2 : ℤ) ^ s := by
                exact_mod_cast (show 2 ^ 2 ≤ 2 ^ s from Nat.pow_le_pow_right (by norm_num) hs2)
              omega
            have hnot2_1 : ∀ t : ℕ, ((4 : ℤ) - k).natAbs ≠ 2 ^ t := by
              intro t ht
              have h4k_eq : (4 : ℤ) - k = 2 * (1 + (2 : ℤ) ^ (s - 1)) := by
                have hpow : (2 : ℤ) ^ s = 2 * (2 : ℤ) ^ (s - 1) := by
                  conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
                omega
              have hodd_gt1 : 3 ≤ 1 + 2 ^ (s - 1) := by
                have : 2 ≤ 2 ^ (s - 1) := Nat.le_self_pow (by omega) 2
                omega
              have hdvd_pow : 1 + 2 ^ (s - 1) ∣ 2 ^ t := by
                have hnat : ((4 : ℤ) - k).natAbs = 2 * (1 + 2 ^ (s - 1)) := by
                  rw [h4k_eq]
                  have heqZ : 2 * (1 + (2 : ℤ) ^ (s - 1)) =
                      ((2 * (1 + 2 ^ (s - 1)) : ℕ) : ℤ) := by
                    push_cast; rfl
                  rw [heqZ, Int.natAbs_natCast]
                rw [← ht, hnat]
                exact dvd_mul_left _ 2
              have hp_min := (1 + 2 ^ (s - 1)).minFac_prime (by omega)
              have hp_dvd_2 : (1 + 2 ^ (s - 1)).minFac = 2 :=
                (Nat.prime_dvd_prime_iff_eq hp_min Nat.prime_two).mp
                  (hp_min.dvd_of_dvd_pow ((Nat.minFac_dvd _).trans hdvd_pow))
              have h2dvd : 2 ∣ 1 + 2 ^ (s - 1) := by
                have h := Nat.minFac_dvd (1 + 2 ^ (s - 1))
                rwa [hp_dvd_2] at h
              have h2pow : 2 ∣ 2 ^ (s - 1) := dvd_pow_self 2 (by omega)
              obtain ⟨u, hu⟩ := h2dvd
              obtain ⟨v, hv⟩ := h2pow
              omega
            obtain ⟨p, hp, hp2, hpdvd⟩ := has_odd_prime_factor_of_not_two_pow hne0 hnot2_1
            exact witness_fail (b := 1) hp hp2 (by simpa using h2k) (by simpa using hpdvd)
          · -- `k = 2 + 2^s`, so `4 - k = 2 - 2^s = 2 * (1 - 2^(s-1))`; since `k ≠ 6`, `s ≠ 2`, so `s ≥ 3`
            have hs3 : 3 ≤ s := by
              by_contra hlt
              have hs_eq2 : s = 2 := by omega
              rw [hs_eq2] at h
              exact hk6 (by omega)
            have hne0 : (4 : ℤ) - k ≠ 0 := by
              have : (8 : ℤ) ≤ (2 : ℤ) ^ s := by
                exact_mod_cast (show 2 ^ 3 ≤ 2 ^ s from Nat.pow_le_pow_right (by norm_num) hs3)
              omega
            have hnot2_1 : ∀ t : ℕ, ((4 : ℤ) - k).natAbs ≠ 2 ^ t := by
              intro t ht
              have h4k_eq : k - 4 = 2 * ((2 : ℤ) ^ (s - 1) - 1) := by
                have hpow : (2 : ℤ) ^ s = 2 * (2 : ℤ) ^ (s - 1) := by
                  conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
                omega
              have hodd_gt1 : 3 ≤ 2 ^ (s - 1) - 1 := by
                have : 4 ≤ 2 ^ (s - 1) :=
                  (show 2 ^ 2 ≤ 2 ^ (s - 1) from Nat.pow_le_pow_right (by norm_num) (by omega))
                omega
              have hdvd_pow : 2 ^ (s - 1) - 1 ∣ 2 ^ t := by
                have hnat : ((4 : ℤ) - k).natAbs = 2 * (2 ^ (s - 1) - 1) := by
                  rw [show (4 : ℤ) - k = -(k - 4) by ring, Int.natAbs_neg, h4k_eq]
                  have h1pow : 1 ≤ 2 ^ (s - 1) := Nat.one_le_two_pow
                  have heqZ : 2 * ((2 : ℤ) ^ (s - 1) - 1) =
                      ((2 * (2 ^ (s - 1) - 1) : ℕ) : ℤ) := by
                    push_cast [Nat.cast_sub h1pow]; rfl
                  rw [heqZ, Int.natAbs_natCast]
                rw [← ht, hnat]
                exact dvd_mul_left _ 2
              have hp_min := (2 ^ (s - 1) - 1).minFac_prime (by omega)
              have hp_dvd_2 : (2 ^ (s - 1) - 1).minFac = 2 :=
                (Nat.prime_dvd_prime_iff_eq hp_min Nat.prime_two).mp
                  (hp_min.dvd_of_dvd_pow ((Nat.minFac_dvd _).trans hdvd_pow))
              have h2dvd : 2 ∣ 2 ^ (s - 1) - 1 := by
                have h := Nat.minFac_dvd (2 ^ (s - 1) - 1)
                rwa [hp_dvd_2] at h
              have h2pow : 2 ∣ 2 ^ (s - 1) := dvd_pow_self 2 (by omega)
              have h1pow : 1 ≤ 2 ^ (s - 1) := Nat.one_le_two_pow
              obtain ⟨u, hu⟩ := h2dvd
              obtain ⟨v, hv⟩ := h2pow
              omega
            obtain ⟨p, hp, hp2, hpdvd⟩ := has_odd_prime_factor_of_not_two_pow hne0 hnot2_1
            exact witness_fail (b := 1) hp hp2 (by simpa using h2k) (by simpa using hpdvd)
        · push Not at hnot2_0
          have hne0 : (2 : ℤ) - k ≠ 0 := by omega
          obtain ⟨p, hp, hp2, hpdvd⟩ := has_odd_prime_factor_of_not_two_pow hne0 hnot2_0
          exact witness_fail (b := 0) hp hp2 (by norm_num) (by simpa using hpdvd)
    · -- `k` odd, `k ≠ 1, 3`: `2 - k` is odd and `|2 - k| ≥ 3`, so `has_odd_prime_factor` applies!
      have hne0 : (2 : ℤ) - k ≠ 0 := by omega
      have hnot2 : ∀ s : ℕ, ((2 : ℤ) - k).natAbs ≠ 2 ^ s := by
        intro s hs
        rcases Nat.eq_zero_or_pos s with rfl | hs_pos
        · rw [pow_zero] at hs; omega
        · have h2dvd : 2 ∣ ((2 : ℤ) - k).natAbs := by rw [hs]; exact dvd_pow_self 2 hs_pos.ne'
          have h2z : (2 : ℤ) ∣ 2 - k := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h2dvd)
          exact h2k (by omega)
      obtain ⟨p, hp, hp2, hpdvd⟩ := has_odd_prime_factor_of_not_two_pow hne0 hnot2
      exact witness_fail (b := 0) hp hp2 (by norm_num) (by simpa using hpdvd)
  · rintro (rfl | rfl | rfl | rfl)
    · ext n
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hn hw
      have h2m : n = 2 ^ n.factorization 2 := by
        have h := Nat.prod_primeFactors_pow_factorization hn.1.ne'
        have hpf : n.primeFactors ⊆ {2} := by
          intro p hp
          have hpr := Nat.prime_of_mem_primeFactors hp
          have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
          have hp2n : (p : ℤ) ∣ (2 : ℤ) ^ n := (Int.natCast_dvd_natCast.mpr hpn).trans (by simpa using hn.2)
          have hp2nat : p ∣ 2 ^ n := Int.natCast_dvd_natCast.mp (by simpa using hp2n)
          simp [(Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow hp2nat)]
        by_cases h2 : 2 ∈ n.primeFactors
        · have heq : n.primeFactors = {2} := Finset.Subset.antisymm hpf (by simp [h2])
          rwa [heq, Finset.prod_singleton] at h
        · have heq : n.primeFactors = ∅ := by
            refine Finset.Subset.antisymm (fun x hx => ?_) (Finset.empty_subset _)
            have hx2 := Finset.mem_singleton.mp (hpf hx); subst hx2; exact absurd hx h2
          rw [heq, Finset.prod_empty] at h
          have ha0 : n.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd fun h2d =>
            h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hn.1.ne'⟩)
          rw [ha0, pow_zero]
          exact h
      rw [h2m, omegaO_two_pow] at hw
      omega
    · ext n
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hn hw
      have := mem_A_one_iff.mp hn
      subst this
      simp [omegaO, oddPrimeSupport] at hw
    · ext n
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hn hw
      rw [omegaO, Finset.card_eq_one] at hw
      obtain ⟨p, hp_supp⟩ := hw
      have hp_mem : p ∈ oddPrimeSupport n := by rw [hp_supp]; simp
      have hp_pf := (mem_oddPrimeSupport.mp hp_mem).1
      have hp2 := (mem_oddPrimeSupport.mp hp_mem).2
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
      have hn_odd : Odd n := odd_of_mem_A_of_odd (by norm_num) hn
      have hn_eq : n = p ^ n.factorization p := by
        have h := Nat.prod_primeFactors_pow_factorization hn.1.ne'
        have hpf : n.primeFactors = {p} := by
          ext x
          rw [Finset.mem_singleton]
          constructor
          · intro hx
            have hx2 : x ≠ 2 := by
              rintro rfl
              have h2n : 2 ∣ n := Nat.dvd_of_mem_primeFactors hx
              obtain ⟨t, ht⟩ := hn_odd; omega
            have hxm : x ∈ oddPrimeSupport n := mem_oddPrimeSupport.mpr ⟨hx, hx2⟩
            rw [hp_supp, Finset.mem_singleton] at hxm
            exact hxm
          · rintro rfl; exact hp_pf
        rwa [hpf, Finset.prod_singleton] at h
      have he : 1 ≤ n.factorization p :=
        Nat.Prime.factorization_pos_of_dvd hp hn.1.ne' (Nat.dvd_of_mem_primeFactors hp_pf)
      have hn' : 2 ^ 0 * p ^ n.factorization p ∈ A 3 := by simpa [← hn_eq] using hn
      have hdiv := ((single_odd_prime_mem hp hp2 he).mp hn').2.1
      norm_num at hdiv
      exact hp.not_dvd_one (Int.natCast_dvd.mp (by simpa using hdiv))
    · ext n
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hn hw
      rw [omegaO, Finset.card_eq_one] at hw
      obtain ⟨p, hp_supp⟩ := hw
      have hp_mem : p ∈ oddPrimeSupport n := by rw [hp_supp]; simp
      have hp_pf := (mem_oddPrimeSupport.mp hp_mem).1
      have hp2 := (mem_oddPrimeSupport.mp hp_mem).2
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
      have hpf : n.primeFactors ⊆ {2, p} := by
        intro x hx
        by_cases hx2 : x = 2
        · simp [hx2]
        · have hxm : x ∈ oddPrimeSupport n := mem_oddPrimeSupport.mpr ⟨hx, hx2⟩
          rw [hp_supp, Finset.mem_singleton] at hxm
          simp [hxm]
      have hn_eq : n = 2 ^ n.factorization 2 * p ^ n.factorization p := by
        have h := Nat.prod_primeFactors_pow_factorization hn.1.ne'
        by_cases h2 : 2 ∈ n.primeFactors
        · have hset : n.primeFactors = {2, p} := Finset.Subset.antisymm hpf (by
            intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact h2
            · rw [Finset.mem_singleton.mp hx']; exact hp_pf)
          have h2np : (2 : ℕ) ∉ ({p} : Finset ℕ) := by simp [Ne.symm hp2]
          rwa [hset, Finset.prod_insert h2np, Finset.prod_singleton] at h
        · have hset : n.primeFactors = {p} := by
            ext x; rw [Finset.mem_singleton]
            constructor
            · intro hx
              rcases Finset.mem_insert.mp (hpf hx) with rfl | hx'
              · exact absurd hx h2
              · exact Finset.mem_singleton.mp hx'
            · rintro rfl; exact hp_pf
          have ha0 : n.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd fun h2d =>
            h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hn.1.ne'⟩)
          rw [hset, Finset.prod_singleton] at h
          rw [ha0, pow_zero, one_mul]
          exact h
      have he : 1 ≤ n.factorization p :=
        Nat.Prime.factorization_pos_of_dvd hp hn.1.ne' (Nat.dvd_of_mem_primeFactors hp_pf)
      have hn' : 2 ^ n.factorization 2 * p ^ n.factorization p ∈ A 6 := by rwa [← hn_eq]
      obtain ⟨h2b, hp2b, _⟩ := (single_odd_prime_mem hp hp2 he).mp hn'
      have hb_le1 : n.factorization 2 ≤ 1 := by
        have h4 : ¬ (4 : ℤ) ∣ 6 := by omega
        by_contra hb2
        have h4_dvd : (4 : ℤ) ∣ ((2 ^ n.factorization 2 : ℕ) : ℤ) := by
          exact_mod_cast (show 2 ^ 2 ∣ 2 ^ n.factorization 2 from
            Nat.pow_dvd_pow 2 (by omega))
        exact h4 (h4_dvd.trans h2b)
      interval_cases hb : n.factorization 2
      · norm_num at hp2b
        have hnat : p ∣ 4 := Int.natCast_dvd.mp (by simpa using hp2b)
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using hnat)))
      · norm_num at hp2b
        have hnat : p ∣ 2 := Int.natCast_dvd.mp (by simpa using hp2b)
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hnat)

/-- Corollary on `K_remaining`: `A k ∩ { n | omegaO n = 1 } = ∅ ↔ k = 3 ∨ k = 6`. -/
theorem A_inter_omegaO_eq_one_empty_remaining_iff {k : ℤ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    A k ∩ { n : ℕ | omegaO n = 1 } = ∅ ↔ k = 3 ∨ k = 6 := by
  rw [A_inter_omegaO_eq_one_empty_iff]
  tauto

/-- **Unified Even-Base Power Transfer:**
If `m` is even, `(p - 1) ∣ m` for every odd prime `p ∣ m`, `c` is even, and `Nat.Coprime c.natAbs (oddPart m)`,
then `t ∈ A c → m * t ∈ A (c ^ m)` (and in particular `m = 2^r` works for ALL even `c`). -/
private lemma int_modEq_one_pow_prime_pow {x : ℤ} {p a₀ s : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (ha₀ : 1 ≤ a₀)
    (hx : x ≡ 1 [ZMOD ((p ^ a₀ : ℕ) : ℤ)]) :
    x ^ (p ^ s) ≡ 1 [ZMOD ((p ^ (a₀ + s) : ℕ) : ℤ)] := by
  induction s with
  | zero => simpa using hx
  | succ s ih =>
    have hdvd : ((p ^ (a₀ + s) : ℕ) : ℤ) ∣ x ^ (p ^ s) - 1 := ih.symm.dvd
    obtain ⟨z, hz⟩ := hdvd
    have hval : x ^ (p ^ s) = 1 + z * ((p ^ (a₀ + s) : ℕ) : ℤ) := by linarith
    rw [pow_succ, pow_mul, hval]
    refine Int.ModEq.symm (Int.modEq_iff_dvd.mpr ?_)
    have hsplit : ∑ i ∈ Finset.range (p + 1),
        (1 : ℤ) ^ i * (z * ((p ^ (a₀ + s) : ℕ) : ℤ)) ^ (p - i) * (p.choose i : ℤ) =
        (∑ i ∈ Finset.range p,
          (1 : ℤ) ^ i * (z * ((p ^ (a₀ + s) : ℕ) : ℤ)) ^ (p - i) * (p.choose i : ℤ)) + 1 := by
      rw [Finset.sum_range_succ]; simp
    have hdiff : (1 + z * ((p ^ (a₀ + s) : ℕ) : ℤ)) ^ p - 1 =
        ∑ i ∈ Finset.range p,
          (1 : ℤ) ^ i * (z * ((p ^ (a₀ + s) : ℕ) : ℤ)) ^ (p - i) * (p.choose i : ℤ) := by
      rw [add_pow, hsplit]; ring
    rw [hdiff]
    refine Finset.dvd_sum fun i hi => ?_
    have hi_lt : i < p := Finset.mem_range.mp hi
    by_cases hi0 : i = 0
    · subst hi0
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      have hpow_dvd : ((p ^ (a₀ + (s + 1)) : ℕ) : ℤ) ∣ ((p ^ (a₀ + s) : ℕ) : ℤ) ^ p := by
        have hnat : p ^ (a₀ + (s + 1)) ∣ (p ^ (a₀ + s)) ^ p := by
          rw [← pow_mul]; refine pow_dvd_pow p ?_
          have hp3 : 3 ≤ p := by have := hp.two_le; omega
          nlinarith
        exact_mod_cast hnat
      exact hpow_dvd.trans (by rw [mul_pow]; exact dvd_mul_left _ _)
    · have hp_choose : (p : ℤ) ∣ (p.choose i : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.Prime.dvd_choose_self hp hi0 hi_lt)
      have hm_dvd : ((p ^ (a₀ + s) : ℕ) : ℤ) ∣ (z * ((p ^ (a₀ + s) : ℕ) : ℤ)) ^ (p - i) :=
        (dvd_mul_left _ z).trans (dvd_pow_self _ (by omega))
      have hmul : ((p ^ (a₀ + (s + 1)) : ℕ) : ℤ) ∣
          (z * ((p ^ (a₀ + s) : ℕ) : ℤ)) ^ (p - i) * (p.choose i : ℤ) := by
        have hcast : ((p ^ (a₀ + (s + 1)) : ℕ) : ℤ) =
            ((p ^ (a₀ + s) : ℕ) : ℤ) * (p : ℤ) := by
          push_cast; rw [show a₀ + (s + 1) = (a₀ + s) + 1 by omega, pow_succ]
        rw [hcast]
        exact mul_dvd_mul hm_dvd hp_choose
      simpa [one_pow, one_mul] using hmul

/-- **General Mixed Even/Odd LTE Power Transfer:**
For `m > 0`, if `2 ∣ m → Even c` and every odd prime `p ∣ m` satisfies either `p ∣ t` (LTE route,
requiring neither `Even m` nor `p - 1 ∣ m`) or `(p - 1 ∣ m ∧ ¬ (p : ℤ) ∣ c)` (Euler route),
then `t ∈ A c → m * t ∈ A (c ^ m)`. -/
theorem even_or_odd_power_transfer_mem_A {c : ℤ} {m t : ℕ}
    (hm_pos : 0 < m)
    (h2 : 2 ∣ m → Even c)
    (hodd : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ m →
      p ∣ t ∨ (p - 1 ∣ m ∧ ¬ (p : ℤ) ∣ c))
    (ht : t ∈ A c) :
    m * t ∈ A (c ^ m) := by
  have ht_pos : 0 < t := ht.1
  refine ⟨Nat.mul_pos hm_pos ht_pos, ?_⟩
  let S_m := (m * t).primeFactors.filter (fun p => p ∣ m)
  let S_u := (m * t).primeFactors.filter (fun p => ¬ p ∣ m)
  have hdisj : Disjoint S_m S_u := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : S_m ∪ S_u = (m * t).primeFactors := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, S_m, S_u]
    tauto
  let N_m := ∏ p ∈ S_m, p ^ (m * t).factorization p
  let N_u := ∏ p ∈ S_u, p ^ (m * t).factorization p
  have hmt_eq : N_m * N_u = m * t := by
    calc N_m * N_u = ∏ p ∈ S_m ∪ S_u, p ^ (m * t).factorization p := (Finset.prod_union hdisj).symm
      _ = ∏ p ∈ (m * t).primeFactors, p ^ (m * t).factorization p := by rw [hunion]
      _ = m * t := (Nat.prod_primeFactors_pow_factorization (Nat.mul_pos hm_pos ht_pos).ne').symm
  have hcop_Nm_Nu : Nat.Coprime N_m N_u := by
    refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
    have hp_pf := (Finset.mem_filter.mp hp).1
    have hq_pf := (Finset.mem_filter.mp hq).1
    have hp_m := (Finset.mem_filter.mp hp).2
    have hq_nm := (Finset.mem_filter.mp hq).2
    have hne : p ≠ q := by rintro rfl; exact hq_nm hp_m
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp_pf)
      (Nat.prime_of_mem_primeFactors hq_pf)).mpr hne).pow _ _
  have hcopZ : IsCoprime (N_m : ℤ) (N_u : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_Nm_Nu
  suffices hboth : (N_m : ℤ) ∣ (2 : ℤ) ^ (m * t) - c ^ m ∧
      (N_u : ℤ) ∣ (2 : ℤ) ^ (m * t) - c ^ m by
    have h1 := hboth.1
    have h2' := hboth.2
    rw [← hmt_eq] at h1 h2'
    rw [← hmt_eq]; push_cast; exact hcopZ.mul_dvd h1 h2'
  constructor
  · have hprod_dvd : ∀ z : ℤ, (N_m : ℤ) ∣ z ↔
        ∀ p ∈ S_m, ((p ^ (m * t).factorization p : ℕ) : ℤ) ∣ z := by
      intro z
      rw [Int.natCast_dvd]
      have prod_aux : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
          (∀ p ∈ T, p ^ (m * t).factorization p ∣ z.natAbs) →
          (∏ p ∈ T, p ^ (m * t).factorization p) ∣ z.natAbs := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _ _; simp
        | @insert r s hrs ih =>
          intro hT_pr hall
          have hr := hT_pr r (Finset.mem_insert_self r s)
          have hs : ∀ p ∈ s, p.Prime := fun p hp => hT_pr p (Finset.mem_insert_of_mem hp)
          have hcop_rs : Nat.Coprime (r ^ (m * t).factorization r)
              (∏ p ∈ s, p ^ (m * t).factorization p) := by
            refine Nat.Coprime.prod_right fun p hp => ?_
            have hne : r ≠ p := by rintro rfl; exact hrs hp
            exact ((Nat.coprime_primes hr (hs p hp)).mpr hne).pow _ _
          rw [Finset.prod_insert hrs]
          exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_rs
            (hall r (Finset.mem_insert_self r s))
            (ih hs (fun p hp => hall p (Finset.mem_insert_of_mem hp)))
      have hiff : N_m ∣ z.natAbs ↔ ∀ p ∈ S_m, p ^ (m * t).factorization p ∣ z.natAbs := by
        constructor
        · intro hN p hp; exact (Finset.dvd_prod_of_mem _ hp).trans hN
        · intro hall
          have hS_pr : ∀ p ∈ S_m, p.Prime := fun p hp =>
            Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
          exact prod_aux S_m hS_pr hall
      simpa only [Int.natCast_dvd] using hiff
    rw [hprod_dvd]
    intro p hp_mem
    have hp_pf := (Finset.mem_filter.mp hp_mem).1
    have hp_m := (Finset.mem_filter.mp hp_mem).2
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have hfac_eq : (m * t).factorization p = m.factorization p + t.factorization p := by
      rw [Nat.factorization_mul hm_pos.ne' ht_pos.ne', Finsupp.add_apply]
    by_cases hp2 : p = 2
    · subst hp2
      have hc_even : Even c := h2 hp_m
      have hc_2dvd : (2 : ℤ) ∣ c := by obtain ⟨s, hs⟩ := hc_even; exact ⟨s, by omega⟩
      let a := t.factorization 2
      let e := m.factorization 2
      have h2a_t : 2 ^ a ∣ t := Nat.ordProj_dvd t 2
      have h2a_c : ((2 ^ a : ℕ) : ℤ) ∣ c := two_pow_dvd_k_of_mem_A ht h2a_t
      have h2e_m : 2 ^ e ∣ m := Nat.ordProj_dvd m 2
      have he_le_m : 2 ^ e ≤ m := Nat.le_of_dvd hm_pos h2e_m
      have he_pos : 1 ≤ e :=
        Nat.Prime.factorization_pos_of_dvd Nat.prime_two hm_pos.ne' hp_m
      have ha_le_va : a ≤ c.natAbs.factorization 2 ∨ c = 0 := by
        by_cases hc0 : c = 0
        · exact Or.inr hc0
        · left
          have hnat : 2 ^ a ∣ c.natAbs := Int.natCast_dvd.mp (by simpa using h2a_c)
          exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two
            (Int.natAbs_ne_zero.mpr hc0)).mp hnat
      have h_exp_le_mt : e + a ≤ m * t := by
        have h1 : e + a ≤ 2 ^ e * 2 ^ a := by
          have ha2 : a ≤ 2 ^ a := Nat.lt_two_pow_self.le
          have he2 : e ≤ 2 ^ e := Nat.lt_two_pow_self.le
          have h2e2 : 2 ≤ 2 ^ e := Nat.le_self_pow (by omega) 2
          rcases Nat.eq_zero_or_pos a with ha0 | ha_pos
          · rw [ha0, add_zero, pow_zero, mul_one]; exact he2
          · have h2a2 : 2 ≤ 2 ^ a := Nat.le_self_pow ha_pos.ne' 2
            have hmul_sum : 2 ^ e + 2 ^ a ≤ 2 ^ e * 2 ^ a := by nlinarith
            omega
        exact h1.trans (Nat.mul_le_mul he_le_m (Nat.le_of_dvd ht_pos h2a_t))
      have hpow2 : ((2 ^ (e + a) : ℕ) : ℤ) ∣ (2 : ℤ) ^ (m * t) := by
        push_cast; exact pow_dvd_pow (2 : ℤ) h_exp_le_mt
      have hcm_dvd : ((2 ^ (e + a) : ℕ) : ℤ) ∣ c ^ m := by
        rcases ha_le_va with _ha_le | rfl
        · have h2_max : ((2 ^ (max 1 a) : ℕ) : ℤ) ∣ c := by
            rcases Nat.eq_zero_or_pos a with ha0 | ha_pos
            · simpa [ha0] using hc_2dvd
            · simpa [Nat.max_eq_right ha_pos] using h2a_c
          have hm_ge_ea : e + a ≤ max 1 a * m := by
            have he2 : e < 2 ^ e := Nat.lt_two_pow_self
            have hm_ge2e : 2 ^ e ≤ m := he_le_m
            rcases Nat.eq_zero_or_pos a with ha0 | ha_pos
            · rw [ha0, add_zero, max_eq_left (by omega), one_mul]; omega
            · rw [max_eq_right ha_pos]
              have h2e_ge2 : 2 ≤ 2 ^ e := Nat.le_self_pow (by omega) 2
              nlinarith
          have hpow_c : ((2 ^ (max 1 a) : ℕ) : ℤ) ^ m ∣ c ^ m := pow_dvd_pow_of_dvd h2_max m
          have hpow_2 : ((2 ^ (e + a) : ℕ) : ℤ) ∣ ((2 ^ (max 1 a) : ℕ) : ℤ) ^ m := by
            push_cast; rw [← pow_mul]; exact pow_dvd_pow (2 : ℤ) hm_ge_ea
          exact hpow_2.trans hpow_c
        · rw [zero_pow hm_pos.ne']
          exact dvd_zero _
      rw [hfac_eq]
      exact dvd_sub hpow2 hcm_dvd
    · -- Odd prime `p ∣ m`: split between LTE (`p ∣ t`) and Euler (`p - 1 ∣ m ∧ p ∤ c`)
      let e := m.factorization p
      let b := t.factorization p
      have he_pos : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp hm_pos.ne' hp_m
      have hpe_m : p ^ e ∣ m := Nat.ordProj_dvd m p
      have hpb_t : p ^ b ∣ t := Nat.ordProj_dvd t p
      rcases hodd p hp hp2 hp_m with hpt | ⟨hp1_m, hpc_ndvd⟩
      · -- Branch 1 (LTE): `p ∣ t`
        have hb_pos : 1 ≤ b := Nat.Prime.factorization_pos_of_dvd hp ht_pos.ne' hpt
        let um := m / p ^ e
        let ut := t / p ^ b
        have hum_not_p : ¬ p ∣ um := Nat.not_dvd_ordCompl hp hm_pos.ne'
        have hut_not_p : ¬ p ∣ ut := Nat.not_dvd_ordCompl hp ht_pos.ne'
        have hum_eq : um * p ^ e = m := Nat.div_mul_cancel hpe_m
        have hut_eq : ut * p ^ b = t := Nat.div_mul_cancel hpb_t
        have hnot_um_ut : ¬ p ∣ um * ut := fun h => by
          rcases hp.dvd_mul.mp h with h1 | h2
          · exact hum_not_p h1
          · exact hut_not_p h2
        have hmt_split : um * ut * p ^ (e + b) = m * t := by
          rw [pow_add]
          calc um * ut * (p ^ e * p ^ b) = (um * p ^ e) * (ut * p ^ b) := by ring
            _ = m * t := by rw [hum_eq, hut_eq]
        have ht_split : ut * p ^ b ∈ A c := by rwa [hut_eq]
        have hpb_split : p ^ b ∣ ut * p ^ b := dvd_mul_left (p ^ b) ut
        obtain ⟨hp_ut, hpb_c⟩ :=
          (odd_prime_pow_dvd_two_pow_mul_sub_iff hp hp2 hb_pos).mp
            ((Int.natCast_dvd_natCast.mpr hpb_split).trans ht_split.2)
        have : Fact p.Prime := ⟨hp⟩
        have h2ut_c : (2 : ZMod p) ^ ut = (c : ZMod p) := by
          have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hp_ut
          push_cast at hz
          exact sub_eq_zero.mp hz
        have hcpe_c : (c : ZMod p) ^ (p ^ e) = (c : ZMod p) := by
          have step : ∀ s : ℕ, (c : ZMod p) ^ (p ^ s) = (c : ZMod p) := by
            intro s
            induction s with
            | zero => simp
            | succ s ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
          exact step e
        have hp_umut : (p : ℤ) ∣ (2 : ℤ) ^ (um * ut) - c ^ m := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [mul_comm um ut, pow_mul, h2ut_c, ← hum_eq, mul_comm um (p ^ e), pow_mul, hcpe_c,
            sub_self]
        have hcp_b : c ^ (p - 1) ≡ 1 [ZMOD ((p ^ b : ℕ) : ℤ)] :=
          Int.ModEq.symm (Int.modEq_iff_dvd.mpr hpb_c)
        have hlift := int_modEq_one_pow_prime_pow hp hp2 hb_pos hcp_b (s := e)
        have hcm_eb : ((p ^ (e + b) : ℕ) : ℤ) ∣ (c ^ m) ^ (p - 1) - 1 := by
          have hpow_um := hlift.pow um
          rw [← pow_mul, ← pow_mul, one_pow] at hpow_um
          have hexp : (p - 1) * (p ^ e * um) = m * (p - 1) := by
            rw [mul_comm (p ^ e) um, hum_eq]; ring
          rw [hexp, pow_mul] at hpow_um
          have heq_eb : b + e = e + b := add_comm b e
          rw [heq_eb] at hpow_um
          exact hpow_um.symm.dvd
        rw [hfac_eq, ← hmt_split]
        exact (odd_prime_pow_dvd_two_pow_mul_sub_iff hp hp2 (by omega)).mpr
          ⟨hp_umut, hcm_eb⟩
      · -- Branch 2 (Euler): `p - 1 ∣ m ∧ ¬ (p : ℤ) ∣ c`
        have hp_two_le := hp.two_le
        have h_phi_dvd_mt : (p - 1) * p ^ (e + b - 1) ∣ m * t := by
          have hcop_p1_p : Nat.Coprime (p - 1) (p ^ e) :=
            (Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr (by
              intro hdiv
              have := Nat.le_of_dvd (by omega) hdiv
              omega))).pow_right e
          have h1 : (p - 1) * p ^ e ∣ m := hcop_p1_p.mul_dvd_of_dvd_of_dvd hp1_m hpe_m
          have h2 : (p - 1) * p ^ (e + b) ∣ m * t := by
            rw [pow_add, ← mul_assoc]
            exact mul_dvd_mul h1 hpb_t
          have hpow_dvd : p ^ (e + b - 1) ∣ p ^ (e + b) := pow_dvd_pow p (Nat.sub_le _ 1)
          exact (mul_dvd_mul_left (p - 1) hpow_dvd).trans h2
        have h_tot_dvd : (p ^ (e + b)).totient ∣ m * t := by
          rw [Nat.totient_prime_pow hp (by omega)]
          simpa [mul_comm] using h_phi_dvd_mt
        have hcop2p : Nat.Coprime 2 (p ^ (e + b)) :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
            hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm).pow_right _
        have h2mt_1 : (2 : ℤ) ^ (m * t) ≡ 1 [ZMOD ((p ^ (e + b) : ℕ) : ℤ)] := by
          obtain ⟨u, hu⟩ := h_tot_dvd
          have heul : (2 : ℕ) ^ (p ^ (e + b)).totient ≡ 1 [MOD p ^ (e + b)] :=
            Nat.ModEq.pow_totient hcop2p
          have hnat : (2 : ℕ) ^ (m * t) ≡ 1 [MOD p ^ (e + b)] := by
            rw [hu, pow_mul]
            simpa [one_pow] using heul.pow u
          exact_mod_cast hnat
        have hcp_1 : (p : ℤ) ∣ c ^ (p - 1) - 1 := by
          have : Fact p.Prime := ⟨hp⟩
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          have hcne0 : (c : ZMod p) ≠ 0 := fun h0 =>
            hpc_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).1 h0)
          rw [ZMod.pow_card_sub_one_eq_one hcne0, sub_self]
        have hpb_c : ((p ^ b : ℕ) : ℤ) ∣ c ^ (p - 1) - 1 :=
          odd_prime_pow_dvd_k_pow_pred_sub_one ht hp hp2 hpb_t
        have hcp_b : c ^ (p - 1) ≡ 1 [ZMOD ((p ^ (max 1 b) : ℕ) : ℤ)] := by
          rcases Nat.eq_zero_or_pos b with hb0 | hb_pos
          · rw [hb0, max_eq_left (by omega), pow_one]
            exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr hcp_1)
          · rw [max_eq_right hb_pos]
            exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr hpb_c)
        have hpe_m_dvd : p ^ e ∣ m / (p - 1) := by
          have hcop_p1_pe : Nat.Coprime (p - 1) (p ^ e) :=
            (Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr (by
              intro hdiv
              have := Nat.le_of_dvd (by omega) hdiv
              omega))).pow_right e
          have h1 : (p - 1) * p ^ e ∣ m := hcop_p1_pe.mul_dvd_of_dvd_of_dvd hp1_m hpe_m
          obtain ⟨u, hu⟩ := h1
          have hp1_pos : 0 < p - 1 := by omega
          refine ⟨u, ?_⟩
          calc m / (p - 1) = ((p - 1) * (p ^ e * u)) / (p - 1) := by rw [hu, mul_assoc]
            _ = p ^ e * u := Nat.mul_div_right _ hp1_pos
        obtain ⟨w, hw⟩ := hpe_m_dvd
        have hm_eq_prod : m = (p - 1) * p ^ e * w := by
          have h := Nat.mul_div_cancel' hp1_m
          rw [hw] at h
          calc m = (p - 1) * (p ^ e * w) := h.symm
            _ = (p - 1) * p ^ e * w := by ring
        have hlift : (c ^ (p - 1)) ^ (p ^ e) ≡ 1 [ZMOD ((p ^ (max 1 b + e) : ℕ) : ℤ)] :=
          int_modEq_one_pow_prime_pow hp hp2 (le_max_left 1 b) hcp_b
        have hcm_1 : c ^ m ≡ 1 [ZMOD ((p ^ (e + b) : ℕ) : ℤ)] := by
          have hdvd_pow : ((p ^ (e + b) : ℕ) : ℤ) ∣ ((p ^ (max 1 b + e) : ℕ) : ℤ) := by
            exact_mod_cast pow_dvd_pow p (by omega)
          have h1 : (c ^ (p - 1)) ^ (p ^ e) ≡ 1 [ZMOD ((p ^ (e + b) : ℕ) : ℤ)] :=
            hlift.of_dvd hdvd_pow
          have h2 := h1.pow w
          rw [← pow_mul, ← pow_mul, ← mul_assoc, ← hm_eq_prod, one_pow] at h2
          exact h2
        rw [hfac_eq]
        exact (h2mt_1.trans hcm_1.symm).symm.dvd
  · have hNu_dvd_t : N_u ∣ t := by
      have hNu_dvd_mt : N_u ∣ m * t := ⟨N_m, by rw [← hmt_eq, mul_comm]⟩
      have hcop_Nu_m : Nat.Coprime N_u m := by
        refine Nat.Coprime.prod_left fun p hp => ?_
        have hp_pf := (Finset.mem_filter.mp hp).1
        have hp_nm := (Finset.mem_filter.mp hp).2
        have hpr := Nat.prime_of_mem_primeFactors hp_pf
        exact (hpr.coprime_iff_not_dvd.mpr hp_nm).pow_left _
      exact hcop_Nu_m.dvd_of_dvd_mul_left hNu_dvd_mt
    have ht_mod : (2 : ℤ) ^ t ≡ c [ZMOD (N_u : ℤ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr ((Int.natCast_dvd_natCast.mpr hNu_dvd_t).trans ht.2))
    have hmt_mod := ht_mod.pow m
    rw [← pow_mul, mul_comm t m] at hmt_mod
    exact hmt_mod.symm.dvd

/-- Unconditional odd-prime LTE power transfer for EVERY `c : ℤ` and odd prime `p`:
`p ∣ t → t ∈ A c → p ^ r * t ∈ A (c ^ (p ^ r))`. -/
theorem odd_prime_pow_transfer_mem_A {c : ℤ} {p r t : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hpt : p ∣ t) (ht : t ∈ A c) :
    p ^ r * t ∈ A (c ^ (p ^ r)) := by
  refine even_or_odd_power_transfer_mem_A (pow_pos hp.pos r) (fun h => absurd h ?_) ?_ ht
  · intro h2pr
    have h2p : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow h2pr
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm
  · intro q hq _hq2 hq_dvd
    left
    have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hq_dvd)
    exact hqp ▸ hpt

theorem even_or_odd_power_transfer_infinite {c : ℤ} {m : ℕ}
    (hm_pos : 0 < m)
    (h2 : 2 ∣ m → Even c)
    (hodd : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ m → p - 1 ∣ m ∧ ¬ (p : ℤ) ∣ c)
    (hc1 : c ≠ 1) (hcm1 : c ^ m ≠ 1) (hinf : (solutionSet c).Infinite) :
    (solutionSet (c ^ m)).Infinite := by
  rw [solutionSet_eq_A hc1] at hinf
  rw [solutionSet_eq_A hcm1]
  have hf_inj : Set.InjOn (fun t => m * t) (A c) :=
    fun _ _ _ _ hxy => Nat.mul_left_cancel hm_pos hxy
  refine (hinf.image hf_inj).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  exact even_or_odd_power_transfer_mem_A hm_pos h2 (fun p hp hp2 hpm => Or.inr (hodd p hp hp2 hpm)) ht

/-- **Unified Even-Base Power Transfer:**
If `m` is even, `(p - 1) ∣ m` for every odd prime `p ∣ m`, `c` is even, and `Nat.Coprime c.natAbs (oddPart m)`,
then `t ∈ A c → m * t ∈ A (c ^ m)` (and in particular `m = 2^r` works for ALL even `c`). -/
theorem even_base_unified_power_transfer_mem_A {c : ℤ} {m t : ℕ}
    (_hm_even : Even m) (hm_pos : 0 < m)
    (hm_euler : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ m → p - 1 ∣ m)
    (hc_even : Even c) (hcop_cm : Nat.Coprime c.natAbs (oddPart m))
    (ht : t ∈ A c) :
    m * t ∈ A (c ^ m) := by
  refine even_or_odd_power_transfer_mem_A hm_pos (fun _ => hc_even) (fun p hp hp2 hp_m => Or.inr ⟨hm_euler p hp hp2 hp_m, ?_⟩) ht
  have hp_oddPart : p ∣ oddPart m := by
    have hcop2p : Nat.Coprime (2 ^ m.factorization 2) p :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
        hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm).pow_left _
    exact hcop2p.symm.dvd_of_dvd_mul_left (by rw [two_pow_mul_oddPart]; exact hp_m)
  intro hpc
  have hpc_nat : p ∣ c.natAbs := Int.natCast_dvd.mp (by simpa using hpc)
  have hdvd_gcd : p ∣ Nat.gcd c.natAbs (oddPart m) := Nat.dvd_gcd hpc_nat hp_oddPart
  rw [hcop_cm] at hdvd_gcd
  exact hp.not_dvd_one hdvd_gcd

theorem even_base_unified_power_transfer_infinite {c : ℤ} {m : ℕ}
    (hm_even : Even m) (hm_pos : 0 < m)
    (hm_euler : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ m → p - 1 ∣ m)
    (hc_even : Even c) (hcop_cm : Nat.Coprime c.natAbs (oddPart m))
    (hinf : (solutionSet c).Infinite) :
    (solutionSet (c ^ m)).Infinite := by
  have hc_ne1 : c ≠ 1 := by obtain ⟨s, hs⟩ := hc_even; omega
  have hcm_ne1 : c ^ m ≠ 1 := by
    intro h1
    have h2dvd : (2 : ℤ) ∣ c ^ m := by
      obtain ⟨s, hs⟩ := hc_even
      have : (2 : ℤ) ∣ c := ⟨s, by omega⟩
      exact this.trans (dvd_pow_self c hm_pos.ne')
    rw [h1] at h2dvd
    omega
  rw [solutionSet_eq_A hc_ne1] at hinf
  rw [solutionSet_eq_A hcm_ne1]
  have hf_inj : Set.InjOn (fun t => m * t) (A c) :=
    fun x _ y _ hxy => Nat.mul_left_cancel hm_pos hxy
  refine (hinf.image hf_inj).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  exact even_base_unified_power_transfer_mem_A hm_even hm_pos hm_euler hc_even hcop_cm ht

/-- Even-base `2^r`-power transfer: for ALL even `c : ℤ` and `r : ℕ`,
`t ∈ A c → 2 ^ r * t ∈ A (c ^ (2 ^ r))`. -/
theorem even_base_two_pow_transfer_mem_A {c : ℤ} {r t : ℕ}
    (hc_even : Even c) (ht : t ∈ A c) :
    2 ^ r * t ∈ A (c ^ (2 ^ r)) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simpa using ht
  · have hm_even : Even (2 ^ r) := by
      refine ⟨2 ^ (r - 1), ?_⟩
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      ring
    have hm_euler : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 2 ^ r → p - 1 ∣ 2 ^ r := by
      intro p hp hp2 hpdvd
      exfalso
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpdvd))
    have hodd1 : oddPart (2 ^ r) = 1 := by
      have hmul := two_pow_mul_oddPart (n := 2 ^ r)
      have hfac2 : (2 ^ r).factorization 2 = r := by
        rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
      rw [hfac2] at hmul
      exact Nat.mul_left_cancel (by positivity : 0 < 2 ^ r) (by simpa using hmul)
    have hcop : Nat.Coprime c.natAbs (oddPart (2 ^ r)) := by
      rw [hodd1]; exact Nat.coprime_one_right _
    exact even_base_unified_power_transfer_mem_A hm_even (by positivity) hm_euler hc_even hcop ht

theorem even_base_two_pow_transfer_infinite {c : ℤ} (r : ℕ)
    (hc_even : Even c) (hinf : (solutionSet c).Infinite) :
    (solutionSet (c ^ (2 ^ r))).Infinite := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simpa using hinf
  · have hc_ne1 : c ≠ 1 := by obtain ⟨s, hs⟩ := hc_even; omega
    have hcm_ne1 : c ^ (2 ^ r) ≠ 1 := by
      intro h1
      have h2dvd : (2 : ℤ) ∣ c ^ (2 ^ r) := by
        obtain ⟨s, hs⟩ := hc_even
        exact dvd_trans ⟨s, by omega⟩ (dvd_pow_self c (by positivity))
      rw [h1] at h2dvd; omega
    rw [solutionSet_eq_A hc_ne1] at hinf
    rw [solutionSet_eq_A hcm_ne1]
    have hf_inj : Set.InjOn (fun t => 2 ^ r * t) (A c) :=
      fun x _ y _ hxy => Nat.mul_left_cancel (by positivity) hxy
    refine (hinf.image hf_inj).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    exact even_base_two_pow_transfer_mem_A hc_even ht

/-! ## 4. Cycle 4 Unconditional Multiplicity Bounds (`2/3` of `ℤ`) -/

/-- Every even nonzero integer `k` has at least two distinct solutions `n > 1` in `A k`. -/
theorem even_ne_zero_exists_two_gt_one_mem_A {k : ℤ} (hk_even : Even k) (hk0 : k ≠ 0) :
    ∃ n₁ n₂ : ℕ, 1 < n₁ ∧ 1 < n₂ ∧ n₁ ≠ n₂ ∧ n₁ ∈ A k ∧ n₂ ∈ A k := by
  have h2_mem : 2 ∈ A k := two_mem_A_of_even (by obtain ⟨s, hs⟩ := hk_even; omega)
  have hk1 : k ≠ 1 := by obtain ⟨s, hs⟩ := hk_even; omega
  have hk3 : k ≠ 3 := by obtain ⟨s, hs⟩ := hk_even; omega
  by_cases hk6 : k = 6
  · subst hk6
    have h10669 : 10669 ∈ A 6 := by
      refine ⟨by decide, ?_⟩
      have hmod : (2 : ZMod 10669) ^ 10669 = 6 := by
        rw [show (10669 : ℕ) = 100 * 106 + 69 by decide, pow_add, pow_mul]
        decide
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]
      change (2 : ZMod 10669) ^ 10669 - 6 = 0
      rw [hmod, sub_self]
    exact ⟨2, 10669, by decide, by decide, by decide, h2_mem, h10669⟩
  · have hne : A k ∩ { n : ℕ | omegaO n = 1 } ≠ ∅ := by
      intro hempty
      rcases (A_inter_omegaO_eq_one_empty_remaining_iff hk0 hk1).mp hempty with rfl | rfl
      · exact hk3 rfl
      · exact hk6 rfl
    obtain ⟨n₂, hn₂, hw1⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hn₂_ne2 : n₂ ≠ 2 := by
      rintro rfl
      change omegaO 2 = 1 at hw1
      rw [show (2 : ℕ) = 2 ^ 1 by decide, omegaO_two_pow] at hw1
      omega
    have hn₂_gt1 : 1 < n₂ := by
      by_contra hle
      have hn₂_eq1 : n₂ = 1 := by have := hn₂.1; omega
      change omegaO n₂ = 1 at hw1
      rw [hn₂_eq1] at hw1
      simp [omegaO, oddPrimeSupport] at hw1
    exact ⟨2, n₂, by decide, hn₂_gt1, hn₂_ne2.symm, h2_mem, hn₂⟩

/-- Every integer `k ≡ 5 [ZMOD 6]` (i.e. `k % 6 = 5`) has at least two distinct solutions `n > 1`
in `A k`. Together with `even_ne_zero_exists_two_gt_one_mem_A`, this covers `2/3` of all integers. -/
theorem mod_six_eq_five_exists_two_gt_one_mem_A {k : ℤ} (hk6 : k % 6 = 5) :
    ∃ n₁ n₂ : ℕ, 1 < n₁ ∧ 1 < n₂ ∧ n₁ ≠ n₂ ∧ n₁ ∈ A k ∧ n₂ ∈ A k := by
  have h3_dvd : (3 : ℤ) ∣ 2 - k := by omega
  have h3_mem : 3 ∈ A k := (prime_mem_A_iff Nat.prime_three).mpr h3_dvd
  by_cases hk5 : k = 5
  · subst hk5
    have h19147 : 19147 ∈ A 5 := by
      refine ⟨by decide, ?_⟩
      have hmod : (2 : ZMod 19147) ^ 19147 = 5 := by
        rw [show (19147 : ℕ) = 200 * 95 + 147 by decide, pow_add, pow_mul]
        decide
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]
      change (2 : ZMod 19147) ^ 19147 - 5 = 0
      rw [hmod, sub_self]
    exact ⟨3, 19147, by decide, by decide, by decide, h3_mem, h19147⟩
  by_cases hk11 : k = 11
  · subst hk11
    have h262279 : 262279 ∈ A 11 := by
      refine ⟨by decide, ?_⟩
      have hmod : (2 : ZMod 262279) ^ 262279 = 11 := by
        rw [show (262279 : ℕ) = 200 * (200 * 6 + 111) + 79 by decide,
          pow_add, pow_mul, pow_add, pow_mul]
        decide
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]
      change (2 : ZMod 262279) ^ 262279 - 11 = 0
      rw [hmod, sub_self]
    exact ⟨3, 262279, by decide, by decide, by decide, h3_mem, h262279⟩
  have hne0 : (8 : ℤ) - k ≠ 0 := by omega
  -- Since `8 - k ≡ 3 (mod 6)`, `8 - k` is odd and divisible by 3.
  -- Check whether `(8 - k).natAbs` has an odd prime factor `q ≠ 3`:
  by_cases hex_q : ∃ q : ℕ, q.Prime ∧ q ≠ 3 ∧ q ∣ ((8 : ℤ) - k).natAbs
  · obtain ⟨q, hq, hq3, hqdvd⟩ := hex_q
    have hq2 : q ≠ 2 := by
      rintro rfl
      have h2z : (2 : ℤ) ∣ 8 - k := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hqdvd)
      omega
    have hq_2_3 : (q : ℤ) ∣ (2 : ℤ) ^ 3 - k :=
      Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hqdvd)
    have hq_3q : (q : ℤ) ∣ (2 : ℤ) ^ (3 * q) - k := by
      have : Fact q.Prime := ⟨hq⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      have h23 : (2 : ZMod q) ^ 3 = (k : ZMod q) := by
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd ((2 : ℤ) ^ 3 - k) q).2 hq_2_3
        rw [Int.cast_sub, Int.cast_pow, Int.cast_ofNat] at hz
        exact sub_eq_zero.mp hz
      rw [mul_comm 3 q, pow_mul, ZMod.pow_card, h23, sub_self]
    have hq_odd : Odd q := hq.odd_of_ne_two hq2
    have h3_kq : (3 : ℤ) ∣ k ^ q - k := (ZMod.intCast_zmod_eq_zero_iff_dvd (k ^ q - k) 3).1 (by
      have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel hq.one_le
      have hq_even : Even (q - 1) := by obtain ⟨t, ht⟩ := hq_odd; exact ⟨t, by omega⟩
      obtain ⟨s, hs⟩ := hq_even
      have h2k_3 : (k : ZMod 3) = (2 : ZMod 3) := by
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 h3_dvd
        push_cast at hz; exact (sub_eq_zero.mp hz).symm
      push_cast
      conv_lhs => lhs; rw [← hq1, pow_succ, hs, ← two_mul, pow_mul]
      rw [h2k_3]
      have h22 : (2 : ZMod 3) ^ 2 = 1 := by decide
      rw [h22, one_pow, one_mul]
      decide)
    have h3q_mem : 3 * q ∈ A k := by
      have hcop : Nat.Coprime 3 q := (Nat.coprime_primes Nat.prime_three hq).mpr hq3.symm
      refine (adjoin_coprime_iff h3_mem hq.pos hcop).mpr ⟨?_, hq_3q⟩
      exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr h3_kq)
    have h3q_gt3 : 3 < 3 * q := by
      have := hq.two_le
      omega
    exact ⟨3, 3 * q, by decide, by omega, by omega, h3_mem, h3q_mem⟩
  · -- Only prime factor of `|8 - k|` is `3`: since `k ≠ 5, 11`, `9 ∣ 8 - k`, giving `9 ∈ A k`.
    push Not at hex_q
    have h9_dvd : (9 : ℤ) ∣ 8 - k := by
      have hpf_sub : ((8 : ℤ) - k).natAbs.primeFactors ⊆ {3} := by
        intro q hq
        have hpr := Nat.prime_of_mem_primeFactors hq
        have hqd := Nat.dvd_of_mem_primeFactors hq
        by_contra hne3
        rw [Finset.mem_singleton] at hne3
        exact hex_q q hpr hne3 hqd
      have h3_dvd_abs : 3 ∣ ((8 : ℤ) - k).natAbs := by
        have : (3 : ℤ) ∣ 8 - k := by omega
        exact Int.natCast_dvd.mp (by simpa using this)
      have h3_mem_pf : 3 ∈ ((8 : ℤ) - k).natAbs.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3_dvd_abs, Int.natAbs_ne_zero.mpr hne0⟩
      have hpf_eq : ((8 : ℤ) - k).natAbs.primeFactors = {3} :=
        Finset.Subset.antisymm hpf_sub (Finset.singleton_subset_iff.mpr h3_mem_pf)
      have hprod := Nat.prod_primeFactors_pow_factorization (Int.natAbs_ne_zero.mpr hne0)
      rw [hpf_eq, Finset.prod_singleton] at hprod
      have he_ge2 : 2 ≤ ((8 : ℤ) - k).natAbs.factorization 3 := by
        by_contra hlt
        have he1 : 1 ≤ ((8 : ℤ) - k).natAbs.factorization 3 :=
          Nat.Prime.factorization_pos_of_dvd Nat.prime_three
            (Int.natAbs_ne_zero.mpr hne0) h3_dvd_abs
        have he_eq1 : ((8 : ℤ) - k).natAbs.factorization 3 = 1 := by omega
        rw [he_eq1, pow_one] at hprod
        rcases Int.natAbs_eq (8 - k) with h | h <;> omega
      have h9_nat : 9 ∣ ((8 : ℤ) - k).natAbs := by
        rw [hprod]
        exact (show 3 ^ 2 ∣ 3 ^ ((8 : ℤ) - k).natAbs.factorization 3 from
          Nat.pow_dvd_pow 3 he_ge2)
      exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h9_nat)
    have h9_mem : 9 ∈ A k := by
      have hk_sq : (9 : ℤ) ∣ k ^ 2 - 1 := by
        obtain ⟨t, ht⟩ := h9_dvd
        have hk_eq : k = 8 - 9 * t := by omega
        rw [hk_eq]
        refine ⟨9 * t ^ 2 - 16 * t + 7, by ring⟩
      have h1_9 : ((3 ^ 2 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (1 * 3 ^ 2) - k :=
        (odd_prime_pow_dvd_two_pow_mul_sub_iff Nat.prime_three (by decide) (by decide : 1 ≤ 2)).mpr
          ⟨by simpa using h3_dvd, by simpa using hk_sq⟩
      exact ⟨by decide, by simpa using h1_9⟩
    exact ⟨3, 9, by decide, by decide, by decide, h3_mem, h9_mem⟩

end ProofGen.Erdos479
