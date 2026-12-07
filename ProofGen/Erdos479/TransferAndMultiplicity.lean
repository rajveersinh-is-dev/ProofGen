module

public import ProofGen.Erdos479.SubclassClassification
public import ProofGen.Erdos479.MultiPrimeExtensions

/-!
# Erdős Problem 479: Phase 5 — Exact Power-Transfer & Density-1 / Gap Multiplicity

This module formalizes the Phase 5 Research Group F theorems:

1. **Exact Power-Transfer Criterion (F1):**
   - `modEq_pow_prime_pow_from_ge`: lifting `a ≡ y [ZMOD p^b]` (`b ≥ 1`) to
     `a^(p^e) ≡ y^(p^e) [ZMOD p^(b+e)]`.
   - `exact_power_transfer_zero_iff`: for `t ∈ A 0` and `1 ≤ m`,
     `m * t ∈ A (0 ^ m) ↔ ∃ r, m = 2 ^ r`.
   - `exact_power_transfer_mem_A_iff`: for `c ≠ 0`, `t ∈ A c`, `1 ≤ m`, exact iff for
     `m * t ∈ A (c ^ m)` in terms of `Even c` (when `2 ∣ m`) and
     `orderOf ((2 : ZMod p)^t * (c : ZMod p)⁻¹) ∣ m` for odd primes `p ∣ m`.
   - `power_transfer_infinite_of_infinite_A` and `power_transfer_multiplicity_of_pairs`:
     infinitude and pair multiplicity transfer from `A c` to `A (c ^ m)`.
2. **Density-1 Multiplicity `≥ 2` in `A(k) ∩ {n > 1}` (F2):**
   - `primeFactors_two_sub_subset_A_gt_one`: every prime factor of `|2 - k|` lies in `A k ∩ {n > 1}`.
   - `exists_two_gt_one_mem_A_of_not_isPrimePow`: non-prime-power `|2 - k|` gives `n₁ ≠ n₂ > 1` in `A k`.
   - `density_one_exists_two_gt_one_mem_A`: outside `k = 1`, `k = 3`, and the density-0 prime-power
     gap `k % 6 ∈ {1, 3} ∧ IsPrimePow (2 - k).natAbs`, there exist `n₁ ≠ n₂ > 1` in `A k`.
3. **Infinite Composite Multiplicity Families Inside the Prime-Power Gap (F3):**
   - `two_prime_add_prime_pow_mem_A`: exact criterion for `p * q ∈ A (2 + p ^ r)`.
   - `crt_prime_pair_gap_family_mem_A`: general `(p, q)` AP family inside `|2 - k| = p ^ e`.
   - `eighty_five_mem_A_two_add_five_pow` (`85 ∈ A (2 + 5 ^ m)` for `m % 16 = 4`) and
     `two_hundred_seventeen_mem_A_two_add_seven_pow` (`217 ∈ A (2 + 7 ^ m)` for `m % 15 = 3`).
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. Exact Power-Transfer Criterion (F1) -/

private lemma modEq_pow_prime_of_modEq_pow {p b : ℕ} (hp : p.Prime) (hb : 1 ≤ b)
    {a y : ℤ} (h : a ≡ y [ZMOD ((p ^ b : ℕ) : ℤ)]) :
    a ^ p ≡ y ^ p [ZMOD ((p ^ (b + 1) : ℕ) : ℤ)] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  obtain ⟨q, hq⟩ := h
  have hs : a = y + ((p ^ b : ℕ) : ℤ) * (-q) := by linarith
  rw [hs, add_pow, Finset.sum_range_succ]
  simp only [pow_zero, mul_one, Nat.choose_self, Nat.cast_one, Nat.sub_self]
  have hsub : y ^ p - (∑ i ∈ Finset.range p,
      y ^ i * (((p ^ b : ℕ) : ℤ) * (-q)) ^ (p - i) * ↑(p.choose i) + y ^ p) =
      -(∑ i ∈ Finset.range p,
        y ^ i * (((p ^ b : ℕ) : ℤ) * (-q)) ^ (p - i) * ↑(p.choose i)) := by ring
  rw [hsub]
  refine dvd_neg.mpr (Finset.dvd_sum fun i hi => ?_)
  have hip : i < p := Finset.mem_range.mp hi
  by_cases hi0 : i = 0
  · subst hi0
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      mul_pow]
    refine dvd_mul_of_dvd_left ?_ _
    have hpow_le : b + 1 ≤ b * p := by
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith
    rw [← Nat.cast_pow]
    exact Int.natCast_dvd_natCast.mpr (by simpa [← pow_mul] using Nat.pow_dvd_pow p hpow_le)
  · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
    have hch : p ∣ p.choose i := hp.dvd_choose_self hi_pos.ne' hip
    have h1pi : 1 ≤ p - i := by omega
    have hdvd_p : ((p : ℕ) : ℤ) ∣ ↑(p.choose i) := Int.natCast_dvd_natCast.mpr hch
    have hdvd_pb : ((p ^ b : ℕ) : ℤ) ∣ (((p ^ b : ℕ) : ℤ) * (-q)) ^ (p - i) := by
      rw [mul_pow]
      refine dvd_mul_of_dvd_left ?_ _
      rw [← Nat.cast_pow]
      exact Int.natCast_dvd_natCast.mpr (by rw [← pow_mul]; exact Nat.pow_dvd_pow p (by nlinarith))
    have hterm_dvd : ((p ^ (b + 1) : ℕ) : ℤ) ∣
        (((p ^ b : ℕ) : ℤ) * (-q)) ^ (p - i) * ↑(p.choose i) := by
      rw [pow_succ, Nat.cast_mul]
      exact mul_dvd_mul hdvd_pb hdvd_p
    have hreord : y ^ i * (((p ^ b : ℕ) : ℤ) * (-q)) ^ (p - i) * ↑(p.choose i) =
        y ^ i * ((((p ^ b : ℕ) : ℤ) * (-q)) ^ (p - i) * ↑(p.choose i)) := by ring
    rw [hreord]
    exact dvd_mul_of_dvd_right hterm_dvd _

/-- Lifting congruence modulo `p^b` (`b ≥ 1`) to `p^(b + e)` by raising to `p^e`. -/
theorem modEq_pow_prime_pow_from_ge {p b : ℕ} (hp : p.Prime) (hb : 1 ≤ b)
    {a y : ℤ} (h : a ≡ y [ZMOD ((p ^ b : ℕ) : ℤ)]) :
    ∀ e : ℕ, a ^ (p ^ e) ≡ y ^ (p ^ e) [ZMOD ((p ^ (b + e) : ℕ) : ℤ)]
  | 0 => by simpa using h
  | e + 1 => by
    have ih := modEq_pow_prime_pow_from_ge hp hb h e
    have hstep := modEq_pow_prime_of_modEq_pow hp (by omega : 1 ≤ b + e) ih
    simpa [pow_succ, pow_mul, Nat.add_assoc] using hstep

private lemma int_dvd_prod_primeFactors {n : ℕ} (hn : 0 < n) {X : ℤ}
    (hall : ∀ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℤ) ∣ X) :
    (n : ℤ) ∣ X := by
  have hprod_dvd : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, ((p ^ n.factorization p : ℕ) : ℤ) ∣ X) →
      ((∏ p ∈ P, p ^ n.factorization p : ℕ) : ℤ) ∣ X := by
    intro P
    induction P using Finset.induction_on with
    | empty => intro _ _; simp
    | @insert r s hrs ih =>
      intro hPr hP
      have hr := hPr r (Finset.mem_insert_self r s)
      have hs : ∀ p ∈ s, p.Prime := fun p hp => hPr p (Finset.mem_insert_of_mem hp)
      have hcop : Nat.Coprime (r ^ n.factorization r) (∏ p ∈ s, p ^ n.factorization p) := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hne : r ≠ p := by rintro rfl; exact hrs hp
        exact ((Nat.coprime_primes hr (hs p hp)).mpr hne).pow _ _
      rw [Finset.prod_insert hrs, Nat.cast_mul]
      exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd
        (hP r (Finset.mem_insert_self r s))
        (ih hs fun p hp => hP p (Finset.mem_insert_of_mem hp))
  have hneq := Nat.prod_primeFactors_pow_factorization hn.ne'
  conv_lhs => rw [hneq]
  exact hprod_dvd n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) hall

/-- Zero-base power transfer: for `t ∈ A 0` and `1 ≤ m`, `m * t ∈ A (0 ^ m) ↔ ∃ r, m = 2 ^ r`. -/
theorem exact_power_transfer_zero_iff {t m : ℕ} (ht : t ∈ A 0) (hm : 1 ≤ m) :
    m * t ∈ A ((0 : ℤ) ^ m) ↔ ∃ r : ℕ, m = 2 ^ r := by
  have hm0 : (0 : ℤ) ^ m = 0 := zero_pow (by omega : m ≠ 0)
  rw [hm0]
  have h2_mem : ∀ n : ℕ, n ∈ A 0 ↔ ∃ e : ℕ, n = 2 ^ e := by
    intro n
    constructor
    · rintro ⟨hn0, hdvd⟩
      rw [sub_zero] at hdvd
      have hnat : n ∣ 2 ^ n := Int.natCast_dvd.mp (by simpa using hdvd)
      obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hnat
      exact ⟨e, he⟩
    · rintro ⟨e, rfl⟩
      refine ⟨by positivity, ?_⟩
      rw [sub_zero]
      exact Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 Nat.lt_two_pow_self.le)
  rw [h2_mem (m * t)]
  obtain ⟨et, het⟩ := (h2_mem t).mp ht
  constructor
  · rintro ⟨e, he⟩
    have hm_dvd : m ∣ 2 ^ e := ⟨t, by rw [he]⟩
    obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hm_dvd
    exact ⟨r, hr⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r + et, by rw [het, pow_add]⟩

private lemma zmod_pow_prime_pow {p : ℕ} (hp : p.Prime) (z : ZMod p) :
    ∀ r : ℕ, z ^ (p ^ r) = z
  | 0 => by simp
  | r + 1 => by
    have : Fact p.Prime := ⟨hp⟩
    rw [pow_succ, pow_mul, ZMod.pow_card, zmod_pow_prime_pow hp z r]

private lemma add_exp_le_mul_vc {a r m vc : ℕ} (hm : 0 < m) (_hr : 1 ≤ r) (hrm : 2 ^ r ∣ m)
    (hvc1 : 1 ≤ vc) (hvca : a ≤ vc) : a + r ≤ m * vc := by
  have h2r_le : 2 ^ r ≤ m := Nat.le_of_dvd hm hrm
  have hr1_le : r + 1 ≤ 2 ^ r := Nat.lt_two_pow_self
  by_cases ha0 : a = 0
  · subst ha0
    have h1 : r ≤ m := by omega
    calc 0 + r = r := zero_add r
      _ ≤ m := h1
      _ = m * 1 := (mul_one m).symm
      _ ≤ m * vc := Nat.mul_le_mul_left m hvc1
  · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
    have hmul : (r + 1) * a ≤ m * vc := Nat.mul_le_mul (by omega) hvca
    have ha_plus : a + r ≤ (r + 1) * a := by
      have : r ≤ r * a := Nat.le_mul_of_pos_right r ha1
      nlinarith
    exact le_trans ha_plus hmul

/-- **Exact Power-Transfer IFF (Group F):**
For `c ≠ 0`, `t ∈ A c`, and `1 ≤ m`:
`m * t ∈ A (c ^ m)` holds iff
1) `2 ∣ m → Even c`, and
2) for every odd prime `p ∣ m`, `¬ (p : ℤ) ∣ c` and `orderOf ((2 : ZMod p) ^ t * (c : ZMod p)⁻¹) ∣ m`. -/
theorem exact_power_transfer_mem_A_iff {c : ℤ} (hc0 : c ≠ 0) {t m : ℕ}
    (ht : t ∈ A c) (hm : 1 ≤ m) :
    m * t ∈ A (c ^ m) ↔
      (2 ∣ m → Even c) ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ m →
        ¬ (p : ℤ) ∣ c ∧ orderOf ((2 : ZMod p) ^ t * (c : ZMod p)⁻¹) ∣ m := by
  constructor
  · intro hmt
    refine ⟨?_, ?_⟩
    · intro h2m
      have h2_mt : (2 : ℤ) ∣ (2 : ℤ) ^ (m * t) - c ^ m :=
        (Int.natCast_dvd_natCast.mpr (h2m.trans (dvd_mul_right m t))).trans hmt.2
      have hmt_pos : 1 ≤ m * t := Nat.mul_pos hm ht.1
      have h2_pow : (2 : ℤ) ∣ (2 : ℤ) ^ (m * t) := dvd_pow_self 2 (by omega : m * t ≠ 0)
      have h2_cm : (2 : ℤ) ∣ c ^ m := (dvd_sub_right h2_pow).mp h2_mt
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hzc : (c : ZMod 2) ^ m = 0 := by
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (c ^ m) 2).2 h2_cm
      have hc2 : (c : ZMod 2) = 0 := eq_zero_of_pow_eq_zero hzc
      have h2c : (2 : ℤ) ∣ c := (ZMod.intCast_zmod_eq_zero_iff_dvd c 2).1 hc2
      obtain ⟨q, hq⟩ := h2c
      exact ⟨q, by omega⟩
    · intro p hp hp2 hpm
      have : Fact p.Prime := ⟨hp⟩
      have hp_dvd : (p : ℤ) ∣ (2 : ℤ) ^ (m * t) - c ^ m :=
        (Int.natCast_dvd_natCast.mpr (hpm.trans (dvd_mul_right m t))).trans hmt.2
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hp_dvd
      push_cast at hz
      have heq_p : (2 : ZMod p) ^ (m * t) = (c : ZMod p) ^ m := sub_eq_zero.mp hz
      have h2ne0 : (2 : ZMod p) ≠ 0 := fun h0 => hp2 (by
        have := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h0)
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
      have hpc : ¬ (p : ℤ) ∣ c := by
        intro hpc
        have hcz : (c : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).2 hpc
        rw [hcz, zero_pow (by omega : m ≠ 0)] at heq_p
        exact pow_ne_zero (m * t) h2ne0 heq_p
      refine ⟨hpc, ?_⟩
      have hcne0 : (c : ZMod p) ≠ 0 := fun h0 =>
        hpc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).1 h0)
      rw [orderOf_dvd_iff_pow_eq_one, mul_pow, ← pow_mul, mul_comm t m, heq_p,
        ← mul_pow, mul_inv_cancel₀ hcne0, one_pow]
  · rintro ⟨h2c, hodd⟩
    refine ⟨Nat.mul_pos hm ht.1, ?_⟩
    refine int_dvd_prod_primeFactors (Nat.mul_pos hm ht.1) fun q hq_pf => ?_
    have hq := Nat.prime_of_mem_primeFactors hq_pf
    let a := t.factorization q
    let r := m.factorization q
    have hfac : (m * t).factorization q = r + a := by
      rw [Nat.factorization_mul (by omega : m ≠ 0) ht.1.ne', Finsupp.add_apply]
    rw [hfac]
    by_cases hq2 : q = 2
    · subst hq2
      rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
      · rw [hr0, zero_add]
        have ha_dvd : 2 ^ a ∣ t := Nat.ordProj_dvd t 2
        have h2a_t : ((2 ^ a : ℕ) : ℤ) ∣ (2 : ℤ) ^ t - c :=
          (Int.natCast_dvd_natCast.mpr ha_dvd).trans ht.2
        have hmod : (2 : ℤ) ^ t ≡ c [ZMOD ((2 ^ a : ℕ) : ℤ)] := (Int.modEq_iff_dvd.mpr h2a_t).symm
        have hpow := hmod.pow m
        rw [← pow_mul, mul_comm t m] at hpow
        exact hpow.symm.dvd
      · have h2r_dvd_m : 2 ^ r ∣ m := Nat.ordProj_dvd m 2
        have h2m : 2 ∣ m := (Nat.pow_dvd_pow 2 hr_pos).trans h2r_dvd_m
        obtain ⟨c1, hc1⟩ := h2c h2m
        have h2c_int : (2 : ℤ) ∣ c := ⟨c1, by omega⟩
        have hc_abs_pos : 0 < c.natAbs := Int.natAbs_pos.mpr hc0
        have h2_cabs : 2 ∣ c.natAbs := Int.natCast_dvd.mp (by simpa using h2c_int)
        let vc := c.natAbs.factorization 2
        have hvc1 : 1 ≤ vc := Nat.Prime.factorization_pos_of_dvd Nat.prime_two hc_abs_pos.ne' h2_cabs
        have hvca : a ≤ vc := by
          by_cases ha0 : a = 0
          · exact ha0 ▸ Nat.zero_le vc
          · have h2a_dvd_c : ((2 ^ a : ℕ) : ℤ) ∣ c :=
              two_pow_dvd_k_of_mem_A ht (Nat.ordProj_dvd t 2)
            have h2a_cabs : 2 ^ a ∣ c.natAbs := Int.natCast_dvd.mp (by simpa using h2a_dvd_c)
            exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hc_abs_pos.ne').mp h2a_cabs
        have hle_mvc : r + a ≤ m * vc := by
          have := add_exp_le_mul_vc hm hr_pos h2r_dvd_m hvc1 hvca
          omega
        have hvc_dvd_c : ((2 ^ vc : ℕ) : ℤ) ∣ c := by
          have := Nat.ordProj_dvd c.natAbs 2
          exact Int.natCast_dvd.mpr this
        have hra_dvd_cm : ((2 ^ (r + a) : ℕ) : ℤ) ∣ c ^ m := by
          have h1 : ((2 ^ (r + a) : ℕ) : ℤ) ∣ ((2 ^ (m * vc) : ℕ) : ℤ) :=
            Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 hle_mvc)
          have h2 : ((2 ^ (m * vc) : ℕ) : ℤ) ∣ c ^ m := by
            rw [mul_comm m vc, pow_mul, Nat.cast_pow]
            exact pow_dvd_pow_of_dvd hvc_dvd_c m
          exact h1.trans h2
        have hra_dvd_mt : 2 ^ (r + a) ∣ m * t := by
          rw [pow_add]
          exact mul_dvd_mul h2r_dvd_m (Nat.ordProj_dvd t 2)
        have hra_le_mt : r + a ≤ m * t :=
          Nat.lt_two_pow_self.le.trans (Nat.le_of_dvd (Nat.mul_pos hm ht.1) hra_dvd_mt)
        have hra_dvd_2mt : ((2 ^ (r + a) : ℕ) : ℤ) ∣ (2 : ℤ) ^ (m * t) := by
          have h2mt_cast : (2 : ℤ) ^ (m * t) = ((2 ^ (m * t) : ℕ) : ℤ) := by push_cast; rfl
          rw [h2mt_cast]
          exact Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 hra_le_mt)
        exact dvd_sub hra_dvd_2mt hra_dvd_cm
    · rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
      · rw [hr0, zero_add]
        have ha_dvd : q ^ a ∣ t := Nat.ordProj_dvd t q
        have hqa_t : ((q ^ a : ℕ) : ℤ) ∣ (2 : ℤ) ^ t - c :=
          (Int.natCast_dvd_natCast.mpr ha_dvd).trans ht.2
        have hmod : (2 : ℤ) ^ t ≡ c [ZMOD ((q ^ a : ℕ) : ℤ)] := (Int.modEq_iff_dvd.mpr hqa_t).symm
        have hpow := hmod.pow m
        rw [← pow_mul, mul_comm t m] at hpow
        exact hpow.symm.dvd
      · have hqr_m : q ^ r ∣ m := Nat.ordProj_dvd m q
        have hq_qr : q ∣ q ^ r := by simpa using Nat.pow_dvd_pow q hr_pos
        have hqm : q ∣ m := hq_qr.trans hqr_m
        obtain ⟨hqc, hord_m⟩ := hodd q hq hq2 hqm
        let u := m / q ^ r
        have hu_mul : q ^ r * u = m := Nat.mul_div_cancel' hqr_m
        have hu_pos : 0 < u := Nat.div_pos (Nat.le_of_dvd hm hqr_m) (pow_pos hq.pos r)
        by_cases ha0 : a = 0
        · rw [ha0, add_zero]
          have : Fact q.Prime := ⟨hq⟩
          have hc_ne0 : (c : ZMod q) ≠ 0 := fun h0 =>
            hqc ((ZMod.intCast_zmod_eq_zero_iff_dvd c q).1 h0)
          have hpow_m : ((2 : ZMod q) ^ t * (c : ZMod q)⁻¹) ^ m = 1 :=
            orderOf_dvd_iff_pow_eq_one.mp hord_m
          have hpow_u : ((2 : ZMod q) ^ t * (c : ZMod q)⁻¹) ^ u = 1 := by
            rw [← hu_mul, mul_comm (q ^ r) u, pow_mul] at hpow_m
            rwa [zmod_pow_prime_pow hq _ r] at hpow_m
          have h2ut_cu : (2 : ZMod q) ^ (u * t) = (c : ZMod q) ^ u := by
            have h1 := congrArg (· * (c : ZMod q) ^ u) hpow_u
            rw [← mul_pow, mul_assoc, inv_mul_cancel₀ hc_ne0, mul_one, one_mul, ← pow_mul,
              mul_comm t u] at h1
            exact h1
          have hmod_1 : (2 : ℤ) ^ (u * t) ≡ c ^ u [ZMOD ((q ^ 1 : ℕ) : ℤ)] := by
            rw [pow_one, Int.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast
            rw [h2ut_cu, sub_self]
          have hlift := modEq_pow_prime_pow_from_ge hq (by decide : 1 ≤ 1) hmod_1 r
          rw [← pow_mul, ← pow_mul, mul_comm (u * t) (q ^ r), ← mul_assoc, hu_mul,
            mul_comm u (q ^ r), hu_mul] at hlift
          have hmod_r : (2 : ℤ) ^ (m * t) ≡ c ^ m [ZMOD ((q ^ r : ℕ) : ℤ)] :=
            hlift.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow q (by omega : r ≤ 1 + r)))
          exact hmod_r.symm.dvd
        · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
          have hqa_t : ((q ^ a : ℕ) : ℤ) ∣ (2 : ℤ) ^ t - c :=
            (Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd t q)).trans ht.2
          have hmod_a : (2 : ℤ) ^ t ≡ c [ZMOD ((q ^ a : ℕ) : ℤ)] := (Int.modEq_iff_dvd.mpr hqa_t).symm
          have hmod_au : (2 : ℤ) ^ (u * t) ≡ c ^ u [ZMOD ((q ^ a : ℕ) : ℤ)] := by
            have h1 := hmod_a.pow u
            rwa [← pow_mul, mul_comm t u] at h1
          have hlift := modEq_pow_prime_pow_from_ge hq ha1 hmod_au r
          rw [← pow_mul, ← pow_mul, mul_comm (u * t) (q ^ r), ← mul_assoc, hu_mul,
            mul_comm u (q ^ r), hu_mul, add_comm a r] at hlift
          exact hlift.symm.dvd

/-- **Power-Transfer of Infinitude:** If `m ≥ 1`, `c ≠ 0` (`2 ∣ m → Even c`), and infinitely many
`t ∈ A c` satisfy the odd-prime order condition modulo every odd prime `p ∣ m`, then
`(A (c ^ m)).Infinite`. -/
theorem power_transfer_infinite_of_infinite_A {c : ℤ} (hc0 : c ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    (h2c : 2 ∣ m → Even c)
    (hinf : { t : ℕ | t ∈ A c ∧ ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ m →
      ¬ (p : ℤ) ∣ c ∧ orderOf ((2 : ZMod p) ^ t * (c : ZMod p)⁻¹) ∣ m }.Infinite) :
    (A (c ^ m)).Infinite := by
  have hinj : Function.Injective (fun t => m * t) := fun x y hxy =>
    Nat.mul_left_cancel hm hxy
  refine (hinf.image hinj.injOn).mono ?_
  rintro n ⟨t, ⟨ht, hodd⟩, rfl⟩
  exact (exact_power_transfer_mem_A_iff hc0 ht hm).mpr ⟨h2c, hodd⟩

/-- **Power-Transfer of Multiplicity Pairs:** Two distinct `t₁, t₂ ∈ A c` passing the exact
power-transfer conditions for `m ≥ 1` produce two distinct elements `m * t₁, m * t₂ ∈ A (c ^ m)`
both `> 1` when `1 < m * t₁` and `1 < m * t₂`. -/
theorem power_transfer_multiplicity_of_pairs {c : ℤ} (hc0 : c ≠ 0) {t₁ t₂ m : ℕ}
    (ht₁ : t₁ ∈ A c) (ht₂ : t₂ ∈ A c) (hne : t₁ ≠ t₂) (hm : 1 ≤ m)
    (h2c : 2 ∣ m → Even c)
    (hodd₁ : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ m →
      ¬ (p : ℤ) ∣ c ∧ orderOf ((2 : ZMod p) ^ t₁ * (c : ZMod p)⁻¹) ∣ m)
    (hodd₂ : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ m →
      ¬ (p : ℤ) ∣ c ∧ orderOf ((2 : ZMod p) ^ t₂ * (c : ZMod p)⁻¹) ∣ m) :
    m * t₁ ≠ m * t₂ ∧ m * t₁ ∈ A (c ^ m) ∧ m * t₂ ∈ A (c ^ m) :=
  ⟨fun h => hne (Nat.mul_left_cancel hm h),
    (exact_power_transfer_mem_A_iff hc0 ht₁ hm).mpr ⟨h2c, hodd₁⟩,
    (exact_power_transfer_mem_A_iff hc0 ht₂ hm).mpr ⟨h2c, hodd₂⟩⟩

/-! ## 2. Density-1 Multiplicity `≥ 2` in `A(k) ∩ {n > 1}` (F2) -/

/-- Every prime factor of `|2 - k|` satisfies `1 < p ∧ p ∈ A k`. -/
theorem primeFactors_two_sub_subset_A_gt_one (k : ℤ) :
    ∀ p ∈ (2 - k).natAbs.primeFactors, 1 < p ∧ p ∈ A k := by
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hpdvd : (p : ℤ) ∣ 2 - k := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
  exact ⟨hpr.one_lt, (prime_mem_A_iff hpr).mpr hpdvd⟩

/-- If `k ∉ {1, 2, 3}` and `|2 - k|` is NOT a prime power, then `A k` contains at least two
distinct integers `> 1`. -/
theorem exists_two_gt_one_mem_A_of_not_isPrimePow {k : ℤ}
    (hk1 : k ≠ 1) (hk2 : k ≠ 2) (hk3 : k ≠ 3) (hnp : ¬ IsPrimePow (2 - k).natAbs) :
    ∃ n₁ n₂ : ℕ, 1 < n₁ ∧ 1 < n₂ ∧ n₁ ≠ n₂ ∧ n₁ ∈ A k ∧ n₂ ∈ A k := by
  let m := (2 - k).natAbs
  have hm_ge2 : 2 ≤ m := by
    dsimp [m]
    rcases Int.natAbs_eq (2 - k) with h | h <;> omega
  have hcard : 2 ≤ m.primeFactors.card := by
    by_contra hlt
    have hle1 : m.primeFactors.card ≤ 1 := by omega
    rcases Nat.eq_zero_or_pos m.primeFactors.card with h0 | h1
    · have hemp : m.primeFactors = ∅ := Finset.card_eq_zero.mp h0
      have hm1 : m = 1 := by
        have hprod := Nat.prod_primeFactors_pow_factorization (by omega : m ≠ 0)
        rw [hemp, Finset.prod_empty] at hprod
        exact hprod
      omega
    · have hcard1 : m.primeFactors.card = 1 := by omega
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
      have hp_mem : p ∈ m.primeFactors := hp_eq ▸ Finset.mem_singleton_self p
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hfac_pos : 0 < m.factorization p :=
        Nat.Prime.factorization_pos_of_dvd hpr (by omega) (Nat.dvd_of_mem_primeFactors hp_mem)
      have hm_eq : m = p ^ m.factorization p := by
        have hprod := Nat.prod_primeFactors_pow_factorization (by omega : m ≠ 0)
        rw [hp_eq, Finset.prod_singleton] at hprod
        exact hprod
      exact hnp (by rw [show (2 - k).natAbs = m from rfl, hm_eq]; exact hpr.isPrimePow.pow hfac_pos.ne')
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨p, q, hpq, hS_eq⟩ := Finset.card_eq_two.mp hS_card
  have hpS : p ∈ S := hS_eq ▸ Finset.mem_insert_self p {q}
  have hqS : q ∈ S := hS_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
  obtain ⟨hp1, hpA⟩ := primeFactors_two_sub_subset_A_gt_one k p (hS_sub hpS)
  obtain ⟨hq1, hqA⟩ := primeFactors_two_sub_subset_A_gt_one k q (hS_sub hqS)
  exact ⟨p, q, hp1, hq1, hpq, hpA, hqA⟩

/-- **Density-1 Multiplicity Theorem (F2):**
For EVERY integer `k ≠ 1` and `k ≠ 3`, if `k` is NOT in the zero-density prime-power gap
`(k % 6 = 1 ∨ k % 6 = 3) ∧ IsPrimePow (2 - k).natAbs`, then `A k` contains at least two
distinct integers strictly greater than `1`. -/
theorem density_one_exists_two_gt_one_mem_A {k : ℤ}
    (hk1 : k ≠ 1) (hk3 : k ≠ 3)
    (hnot_gap : ¬ ((k % 6 = 1 ∨ k % 6 = 3) ∧ IsPrimePow (2 - k).natAbs)) :
    ∃ n₁ n₂ : ℕ, 1 < n₁ ∧ 1 < n₂ ∧ n₁ ≠ n₂ ∧ n₁ ∈ A k ∧ n₂ ∈ A k := by
  by_cases hk0 : k = 0
  · subst hk0
    exact ⟨2, 4, by decide, by decide, by decide,
      ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · by_cases hmod : k % 6 = 0 ∨ k % 6 = 2 ∨ k % 6 = 4
    · have hk_even : Even k := by
        have hdiv : 6 * (k / 6) + k % 6 = k := Int.mul_ediv_add_emod k 6
        rcases hmod with h | h | h
        · exact ⟨3 * (k / 6), by omega⟩
        · exact ⟨3 * (k / 6) + 1, by omega⟩
        · exact ⟨3 * (k / 6) + 2, by omega⟩
      exact even_ne_zero_exists_two_gt_one_mem_A hk_even hk0
    · by_cases h5 : k % 6 = 5
      · exact mod_six_eq_five_exists_two_gt_one_mem_A h5
      · have h13 : k % 6 = 1 ∨ k % 6 = 3 := by
          have := Int.emod_nonneg k (by decide : (6 : ℤ) ≠ 0)
          have := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 6)
          omega
        have hk2 : k ≠ 2 := by intro h2; subst h2; omega
        have hnp : ¬ IsPrimePow (2 - k).natAbs := fun hpp => hnot_gap ⟨h13, hpp⟩
        exact exists_two_gt_one_mem_A_of_not_isPrimePow hk1 hk2 hk3 hnp

/-! ## 3. Infinite Composite Families Inside the Prime-Power Gap (F3) -/

/-- Exact criterion for a two-prime product `p * q` to belong to `A (2 + p ^ r)` (`r ≥ 1`, `p ≠ q`). -/
theorem two_prime_add_prime_pow_mem_A {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hr : 1 ≤ r) :
    p * q ∈ A (2 + (p : ℤ) ^ r) ↔
      (2 : ZMod p) ^ q = 2 ∧ (2 : ZMod q) ^ p = (2 + (p : ℤ) ^ r : ZMod q) := by
  have hp_pos : 0 < p := hp.pos
  have hq_pos : 0 < q := hq.pos
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hp_mem : (p : ℤ) ∣ (2 : ℤ) ^ (p * q) - (2 + (p : ℤ) ^ r) ↔ (2 : ZMod p) ^ q = 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [pow_mul, ZMod.pow_card]
    have hpr0 : (p : ZMod p) ^ r = 0 := by
      have : (p : ZMod p) = 0 := by simp
      rw [this, zero_pow (by omega)]
    rw [hpr0, add_zero, sub_eq_zero]
  have hq_mem : (q : ℤ) ∣ (2 : ℤ) ^ (p * q) - (2 + (p : ℤ) ^ r) ↔
      (2 : ZMod q) ^ p = (2 + (p : ℤ) ^ r : ZMod q) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [mul_comm p q, pow_mul, ZMod.pow_card, sub_eq_zero]
  constructor
  · intro hA
    have hp_dvd : (p : ℤ) ∣ (2 : ℤ) ^ (p * q) - (2 + (p : ℤ) ^ r) :=
      (Int.natCast_dvd_natCast.mpr (dvd_mul_right p q)).trans hA.2
    have hq_dvd : (q : ℤ) ∣ (2 : ℤ) ^ (p * q) - (2 + (p : ℤ) ^ r) :=
      (Int.natCast_dvd_natCast.mpr (dvd_mul_left q p)).trans hA.2
    exact ⟨hp_mem.mp hp_dvd, hq_mem.mp hq_dvd⟩
  · rintro ⟨h2q, h2p⟩
    refine ⟨Nat.mul_pos hp_pos hq_pos, ?_⟩
    rw [Nat.cast_mul]
    exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd (hp_mem.mpr h2q) (hq_mem.mpr h2p)

/-- **General `(p, q)` Prime-Power-Gap AP Family (F3):**
If distinct primes `p ≠ q` satisfy `(2 : ZMod p) ^ q = 2` and `(p : ZMod q) ^ e₀ = (2 : ZMod q) ^ p - 2`
(`1 ≤ e₀`), then for ALL `t : ℕ`, taking `e := e₀ + (q - 1) * t` gives `p ≠ p * q`, both `> 1`, and
`{p, p * q} ⊆ A (2 + (p : ℤ) ^ e)` inside the prime-power gap `|2 - k| = p ^ e`. -/
theorem crt_prime_pair_gap_family_mem_A {p q e₀ : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (he₀ : 1 ≤ e₀) (h2p : (2 : ZMod p) ^ q = 2)
    (he_mod : (p : ZMod q) ^ e₀ = (2 : ZMod q) ^ p - 2) (t : ℕ) :
    let e := e₀ + (q - 1) * t
    1 < p ∧ 1 < p * q ∧ p ≠ p * q ∧ p ∈ A (2 + (p : ℤ) ^ e) ∧ p * q ∈ A (2 + (p : ℤ) ^ e) := by
  intro e
  have he : 1 ≤ e := le_trans he₀ (Nat.le_add_right e₀ _)
  have hp_mem : p ∈ A (2 + (p : ℤ) ^ e) := by
    refine (prime_mem_A_iff hp).mpr ?_
    rw [show (2 : ℤ) - (2 + (p : ℤ) ^ e) = -(p : ℤ) ^ e by ring]
    exact dvd_neg.mpr (dvd_pow_self _ (by omega : e ≠ 0))
  have h2q : (2 : ZMod q) ^ p = (2 + (p : ℤ) ^ e : ZMod q) := by
    have : Fact q.Prime := ⟨hq⟩
    have hp_ne0 : (p : ZMod q) ≠ 0 := fun h0 => hpq (by
      have := (ZMod.natCast_eq_zero_iff p q).1 (by simpa using h0)
      exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp this).symm)
    have hflt : (p : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hp_ne0
    push_cast
    rw [show e = e₀ + (q - 1) * t from rfl, pow_add, pow_mul, hflt, one_pow, mul_one, he_mod]
    ring
  have hpq_mem : p * q ∈ A (2 + (p : ℤ) ^ e) :=
    (two_prime_add_prime_pow_mem_A hp hq hpq he).mpr ⟨h2p, h2q⟩
  have h1pq : 1 < p * q := lt_of_lt_of_le hp.one_lt (Nat.le_mul_of_pos_right p hq.pos)
  have hne : p ≠ p * q := by
    intro h
    have h1 : p * 1 = p * q := by simpa using h
    have := Nat.mul_left_cancel hp.pos h1
    exact hq.ne_one this.symm
  exact ⟨hp.one_lt, h1pq, hne, hp_mem, hpq_mem⟩

/-- Infinite prime-power-gap composite family:
for ALL `m ≡ 4 [MOD 16]`, `85 ∈ A (2 + 5 ^ m)` (together with `5 ∈ A (2 + 5 ^ m)`). -/
theorem eighty_five_mem_A_two_add_five_pow {m : ℕ} (hm : m % 16 = 4) :
    5 ∈ A (2 + (5 : ℤ) ^ m) ∧ 85 ∈ A (2 + (5 : ℤ) ^ m) := by
  have hm1 : 1 ≤ m := by omega
  have h5 : 5 ∈ A (2 + (5 : ℤ) ^ m) := by
    refine (prime_mem_A_iff (by decide : Nat.Prime 5)).mpr ?_
    rw [show (2 : ℤ) - (2 + (5 : ℤ) ^ m) = -(5 : ℤ) ^ m by ring]
    exact dvd_neg.mpr (dvd_pow_self _ (by omega : m ≠ 0))
  have h85 : 85 ∈ A (2 + (5 : ℤ) ^ m) := by
    rw [show (85 : ℕ) = 5 * 17 by norm_num]
    refine (two_prime_add_prime_pow_mem_A (by decide) (by decide) (by decide) hm1).mpr ⟨?_, ?_⟩
    · decide
    · have h2 : (2 : ZMod 17) ^ 5 = (2 + (5 : ℤ) ^ 4 : ZMod 17) := by decide
      have h5_16 : (5 : ZMod 17) ^ 16 = 1 := by decide
      have hm_eq : m = 16 * (m / 16) + 4 := by omega
      push_cast
      rw [hm_eq, pow_add, pow_mul, h5_16, one_pow, one_mul]
      simpa using h2
  exact ⟨h5, h85⟩

/-- Second infinite prime-power-gap composite family:
for ALL `m ≡ 3 [MOD 15]`, `217 ∈ A (2 + 7 ^ m)` (together with `7 ∈ A (2 + 7 ^ m)`). -/
theorem two_hundred_seventeen_mem_A_two_add_seven_pow {m : ℕ} (hm : m % 15 = 3) :
    7 ∈ A (2 + (7 : ℤ) ^ m) ∧ 217 ∈ A (2 + (7 : ℤ) ^ m) := by
  have hm1 : 1 ≤ m := by omega
  have h7 : 7 ∈ A (2 + (7 : ℤ) ^ m) := by
    refine (prime_mem_A_iff (by decide : Nat.Prime 7)).mpr ?_
    rw [show (2 : ℤ) - (2 + (7 : ℤ) ^ m) = -(7 : ℤ) ^ m by ring]
    exact dvd_neg.mpr (dvd_pow_self _ (by omega : m ≠ 0))
  have h217 : 217 ∈ A (2 + (7 : ℤ) ^ m) := by
    rw [show (217 : ℕ) = 7 * 31 by norm_num]
    refine (two_prime_add_prime_pow_mem_A (by decide) (by decide) (by decide) hm1).mpr ⟨?_, ?_⟩
    · decide
    · have h2 : (2 : ZMod 31) ^ 7 = (2 + (7 : ℤ) ^ 3 : ZMod 31) := by decide
      have h7_15 : (7 : ZMod 31) ^ 15 = 1 := by decide
      have hm_eq : m = 15 * (m / 15) + 3 := by omega
      push_cast
      rw [hm_eq, pow_add, pow_mul, h7_15, one_pow, one_mul]
      simpa using h2
  exact ⟨h7, h217⟩

/-! ## 4. Phase 5 Analysis Additions: Density-1 `≥ 3`, Gap Criteria, and Transfers to `A (-c^m)` -/

/-- **Density-1 `≥ 3` via three prime factors of `|2 - k|` (unconditional pointwise form):**
if `(2 - k).natAbs` has at least three distinct prime factors, then `A k` contains at least
three pairwise distinct integers `> 1` (namely three prime factors of `|2 - k|`).

The complementary hypothesis class `(2 - k).natAbs.primeFactors.card ≤ 2` (i.e.
`|2 - k| = 1`, a prime power, or `p^a * q^b` with distinct primes `p ≠ q`) has natural
density `0` in `k` by the standard counting bound for integers with at most two distinct
prime factors; as in `density_one_exists_two_gt_one_mem_A`, the density assertion is the
informal gloss on the explicit exceptional class, not a formalized density measure.  The
hypothesis `3 ≤ card` is sufficient but not necessary for three solutions (e.g. `k = 12`
has `2, 4, 5 ∈ A 12` although `|(2 - 12)| = 10` has only two prime factors). -/
theorem exists_three_gt_one_mem_A_of_three_le_primeFactors_card {k : ℤ}
    (hcard : 3 ≤ (2 - k).natAbs.primeFactors.card) :
    ∃ n₁ n₂ n₃ : ℕ, 1 < n₁ ∧ 1 < n₂ ∧ 1 < n₃ ∧ n₁ ≠ n₂ ∧ n₁ ≠ n₃ ∧ n₂ ≠ n₃ ∧
      n₁ ∈ A k ∧ n₂ ∈ A k ∧ n₃ ∈ A k := by
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨x, y, z, hxy, hxz, hyz, hS_eq⟩ := Finset.card_eq_three.mp hS_card
  have hxS : x ∈ S := by rw [hS_eq]; simp
  have hyS : y ∈ S := by rw [hS_eq]; simp
  have hzS : z ∈ S := by rw [hS_eq]; simp
  obtain ⟨hx1, hxA⟩ := primeFactors_two_sub_subset_A_gt_one k x (hS_sub hxS)
  obtain ⟨hy1, hyA⟩ := primeFactors_two_sub_subset_A_gt_one k y (hS_sub hyS)
  obtain ⟨hz1, hzA⟩ := primeFactors_two_sub_subset_A_gt_one k z (hS_sub hzS)
  exact ⟨x, y, z, hx1, hy1, hz1, hxy, hxz, hyz, hxA, hyA, hzA⟩

/-- **Exact criterion for a prime square:** for an odd prime `ℓ` and ANY `k : ℤ`,
`ℓ ^ 2 ∈ A k` iff `2 ^ ℓ ≡ k [ZMOD ℓ ^ 2]`, because `2 ^ (ℓ ^ 2) ≡ 2 ^ ℓ [ZMOD ℓ ^ 2]`
by Euler (`ℓ ^ 2 - ℓ = φ (ℓ ^ 2)`).

In the prime-power gap `k = 2 ± ℓ ^ e` this becomes: if `e ≥ 2`, `ℓ ^ 2 ∈ A k` iff
`2 ^ ℓ ≡ 2 [ZMOD ℓ ^ 2]` iff `ℓ` is a Wieferich prime base `2`
(`ℓ ^ 2 ∣ 2 ^ (ℓ - 1) - 1`); if `e = 1`, iff `2 ^ ℓ ≡ 2 ± ℓ [ZMOD ℓ ^ 2]`, i.e. the
Wieferich quotient condition `(2 ^ (ℓ - 1) - 1) / ℓ ≡ ± 2 ^ (ℓ - 2) [MOD ℓ]`. -/
theorem prime_sq_mem_A_iff {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) {k : ℤ} :
    ℓ ^ 2 ∈ A k ↔ (2 : ℤ) ^ ℓ ≡ k [ZMOD ((ℓ ^ 2 : ℕ) : ℤ)] := by
  have hcop : Nat.Coprime 2 (ℓ ^ 2) := by
    refine Nat.Coprime.pow_right 2 ?_
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro h2ℓ
    exact hℓ2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hℓ).mp h2ℓ).symm
  have heul_nat : 2 ^ (ℓ * (ℓ - 1)) ≡ 1 [MOD ℓ ^ 2] := by
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime_pow hℓ (by norm_num : 1 ≤ 2)] at h
    simpa using h
  have hkey_nat : 2 ^ (ℓ ^ 2) ≡ 2 ^ ℓ [MOD ℓ ^ 2] := by
    have hexp : ℓ ^ 2 = ℓ + ℓ * (ℓ - 1) := by
      cases ℓ with
      | zero => simp
      | succ n => simp [pow_two]; ring
    nth_rewrite 2 [hexp]
    rw [pow_add]
    simpa using heul_nat.mul_left (2 ^ ℓ)
  have hkey : (2 : ℤ) ^ (ℓ ^ 2) ≡ (2 : ℤ) ^ ℓ [ZMOD ((ℓ ^ 2 : ℕ) : ℤ)] := by
    exact_mod_cast hkey_nat
  have hpos : 0 < ℓ ^ 2 := pow_pos hℓ.pos 2
  constructor
  · intro h
    have hmod : (2 : ℤ) ^ (ℓ ^ 2) ≡ k [ZMOD ((ℓ ^ 2 : ℕ) : ℤ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr h.2)
    exact hkey.symm.trans hmod
  · intro hmod
    refine ⟨hpos, ?_⟩
    have hmod2 : (2 : ℤ) ^ (ℓ ^ 2) ≡ k [ZMOD ((ℓ ^ 2 : ℕ) : ℤ)] := hkey.trans hmod
    exact (Int.modEq_iff_dvd.mp hmod2.symm)

/-- **Exact criterion for adjoining one new prime to a prime anchor (both signs):**
for distinct odd primes `ℓ ≠ q`, `(ℓ : ℤ) ∣ 2 - k` (so `ℓ ∈ A k`) and `(q : ℤ) ∣ 2 ^ ℓ - k`,
`ℓ * q ∈ A k` iff `orderOf (2 : ZMod ℓ) ∣ q - 1`.

In the gap `k = 2 ± ℓ ^ e`, the second hypothesis is `2 ^ ℓ ≡ 2 ± ℓ ^ e [ZMOD q]`, i.e.
`q ∣ 2 ^ ℓ - 2 ∓ ℓ ^ e`; so `ℓ * q` is a second solution iff `2 ^ ℓ - k` has a prime
divisor `q ≠ ℓ` with `orderOf (2 : ZMod ℓ) ∣ q - 1`.  (For the `+` sign this is the
criterion in `two_prime_add_prime_pow_mem_A`, with `(2 : ZMod ℓ) ^ q = 2` rewritten as
the order condition.) -/
theorem prime_mul_mem_A_iff_of_dvd {k : ℤ} {ℓ q : ℕ}
    (hℓ : ℓ.Prime) (hq : q.Prime) (hℓ2 : ℓ ≠ 2) (hℓq : ℓ ≠ q)
    (hℓdvd : (ℓ : ℤ) ∣ 2 - k) (hqdvd : (q : ℤ) ∣ (2 : ℤ) ^ ℓ - k) :
    ℓ * q ∈ A k ↔ orderOf (2 : ZMod ℓ) ∣ q - 1 := by
  have hℓmem : ℓ ∈ A k := (prime_mem_A_iff hℓ).mpr hℓdvd
  have hℓq_ndvd : ¬ q ∣ ℓ := fun h =>
    hℓq ((Nat.prime_dvd_prime_iff_eq hq hℓ).mp h).symm
  have hkℓ : (k : ZMod ℓ) = 2 := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 - k) ℓ).2 hℓdvd
    push_cast at hz
    exact (sub_eq_zero.mp hz).symm
  constructor
  · intro h
    have hℓ_dvd : (ℓ : ℤ) ∣ (2 : ℤ) ^ (ℓ * q) - k :=
      (Int.natCast_dvd_natCast.mpr (dvd_mul_right ℓ q)).trans h.2
    have hz : (2 : ZMod ℓ) ^ (ℓ * q) = (k : ZMod ℓ) := by
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).2 hℓ_dvd
      push_cast at h0
      exact sub_eq_zero.mp h0
    have : Fact ℓ.Prime := ⟨hℓ⟩
    rw [mul_comm ℓ q, pow_mul, ZMod.pow_card, hkℓ] at hz
    have h2ne0 : (2 : ZMod ℓ) ≠ 0 := fun h0 => hℓ2 (by
      have := (ZMod.natCast_eq_zero_iff 2 ℓ).1 (by simpa using h0)
      exact (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp this)
    have hpow1 : (2 : ZMod ℓ) ^ (q - 1) = 1 := by
      have heq : (2 : ZMod ℓ) ^ (q - 1) * 2 = 1 * 2 := by
        calc (2 : ZMod ℓ) ^ (q - 1) * 2 = (2 : ZMod ℓ) ^ q := by
              rw [← pow_succ, Nat.sub_add_cancel hq.one_le]
          _ = 2 := hz
          _ = 1 * 2 := by rw [one_mul]
      exact mul_right_cancel₀ h2ne0 heq
    exact orderOf_dvd_iff_pow_eq_one.mpr hpow1
  · intro hord
    have hk_pow : k ^ q ≡ k [ZMOD (ℓ : ℤ)] := by
      refine pow_modEq_self_of_orderOf_dvd hq.one_le ?_
      rw [hkℓ]
      exact hord
    exact adjoin_prime_of_dvd hℓmem hq hℓq_ndvd hqdvd hk_pow

/-- **Exact characterization of the Phase 5 prime-power gap:** the gap
`(k % 6 = 1 ∨ k % 6 = 3) ∧ IsPrimePow (2 - k).natAbs` holds iff
`k = 2 + ℓ ^ e` or `k = 2 - ℓ ^ e` for a prime `ℓ ∉ {2, 3}` (equivalently `ℓ ≥ 5`) and
`1 ≤ e`.  In particular every even `k` and every `k ≡ 5 [MOD 6]` lies outside the gap,
and inside the `2 ± ℓ ^ e` family exactly the cases `ℓ = 2` (even, outside, covered by
`even_ne_zero_exists_two_gt_one_mem_A`) and `ℓ = 3` (`k ≡ 5 [MOD 6]`, outside, covered by
`mod_six_eq_five_exists_two_gt_one_mem_A`) are outside; all `ℓ ≥ 5` are inside. -/
theorem prime_pow_gap_iff {k : ℤ} :
    ((k % 6 = 1 ∨ k % 6 = 3) ∧ IsPrimePow (2 - k).natAbs) ↔
      ∃ ℓ e : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧ ℓ ≠ 3 ∧ 1 ≤ e ∧
        (k = 2 + (ℓ : ℤ) ^ e ∨ k = 2 - (ℓ : ℤ) ^ e) := by
  constructor
  · rintro ⟨hkmod, hpp⟩
    obtain ⟨ℓ, e, hℓp, hepos, heeq⟩ := hpp
    have hℓ : ℓ.Prime := Nat.prime_iff.mpr hℓp
    have hcast : (((ℓ ^ e : ℕ)) : ℤ) = (ℓ : ℤ) ^ e := by push_cast; ring
    have hk_eq : k = 2 + (ℓ : ℤ) ^ e ∨ k = 2 - (ℓ : ℤ) ^ e := by
      rcases Int.natAbs_eq (2 - k) with h | h
      · right
        have h1 : ((ℓ ^ e : ℕ) : ℤ) = 2 - k := by rw [heeq]; omega
        rw [hcast] at h1
        omega
      · left
        have h1 : ((ℓ ^ e : ℕ) : ℤ) = -(2 - k) := by rw [heeq]; omega
        rw [hcast] at h1
        omega
    have hℓ2 : ℓ ≠ 2 := by
      intro hℓeq
      subst hℓeq
      have hdvd : (2 : ℤ) ∣ 2 - k := by
        have h2nat : 2 ∣ 2 ^ e := dvd_pow_self 2 hepos.ne'
        have : (2 : ℤ) ∣ ((2 ^ e : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr h2nat
        rw [heeq] at this
        exact Int.dvd_natAbs.mp this
      have heven : Even k := by
        have h2k : (2 : ℤ) ∣ k := by
          have := dvd_sub (dvd_refl (2 : ℤ)) hdvd
          simpa using this
        obtain ⟨t, ht⟩ := h2k
        exact ⟨t, by omega⟩
      obtain ⟨t, ht⟩ := heven
      rcases hkmod with h | h <;> omega
    have hℓ3 : ℓ ≠ 3 := by
      intro hℓeq
      subst hℓeq
      have hdvd : (3 : ℤ) ∣ 2 - k := by
        have h3nat : 3 ∣ 3 ^ e := dvd_pow_self 3 hepos.ne'
        have : (3 : ℤ) ∣ ((3 ^ e : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr h3nat
        rw [heeq] at this
        exact Int.dvd_natAbs.mp this
      obtain ⟨t, ht⟩ := hdvd
      rcases hkmod with h | h <;> omega
    exact ⟨ℓ, e, hℓ, hℓ2, hℓ3, hepos, hk_eq⟩
  · rintro ⟨ℓ, e, hℓ, hℓ2, hℓ3, he1, hk_eq⟩
    have hℓodd : ℓ % 2 = 1 := Nat.odd_iff.mp (hℓ.odd_of_ne_two hℓ2)
    have hℓnot3 : ¬ 3 ∣ ℓ := fun h =>
      hℓ3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hℓ).mp h).symm
    have hℓmod6 : ℓ % 6 = 1 ∨ ℓ % 6 = 5 := by
      have h3 : ℓ % 3 ≠ 0 := fun h => hℓnot3 (Nat.dvd_of_mod_eq_zero h)
      omega
    have hpowmod : ((ℓ : ℤ) ^ e) % 6 = 1 ∨ ((ℓ : ℤ) ^ e) % 6 = 5 := by
      have hℓint : (ℓ : ℤ) ≡ 1 [ZMOD (6 : ℤ)] ∨ (ℓ : ℤ) ≡ -1 [ZMOD (6 : ℤ)] := by
        rcases hℓmod6 with h | h
        · left
          show (ℓ : ℤ) % 6 = 1
          exact_mod_cast h
        · right
          show (ℓ : ℤ) % 6 = 5
          exact_mod_cast h
      rcases hℓint with h | h
      · have hpow : (ℓ : ℤ) ^ e ≡ 1 [ZMOD (6 : ℤ)] := by
          simpa using h.pow e
        left
        exact hpow
      · have hpow : (ℓ : ℤ) ^ e ≡ (-1 : ℤ) ^ e [ZMOD (6 : ℤ)] := h.pow e
        rcases neg_one_pow_eq_or ℤ e with he | he
        · left
          rw [he] at hpow
          exact hpow
        · right
          rw [he] at hpow
          exact hpow
    have hnat : (2 - k).natAbs = ℓ ^ e := by
      rcases hk_eq with hk | hk
      · have h1 : (2 : ℤ) - k = -((ℓ ^ e : ℕ) : ℤ) := by rw [hk]; push_cast; ring
        rw [h1]
        simp
      · have h1 : (2 : ℤ) - k = ((ℓ ^ e : ℕ) : ℤ) := by rw [hk]; push_cast; ring
        rw [h1]
        simp
    have hpp : IsPrimePow (2 - k).natAbs := by
      rw [hnat]
      exact ⟨ℓ, e, Nat.prime_iff.mp hℓ, he1, rfl⟩
    refine ⟨?_, hpp⟩
    rcases hk_eq with hk | hk <;> rcases hpowmod with h | h <;> omega

/-- **Exact odd prime-power transfer specialization:** for `c ≠ 0`, `t ∈ A c`, an odd
prime `p`, and `r ≥ 1`, `p ^ r * t ∈ A (c ^ (p ^ r))` iff `(p : ℤ) ∣ 2 ^ t - c`.
This sharpens `odd_prime_pow_transfer_mem_A` (whose hypothesis `p ∣ t` is sufficient but
not necessary: e.g. `t = 1`, `c = 7`, `p = 5` transfers although `5 ∤ 1`): in
`exact_power_transfer_mem_A_iff` the order of `2 ^ t * c ⁻¹` in `ZMod p` divides both
`p ^ r` and `p - 1`, hence is `1`. -/
theorem prime_pow_mul_mem_A_iff_dvd_sub {c : ℤ} (hc0 : c ≠ 0) {t p r : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hr : 1 ≤ r) (ht : t ∈ A c) :
    p ^ r * t ∈ A (c ^ (p ^ r)) ↔ (p : ℤ) ∣ (2 : ℤ) ^ t - c := by
  have hexact := exact_power_transfer_mem_A_iff hc0 ht (pow_pos hp.pos r)
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := fun h0 => hp2 (by
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h0)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  constructor
  · intro hmt
    obtain ⟨-, hodd⟩ := hexact.mp hmt
    obtain ⟨hpc_not, hord⟩ := hodd p hp hp2 (dvd_pow_self p (by omega : r ≠ 0))
    have hcne : (c : ZMod p) ≠ 0 := fun h0 =>
      hpc_not ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).1 h0)
    have hune : (2 : ZMod p) ^ t * (c : ZMod p)⁻¹ ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ h2ne) (inv_ne_zero hcne)
    have hord_dvd_pm1 : orderOf ((2 : ZMod p) ^ t * (c : ZMod p)⁻¹) ∣ p - 1 :=
      ZMod.orderOf_dvd_card_sub_one hune
    have hcop_p : Nat.Coprime p (p - 1) := by
      have hp2le := hp.two_le
      rw [hp.coprime_iff_not_dvd]
      intro h
      have := Nat.le_of_dvd (by omega) h
      omega
    have hcop : Nat.Coprime (p ^ r) (p - 1) := hcop_p.pow_left r
    have hord1 : orderOf ((2 : ZMod p) ^ t * (c : ZMod p)⁻¹) = 1 := by
      have hdvd : orderOf ((2 : ZMod p) ^ t * (c : ZMod p)⁻¹) ∣ Nat.gcd (p ^ r) (p - 1) :=
        Nat.dvd_gcd hord hord_dvd_pm1
      rw [hcop] at hdvd
      exact Nat.dvd_one.mp hdvd
    have hu1 : (2 : ZMod p) ^ t * (c : ZMod p)⁻¹ = 1 := by
      have h := pow_orderOf_eq_one ((2 : ZMod p) ^ t * (c : ZMod p)⁻¹)
      rwa [hord1, pow_one] at h
    have h2t_eq : (2 : ZMod p) ^ t = (c : ZMod p) := by
      calc (2 : ZMod p) ^ t = ((2 : ZMod p) ^ t * (c : ZMod p)⁻¹) * (c : ZMod p) := by
            rw [mul_assoc, inv_mul_cancel₀ hcne, mul_one]
        _ = 1 * (c : ZMod p) := by rw [hu1]
        _ = (c : ZMod p) := one_mul _
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [h2t_eq, sub_self]
  · intro hdvd
    have hpc_not : ¬ (p : ℤ) ∣ c := by
      intro hpc
      have hp2t : (p : ℤ) ∣ (2 : ℤ) ^ t := by
        have := dvd_add hdvd hpc
        simpa using this
      have hp2nat : p ∣ 2 ^ t := Int.natCast_dvd_natCast.mp (by simpa using hp2t)
      have hp2dvd : p ∣ 2 := hp.dvd_of_dvd_pow hp2nat
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2dvd)
    have hcne : (c : ZMod p) ≠ 0 := fun h0 =>
      hpc_not ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).1 h0)
    have h2t_eq : (2 : ZMod p) ^ t = (c : ZMod p) := by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd ((2 : ℤ) ^ t - c) p).2 hdvd
      push_cast at hz
      exact sub_eq_zero.mp hz
    refine hexact.mpr ⟨?_, ?_⟩
    · intro h2m
      exfalso
      have h2p : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow h2m
      exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm
    · intro q hq _hq2 hqm
      have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqm)
      subst hqp
      refine ⟨hpc_not, ?_⟩
      have hu1 : (2 : ZMod q) ^ t * (c : ZMod q)⁻¹ = 1 := by
        rw [h2t_eq]
        exact mul_inv_cancel₀ hcne
      rw [hu1]
      simp

/-- **Exact `2`-power transfer specialization:** for `c ≠ 0`, `t ∈ A c`, and `r ≥ 1`,
`2 ^ r * t ∈ A (c ^ (2 ^ r))` iff `c` is even.  Thus for odd `c` no `2`-power transfer
`A c → A (c ^ (2 ^ r))` via multiplication by `2 ^ r` exists at all, while for even `c`
it is unconditional (`even_base_two_pow_transfer_mem_A`). -/
theorem two_pow_mul_mem_A_pow_iff_even {c : ℤ} (hc0 : c ≠ 0) {t r : ℕ}
    (hr : 1 ≤ r) (ht : t ∈ A c) :
    2 ^ r * t ∈ A (c ^ (2 ^ r)) ↔ Even c := by
  have hexact := exact_power_transfer_mem_A_iff hc0 ht (pow_pos Nat.prime_two.pos r)
  constructor
  · intro hmt
    exact (hexact.mp hmt).1 (dvd_pow_self 2 (by omega : r ≠ 0))
  · intro hc_even
    refine hexact.mpr ⟨fun _ => hc_even, ?_⟩
    intro q hq hq2 hqm
    exfalso
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hqm))

/-- **Obstruction to negative-target transfer:** if an odd prime `q` divides `t ∈ A c`,
then `m * t ∉ A (-(c ^ m))` for every `m`.  Indeed modulo `q` the two memberships give
`2 ^ (m * t) ≡ c ^ m` and `2 ^ (m * t) ≡ -(c ^ m)`, forcing `q ∣ 2 * c ^ m`, impossible
for odd `q ∤ c`.  Hence, unlike the positive target `A (c ^ m)`, transfer to
`A (-(c ^ m))` via multiplication by `m` is possible only from `2`-power anchors. -/
theorem false_of_odd_prime_dvd_of_mem_neg_pow {c : ℤ} {t m q : ℕ}
    (ht : t ∈ A c) (hmt : m * t ∈ A (-(c ^ m)))
    (hq : q.Prime) (hq2 : q ≠ 2) (hqt : q ∣ t) : False := by
  have hq_dvd_sum : (q : ℤ) ∣ (2 : ℤ) ^ (m * t) + c ^ m := by
    have h := (Int.natCast_dvd_natCast.mpr (hqt.trans (dvd_mul_left t m))).trans hmt.2
    simpa using h
  have hq_dvd_t : (q : ℤ) ∣ (2 : ℤ) ^ t - c :=
    (Int.natCast_dvd_natCast.mpr hqt).trans ht.2
  have hq_dvd_pow : (q : ℤ) ∣ (2 : ℤ) ^ (m * t) - c ^ m := by
    have hmod : (2 : ℤ) ^ t ≡ c [ZMOD (q : ℤ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr hq_dvd_t)
    have hpow := hmod.pow m
    rw [← pow_mul, mul_comm t m] at hpow
    exact hpow.symm.dvd
  have hq_two : (q : ℤ) ∣ 2 * c ^ m := by
    have h := dvd_sub hq_dvd_sum hq_dvd_pow
    have heq : ((2 : ℤ) ^ (m * t) + c ^ m) - ((2 : ℤ) ^ (m * t) - c ^ m) = 2 * c ^ m := by ring
    rwa [heq] at h
  have hq_nat : q ∣ 2 * c.natAbs ^ m := by
    have h := Int.natCast_dvd.mp (by simpa using hq_two)
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h
  rcases (hq.dvd_mul.mp hq_nat) with h | h
  · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  · have hqc_nat : q ∣ c.natAbs := hq.dvd_of_dvd_pow h
    have hqc : (q : ℤ) ∣ c := Int.natCast_dvd.mpr hqc_nat
    exact not_dvd_of_mem_A_of_odd_prime_dvd_k hq hq2 hqc ht hqt

/-- Corollary of the negative-target obstruction: if `t ∈ A c` and `m * t ∈ A (-(c ^ m))`
for some `m`, then `t` is a power of two. -/
theorem eq_two_pow_of_mul_mem_A_neg_pow {c : ℤ} {t m : ℕ}
    (ht : t ∈ A c) (hmt : m * t ∈ A (-(c ^ m))) : ∃ a : ℕ, t = 2 ^ a := by
  have hodd1 : oddPart t = 1 := by
    by_contra hne
    have hpos : 0 < oddPart t := oddPart_pos ht.1
    have hgt : 1 < oddPart t := by omega
    set q := (oddPart t).minFac with hqdef
    have hq : q.Prime := Nat.minFac_prime hne
    have hqdvd_odd : q ∣ oddPart t := Nat.minFac_dvd _
    have hqt : q ∣ t :=
      hqdvd_odd.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd t 2))
    have hq2 : q ≠ 2 := fun h => not_two_dvd_oddPart ht.1.ne' (h ▸ hqdvd_odd)
    exact false_of_odd_prime_dvd_of_mem_neg_pow ht hmt hq hq2 hqt
  have h := two_pow_mul_oddPart (n := t)
  rw [hodd1, mul_one] at h
  exact ⟨t.factorization 2, h.symm⟩

/-- **Unconditional `2`-power transfer to the negative target:** if `c ≠ 0` is even and
`2 ^ a ∣ c` in `ℤ`, then `2 ^ r * 2 ^ a ∈ A (-(c ^ (2 ^ r)))` for every `r`.  Both terms
`2 ^ (2 ^ r * 2 ^ a)` and `c ^ (2 ^ r)` are divisible by `2 ^ (r + a)`. -/
theorem two_pow_mul_two_pow_mem_A_neg_pow {c : ℤ} (hc0 : c ≠ 0) (hc_even : Even c)
    {r a : ℕ} (h2a : ((2 ^ a : ℕ) : ℤ) ∣ c) :
    2 ^ r * 2 ^ a ∈ A (-(c ^ (2 ^ r))) := by
  refine ⟨by positivity, ?_⟩
  have hcast : ((2 ^ r * 2 ^ a : ℕ) : ℤ) = ((2 ^ (r + a) : ℕ) : ℤ) := by
    rw [← pow_add]
  rw [hcast]
  have hsum_eq : (2 : ℤ) ^ (2 ^ r * 2 ^ a) - (-(c ^ (2 ^ r))) =
      (2 : ℤ) ^ (2 ^ r * 2 ^ a) + c ^ (2 ^ r) := by ring
  rw [hsum_eq]
  refine dvd_add ?_ ?_
  · have hN : 2 ^ r * 2 ^ a = 2 ^ (r + a) := (pow_add 2 r a).symm
    have hle : r + a ≤ 2 ^ r * 2 ^ a := by
      rw [hN]
      exact Nat.lt_two_pow_self.le
    push_cast
    exact pow_dvd_pow (2 : ℤ) hle
  · rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · subst hr0
      simpa using h2a
    · have hc_abs_pos : 0 < c.natAbs := Int.natAbs_pos.mpr hc0
      have h2cabs : 2 ∣ c.natAbs := by
        obtain ⟨s, hs⟩ := hc_even
        have h2c : (2 : ℤ) ∣ c := ⟨s, by omega⟩
        exact Int.natCast_dvd.mp (by simpa using h2c)
      set vc := c.natAbs.factorization 2 with hvcdef
      have hvc1 : 1 ≤ vc :=
        Nat.Prime.factorization_pos_of_dvd Nat.prime_two hc_abs_pos.ne' h2cabs
      have hvca : a ≤ vc := by
        by_cases ha0 : a = 0
        · subst ha0
          exact Nat.zero_le vc
        · have h2a_nat : 2 ^ a ∣ c.natAbs := Int.natCast_dvd.mp (by simpa using h2a)
          exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two
            hc_abs_pos.ne').mp h2a_nat
      have hle : a + r ≤ 2 ^ r * vc :=
        add_exp_le_mul_vc (pow_pos Nat.prime_two.pos r) hrpos (dvd_refl _) hvc1 hvca
      have hvc_dvd_c : ((2 ^ vc : ℕ) : ℤ) ∣ c :=
        Int.natCast_dvd.mpr (Nat.ordProj_dvd c.natAbs 2)
      have h1 : ((2 ^ (r + a) : ℕ) : ℤ) ∣ ((2 ^ (2 ^ r * vc) : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 (by omega))
      have h2 : ((2 ^ (2 ^ r * vc) : ℕ) : ℤ) ∣ c ^ (2 ^ r) := by
        rw [mul_comm (2 ^ r) vc, pow_mul, Nat.cast_pow]
        exact pow_dvd_pow_of_dvd hvc_dvd_c _
      exact h1.trans h2

/-- **Exact `2`-power transfer to the negative target:** for `c ≠ 0`, `t ∈ A c`, `r ≥ 1`,
`2 ^ r * t ∈ A (-(c ^ (2 ^ r)))` iff `c` is even and `t` is a power of two.  This is the
negative-target analogue of `two_pow_mul_mem_A_pow_iff_even`, with the extra necessary
`2`-power-anchor condition forced by `false_of_odd_prime_dvd_of_mem_neg_pow`. -/
theorem two_pow_mul_mem_A_neg_pow_iff {c : ℤ} (hc0 : c ≠ 0) {t r : ℕ}
    (hr : 1 ≤ r) (ht : t ∈ A c) :
    2 ^ r * t ∈ A (-(c ^ (2 ^ r))) ↔ Even c ∧ ∃ a : ℕ, t = 2 ^ a := by
  constructor
  · intro hmt
    refine ⟨?_, eq_two_pow_of_mul_mem_A_neg_pow ht hmt⟩
    have h2dvd : (2 : ℤ) ∣ (2 : ℤ) ^ (2 ^ r * t) + c ^ (2 ^ r) := by
      have h2mt : (2 : ℤ) ∣ ((2 ^ r * t : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr ((dvd_pow_self 2 (by omega : r ≠ 0)).trans (dvd_mul_right (2 ^ r) t))
      have h := h2mt.trans hmt.2
      simpa using h
    have h2pow : (2 : ℤ) ∣ (2 : ℤ) ^ (2 ^ r * t) :=
      dvd_pow_self 2 (Nat.mul_ne_zero (pow_pos Nat.prime_two.pos r).ne' ht.1.ne')
    have h2cm : (2 : ℤ) ∣ c ^ (2 ^ r) := by
      have h := dvd_sub h2dvd h2pow
      simpa using h
    have h2c : (2 : ℤ) ∣ c := by
      have hnat : 2 ∣ c.natAbs ^ (2 ^ r) := by
        have h := Int.natCast_dvd.mp (by exact_mod_cast h2cm)
        simpa [Int.natAbs_pow] using h
      have h2abs : 2 ∣ c.natAbs := Nat.prime_two.dvd_of_dvd_pow hnat
      exact Int.natCast_dvd.mpr h2abs
    obtain ⟨s, hs⟩ := h2c
    exact ⟨s, by omega⟩
  · rintro ⟨hc_even, a, rfl⟩
    have h2a : ((2 ^ a : ℕ) : ℤ) ∣ c := two_pow_dvd_k_of_mem_A ht dvd_rfl
    exact two_pow_mul_two_pow_mem_A_neg_pow hc0 hc_even h2a

end ProofGen.Erdos479
