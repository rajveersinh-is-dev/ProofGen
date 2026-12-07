module

public import ProofGen.Erdos479.TransferAndMultiplicity

/-!
# Erdős Problem 479: Phase 6 — Prime-Power Gap, Density-1 ≥3 Multiplicity & Signed Transfers

This module formalizes Phase 6 Research Track B theorems:

1. **Exact Prime-Power Gap Characterization:**
   - `gap_iff_abs_two_sub_eq_prime_pow_ge_five`:
     `((k % 6 = 1 ∨ k % 6 = 3) ∧ IsPrimePow (2 - k).natAbs) ↔ ∃ p e, p.Prime ∧ 5 ≤ p ∧ 1 ≤ e ∧ (2 - k).natAbs = p ^ e`.
2. **Density-1 Strengthening to `≥ 3` Solutions `> 1`:**
   - `card_A_gt_one_ge_omega_two_sub`: `(2 - k).natAbs.primeFactors` embeds into `A k ∩ {n > 1}` for `k ≠ 2`.
   - `exists_three_gt_one_mem_A_of_omega_ge_three`: `k = 2 ∨ 3 ≤ (2 - k).natAbs.primeFactors.card` gives 3 distinct elements `> 1` in `A k`.
   - `exists_three_gt_one_mem_A_of_even_or_mod_six_five_omega_ge_two`: `(Even k ∨ k % 6 = 5) ∧ 2 ≤ (2 - k).natAbs.primeFactors.card` also gives 3 distinct elements `> 1` in `A k`.
3. **Prime-Power Membership & `k ≡ 1 (mod 6)` Infinite Gap Families:**
   - `odd_prime_pow_mem_A_iff`: `p ^ e ∈ A k ↔ ((p ^ e : ℕ) : ℤ) ∣ (2 : ℤ) ^ (p ^ (e - 1)) - k`.
   - `two_prime_add_mul_prime_pow_mem_A` & `crt_prime_pair_gap_family_signed_mem_A`:
     general signed `(p, q)` AP family inside `k = 2 + σ * p ^ e`.
   - `eighty_five_mem_A_two_sub_five_pow` (`m % 16 = 12`, `k % 6 = 1`),
     `three_hundred_sixty_five_mem_A_two_add_five_pow` (`m % 72 = 15`, `k % 6 = 1`),
     `one_hundred_thirty_three_mem_A_two_sub_seven_pow` (`m % 3 = 1`, `k % 6 = 1`).
4. **Minus-Target Power Transfer & Unconditional `3^r` Transfer for `c ≡ 5 (mod 6)`:**
   - `exact_neg_power_transfer_mem_A_iff`: exact iff for `m * t ∈ A (-(c ^ m))`.
   - `mod_six_eq_five_pow_three_pow_mem_A` & `mod_six_eq_five_pow_three_pow_infinite`.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. Exact Gap Characterization -/

/-- Exact characterization of the Phase 5 prime-power gap:
`((k % 6 = 1 ∨ k % 6 = 3) ∧ IsPrimePow (2 - k).natAbs)` holds iff `|2 - k| = p^e` for some
prime `p ≥ 5` and `e ≥ 1` (showing `2 ± 2^e` and `2 ± 3^e` never lie in the gap). -/
theorem gap_iff_abs_two_sub_eq_prime_pow_ge_five (k : ℤ) :
    ((k % 6 = 1 ∨ k % 6 = 3) ∧ IsPrimePow (2 - k).natAbs) ↔
      ∃ p e : ℕ, p.Prime ∧ 5 ≤ p ∧ 1 ≤ e ∧ (2 - k).natAbs = p ^ e := by
  constructor
  · rintro ⟨hmod, hpp⟩
    rw [isPrimePow_nat_iff] at hpp
    rcases hpp with ⟨p, e, hp, he, hpe⟩
    have hp2 : p ≠ 2 := by
      rintro rfl
      have h2dvd : 2 ∣ (2 - k).natAbs := hpe ▸ dvd_pow_self 2 he.ne'
      have h2k : (2 : ℤ) ∣ 2 - k := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h2dvd)
      omega
    have hp3 : p ≠ 3 := by
      rintro rfl
      have h3dvd : 3 ∣ (2 - k).natAbs := hpe ▸ dvd_pow_self 3 he.ne'
      have h3k : (3 : ℤ) ∣ 2 - k := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h3dvd)
      omega
    have hp5 : 5 ≤ p := by
      have := hp.two_le
      by_contra hlt
      have hp4 : p ≤ 4 := by omega
      interval_cases p
      · exact hp2 rfl
      · exact hp3 rfl
      · exact (by decide : ¬ Nat.Prime 4) hp
    exact ⟨p, e, hp, hp5, he, hpe.symm⟩
  · rintro ⟨p, e, hp, hp5, he, hpe⟩
    refine ⟨?_, ?_⟩
    · have hp_odd : p % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
        · have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
          omega
        · exact h1
      have hp_not3 : ¬ 3 ∣ p := fun h3 => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3
        omega
      have hpe_odd : (p ^ e) % 2 = 1 := by
        rw [Nat.pow_mod, hp_odd, one_pow]; norm_num
      have hpe_not3 : ¬ 3 ∣ p ^ e := fun h3 => hp_not3 (Nat.prime_three.dvd_of_dvd_pow h3)
      have hpe_mod6 : (p ^ e) % 6 = 1 ∨ (p ^ e) % 6 = 5 := by
        have h3m : (p ^ e) % 3 ≠ 0 := fun h => hpe_not3 (Nat.dvd_of_mod_eq_zero h)
        omega
      have hpe_mod6Z : ((p ^ e : ℕ) : ℤ) % 6 = 1 ∨ ((p ^ e : ℕ) : ℤ) % 6 = 5 := by
        rcases hpe_mod6 with h1 | h5
        · left; exact_mod_cast h1
        · right; exact_mod_cast h5
      rcases Int.natAbs_eq (2 - k) with h | h
      · have hk_eq : k = 2 - ((p ^ e : ℕ) : ℤ) := by omega
        rw [hk_eq]
        rcases hpe_mod6Z with h1 | h5 <;> omega
      · have hk_eq : k = 2 + ((p ^ e : ℕ) : ℤ) := by omega
        rw [hk_eq]
        rcases hpe_mod6Z with h1 | h5 <;> omega
    · rw [isPrimePow_nat_iff]
      exact ⟨p, e, hp, he, hpe.symm⟩

/-! ## 2. Density-1 Strengthening to `≥ 3` Solutions `> 1` -/

/-- For every `k ≠ 2`, every prime factor of `|2 - k|` belongs to `A k` and is `> 1`,
giving at least `(2 - k).natAbs.primeFactors.card` distinct solutions `> 1` in `A k`. -/
theorem card_A_gt_one_ge_omega_two_sub {k : ℤ} (_hk2 : k ≠ 2) :
    ∃ S : Finset ℕ, S.card = (2 - k).natAbs.primeFactors.card ∧ ∀ n ∈ S, 1 < n ∧ n ∈ A k :=
  ⟨(2 - k).natAbs.primeFactors, rfl, primeFactors_two_sub_subset_A_gt_one k⟩

/-- On the natural-density-1 set `k = 2 ∨ 3 ≤ ω(|2 - k|)`, `A k` has at least 3 distinct
elements strictly greater than `1`. -/
theorem exists_three_gt_one_mem_A_of_omega_ge_three {k : ℤ}
    (h : k = 2 ∨ 3 ≤ (2 - k).natAbs.primeFactors.card) :
    ∃ n₁ n₂ n₃ : ℕ, 1 < n₁ ∧ 1 < n₂ ∧ 1 < n₃ ∧
      n₁ ≠ n₂ ∧ n₁ ≠ n₃ ∧ n₂ ≠ n₃ ∧ n₁ ∈ A k ∧ n₂ ∈ A k ∧ n₃ ∈ A k := by
  rcases h with rfl | hcard
  · have h2 : 2 ∈ A 2 := two_mem_A_of_even (by decide)
    have h3 : 3 ∈ A 2 := (prime_mem_A_iff Nat.prime_three).mpr (by decide)
    have h5 : 5 ∈ A 2 := (prime_mem_A_iff (by decide : Nat.Prime 5)).mpr (by decide)
    exact ⟨2, 3, 5, by decide, by decide, by decide, by decide, by decide, by decide, h2, h3, h5⟩
  · obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard
    have hpos_card : 0 < S.card := by omega
    obtain ⟨a, haS⟩ := Finset.card_pos.mp hpos_card
    have hcard_erase : (S.erase a).card = 2 := by
      rw [Finset.card_erase_of_mem haS, hS_card]
    obtain ⟨b, c, hbc, hbc_eq⟩ := Finset.card_eq_two.mp hcard_erase
    have hbS : b ∈ S := Finset.mem_of_mem_erase (hbc_eq ▸ Finset.mem_insert_self b {c})
    have hcS : c ∈ S := Finset.mem_of_mem_erase (hbc_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
    have hab : a ≠ b := fun heq => by
      have hb_er : b ∈ S.erase a := hbc_eq ▸ Finset.mem_insert_self b {c}
      exact (Finset.mem_erase.mp hb_er).1 heq.symm
    have hac : a ≠ c := fun heq => by
      have hc_er : c ∈ S.erase a := hbc_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c)
      exact (Finset.mem_erase.mp hc_er).1 heq.symm
    obtain ⟨ha1, haA⟩ := primeFactors_two_sub_subset_A_gt_one k a (hS_sub haS)
    obtain ⟨hb1, hbA⟩ := primeFactors_two_sub_subset_A_gt_one k b (hS_sub hbS)
    obtain ⟨hc1, hcA⟩ := primeFactors_two_sub_subset_A_gt_one k c (hS_sub hcS)
    exact ⟨a, b, c, ha1, hb1, hc1, hab, hac, hbc, haA, hbA, hcA⟩

private lemma two_mul_prime_mem_A_of_even_dvd {k : ℤ} {r : ℕ} (hk_even : Even k)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrdvd : (r : ℤ) ∣ 4 - k) : 2 * r ∈ A k := by
  have h2_mem : 2 ∈ A k := two_mem_A_of_even (by obtain ⟨t, ht⟩ := hk_even; omega)
  have hcop : Nat.Coprime 2 r := (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
    hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h).symm)
  have h2k : (2 : ℤ) ∣ (2 : ℤ) ^ (2 * r) - k := by
    have hr_pos := hr.pos
    have h2pow : (2 : ℤ) ∣ (2 : ℤ) ^ (2 * r) := dvd_pow_self 2 (by omega)
    obtain ⟨t, ht⟩ := hk_even
    exact dvd_sub h2pow ⟨t, by omega⟩
  have hrk : (r : ℤ) ∣ (2 : ℤ) ^ (2 * r) - k := by
    have : Fact r.Prime := ⟨hr⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have h22 : (2 : ZMod r) ^ 2 = (k : ZMod r) := by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd ((4 : ℤ) - k) r).2 hrdvd
      push_cast at hz
      have h4 : (4 : ZMod r) = (2 : ZMod r) ^ 2 := by norm_num
      rw [h4] at hz
      exact sub_eq_zero.mp hz
    rw [mul_comm 2 r, pow_mul, ZMod.pow_card, h22, sub_self]
  refine ⟨Nat.mul_pos (by decide) hr.pos, ?_⟩
  rw [Nat.cast_mul]
  exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd h2k hrk

/-- Composite extension for `ω(|2 - k|) ≥ 2`: every integer `k` with `(Even k ∨ k % 6 = 5)`
and `2 ≤ (2 - k).natAbs.primeFactors.card` has at least 3 distinct solutions `> 1` in `A k`. -/
theorem exists_three_gt_one_mem_A_of_even_or_mod_six_five_omega_ge_two {k : ℤ}
    (hk_res : Even k ∨ k % 6 = 5) (hcard : 2 ≤ (2 - k).natAbs.primeFactors.card) :
    ∃ n₁ n₂ n₃ : ℕ, 1 < n₁ ∧ 1 < n₂ ∧ 1 < n₃ ∧
      n₁ ≠ n₂ ∧ n₁ ≠ n₃ ∧ n₂ ≠ n₃ ∧ n₁ ∈ A k ∧ n₂ ∈ A k ∧ n₃ ∈ A k := by
  by_cases h3 : 3 ≤ (2 - k).natAbs.primeFactors.card
  · exact exists_three_gt_one_mem_A_of_omega_ge_three (Or.inr h3)
  · rcases hk_res with hk_even | hk5
    · have h2_dvd_2k : 2 ∣ (2 - k).natAbs := by
        obtain ⟨t, ht⟩ := hk_even
        have : (2 : ℤ) ∣ 2 - k := ⟨1 - t, by omega⟩
        exact Int.natCast_dvd.mp (by simpa using this)
      have hk2 : k ≠ 2 := by
        rintro rfl
        simp at hcard
      have h2_ne0 : (2 - k).natAbs ≠ 0 := by omega
      have h2_mem_pf : 2 ∈ (2 - k).natAbs.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2_dvd_2k, h2_ne0⟩
      obtain ⟨p, hp_pf, hp2⟩ : ∃ p ∈ (2 - k).natAbs.primeFactors, p ≠ 2 := by
        by_contra hno
        push Not at hno
        have hsub : (2 - k).natAbs.primeFactors ⊆ {2} := fun q hq =>
          Finset.mem_singleton.mpr (hno q hq)
        have hle := Finset.card_le_card hsub
        simp at hle
        omega
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
      have h2A : 2 ∈ A k := (primeFactors_two_sub_subset_A_gt_one k 2 h2_mem_pf).2
      have hpA : p ∈ A k := (primeFactors_two_sub_subset_A_gt_one k p hp_pf).2
      have h4k_ne0 : (4 : ℤ) - k ≠ 0 := by
        intro h0
        have hk4 : k = 4 := by omega
        subst hk4
        have : (2 - (4 : ℤ)).natAbs = 2 := by decide
        rw [this] at hcard
        have h1 : (2 : ℕ).primeFactors.card = 1 := by
          rw [Nat.prime_two.primeFactors]; simp
        omega
      by_cases hex_r : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ (4 - k).natAbs
      · obtain ⟨r, hr, hr2, hrdvd⟩ := hex_r
        have hr_int : (r : ℤ) ∣ 4 - k := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hrdvd)
        have h2rA : 2 * r ∈ A k := two_mul_prime_mem_A_of_even_dvd hk_even hr hr2 hr_int
        have h2r_gt2 : 2 < 2 * r := by have := hr.two_le; omega
        have h2r_ne_p : 2 * r ≠ p := by
          intro heq
          have h2_dvd_p : 2 ∣ p := ⟨r, heq.symm⟩
          exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2_dvd_p).symm
        exact ⟨2, p, 2 * r, by decide, hp.one_lt, by omega, hp2.symm, by omega, h2r_ne_p.symm,
          h2A, hpA, h2rA⟩
      · push Not at hex_r
        have hpf_sub : (4 - k).natAbs.primeFactors ⊆ {2} := by
          intro r hr
          rw [Finset.mem_singleton]
          by_contra hr2
          exact hex_r r (Nat.prime_of_mem_primeFactors hr) hr2 (Nat.dvd_of_mem_primeFactors hr)
        have h2_dvd_4k : 2 ∣ (4 - k).natAbs := by
          obtain ⟨t, ht⟩ := hk_even
          have : (2 : ℤ) ∣ 4 - k := ⟨2 - t, by omega⟩
          exact Int.natCast_dvd.mp (by simpa using this)
        have h2_mem_4k : 2 ∈ (4 - k).natAbs.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2_dvd_4k, Int.natAbs_ne_zero.mpr h4k_ne0⟩
        have hpf_eq : (4 - k).natAbs.primeFactors = {2} :=
          Finset.Subset.antisymm hpf_sub (Finset.singleton_subset_iff.mpr h2_mem_4k)
        have hprod := Nat.prod_primeFactors_pow_factorization (Int.natAbs_ne_zero.mpr h4k_ne0)
        rw [hpf_eq, Finset.prod_singleton] at hprod
        have he_ge2 : 2 ≤ (4 - k).natAbs.factorization 2 := by
          by_contra hlt
          have he1 : 1 ≤ (4 - k).natAbs.factorization 2 :=
            Nat.Prime.factorization_pos_of_dvd Nat.prime_two (Int.natAbs_ne_zero.mpr h4k_ne0) h2_dvd_4k
          have he_eq1 : (4 - k).natAbs.factorization 2 = 1 := by omega
          rw [he_eq1, pow_one] at hprod
          rcases Int.natAbs_eq (4 - k) with h | h
          · have hk2' : k = 2 := by omega
            exact hk2 hk2'
          · have hk6 : k = 6 := by omega
            subst hk6
            have : (2 - (6 : ℤ)).natAbs = 4 := by decide
            rw [this] at hcard
            have h1 : (4 : ℕ).primeFactors.card = 1 := by
              rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.primeFactors_pow 2 (by decide),
                Nat.prime_two.primeFactors]; simp
            omega
        have h4_dvd_4k : 4 ∣ (4 - k).natAbs := by
          rw [hprod]
          exact Nat.pow_dvd_pow 2 he_ge2
        have h4_int : (4 : ℤ) ∣ 4 - k := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h4_dvd_4k)
        have h4A : 4 ∈ A k := by
          refine ⟨by decide, ?_⟩
          have : (4 : ℤ) ∣ 16 - k := by omega
          simpa using this
        have h4_ne_p : 4 ≠ p := by
          intro heq
          have h2_dvd_p : 2 ∣ p := ⟨2, by omega⟩
          exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2_dvd_p).symm
        exact ⟨2, p, 4, by decide, hp.one_lt, by decide, hp2.symm, by decide, h4_ne_p.symm,
          h2A, hpA, h4A⟩
    · have hk_not5 : k ≠ 5 := by
        intro h5; subst h5
        have h1 : (2 - (5 : ℤ)).natAbs.primeFactors.card = 1 := by
          rw [show (2 - (5 : ℤ)).natAbs = 3 by decide, Nat.prime_three.primeFactors]; simp
        omega
      have hk_not11 : k ≠ 11 := by
        intro h11; subst h11
        have h1 : (2 - (11 : ℤ)).natAbs.primeFactors.card = 1 := by
          rw [show (2 - (11 : ℤ)).natAbs = 3 ^ 2 by decide,
            Nat.primeFactors_pow 3 (by decide), Nat.prime_three.primeFactors]; simp
        omega
      have h3_dvd : (3 : ℤ) ∣ 2 - k := by omega
      have h3_mem_pf : 3 ∈ (2 - k).natAbs.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_three, Int.natCast_dvd.mp (by simpa using h3_dvd), by omega⟩
      obtain ⟨p, hp_pf, hp3⟩ : ∃ p ∈ (2 - k).natAbs.primeFactors, p ≠ 3 := by
        by_contra hno
        push Not at hno
        have hsub : (2 - k).natAbs.primeFactors ⊆ {3} := fun q hq => Finset.mem_singleton.mpr (hno q hq)
        have hle := Finset.card_le_card hsub
        simp at hle; omega
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
      have h3A : 3 ∈ A k := (prime_mem_A_iff Nat.prime_three).mpr h3_dvd
      have hpA : p ∈ A k := (primeFactors_two_sub_subset_A_gt_one k p hp_pf).2
      have h8k_ne0 : (8 : ℤ) - k ≠ 0 := by omega
      by_cases hex_q : ∃ q : ℕ, q.Prime ∧ q ≠ 3 ∧ q ∣ (8 - k).natAbs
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
        have h3qA : 3 * q ∈ A k := by
          have hcop : Nat.Coprime 3 q := (Nat.coprime_primes Nat.prime_three hq).mpr hq3.symm
          exact (adjoin_coprime_iff h3A hq.pos hcop).mpr
            ⟨Int.ModEq.symm (Int.modEq_iff_dvd.mpr h3_kq), hq_3q⟩
        have h3q_gt3 : 3 < 3 * q := by have := hq.two_le; omega
        have h3q_nep : 3 * q ≠ p := by
          intro heq
          have h3p : 3 ∣ p := ⟨q, heq.symm⟩
          exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p).symm
        exact ⟨3, p, 3 * q, by decide, hp.one_lt, by omega, hp3.symm, by omega, h3q_nep.symm,
          h3A, hpA, h3qA⟩
      · push Not at hex_q
        have hpf_sub : (8 - k).natAbs.primeFactors ⊆ {3} := fun q hq => by
          rw [Finset.mem_singleton]
          by_contra hne
          exact hex_q q (Nat.prime_of_mem_primeFactors hq) hne (Nat.dvd_of_mem_primeFactors hq)
        have h3_dvd_8k : 3 ∣ (8 - k).natAbs := Int.natCast_dvd.mp (by simpa using (show (3 : ℤ) ∣ 8 - k by omega))
        have h3_mem_8k : 3 ∈ (8 - k).natAbs.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3_dvd_8k, Int.natAbs_ne_zero.mpr h8k_ne0⟩
        have hpf_eq : (8 - k).natAbs.primeFactors = {3} :=
          Finset.Subset.antisymm hpf_sub (Finset.singleton_subset_iff.mpr h3_mem_8k)
        have hprod := Nat.prod_primeFactors_pow_factorization (Int.natAbs_ne_zero.mpr h8k_ne0)
        rw [hpf_eq, Finset.prod_singleton] at hprod
        have he_ge2 : 2 ≤ (8 - k).natAbs.factorization 3 := by
          by_contra hlt
          have he1 : 1 ≤ (8 - k).natAbs.factorization 3 :=
            Nat.Prime.factorization_pos_of_dvd Nat.prime_three (Int.natAbs_ne_zero.mpr h8k_ne0) h3_dvd_8k
          have he_eq1 : (8 - k).natAbs.factorization 3 = 1 := by omega
          rw [he_eq1, pow_one] at hprod
          rcases Int.natAbs_eq (8 - k) with h | h <;> omega
        have h9_dvd : (9 : ℤ) ∣ 8 - k := by
          have h9_nat : 9 ∣ (8 - k).natAbs := by rw [hprod]; exact Nat.pow_dvd_pow 3 he_ge2
          exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h9_nat)
        have h9A : 9 ∈ A k := by
          obtain ⟨t, ht⟩ := h9_dvd
          have hk_eq : k = 8 - 9 * t := by omega
          have hk_sq : (9 : ℤ) ∣ k ^ 2 - 1 := by rw [hk_eq]; refine ⟨9 * t ^ 2 - 16 * t + 7, by ring⟩
          have h1_9 : ((3 ^ 2 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (1 * 3 ^ 2) - k :=
            (odd_prime_pow_dvd_two_pow_mul_sub_iff Nat.prime_three (by decide) (by decide : 1 ≤ 2)).mpr
              ⟨by simpa using h3_dvd, by simpa using hk_sq⟩
          exact ⟨by decide, by simpa using h1_9⟩
        have h9_nep : 9 ≠ p := by
          intro heq
          have h3p : 3 ∣ p := ⟨3, by omega⟩
          exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p).symm
        exact ⟨3, p, 9, by decide, hp.one_lt, by decide, hp3.symm, by decide, h9_nep.symm,
          h3A, hpA, h9A⟩

/-! ## 3. Prime-Power Criterion & `k ≡ 1 (mod 6)` Infinite Gap Families -/

/-- Exact odd prime-power membership criterion:
for odd prime `p` and `e ≥ 1`, `p ^ e ∈ A k ↔ ((p ^ e : ℕ) : ℤ) ∣ (2 : ℤ) ^ (p ^ (e - 1)) - k`. -/
theorem odd_prime_pow_mem_A_iff {k : ℤ} {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    p ^ e ∈ A k ↔ ((p ^ e : ℕ) : ℤ) ∣ (2 : ℤ) ^ (p ^ (e - 1)) - k := by
  have : NeZero (p ^ e) := ⟨(pow_pos hp.pos e).ne'⟩
  have hcop : Nat.Coprime 2 (p ^ e) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2).symm).pow_right e
  have heul : (2 : ℕ) ^ (p ^ e).totient ≡ 1 [MOD p ^ e] := Nat.ModEq.pow_totient hcop
  have htot : (p ^ e).totient = p ^ (e - 1) * (p - 1) := Nat.totient_prime_pow hp he
  have hsplit : p ^ e = p ^ (e - 1) + (p ^ e).totient := by
    rw [htot]
    have hpe : p ^ e = p ^ (e - 1) * p := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
    have hp1 : 1 ≤ p := hp.one_lt.le
    calc p ^ e = p ^ (e - 1) * p := hpe
      _ = p ^ (e - 1) * (1 + (p - 1)) := by congr 1; omega
      _ = p ^ (e - 1) + p ^ (e - 1) * (p - 1) := by ring
  have h2_eq : (2 : ZMod (p ^ e)) ^ (p ^ e) = (2 : ZMod (p ^ e)) ^ (p ^ (e - 1)) := by
    have hpow_congr : (2 : ZMod (p ^ e)) ^ (p ^ e) =
        (2 : ZMod (p ^ e)) ^ (p ^ (e - 1) + (p ^ e).totient) :=
      congrArg ((2 : ZMod (p ^ e)) ^ ·) hsplit
    rw [hpow_congr, pow_add]
    have h1 : (2 : ZMod (p ^ e)) ^ (p ^ e).totient = 1 := by
      have hz : ((2 ^ (p ^ e).totient - 1 : ℕ) : ZMod (p ^ e)) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp heul.symm
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide))] at hz
      push_cast at hz
      exact sub_eq_zero.mp hz
    rw [h1, mul_one]
  constructor
  · intro hn
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ e)).2 hn.2
    push_cast at hz ⊢
    rwa [← h2_eq]
  · intro hdvd
    refine ⟨pow_pos hp.pos e, ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ e)).2 hdvd
    push_cast at hz ⊢
    rwa [h2_eq]

/-- Exact criterion for `p * q ∈ A (2 + σ * p ^ r)` (`σ : ℤ`, `r ≥ 1`, `p ≠ q` primes). -/
theorem two_prime_add_mul_prime_pow_mem_A {σ : ℤ} {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hr : 1 ≤ r) :
    p * q ∈ A (2 + σ * (p : ℤ) ^ r) ↔
      (2 : ZMod p) ^ q = 2 ∧ (2 : ZMod q) ^ p = (2 + σ * (p : ℤ) ^ r : ZMod q) := by
  have hp_pos : 0 < p := hp.pos
  have hq_pos : 0 < q := hq.pos
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hp_mem : (p : ℤ) ∣ (2 : ℤ) ^ (p * q) - (2 + σ * (p : ℤ) ^ r) ↔ (2 : ZMod p) ^ q = 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [pow_mul, ZMod.pow_card]
    have hpr0 : (p : ZMod p) ^ r = 0 := by
      have : (p : ZMod p) = 0 := by simp
      rw [this, zero_pow (by omega)]
    rw [hpr0, mul_zero, add_zero, sub_eq_zero]
  have hq_mem : (q : ℤ) ∣ (2 : ℤ) ^ (p * q) - (2 + σ * (p : ℤ) ^ r) ↔
      (2 : ZMod q) ^ p = (2 + σ * (p : ℤ) ^ r : ZMod q) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [mul_comm p q, pow_mul, ZMod.pow_card, sub_eq_zero]
  constructor
  · intro hA
    have hp_dvd : (p : ℤ) ∣ (2 : ℤ) ^ (p * q) - (2 + σ * (p : ℤ) ^ r) :=
      (Int.natCast_dvd_natCast.mpr (dvd_mul_right p q)).trans hA.2
    have hq_dvd : (q : ℤ) ∣ (2 : ℤ) ^ (p * q) - (2 + σ * (p : ℤ) ^ r) :=
      (Int.natCast_dvd_natCast.mpr (dvd_mul_left q p)).trans hA.2
    exact ⟨hp_mem.mp hp_dvd, hq_mem.mp hq_dvd⟩
  · rintro ⟨h2q, h2p⟩
    refine ⟨Nat.mul_pos hp_pos hq_pos, ?_⟩
    rw [Nat.cast_mul]
    exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd (hp_mem.mpr h2q) (hq_mem.mpr h2p)

/-- **Signed `(p, q)` Prime-Power-Gap AP Family:**
Works for both `σ = 1` (`2 + p^e`) and `σ = -1` (`2 - p^e`) across `k ≡ 1 (mod 6)` and `k ≡ 3 (mod 6)`. -/
theorem crt_prime_pair_gap_family_signed_mem_A {σ : ℤ} {p q e₀ : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (he₀ : 1 ≤ e₀)
    (h2p : (2 : ZMod p) ^ q = 2)
    (he_mod : (σ : ZMod q) * (p : ZMod q) ^ e₀ = (2 : ZMod q) ^ p - 2) (t : ℕ) :
    let e := e₀ + (q - 1) * t
    1 < p ∧ 1 < p * q ∧ p ≠ p * q ∧
      p ∈ A (2 + σ * (p : ℤ) ^ e) ∧ p * q ∈ A (2 + σ * (p : ℤ) ^ e) := by
  intro e
  have he : 1 ≤ e := le_trans he₀ (Nat.le_add_right e₀ _)
  have hp_mem : p ∈ A (2 + σ * (p : ℤ) ^ e) := by
    refine (prime_mem_A_iff hp).mpr ?_
    rw [show (2 : ℤ) - (2 + σ * (p : ℤ) ^ e) = -(σ * (p : ℤ) ^ e) by ring]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : e ≠ 0)) σ)
  have h2q : (2 : ZMod q) ^ p = (2 + σ * (p : ℤ) ^ e : ZMod q) := by
    have : Fact q.Prime := ⟨hq⟩
    have hp_ne0 : (p : ZMod q) ≠ 0 := fun h0 => hpq (by
      have := (ZMod.natCast_eq_zero_iff p q).1 (by simpa using h0)
      exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp this).symm)
    have hflt : (p : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hp_ne0
    push_cast
    rw [show e = e₀ + (q - 1) * t from rfl, pow_add, pow_mul, hflt, one_pow, mul_one]
    linear_combination -he_mod
  have hpq_mem : p * q ∈ A (2 + σ * (p : ℤ) ^ e) :=
    (two_prime_add_mul_prime_pow_mem_A hp hq hpq he).mpr ⟨h2p, h2q⟩
  have h1pq : 1 < p * q := lt_of_lt_of_le hp.one_lt (Nat.le_mul_of_pos_right p hq.pos)
  have hne : p ≠ p * q := by
    intro h
    have h1 : p * 1 = p * q := by simpa using h
    exact hq.ne_one (Nat.mul_left_cancel hp.pos h1).symm
  exact ⟨hp.one_lt, h1pq, hne, hp_mem, hpq_mem⟩

/-- Infinite `k ≡ 1 (mod 6)` prime-power-gap family (even exponent, minus sign):
for ALL `m ≡ 12 [MOD 16]`, `(2 - 5^m) % 6 = 1`, `5 ∈ A (2 - 5^m)`, and `85 ∈ A (2 - 5^m)`. -/
theorem eighty_five_mem_A_two_sub_five_pow {m : ℕ} (hm : m % 16 = 12) :
    (2 - (5 : ℤ) ^ m) % 6 = 1 ∧ 5 ∈ A (2 - (5 : ℤ) ^ m) ∧ 85 ∈ A (2 - (5 : ℤ) ^ m) := by
  have hm1 : 1 ≤ m := by omega
  have hm_even : 2 ∣ m := ⟨m / 2, by omega⟩
  have hmod6 : (2 - (5 : ℤ) ^ m) % 6 = 1 := by
    have hm_eq : m = 2 * (m / 2) := by omega
    rw [hm_eq]
    have h25 : ((5 : ℤ) ^ 2) ^ (m / 2) ≡ 1 ^ (m / 2) [ZMOD 6] :=
      Int.ModEq.pow (m / 2) (by decide : (5 : ℤ) ^ 2 ≡ 1 [ZMOD 6])
    rw [one_pow] at h25
    have h6 : (6 : ℤ) ∣ (5 : ℤ) ^ (2 * (m / 2)) - 1 := by
      rw [pow_mul]; exact h25.symm.dvd
    obtain ⟨t, ht⟩ := h6
    have h5m : (5 : ℤ) ^ (2 * (m / 2)) = 6 * t + 1 := by linarith
    rw [h5m]
    omega
  have hres := crt_prime_pair_gap_family_signed_mem_A (σ := -1) (p := 5) (q := 17) (e₀ := 12)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (m / 16)
  have hm_eq : m = 12 + (17 - 1) * (m / 16) := by omega
  have h5_eq : (2 : ℤ) + (-1 : ℤ) * (5 : ℤ) ^ (12 + (17 - 1) * (m / 16)) = 2 - (5 : ℤ) ^ m := by
    rw [← hm_eq]; ring
  dsimp at hres
  rw [h5_eq] at hres
  exact ⟨hmod6, hres.2.2.2.1, hres.2.2.2.2⟩

/-- Infinite `k ≡ 1 (mod 6)` prime-power-gap family (odd exponent, plus sign):
for ALL `m ≡ 15 [MOD 72]`, `(2 + 5^m) % 6 = 1`, `5 ∈ A (2 + 5^m)`, and `365 ∈ A (2 + 5^m)`. -/
theorem three_hundred_sixty_five_mem_A_two_add_five_pow {m : ℕ} (hm : m % 72 = 15) :
    (2 + (5 : ℤ) ^ m) % 6 = 1 ∧ 5 ∈ A (2 + (5 : ℤ) ^ m) ∧ 365 ∈ A (2 + (5 : ℤ) ^ m) := by
  have hmod6 : (2 + (5 : ℤ) ^ m) % 6 = 1 := by
    have hm_eq : m = 2 * (m / 2) + 1 := by omega
    rw [hm_eq, pow_add, pow_one]
    have h25 : ((5 : ℤ) ^ 2) ^ (m / 2) ≡ 1 ^ (m / 2) [ZMOD 6] :=
      Int.ModEq.pow (m / 2) (by decide : (5 : ℤ) ^ 2 ≡ 1 [ZMOD 6])
    rw [one_pow] at h25
    have h6 : (6 : ℤ) ∣ (5 : ℤ) ^ (2 * (m / 2)) - 1 := by
      rw [pow_mul]; exact h25.symm.dvd
    obtain ⟨t, ht⟩ := h6
    have h5m : (5 : ℤ) ^ (2 * (m / 2)) * 5 = (6 * t + 1) * 5 := by linarith
    rw [h5m]
    omega
  have hres := crt_prime_pair_gap_family_signed_mem_A (σ := 1) (p := 5) (q := 73) (e₀ := 15)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (m / 72)
  have hm_eq : m = 15 + (73 - 1) * (m / 72) := by omega
  have h5_eq : (2 : ℤ) + (1 : ℤ) * (5 : ℤ) ^ (15 + (73 - 1) * (m / 72)) = 2 + (5 : ℤ) ^ m := by
    rw [← hm_eq]; ring
  dsimp at hres
  rw [h5_eq] at hres
  exact ⟨hmod6, hres.2.2.2.1, by simpa [show 5 * 73 = 365 by norm_num] using hres.2.2.2.2⟩

/-- Infinite `k ≡ 1 (mod 6)` prime-power-gap family (both exponent parities, `p = 7`):
for ALL `m ≡ 1 [MOD 3]`, `(2 - 7^m) % 6 = 1`, `7 ∈ A (2 - 7^m)`, and `133 ∈ A (2 - 7^m)`. -/
theorem one_hundred_thirty_three_mem_A_two_sub_seven_pow {m : ℕ} (hm : m % 3 = 1) :
    (2 - (7 : ℤ) ^ m) % 6 = 1 ∧ 7 ∈ A (2 - (7 : ℤ) ^ m) ∧ 133 ∈ A (2 - (7 : ℤ) ^ m) := by
  have hmod6 : (2 - (7 : ℤ) ^ m) % 6 = 1 := by
    have h7 : (7 : ℤ) ^ m ≡ 1 ^ m [ZMOD 6] := Int.ModEq.pow m (by decide : (7 : ℤ) ≡ 1 [ZMOD 6])
    rw [one_pow] at h7
    have h6 : (6 : ℤ) ∣ (7 : ℤ) ^ m - 1 := h7.symm.dvd
    obtain ⟨t, ht⟩ := h6
    have h7m : (7 : ℤ) ^ m = 6 * t + 1 := by linarith
    rw [h7m]
    omega
  have hm1 : 1 ≤ m := by omega
  have h7 : 7 ∈ A (2 - (7 : ℤ) ^ m) := by
    refine (prime_mem_A_iff (by decide : Nat.Prime 7)).mpr ?_
    rw [show (2 : ℤ) - (2 - (7 : ℤ) ^ m) = (7 : ℤ) ^ m by ring]
    exact dvd_pow_self _ (by omega : m ≠ 0)
  have h133 : 133 ∈ A (2 - (7 : ℤ) ^ m) := by
    rw [show (133 : ℕ) = 7 * 19 by norm_num]
    have hsub_eq : 2 - (7 : ℤ) ^ m = 2 + (-1 : ℤ) * (7 : ℤ) ^ m := by ring
    rw [hsub_eq]
    refine (two_prime_add_mul_prime_pow_mem_A (σ := -1) (p := 7) (q := 19) (r := m)
      (by decide) (by decide) (by decide) hm1).mpr ?_
    refine ⟨by decide, ?_⟩
    have h2 : (2 : ZMod 19) ^ 7 = (2 + (-1 : ℤ) * (7 : ℤ) ^ 1 : ZMod 19) := by decide
    have h7_3 : (7 : ZMod 19) ^ 3 = 1 := by decide
    have hm_eq : m = 3 * (m / 3) + 1 := by omega
    push_cast
    rw [hm_eq, pow_add, pow_mul, h7_3, one_pow, one_mul, pow_one]
    simpa using h2
  exact ⟨hmod6, h7, h133⟩

/-! ## 4. Exact Minus-Target Power Transfer & `c ≡ 5 (mod 6)` `3^r` Transfer -/

private lemma zmod_pow_prime_pow_aux {p : ℕ} (hp : p.Prime) (z : ZMod p) :
    ∀ r : ℕ, z ^ (p ^ r) = z
  | 0 => by simp
  | r + 1 => by
    have : Fact p.Prime := ⟨hp⟩
    rw [pow_succ, pow_mul, ZMod.pow_card, zmod_pow_prime_pow_aux hp z r]

theorem zmod_pow_m_eq_neg_one_iff_div_gcd_eq_two_helper {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {x : ZMod p} (_hx0 : x ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    x ^ m = -1 ↔ orderOf x / Nat.gcd (orderOf x) m = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hneg_ne1 : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h20 : (2 : ZMod p) = 0 := by linear_combination -h
    have h2p : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h20)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2p)
  have hord_eq : orderOf (x ^ m) = orderOf x / Nat.gcd (orderOf x) m := orderOf_pow' x (by omega)
  rw [← hord_eq]
  constructor
  · intro hxm
    rw [hxm]
    exact orderOf_eq_prime (by norm_num) hneg_ne1
  · intro hord2
    have hsq : (x ^ m) ^ 2 = 1 := by
      rw [← hord2]
      exact pow_orderOf_eq_one (x ^ m)
    have hne1 : x ^ m ≠ 1 := by
      intro h1
      rw [h1, orderOf_one] at hord2
      omega
    have hfac : (x ^ m - 1) * (x ^ m + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with hsub | hadd
    · exact absurd (sub_eq_zero.mp hsub) hne1
    · exact eq_neg_of_add_eq_zero_left hadd

private lemma int_dvd_prod_primeFactors_p6 {n : ℕ} (hn : 0 < n) {X : ℤ}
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

/-- **Exact Minus-Target Power-Transfer IFF (Track B):**
For `c ≠ 0`, `t ∈ A c`, and `1 ≤ m`:
`m * t ∈ A (-(c ^ m))` holds iff:
1) `t` is a power of `2` (`∃ s : ℕ, t = 2 ^ s`),
2) `2 ∣ m → Even c`, and
3) for every odd prime `p ∣ m`, `¬ (p : ℤ) ∣ c` and
   `orderOf ((2 : ZMod p) ^ t * (c : ZMod p)⁻¹) / gcd(...) = 2`. -/
theorem exact_neg_power_transfer_mem_A_iff {c : ℤ} (hc0 : c ≠ 0) {t m : ℕ}
    (ht : t ∈ A c) (hm : 1 ≤ m) :
    m * t ∈ A (-(c ^ m)) ↔
      (∃ s : ℕ, t = 2 ^ s) ∧
      (2 ∣ m → Even c) ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ m →
        ¬ (p : ℤ) ∣ c ∧
          orderOf ((2 : ZMod p) ^ t * (c : ZMod p)⁻¹) /
            Nat.gcd (orderOf ((2 : ZMod p) ^ t * (c : ZMod p)⁻¹)) m = 2 := by
  constructor
  · intro hmt
    have ht_pow2 : ∃ s : ℕ, t = 2 ^ s := by
      have hno_odd : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ t := by
        intro p hp hp2 hpt
        have : Fact p.Prime := ⟨hp⟩
        have hpc : ¬ (p : ℤ) ∣ c := fun hpk =>
          not_dvd_of_mem_A_of_odd_prime_dvd_k hp hp2 hpk ht hpt
        have hp_t : (p : ℤ) ∣ (2 : ℤ) ^ t - c :=
          (Int.natCast_dvd_natCast.mpr hpt).trans ht.2
        have h2t_c : (2 : ZMod p) ^ t = (c : ZMod p) := by
          have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hp_t
          push_cast at hz
          exact sub_eq_zero.mp hz
        have hp_mt : (p : ℤ) ∣ (2 : ℤ) ^ (m * t) - (-(c ^ m)) :=
          (Int.natCast_dvd_natCast.mpr (hpt.trans (dvd_mul_left t m))).trans hmt.2
        have h2mt_neg : (2 : ZMod p) ^ (m * t) = -((c : ZMod p) ^ m) := by
          have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hp_mt
          push_cast at hz
          exact sub_eq_zero.mp hz
        have hcm_eq : (c : ZMod p) ^ m = -((c : ZMod p) ^ m) := by
          rw [mul_comm, pow_mul, h2t_c] at h2mt_neg
          exact h2mt_neg
        have h2cm : (2 : ZMod p) * (c : ZMod p) ^ m = 0 := by linear_combination hcm_eq
        have h2ne0 : (2 : ZMod p) ≠ 0 := fun h0 => hp2 (by
          have := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h0)
          exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
        have hcne0 : (c : ZMod p) ≠ 0 := fun h0 =>
          hpc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).1 h0)
        rcases mul_eq_zero.mp h2cm with h2z | hcz
        · exact h2ne0 h2z
        · exact pow_ne_zero m hcne0 hcz
      refine ⟨t.factorization 2, ?_⟩
      have hprod := Nat.prod_primeFactors_pow_factorization ht.1.ne'
      have hsub : t.primeFactors ⊆ {2} := fun p hp =>
        Finset.mem_singleton.mpr (by
          by_contra hp2
          exact hno_odd p (Nat.prime_of_mem_primeFactors hp) hp2 (Nat.dvd_of_mem_primeFactors hp))
      by_cases h2t : 2 ∈ t.primeFactors
      · have heq : t.primeFactors = {2} :=
          Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr h2t)
        rw [heq, Finset.prod_singleton] at hprod
        exact hprod
      · have hemp : t.primeFactors = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          have hp2 := Finset.mem_singleton.mp (hsub hp)
          exact h2t (hp2 ▸ hp)
        have hf2 : t.factorization 2 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun h2 =>
            h2t (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, ht.1.ne'⟩)
        rw [hemp, Finset.prod_empty] at hprod
        rw [hf2, pow_zero, hprod]
    refine ⟨ht_pow2, ?_, ?_⟩
    · intro h2m
      have h2_mt : (2 : ℤ) ∣ (2 : ℤ) ^ (m * t) - (-(c ^ m)) :=
        (Int.natCast_dvd_natCast.mpr (h2m.trans (dvd_mul_right m t))).trans hmt.2
      have hmt_pos : 1 ≤ m * t := Nat.mul_pos hm ht.1
      have h2_pow : (2 : ℤ) ∣ (2 : ℤ) ^ (m * t) := dvd_pow_self 2 (by omega : m * t ≠ 0)
      have h2_cm : (2 : ℤ) ∣ c ^ m := by
        have h1 : (2 : ℤ) ∣ (2 : ℤ) ^ (m * t) + c ^ m := by simpa [sub_neg_eq_add] using h2_mt
        have h2 := dvd_sub h1 h2_pow
        simpa using h2
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hzc : (c : ZMod 2) ^ m = 0 := by
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (c ^ m) 2).2 h2_cm
      have hc2 : (c : ZMod 2) = 0 := eq_zero_of_pow_eq_zero hzc
      have h2c : (2 : ℤ) ∣ c := (ZMod.intCast_zmod_eq_zero_iff_dvd c 2).1 hc2
      obtain ⟨q, hq⟩ := h2c
      exact ⟨q, by omega⟩
    · intro p hp hp2 hpm
      have : Fact p.Prime := ⟨hp⟩
      have hp_dvd : (p : ℤ) ∣ (2 : ℤ) ^ (m * t) - (-(c ^ m)) :=
        (Int.natCast_dvd_natCast.mpr (hpm.trans (dvd_mul_right m t))).trans hmt.2
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hp_dvd
      push_cast at hz
      have heq_p : (2 : ZMod p) ^ (m * t) = -((c : ZMod p) ^ m) := sub_eq_zero.mp hz
      have h2ne0 : (2 : ZMod p) ≠ 0 := fun h0 => hp2 (by
        have := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h0)
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
      have hpc : ¬ (p : ℤ) ∣ c := by
        intro hpc
        have hcz : (c : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).2 hpc
        rw [hcz, zero_pow (by omega : m ≠ 0), neg_zero] at heq_p
        exact pow_ne_zero (m * t) h2ne0 heq_p
      refine ⟨hpc, ?_⟩
      have hcne0 : (c : ZMod p) ≠ 0 := fun h0 =>
        hpc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).1 h0)
      have hxne0 : (2 : ZMod p) ^ t * (c : ZMod p)⁻¹ ≠ 0 :=
        mul_ne_zero (pow_ne_zero t h2ne0) (inv_ne_zero hcne0)
      rw [← zmod_pow_m_eq_neg_one_iff_div_gcd_eq_two_helper hp hp2 hxne0 hm, mul_pow, ← pow_mul,
        mul_comm t m, heq_p, neg_mul, ← mul_pow, mul_inv_cancel₀ hcne0, one_pow]
  · rintro ⟨⟨s, rfl⟩, h2c, hodd⟩
    refine ⟨Nat.mul_pos hm (by positivity), ?_⟩
    refine int_dvd_prod_primeFactors_p6 (Nat.mul_pos hm (by positivity)) fun q hq_pf => ?_
    have hq := Nat.prime_of_mem_primeFactors hq_pf
    let a := (2 ^ s).factorization q
    let r := m.factorization q
    have hfac : (m * 2 ^ s).factorization q = r + a := by
      rw [Nat.factorization_mul (by omega) (by positivity), Finsupp.add_apply]
    rw [hfac]
    by_cases hq2 : q = 2
    · subst hq2
      have ha_eq : a = s := by
        dsimp [a]
        rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
      rw [ha_eq]
      have h2s_dvd_c : ((2 ^ s : ℕ) : ℤ) ∣ c :=
        two_pow_dvd_k_of_mem_A ht (dvd_refl (2 ^ s))
      rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
      · rw [hr0, zero_add]
        have hs_le_ms : s ≤ m * 2 ^ s :=
          Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left (2 ^ s) hm)
        have h2s_pow : ((2 ^ s : ℕ) : ℤ) ∣ (2 : ℤ) ^ (m * 2 ^ s) := by
          push_cast; exact pow_dvd_pow (2 : ℤ) hs_le_ms
        have h2s_cm : ((2 ^ s : ℕ) : ℤ) ∣ c ^ m :=
          h2s_dvd_c.trans (dvd_pow_self c (by omega))
        simpa [sub_neg_eq_add] using dvd_add h2s_pow h2s_cm
      · have h2r_dvd_m : 2 ^ r ∣ m := Nat.ordProj_dvd m 2
        have h2m : 2 ∣ m := (Nat.pow_dvd_pow 2 hr_pos).trans h2r_dvd_m
        obtain ⟨c1, hc1⟩ := h2c h2m
        have h2c_int : (2 : ℤ) ∣ c := ⟨c1, by omega⟩
        have hc_abs_pos : 0 < c.natAbs := Int.natAbs_pos.mpr hc0
        have h2_cabs : 2 ∣ c.natAbs := Int.natCast_dvd.mp (by simpa using h2c_int)
        let vc := c.natAbs.factorization 2
        have hvc1 : 1 ≤ vc := Nat.Prime.factorization_pos_of_dvd Nat.prime_two hc_abs_pos.ne' h2_cabs
        have hvcs : s ≤ vc := by
          have h2s_cabs : 2 ^ s ∣ c.natAbs := Int.natCast_dvd.mp (by simpa using h2s_dvd_c)
          exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hc_abs_pos.ne').mp h2s_cabs
        have hle_mvc : r + s ≤ m * vc := by
          by_cases hs0 : s = 0
          · subst hs0
            have h2r_le : 2 ^ r ≤ m := Nat.le_of_dvd hm h2r_dvd_m
            have hr_le_m : r ≤ m := Nat.lt_two_pow_self.le.trans h2r_le
            calc r + 0 = r := add_zero r
              _ ≤ m := hr_le_m
              _ = m * 1 := (mul_one m).symm
              _ ≤ m * vc := Nat.mul_le_mul_left m hvc1
          · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
            have h2r_le : 2 ^ r ≤ m := Nat.le_of_dvd hm h2r_dvd_m
            have hr1_le : r + 1 ≤ 2 ^ r := Nat.lt_two_pow_self
            have hmul : (r + 1) * s ≤ m * vc := Nat.mul_le_mul (by omega) hvcs
            have hs_plus : s + r ≤ (r + 1) * s := by
              have : r ≤ r * s := Nat.le_mul_of_pos_right r hs1
              nlinarith
            omega
        have hvc_dvd_c : ((2 ^ vc : ℕ) : ℤ) ∣ c :=
          Int.natCast_dvd.mpr (Nat.ordProj_dvd c.natAbs 2)
        have hrs_dvd_cm : ((2 ^ (r + s) : ℕ) : ℤ) ∣ c ^ m := by
          have h1 : ((2 ^ (r + s) : ℕ) : ℤ) ∣ ((2 ^ (m * vc) : ℕ) : ℤ) :=
            Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 hle_mvc)
          have h2 : ((2 ^ (m * vc) : ℕ) : ℤ) ∣ c ^ m := by
            rw [mul_comm m vc, pow_mul, Nat.cast_pow]
            exact pow_dvd_pow_of_dvd hvc_dvd_c m
          exact h1.trans h2
        have hrs_dvd_mt : 2 ^ (r + s) ∣ m * 2 ^ s := by
          rw [pow_add]
          exact mul_dvd_mul_right h2r_dvd_m (2 ^ s)
        have hrs_le_mt : r + s ≤ m * 2 ^ s :=
          Nat.lt_two_pow_self.le.trans (Nat.le_of_dvd (Nat.mul_pos hm (by positivity)) hrs_dvd_mt)
        have hrs_dvd_2mt : ((2 ^ (r + s) : ℕ) : ℤ) ∣ (2 : ℤ) ^ (m * 2 ^ s) := by
          have h2mt_cast : (2 : ℤ) ^ (m * 2 ^ s) = ((2 ^ (m * 2 ^ s) : ℕ) : ℤ) := by push_cast; rfl
          rw [h2mt_cast]
          exact Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 hrs_le_mt)
        simpa [sub_neg_eq_add] using dvd_add hrs_dvd_2mt hrs_dvd_cm
    · have ha0 : a = 0 := by
        dsimp [a]
        exact Nat.factorization_eq_zero_of_not_dvd fun hq2s =>
          hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hq2s))
      rw [ha0, add_zero]
      have hr_pos : 1 ≤ r := by
        have hq_dvd_prod := Nat.dvd_of_mem_primeFactors hq_pf
        have hq_not_2s : ¬ q ∣ 2 ^ s := fun hq2s =>
          hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hq2s))
        have hqm : q ∣ m := (hq.coprime_iff_not_dvd.mpr hq_not_2s).dvd_of_dvd_mul_right hq_dvd_prod
        exact Nat.Prime.factorization_pos_of_dvd hq (by omega) hqm
      have hqr_m : q ^ r ∣ m := Nat.ordProj_dvd m q
      have hqm : q ∣ m := (dvd_pow_self q (by omega)).trans hqr_m
      obtain ⟨hqc, hord_div⟩ := hodd q hq hq2 hqm
      let u := m / q ^ r
      have hu_mul : q ^ r * u = m := Nat.mul_div_cancel' hqr_m
      have hu_pos : 0 < u := Nat.div_pos (Nat.le_of_dvd hm hqr_m) (pow_pos hq.pos r)
      have : Fact q.Prime := ⟨hq⟩
      have h2ne0 : (2 : ZMod q) ≠ 0 := fun h0 => hq2 (by
        have := (ZMod.natCast_eq_zero_iff 2 q).1 (by simpa using h0)
        exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this)
      have hc_ne0 : (c : ZMod q) ≠ 0 := fun h0 =>
        hqc ((ZMod.intCast_zmod_eq_zero_iff_dvd c q).1 h0)
      have hx_ne0 : (2 : ZMod q) ^ (2 ^ s) * (c : ZMod q)⁻¹ ≠ 0 :=
        mul_ne_zero (pow_ne_zero (2 ^ s) h2ne0) (inv_ne_zero hc_ne0)
      have hxm_neg1 : ((2 : ZMod q) ^ (2 ^ s) * (c : ZMod q)⁻¹) ^ m = -1 :=
        (zmod_pow_m_eq_neg_one_iff_div_gcd_eq_two_helper hq hq2 hx_ne0 hm).mpr hord_div
      have hq_odd : Odd (q ^ r) := (hq.odd_of_ne_two hq2).pow
      have hxu_neg1 : ((2 : ZMod q) ^ (2 ^ s) * (c : ZMod q)⁻¹) ^ u = -1 := by
        rw [← hu_mul, mul_comm (q ^ r) u, pow_mul, zmod_pow_prime_pow_aux hq _ r] at hxm_neg1
        exact hxm_neg1
      have h2us_cu : (2 : ZMod q) ^ (u * 2 ^ s) = -((c : ZMod q) ^ u) := by
        have h1 := congrArg (· * (c : ZMod q) ^ u) hxu_neg1
        rw [← mul_pow, mul_assoc, inv_mul_cancel₀ hc_ne0, mul_one, neg_one_mul, ← pow_mul,
          mul_comm (2 ^ s) u] at h1
        exact h1
      have hmod_1 : (2 : ℤ) ^ (u * 2 ^ s) ≡ -(c ^ u) [ZMOD ((q ^ 1 : ℕ) : ℤ)] := by
        rw [pow_one, Int.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [h2us_cu, sub_neg_eq_add, neg_add_cancel]
      have hlift := modEq_pow_prime_pow_from_ge hq (by decide : 1 ≤ 1) hmod_1 r
      rw [← pow_mul, mul_comm (u * 2 ^ s) (q ^ r), ← mul_assoc, hu_mul, hq_odd.neg_pow,
        ← pow_mul, mul_comm u (q ^ r), hu_mul] at hlift
      have hmod_r : (2 : ℤ) ^ (m * 2 ^ s) ≡ -(c ^ m) [ZMOD ((q ^ r : ℕ) : ℤ)] :=
        hlift.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow q (by omega : r ≤ 1 + r)))
      exact hmod_r.symm.dvd

/-- **Unconditional `3^r` Power Transfer on `c ≡ 5 (mod 6)`:**
For EVERY integer `c` with `c % 6 = 5` and EVERY `r : ℕ`, EVERY `t ∈ A c` satisfies
`3 ^ r * t ∈ A (c ^ (3 ^ r))`. -/
theorem mod_six_eq_five_pow_three_pow_mem_A {c : ℤ} (hc6 : c % 6 = 5) (r : ℕ)
    {t : ℕ} (ht : t ∈ A c) :
    3 ^ r * t ∈ A (c ^ (3 ^ r)) := by
  have hc0 : c ≠ 0 := by omega
  have hm1 : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by decide)
  refine (exact_power_transfer_mem_A_iff hc0 ht hm1).mpr ⟨?_, ?_⟩
  · intro h2
    exfalso
    have h2_not : ¬ 2 ∣ 3 ^ r := fun h => by
      have := Nat.prime_two.dvd_of_dvd_pow h
      omega
    exact h2_not h2
  · intro p hp hp2 hpm
    have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow hpm)
    subst hp3
    refine ⟨by omega, ?_⟩
    have hc_odd : c % 2 = 1 := by omega
    have ht_odd : Odd t := odd_of_mem_A_of_odd hc_odd ht
    have hc_mod3 : (c : ZMod 3) = 2 := by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (c - 2) 3).2 (by omega : (3 : ℤ) ∣ c - 2)
      push_cast at hz
      exact sub_eq_zero.mp hz
    have h2t_mod3 : (2 : ZMod 3) ^ t = 2 := by
      obtain ⟨s, rfl⟩ := ht_odd
      rw [pow_add, pow_mul, pow_one, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow, one_mul]
    have hinv : ((2 : ZMod 3) ^ t * (c : ZMod 3)⁻¹) = 1 := by
      have h2_ne0 : (2 : ZMod 3) ≠ 0 := by decide
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      rw [h2t_mod3, hc_mod3]
      exact mul_inv_cancel₀ h2_ne0
    rw [hinv, orderOf_one]
    exact one_dvd _

/-- Infinitude transfer along `3^r` for `c ≡ 5 (mod 6)`:
`(solutionSet c).Infinite → (solutionSet (c ^ (3 ^ r))).Infinite`. -/
theorem mod_six_eq_five_pow_three_pow_infinite {c : ℤ} (hc6 : c % 6 = 5) (r : ℕ)
    (hinf : (solutionSet c).Infinite) :
    (solutionSet (c ^ (3 ^ r))).Infinite := by
  have hc_ne1 : c ≠ 1 := by omega
  have hc3_mod6 : (c ^ (3 ^ r)) % 6 = 5 := by
    have hmod : c ^ (3 ^ r) ≡ 5 ^ (3 ^ r) [ZMOD 6] :=
      Int.ModEq.pow (3 ^ r) (by
        rw [Int.modEq_iff_dvd]
        omega)
    have h5_odd : Odd (3 ^ r) := (by decide : Odd 3).pow
    have h5_pow : (5 : ℤ) ^ (3 ^ r) ≡ 5 [ZMOD 6] := by
      obtain ⟨s, hs⟩ := h5_odd
      rw [hs, pow_add, pow_mul, pow_one]
      have h25 : ((5 : ℤ) ^ 2) ^ s ≡ 1 ^ s [ZMOD 6] :=
        Int.ModEq.pow s (by decide : (5 : ℤ) ^ 2 ≡ 1 [ZMOD 6])
      rw [one_pow] at h25
      simpa [one_mul] using h25.mul_right 5
    have htot := hmod.trans h5_pow
    have h6 : (6 : ℤ) ∣ c ^ (3 ^ r) - 5 := htot.symm.dvd
    omega
  have hcr_ne1 : c ^ (3 ^ r) ≠ 1 := by omega
  rw [solutionSet_eq_A hc_ne1] at hinf
  rw [solutionSet_eq_A hcr_ne1]
  have hf_inj : Set.InjOn (fun t => 3 ^ r * t) (A c) :=
    fun x _ y _ hxy => Nat.mul_left_cancel (by positivity) hxy
  refine (hinf.image hf_inj).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  exact mod_six_eq_five_pow_three_pow_mem_A hc6 r ht

end ProofGen.Erdos479

