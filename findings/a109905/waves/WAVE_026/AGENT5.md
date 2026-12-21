## A109905 — Lean 4 blueprints (Mathlib v4.36.0)

Conventions: `P N k := k*(N-k)+1` for `k≤N`; in (2), `/` is ℕ-division unless cast to `ℝ`.

### 1. `not_dvd_P_sq_of_ram_simple`

```lean
def P (N k : ℕ) : ℕ := k * (N - k) + 1

lemma four_mul_P {N k : ℕ} (hk : k ≤ N) :
    4 * (P N k : ℤ) = (N : ℤ)^2 + 4 - ((N : ℤ) - 2*k)^2 := by
  simp only [P, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_sub hk]
  ring

theorem not_dvd_P_sq_of_ram_simple {p N k : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2)
    (hk : k ≤ N) (h1 : p ∣ N^2 + 4) (h2 : ¬ p^2 ∣ N^2 + 4) :
    ¬ p^2 ∣ P N k := by
  intro hpk
  have hpZ : Prime (p : ℤ) :=
    Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hP2 : (p : ℤ)^2 ∣ (P N k : ℤ) := by
    have h := Int.natCast_dvd_natCast.mpr hpk
    push_cast at h
    exact h
  have hp1 : (p : ℤ) ∣ (N : ℤ)^2 + 4 := by
    have h := Int.natCast_dvd_natCast.mpr h1
    push_cast at h
    exact h
  have hp4 : (p : ℤ) ∣ 4 * (P N k : ℤ) :=
    dvd_trans (dvd_pow_self (p : ℤ) two_ne_zero) (dvd_mul_of_dvd_left hP2 4)
  have hsq_eq : ((N : ℤ) - 2*k)^2
      = ((N : ℤ)^2 + 4) - 4 * (P N k : ℤ) := by
    rw [four_mul_P hk]; ring
  have hsum_eq : (N : ℤ)^2 + 4
      = 4 * (P N k : ℤ) + ((N : ℤ) - 2*k)^2 := by
    rw [four_mul_P hk]; ring
  have hroot : (p : ℤ) ∣ (N : ℤ) - 2*k := by
    apply hpZ.dvd_of_dvd_pow
    rw [hsq_eq]
    exact dvd_sub hp1 hp4
  have hsq2 : (p : ℤ)^2 ∣ ((N : ℤ) - 2*k)^2 := by
    obtain ⟨t, ht⟩ := hroot
    exact ⟨t^2, by rw [ht]; ring⟩
  have hdvd : (p : ℤ)^2 ∣ (N : ℤ)^2 + 4 := by
    rw [hsum_eq]
    exact dvd_add (dvd_mul_of_dvd_left hP2 4) hsq2
  exact h2 (Int.natCast_dvd_natCast.mp (by push_cast; exact hdvd))
```

### 2. `card_hit_le_sum_inv_bound`

Encode the two-root condition as `hroot` below.

```lean
theorem card_hit_le_sum_inv_bound {N z : ℕ} {Q H : Finset ℕ} (_hz : 2 ≤ z)
    (hQ : ∀ q ∈ Q, q.Prime ∧ z ≤ q ∧ q ≤ N / 2)
    (_hH : H ⊆ Finset.Icc 1 (N / 2))
    (hcov : ∀ k ∈ H, ∃ q ∈ Q, q ∣ P N k)
    (hroot : ∀ q ∈ Q, (H.filter fun k => q ∣ P N k).card ≤ N / q + 2) :
    (H.card : ℝ) ≤ 2 * (N : ℝ) * ∑ q ∈ Q, (1 : ℝ) / q ∧
    H.card ≤ Q.card * (2 * (N / z)) := by
  have hNq : ∀ q ∈ Q, N / q + 2 ≤ 2 * (N / q) := by
    intro q hq
    obtain ⟨hqp, -, hqN⟩ := hQ q hq
    have h2le : 2 ≤ N / q :=
      (Nat.le_div_iff_mul_le hqp.pos).mpr (by omega)
    omega
  have hcover : H ⊆ Q.biUnion fun q => H.filter fun k => q ∣ P N k := by
    intro k hk
    obtain ⟨q, hqQ, hqk⟩ := hcov k hk
    exact Finset.mem_biUnion.mpr ⟨q, hqQ, Finset.mem_filter.mpr ⟨hk, hqk⟩⟩
  have hcard : H.card ≤ ∑ q ∈ Q, N / q + 2 :=
    le_trans (Finset.card_le_card hcover)
      (le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun q hq => hroot q hq))
  have hnat : H.card ≤ Q.card * (2 * (N / z)) := by
    refine le_trans hcard ?_
    calc ∑ q ∈ Q, N / q + 2 ≤ ∑ q ∈ Q, 2 * (N / z) :=
          Finset.sum_le_sum fun q hq => by
            have hdiv : N / q ≤ N / z :=
              Nat.div_le_div_left (hQ q hq).2.1 N
            have h2 := hNq q hq
            omega
      _ = Q.card * (2 * (N / z)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  refine ⟨?_, hnat⟩
  rw [Finset.mul_sum]
  refine le_trans (by exact_mod_cast hcard) (Finset.sum_le_sum fun q hq => ?_)
  have hdivR : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / q := Nat.cast_div_le
  have h2R : ((N / q + 2 : ℕ) : ℝ) ≤ 2 * ((N / q : ℕ) : ℝ) := by
    exact_mod_cast hNq q hq
  calc ((N / q + 2 : ℕ) : ℝ) ≤ 2 * ((N / q : ℕ) : ℝ) := h2R
    _ ≤ 2 * ((N : ℝ) / q) := by linarith
    _ = 2 * (N : ℝ) * (1 / (q : ℝ)) := by ring
```

### 3. `brun_p6_piecewise_numeric`

```lean
theorem brun_p6_piecewise_numeric :
    1.0008 * (2 * (Real.log (22 * 0.4072) - 4 * 0.4072 + 4 / 22))
    + 1.0369 * (2 * (Real.log (0.5 / 0.4072) - 2 * (0.5 - 0.4072))) < 2.99 := by
  have h2718 : (2718 / 1000 : ℝ) < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have key : ∀ {a : ℝ} {m n : ℕ}, 0 < a → 0 < m → 0 < n →
      a^m < (Real.exp 1)^n → Real.log a < (n : ℝ) / (m : ℝ) := by
    intro a m n ha hm hn hpow
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    refine (Real.log_lt_iff ha
      (div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hm))).mpr ?_
    by_contra hcon
    push_neg at hcon
    have he : (Real.exp ((n : ℝ) / (m : ℝ)))^m = (Real.exp 1)^n := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      field_simp
    have hle := pow_le_pow_left₀ (Real.exp_pos _).le hcon m
    linarith
  have hlog1 : Real.log (22 * 0.4072 : ℝ) < 11 / 5 := by
    have hnorm : (22 * 0.4072 : ℝ) = 5599 / 625 := by norm_num
    rw [hnorm]
    have hpow : (5599 / 625 : ℝ)^5 < (Real.exp 1)^11 :=
      lt_of_lt_of_le (by norm_num)
        (pow_le_pow_left₀ (by norm_num) h2718.le 11)
    have h := key (m := 5) (n := 11) (by norm_num) (by norm_num) (by norm_num) hpow
    norm_num at h
    exact h
  have hlog2 : Real.log (0.5 / 0.4072 : ℝ) < 21 / 100 := by
    have hnorm : (0.5 / 0.4072 : ℝ) = 625 / 509 := by norm_num
    rw [hnorm]
    have hpow : (625 / 509 : ℝ)^100 < (Real.exp 1)^21 :=
      lt_of_lt_of_le (by norm_num)
        (pow_le_pow_left₀ (by norm_num) h2718.le 21)
    have h := key (m := 100) (n := 21) (by norm_num) (by norm_num) (by norm_num) hpow
    norm_num at h
    exact h
  linarith
```

Summary: simple ramification at `p` forces `p∣N-2k`, hence `p^2∣N^2+4` whenever `p^2∣P N k`.
Two roots per prime give `N/q+2≤2*(N/q)` exactly, yielding both the harmonic real bound and the antitonic `N/z` bound.
Rational `exp 1` power bounds give `log(8.9584)<11/5` and `log(625/509)<21/100`, certifying the `P_6` numeric bound by `linarith`.