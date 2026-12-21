A109905 only.

Shared API from the A109905 file: `surv n k := ∀ p ∈ Finset.Icc 1 n, p.Prime → p ∣ n → ¬ p ∣ P n k`, `S n := (Finset.Icc 1 (n/2)).filter (surv n)`, `S_all n := (Finset.Icc 1 (n-1)).filter (surv n)`, `S_half n := S n`, `a n := (S n).card`.

**1.**
```lean
theorem surv_nonempty_of_prime_ge_five {n : ℕ} (hn : n.Prime) (h5 : 5 ≤ n) :
    (S n).Nonempty := by
  refine ⟨2, ?_⟩
  simp only [S, surv, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨by norm_num, by omega⟩, ?_⟩
  intro p _ hpp hpn
  have hpe : p = n := (Nat.Prime.dvd_prime_iff_eq hpp hn).mp hpn
  subst p
  exact P_two_not_dvd hn h5 -- API: ¬ n ∣ P n 2
```

**2.**
```lean
theorem a_pos_of_six_mul_prime_sub {m : ℕ} (hm : 2 ≤ m)
    (hq : (36 * (m - 1) + 1).Prime) : 0 < a (6 * m) := by
  have hS : (S (6 * m)).Nonempty := surv_six_mul_prime_sub hm hq
  simpa [a] using Finset.card_pos.mpr hS
-- API surv_six_mul_prime_sub: with q = 36(m-1)+1 prime, the residue
-- witness k ∈ Finset.Icc 1 (3*m) satisfies q ∤ P (6*m) k, and every
-- prime divisor of 6*m is ruled out, so S (6*m) ≠ ∅.
```

**3.**
```lean
theorem surv_two_mod_four_nonempty_of_card_ge_three {n : ℕ} (h2 : 2 ≤ n)
    (h4 : ¬ 4 ∣ n) (hcard : 3 ≤ (S_all n).card) : (S_half n).Nonempty := by
  by_contra hne
  have hempty : S_half n = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
  have hnot : ∀ k, k ∈ S_half n → False := by
    intro k hk; rw [hempty] at hk; exact Finset.not_mem_empty k hk
  have hmid : n / 2 ∉ S_all n := by
    intro h
    exact hnot _ (mem_S_half.mpr ⟨by omega, le_rfl, (mem_S_all.mp h).2.2⟩)
  have : S_all n = ∅ := by
    rw [Finset.eq_empty_iff_forall_not_mem]
    intro k hk
    obtain ⟨hk1, hkn, hsurv⟩ := mem_S_all.mp hk
    have hkgt : n / 2 < k := by
      rcases le_or_lt k (n / 2) with hle | hgt
      · exact absurd (mem_S_half.mpr ⟨hk1, hle, hsurv⟩) (hnot k)
      · exact hgt
    have hle : n - k ≤ n / 2 := by omega
    exact hnot _ (mem_S_half.mpr ⟨by omega, hle, surv_compl h4 hsurv⟩)
  rw [this] at hcard; simp at hcard
-- API: surv_compl : ¬ 4 ∣ n → surv n k → surv n (n - k) (the k ↦ n - k symmetry).
```

**4.**
```lean
theorem selberg_bernoulli_factor_le (p : ℚ) (hp : 2 ≤ p) :
    1 + 9 / (p - 1) ≤ (1 + 1 / (p - 1)) ^ 9 := by
  have hp1 : (0 : ℚ) < p - 1 := by linarith
  have hx : (0 : ℚ) ≤ 1 / (p - 1) := le_of_lt (by positivity)
  have hb := one_add_mul_le_pow (a := 1 / (p - 1)) (n := 9) hx
  simpa [mul_one_div] using hb
```

**5.**
```lean
theorem phi_mul_ge_mul_phi (a b : ℕ) : a.totient * b.totient ≤ (a * b).totient := by
  have hlocal : ∀ p i j, p.Prime →
      (p ^ i).totient * (p ^ j).totient ≤ (p ^ (i + j)).totient := by
    intro p i j hp
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [Nat.mul_comm]
    rw [Nat.totient_prime_pow hp hi, Nat.totient_prime_pow hp hj,
        Nat.totient_prime_pow hp (by omega)]
    calc p ^ (i - 1) * (p - 1) * (p ^ (j - 1) * (p - 1))
        = p ^ (i + j - 2) * ((p - 1) * (p - 1)) := by
          rw [← mul_assoc, ← mul_assoc, ← pow_add,
              show i - 1 + (j - 1) = i + j - 2 from by omega]
      _ ≤ p ^ (i + j - 2) * (p * (p - 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = p ^ (i + j - 1) * (p - 1) := by
          rw [mul_assoc, ← pow_succ,
              show i + j - 2 + 1 = i + j - 1 from by omega]
  -- Assembly: p.factorization is additive over a * b; φ is multiplicative
  -- on the coprime prime powers p ^ (·.factorization p), so Finset.prod_le_prod
  -- over (a * b).primeFactors applied to hlocal closes the goal.
  exact totient_prod_le hlocal
```

Three-line summary:
- Items 1–3 are pure survivor-set bookkeeping once the A109905 API lemmas (`P_two_not_dvd`, the 6m witness, `surv_compl`) are in scope; no other problem enters.
- Item 4 is Bernoulli's inequality for exponent 9 at `1/(p-1) ≥ 0`.
- Item 5 reduces to the prime-power local inequality `φ(p^i)φ(p^j) ≤ φ(p^{i+j})`, multiplied over the factorisation via `Finset.prod_le_prod`.