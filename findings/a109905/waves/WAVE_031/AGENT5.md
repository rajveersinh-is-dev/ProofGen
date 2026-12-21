# OEIS A109905 — Wave 31 blueprints (Mathlib v4.36.0; toward 213 audited theorems)

Interfaces from prior waves, unchanged: `P n k := k*(n-k)+1`; `a_eq_zero_iff : a n = 0 ↔ ∀ k, 1 ≤ k → k ≤ n/2 → ¬(P n k).Prime` (from `a_pos_iff`); and `P_even_eq_sq_sub_sq {m k} (hk : k ≤ m) : P (2*m) k + (m-k)^2 = m^2+1`.

### 1. Even case
```lean
theorem a_even_eq_zero_iff_ne_prime_add_sq (m : ℕ) (hm : 1 ≤ m) :
    a (2*m) = 0 ↔ ∀ p r : ℕ, p.Prime → p + r^2 ≠ m^2 + 1 := by
  constructor
  · intro h0 p r hp heq
    have hr : r < m := by
      by_contra h; push_neg at h
      have hle : m^2 ≤ r^2 := Nat.pow_le_pow_left h 2
      have hp2 : 2 ≤ p := hp.two_le; omega
    have hsum : P (2*m) (m-r) + (m-(m-r))^2 = m^2+1 :=
      P_even_eq_sq_sub_sq (by omega)
    rw [show m-(m-r) = r by omega] at hsum
    have hP : P (2*m) (m-r) = p := by omega
    exact (a_eq_zero_iff.mp h0 _ (by omega) (by omega)) (by rwa [hP])
  · intro h
    refine a_eq_zero_iff.mpr ?_
    intro k hk1 hk2 hprime
    exact h _ _ hprime (P_even_eq_sq_sub_sq (by omega))
```

### 2. Parity case
```lean
lemma four_mul_P_eq {n s k : ℕ} (hk : n = s + 2*k) :
    4 * P n k = n^2 + 4 - s^2 := by
  have h1 : s ≤ n := by omega
  have h2 : s^2 ≤ n^2 := Nat.pow_le_pow_left h1 2
  have h3 : k ≤ n := by omega
  have hz : ((4 * P n k : ℕ) : ℤ) = ((n^2+4-s^2 : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h2, Nat.cast_sub h3]
    simp only [P]; rw [hk]; push_cast; ring
  exact Nat.cast_injective hz

theorem a_zero_iff_forall_parity_composite (n : ℕ) (hn : 2 ≤ n) :
    a n = 0 ↔ ∀ s : ℕ, s + 2 ≤ n → s % 2 = n % 2 →
      ¬ ((n^2 + 4 - s^2) / 4).Prime := by
  constructor
  · intro h0 s hs2 hpar hprime
    obtain ⟨k, hk⟩ : ∃ k, n = s + 2*k := ⟨(n-s)/2, by omega⟩
    have hdiv : (n^2+4-s^2)/4 = P n k :=
      by have := four_mul_P_eq hk; omega
    rw [hdiv] at hprime
    exact (a_eq_zero_iff.mp h0 k (by omega) (by omega)) hprime
  · intro h
    refine a_eq_zero_iff.mpr ?_
    intro k hk1 hk2 hprime
    have hk' : n = (n-2*k) + 2*k := by omega
    have hdiv : (n^2+4-(n-2*k)^2)/4 = P n k :=
      by have := four_mul_P_eq hk'; omega
    exact h _ (by omega) (by omega) (by rwa [hdiv])
```

### 3. Seven never divides `N²+4`
```lean
theorem seven_not_dvd_sq_add_four (N : ℕ) : ¬ (7 ∣ N^2 + 4) := by
  intro h
  have hmod : (N^2+4) % 7 = 0 := Nat.dvd_iff_mod_eq_zero.mp h
  have hr : N%7=0 ∨ N%7=1 ∨ N%7=2 ∨ N%7=3 ∨ N%7=4 ∨ N%7=5 ∨ N%7=6 := by
    have := Nat.mod_lt N (show 0 < 7 by norm_num); omega
  have hcalc : (N^2+4) % 7 = ((N%7)^2+4) % 7 := by
    simp [pow_two, Nat.add_mod, Nat.mul_mod]
  rw [hcalc] at hmod
  rcases hr with h|h|h|h|h|h|h <;> rw [h] at hmod <;> norm_num at hmod
```
Hence squares mod `7` lie in `{0,1,2,4}`, so `N²+4 ≢ 0 (mod 7)` for every `N`.

### 4. Residues when `N ≡ 2,5 (mod 7)`
```lean
theorem seven_dvd_P_iff_of_mod_two_five (N k : ℕ) (hkN : k ≤ N)
    (hN : N % 7 = 2 ∨ N % 7 = 5) :
    7 ∣ P N k ↔ (k % 7 = 4 ∨ k % 7 = 5) ∧ N % 7 = 2 ∨
      (k % 7 = 2 ∨ k % 7 = 3) ∧ N % 7 = 5 := by
  have hk7 : k%7=0 ∨ k%7=1 ∨ k%7=2 ∨ k%7=3 ∨ k%7=4 ∨ k%7=5 ∨ k%7=6 := by
    have := Nat.mod_lt k (show 0 < 7 by norm_num); omega
  have hdvd : 7 ∣ P N k ↔ (P N k : ZMod 7) = 0 :=
    (ZMod.natCast_zmod_eq_zero_iff_dvd (P N k) 7).symm
  have hcast : (P N k : ZMod 7) =
      (k : ZMod 7) * ((N : ZMod 7) - (k : ZMod 7)) + 1 := by
    simp only [P, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hkN, Nat.cast_one]
  rw [hdvd, hcast]
  rcases hN with hN|hN <;> rcases hk7 with hk|hk|hk|hk|hk|hk|hk <;>
    rw [← ZMod.natCast_mod, ← ZMod.natCast_mod, hN, hk] <;> decide
```
The fourteen cases are exactly `k(2-k)+1≡0` for `k≡4,5`, and `k(5-k)+1≡0` for `k≡2,3 (mod 7)`.

Summary: the even case equates vanishing with absence of prime-plus-square representations of `m²+1`.
The parity case equates vanishing with non-primality of `(n²+4-s²)/4` along same-parity classes.
Modulo `7`, `N²+4` is never `0`, and `N≡2,5` restricts prime/P-divisibility residues as above.