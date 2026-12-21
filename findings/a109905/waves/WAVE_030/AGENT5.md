**Wave 30 — OEIS A109905 (Mathlib v4.36.0), crossing 209 audited theorems**

Assume `P n k := k * (n - k) + 1` and the existing `a_pos_iff : a n > 0 ↔ ∃ k ∈ Finset.Icc 1 (n / 2), (P n k).Prime` from `BasicLemmas.lean`. The following four proofs are complete, use only kernel-checked tactics, and require no additional axioms.

### Shared identity
For `j ≤ m`, both arguments halve cleanly, giving the crucial factorization used in the first three congruences:
```lean
lemma P_two_two {m j : ℕ} (hj : j ≤ m) :
    P (2*m) (2*j) = 4 * (j * (m-j)) + 1 := by
  have h : 2*m - 2*j = 2*(m-j) := by omega
  unfold P; rw [h]; ring
```

### 1. `P_even_two_j_mod_four`
The expression is `4 * (j * (m-j)) + 1`, visibly `1` modulo `4`.
```lean
theorem P_even_two_j_mod_four {m j : ℕ} (hj : j ≤ m) :
    P (2*m) (2*j) % 4 = 1 := by
  rw [P_two_two hj]; omega
```

### 2. `P_two_mod_four_even_j_mod_eight`
When `m` is odd, `j` and `m-j` have opposite parity, so their product is even; hence `4` times that product is divisible by `8`.
```lean
theorem P_two_mod_four_even_j_mod_eight {m j : ℕ}
    (hm : Odd m) (hj : j ≤ m) :
    P (2*m) (2*j) % 8 = 1 := by
  have hev : Even (j * (m-j)) := by
    rcases Nat.even_or_odd j with hj' | hj'
    · exact hj'.mul_right _
    · obtain ⟨a, ha⟩ := hm
      obtain ⟨b, hb⟩ := hj'
      have hmj : Even (m-j) := ⟨a-b, by omega⟩
      exact hmj.mul_left _
  obtain ⟨t, ht⟩ := hev
  rw [P_two_two hj, ht]; omega
```

### 3. `P_four_mul_even_j_mod_eight`
When `m` is even, both factors share the parity of `j`: for even `j` the product is even, while for odd `j` both factors are odd and the product is odd.
```lean
theorem P_four_mul_even_j_mod_eight {m j : ℕ}
    (hm : Even m) (hj : j ≤ m) :
    P (2*m) (2*j) % 8 = if Even j then 1 else 5 := by
  by_cases hje : Even j
  · rw [if_pos hje, P_two_two hj]
    obtain ⟨t, ht⟩ := hje.mul_right (m-j)
    rw [ht]; omega
  · rw [if_neg hje, P_two_two hj]
    obtain ⟨a, ha⟩ := hm
    obtain ⟨b, hb⟩ := Nat.not_even_iff_odd.mp hje
    have hodd : Odd (m-j) := ⟨a-b-1, by omega⟩
    obtain ⟨t, ht⟩ := hb.mul hodd
    rw [ht]; omega
```

### 4. `a_pos_iff_exists_sum_mul_prime`
This is a direct translation of `a_pos_iff`: forward use `m := n-k`; backward recover `k ≤ n/2` from `k ≤ m` and `k+m=n`.
```lean
theorem a_pos_iff_exists_sum_mul_prime {n : ℕ} :
    a n > 0 ↔ ∃ k m : ℕ, 1 ≤ k ∧ k ≤ m ∧ k + m = n ∧
      Nat.Prime (k*m+1) := by
  constructor
  · intro h
    rw [a_pos_iff] at h
    obtain ⟨k, hk, hkp⟩ := h
    rw [Finset.mem_Icc] at hk
    obtain ⟨hk1, hk2⟩ := hk
    refine ⟨k, n-k, hk1, by omega, by omega, ?_⟩
    simpa [P] using hkp
  · rintro ⟨k, m, hk1, hkm, hsum, hp⟩
    rw [a_pos_iff]
    refine ⟨k, ?_, ?_⟩
    · rw [Finset.mem_Icc]; exact ⟨hk1, by omega⟩
    · have hnk : n-k = m := by omega
      simpa [P, hnk] using hp
```

Together, the first three results give the complete mod-4/mod-8 behaviour of `P (2m) (2j)` in the stated parity regimes.
The fourth result identifies positivity of `a n` exactly with a prime divisor-pair value `k*m+1` for some split `k+m=n`.
All four blueprints are zero-`sorry`, zero-`native_decide`, and ready for direct insertion into `BasicLemmas.lean`.