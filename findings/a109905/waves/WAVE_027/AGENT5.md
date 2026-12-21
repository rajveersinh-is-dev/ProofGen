Take `P N k := k * (N - k) + 1`; the `ℤ`-form below avoids truncated subtraction.

### Resultant divisibility
```lean
theorem gcd_P_shift_dvd {N k d : ℕ} (h : k + d ≤ N) :
    ((Nat.gcd (P N k) (P N (k + d)) : ℕ) : ℤ) ∣
      (d : ℤ) ^ 2 * ((N : ℤ) ^ 2 + 4 - (d : ℤ) ^ 2) := by
  set g : ℕ := Nat.gcd (P N k) (P N (k + d)) with hg
  have hk : k ≤ N := le_trans (Nat.le_add_right k d) h
  set E : ℤ → ℤ := fun t => t * ((N : ℤ) - t) + 1 with hE
  set s : ℤ := (N : ℤ) - 2 * (k : ℤ) - (d : ℤ) with hs
  have hP : ∀ m ≤ N, ((P N m : ℕ) : ℤ) = E (m : ℤ) := by
    intro m hm
    simp [hE, P, Nat.cast_sub hm]
  have h1 : (g : ℤ) ∣ E (k : ℤ) := by
    rw [← hP k hk]
    exact_mod_cast Nat.gcd_dvd_left _ _
  have h2 : (g : ℤ) ∣ E ((k : ℤ) + (d : ℤ)) := by
    have hd : (g : ℤ) ∣ ((P N (k + d) : ℕ) : ℤ) := by
      exact_mod_cast Nat.gcd_dvd_right _ _
    rw [hP (k + d) h] at hd
    push_cast at hd
    exact hd
  have hdiff : (g : ℤ) ∣ (d : ℤ) * s := by
    have hsub := dvd_sub h2 h1
    have heq : E ((k : ℤ) + (d : ℤ)) - E (k : ℤ) = (d : ℤ) * s := by
      simp only [hE, hs]; ring
    rwa [heq] at hsub
  have hid : (d : ℤ) ^ 2 * ((N : ℤ) ^ 2 + 4 - (d : ℤ) ^ 2)
      = 4 * (d : ℤ) ^ 2 * E (k : ℤ) + ((d : ℤ) * s) ^ 2
        + 2 * (d : ℤ) ^ 2 * ((d : ℤ) * s) := by
    simp only [hE, hs]; ring
  rw [hid]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right h1 _)
    (dvd_pow hdiff two_ne_zero)) (dvd_mul_of_dvd_right hdiff _)
```

### Corollary
```lean
theorem coprime_P_add_two_of_even_survivor {N k : ℕ} (hN : Even N)
    (hk : k + 2 ≤ N) (hcop : Nat.Coprime (P N k) N) :
    Nat.Coprime (P N k) (P N (k + 2)) := by
  set g : ℕ := Nat.gcd (P N k) (P N (k + 2)) with hg
  have hdvd : g ∣ 4 * N ^ 2 := by
    have h2 := gcd_P_shift_dvd (d := 2) hk
    norm_num at h2
    exact_mod_cast h2
  have hnot2 : ¬ 2 ∣ P N k := by
    intro h2p
    have h2g : 2 ∣ Nat.gcd (P N k) N :=
      Nat.dvd_gcd h2p (even_iff_two_dvd.mp hN)
    rw [hcop] at h2g
    omega
  have hg2 : Nat.Coprime g 2 :=
    Nat.Coprime.coprime_dvd_left Nat.gcd_dvd_left
      ((Nat.prime_two.coprime_iff_not_dvd).mpr hnot2).symm
  have hgN : Nat.Coprime g N :=
    Nat.Coprime.coprime_dvd_left Nat.gcd_dvd_left hcop
  have hg4N2 : Nat.Coprime g (4 * N ^ 2) := by
    have hcc := (hg2.pow_right 2).mul_right (hgN.pow_right 2)
    simpa using hcc
  exact Nat.eq_one_of_dvd_coprimes hg4N2 dvd_rfl hdvd
```

### Odd case
```lean
theorem odd_P_of_odd_n {N k : ℕ} (hN : Odd N) (hk : k ≤ N) :
    Odd (P N k) := by
  obtain ⟨a, ha⟩ := hN
  have hev : Even (k * (N - k)) := by
    rcases Nat.even_or_odd k with hkE | hkO
    · exact hkE.mul_right _
    · obtain ⟨b, hb⟩ := hkO
      exact (⟨a - b, by omega⟩ : Even (N - k)).mul_left _
  show Odd (k * (N - k) + 1)
  exact hev.add_odd odd_one
```

### Squarefree from vanishing survivor count
Use `card_S_lift_of_rad`, with `q = n / n.radical`.
```lean
theorem squarefree_of_card_S_eq_zero {n : ℕ} (hn : 2 ≤ n)
    (hcard : ((Finset.Icc 1 (n / 2)).filter fun k =>
      ∀ p ∈ Finset.Icc 1 n, p.Prime → p ∣ n → ¬ p ∣ P n k).card = 0) :
    Squarefree n := by
  rw [card_S_lift_of_rad hn] at hcard
  set q := n / n.radical with hqdef
  have hn0 : n ≠ 0 := by omega
  have hqpos : 0 < q := by
    rw [hqdef]
    exact Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.radical_dvd (n := n)))
      Nat.radical_pos
  have hqfact2 : q.factorization 2 =
      n.factorization 2 - (if 2 ∣ n then 1 else 0) := by
    have h := congr_arg (fun f : ℕ →₀ ℕ => f 2)
      (Nat.factorization_div (Nat.radical_dvd (n := n)) hn0)
    simpa [hqdef, Nat.factorization_radical hn0, Nat.mem_primeFactors,
      Nat.prime_two, hn0] using h
  by_cases h4 : 4 ∣ n
  · rw [if_pos h4] at hcard
    have h2n : 2 ∣ n := dvd_trans (by norm_num) h4
    have hge2 : 2 ≤ n.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp (by simpa using h4)
    have h2q : 2 ∣ q := by
      have hge1 : 1 ≤ q.factorization 2 := by
        rw [hqfact2]; simp [h2n]; omega
      exact (Nat.prime_two.pow_dvd_iff_le_factorization hqpos.ne').mpr
        (by simpa using hge1)
    obtain ⟨t, ht⟩ := h2q
    exfalso; omega
  · rw [if_neg h4] at hcard
    have hqfact0 : q.factorization 2 = 0 := by
      rw [hqfact2]
      by_cases h2n : 2 ∣ n
      · have hge1 : 1 ≤ n.factorization 2 :=
          (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp (by simpa using h2n)
        have hlt2 : n.factorization 2 < 2 := by
          by_contra hc
          push_neg at hc
          exact h4 ((Nat.prime_two.pow_dvd_iff_le_factorization hn0).mpr
            (by simpa using hc))
        simp [h2n]; omega
      · simp [h2n, Nat.factorization_eq_zero_of_not_dvd h2n]
    have hnot2q : ¬ 2 ∣ q := by
      intro h2q
      have hge1 : 1 ≤ q.factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hqpos.ne').mp
          (by simpa using h2q)
      omega
    have hqodd : Odd q := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      exact hnot2q
    obtain ⟨t, ht⟩ := hqodd
    have hq1 : q = 1 := by omega
    have hnrad : n = n.radical := by
      have h : n.radical * q = n := Nat.mul_div_cancel' (Nat.radical_dvd (n := n))
      rw [hq1, mul_one] at h
      exact h.symm
    rw [hnrad]
    exact Nat.squarefree_radical n
```

The shift-gcd divides `d²(N²+4−d²)` in `ℤ`, yielding coprimality at shift `2` for even survivors.
Odd `N` forces every `P N k` with `k≤N` to be odd.
Vanishing survivor count contradicts the `4∣n` branch, and forces `n/n.radical=1` otherwise, hence `n` squarefree.