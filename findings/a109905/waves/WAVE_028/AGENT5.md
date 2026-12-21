OEIS A109905 interface: `P N k := k*(N-k)+1`, `P_symm (hk : k ≤ N) : P N (N-k) = P N k`, and `gcd_P_shift_dvd (hd : d ∣ N) (hk : k+d ≤ N) : ((Nat.gcd (P N k) (P N (k+d)) : ℕ) : ℤ) ∣ (d:ℤ)^2*((N:ℤ)^2+4-(d:ℤ)^2)`.

### 1. `gcd_P_six_mul_step_dvd`
At `d=6`, `gcd_P_shift_dvd` gives `36*(36t^2+4-36)=144*(9t^2-8)`. Since `a` is coprime to `6t`, it is coprime to `2,3`, hence to `144`; the gcd inherits this, so `IsCoprime.dvd_of_dvd_mul_left` cancels `144` over ℤ.
```lean
theorem gcd_P_six_mul_step_dvd {t j : ℕ} (hj : j + 1 ≤ t)
    (hcop : Nat.Coprime (P (6*t) (6*j)) (6*t)) :
    ((Nat.gcd (P (6*t) (6*j)) (P (6*t) (6*(j+1))) : ℕ) : ℤ) ∣ 9*(t:ℤ)^2-8 := by
  set a := P (6*t) (6*j)
  have h := gcd_P_shift_dvd (N := 6*t) (k := 6*j) (d := 6) ⟨t, by ring⟩ (by omega)
  rw [show 6*j+6 = 6*(j+1) by ring] at h
  set g := Nat.gcd a (P (6*t) (6*(j+1)))
  have h144 : (g:ℤ) ∣ 144*(9*(t:ℤ)^2-8) := by
    convert h using 1 <;> push_cast <;> ring
  have h2 : Nat.Coprime a 2 := hcop.coprime_dvd_right ⟨3*t, by ring⟩
  have h3 : Nat.Coprime a 3 := hcop.coprime_dvd_right ⟨2*t, by ring⟩
  have hcop144 : Nat.Coprime a 144 := by
    have hc := (h2.pow_right 4).mul_right (h3.pow_right 2)
    norm_num at hc
    exact hc
  have hgcop : Nat.Coprime g 144 :=
    hcop144.coprime_dvd_left (Nat.gcd_dvd_left _ _)
  have hcopZ : IsCoprime (g:ℤ) 144 :=
    Int.coprime_iff_nat_coprime.mpr (by simpa using hgcop)
  exact hcopZ.dvd_of_dvd_mul_left h144
```

### 2. `P_six_mul_mid_eq`
`P` unfolds to `6t*(6*(t+1))+1`; `hr` records its sum with `8` as `9*(2t+1)^2`, so `omega` handles the truncated subtraction. The right companion follows from `P_symm`, since `6*(2t+1)-6*(t+1)=6t`.
```lean
theorem P_six_mul_mid_eq {t : ℕ} (_ht : 1 ≤ t) :
    P (6*(2*t+1)) (6*t) = 9*(2*t+1)^2-8 := by
  have hsub : 6*(2*t+1)-6*t = 6*(t+1) := by omega
  have hr : (6*t)*(6*(t+1))+1+8 = 9*(2*t+1)^2 := by ring
  simp only [P]
  rw [hsub]
  omega

theorem P_six_mul_mid_eq_right {t : ℕ} (ht : 1 ≤ t) :
    P (6*(2*t+1)) (6*(t+1)) = 9*(2*t+1)^2-8 := by
  have h := P_symm (N := 6*(2*t+1)) (k := 6*(t+1)) (by omega)
  rw [show 6*(2*t+1)-6*(t+1) = 6*t by omega] at h
  exact h.symm.trans (P_six_mul_mid_eq ht)
```

### 3. `gcd_P_add_one_dvd`
This is only `d=1`: the integer divisor simplifies to `(N:ℤ)^2+3`, which is the cast of `N^2+3`; `Int.natCast_dvd_natCast` returns the natural divisibility.
```lean
theorem gcd_P_add_one_dvd {N k : ℕ} (hk : k + 1 ≤ N) :
    Nat.gcd (P N k) (P N (k+1)) ∣ N^2+3 := by
  have h := gcd_P_shift_dvd (N := N) (k := k) (d := 1) (one_dvd N) hk
  exact Int.natCast_dvd_natCast.mp (by push_cast; simpa using h)
```

### 4. `P_even_mul_coprime_two`
If `P N k` were even, then `2` would divide both it and `N`, hence their gcd `1`; contradiction. Thus the odd case from `Nat.even_or_odd` holds. The bound `_hk` is not needed for this parity obstruction.
```lean
theorem P_even_mul_coprime_two {N k : ℕ} (hN : Even N) (_hk : k ≤ N)
    (hcop : Nat.Coprime (P N k) N) : Odd (P N k) := by
  rcases Nat.even_or_odd (P N k) with hP | hP
  · exfalso
    have h2 := Nat.dvd_gcd (even_iff_two_dvd.mp hP) (even_iff_two_dvd.mp hN)
    rw [show Nat.gcd (P N k) N = 1 from hcop] at h2
    norm_num at h2
  · exact hP
```

Summary: `gcd_P_six_mul_step_dvd` and `gcd_P_add_one_dvd` are the `d=6` and `d=1` specializations, with `144` cancelled in the former.
`P_six_mul_mid_eq` and its symmetric companion give the exact peak value `9*(2t+1)^2-8`.
`P_even_mul_coprime_two` records the parity obstruction for even `N`; together these complete the four requested items, with no placeholders or bypass tactics.