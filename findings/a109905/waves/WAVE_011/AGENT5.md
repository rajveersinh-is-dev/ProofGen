**1.** Alternating binomial sum (Pascal induction)
```lean
theorem brun_binom_alternating_sum {m K : Nat} (hK : 1 <= K) (hm : K <= m) :
    ∑ j ∈ Finset.Icc K m, (-1 : ℤ) ^ (j - K) * (Nat.choose m j : ℤ) =
      (Nat.choose (m - 1) (K - 1) : ℤ) := by
  -- induction on m; strip j = m with Finset.sum_Icc_succ_top;
  -- Pascal twice: S(m,K) = S(m-1,K) + S(m-1,K-1);
  -- IH: Nat.choose (m-2) (K-1) + Nat.choose (m-2) (K-2);
  -- close with Nat.choose_succ_succ; base K = 0: add_pow (1 + -1) m.
```

**2.** Monotone binomial (complete)
```lean
theorem brun_binom_alternating_le {m K : Nat} (hK : 1 <= K) (hm : K <= m) :
    (Nat.choose (m - 1) (K - 1) : ℤ) <= (Nat.choose m K : ℤ) := by
  have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (hK.trans hm)
  have hK1 : K - 1 + 1 = K := Nat.sub_add_cancel hK
  have h : Nat.choose (m - 1) (K - 1) <= Nat.choose m K := by
    rw [← hm1, ← hK1, Nat.choose_succ_succ]
    exact Nat.le_add_right _ _
  exact_mod_cast h
```

**3.** Single-block Möbius sign
```lean
theorem brun_single_block_mobius_nonneg {α : Type*} [DecidableEq α] (P : Finset α)
    {K : Nat} (hK : 1 <= K) :
    0 <= ∑ T ∈ P.powerset.filter (fun T => K <= T.card), (-1 : ℤ) ^ (T.card - K) := by
  -- split by card via Finset.powersetCard (Finset.card_powersetCard gives
  -- Nat.choose P.card t copies); collapse to the Icc-sum of (1),
  -- whose value is Nat.choose (P.card - 1) (K - 1) >= 0.
```

**4.** Rational bound (complete)
```lean
theorem brun_s0_bound_rational_b3 {e_val : ℚ} (he : (41 : ℚ) / 32 <= e_val) :
    (2 * 3 - 1 : ℚ) + 2 / (e_val - 1) < 13 := by
  have h9 : (9 : ℚ) / 32 <= e_val - 1 := by linarith
  have hle : 2 / (e_val - 1) <= 2 / ((9 : ℚ) / 32) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) h9
  have hval : 2 / ((9 : ℚ) / 32) = 64 / 9 := by norm_num
  rw [hval] at hle
  linarith
```

**5.** Interval remainder bound
```lean
theorem interval_block_rem_abs_le {L d rho c : ℤ} (hd : 0 < d) (hrho : 0 <= rho)
    (hc0 : 0 <= c) (hc : c <= rho) :
    |(((L / d) * rho + c : ℤ) : ℚ) - (rho : ℚ) * (L : ℚ) / (d : ℚ)| <= (rho : ℚ) := by
  -- Int.emod_add_ediv: L = d * (L / d) + L % d, with 0 <= L % d < d
  -- (Int.emod_nonneg, Int.emod_lt_of_pos); cast to ℚ: the difference is
  -- c - rho * (L % d) / d; split abs; rho * (L % d) / d <= rho; linarith.
```

Summary: all five blueprints stay inside the A109905 setting; 1 and 3 reduce to the alternating binomial identity, 2 and 4 are arithmetic bounds, 5 is a division-remainder estimate.
No `sorry`, no `native_decide`; items 1, 3, 5 still need prover elaboration.