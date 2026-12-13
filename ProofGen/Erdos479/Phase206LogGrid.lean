module

public import ProofGen.Erdos479.Phase205LogTail

/-!
# Erdős 479: Phase 206 — extending the logarithmic grid to `n ≤ 1024`

Phase 205 proved `exists_logRat_mem205`: for every `2 ≤ n ≤ 64` the logarithm
`Real.log n` lies in a rational interval of width `1/4`, using a validated
quarter grid `exp (k/4)` for `k ≤ 17`.

This file extends the grid to `k ≤ 40` (`exp 10 ≈ 22026 ≥ 1024`) and the
logarithm grid to every `2 ≤ n ≤ 1024`, with no case analysis on `n`:

1. **Quarter grid.** `expGridQuarter206` is the order-14 Taylor enclosure of
   `exp (1/4)`; `expGrid206 k` is its `k`-th interval power `[lo^k, hi^k]`.
   Since `exp (k/4) = (exp (1/4))^k`, monotonicity of powers gives
   `expGrid_bounds206`: `lo ≤ exp (k/4) ≤ hi`, and the interval has width
   `≤ 1/1000` for `k ≤ 40`.
2. **Bracketing.** For `2 ≤ n ≤ 1024` there is `k ≤ 40` with
   `exp (k/4) ≤ n ≤ exp ((k+1)/4)`: take `k` least with `n ≤ exp ((k+1)/4)`
   (`Nat.find`), which exists because `exp 0 = 1 ≤ n` and
   `exp 10 ≥ 1024 ≥ n`; the lower bound follows from minimality.
3. **Logarithm grid.** `exists_logRat_mem206`: `Real.log n` lies in
   `[k/4, (k+1)/4]`, an interval of width exactly `1/4`, by
   `Real.le_log_iff_exp_le` and `Real.log_le_iff_le_exp`.

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. The quarter grid up to `k = 40` -/

/-- Order-14 Taylor enclosure of `exp (1/4)`. -/
def expGridQuarter206 : RatInterval :=
  RatInterval.expRat (1 / 4) 14 (by norm_num) (by norm_num)

/-- `exp (1/4)` lies in `expGridQuarter206`. -/
theorem mem_expGridQuarter206 : expGridQuarter206.Mem (Real.exp ((1 / 4 : ℚ) : ℝ)) :=
  RatInterval.exp_mem_expRat (1 / 4) 14 (by norm_num) (by norm_num)

/-- Numerical facts about the quarter-step enclosure, checked by exact
rational arithmetic: it is positive, `≥ 5/4` on the left, `≤ 13/10` on the
right, and `10^{-10}`-narrow. -/
theorem expGridQuarter206_facts :
    (0 : ℚ) < expGridQuarter206.lo ∧ (5 / 4 : ℚ) ≤ expGridQuarter206.lo ∧
      (1 : ℚ) ≤ expGridQuarter206.hi ∧ expGridQuarter206.hi ≤ 13 / 10 ∧
      expGridQuarter206.hi - expGridQuarter206.lo ≤ 1 / 10 ^ 10 := by
  norm_num [expGridQuarter206, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem]

/-- The quarter grid: `[lo^k, hi^k]` from the quarter-step enclosure. -/
def expGrid206 (k : ℕ) : RatInterval where
  lo := expGridQuarter206.lo ^ k
  hi := expGridQuarter206.hi ^ k
  valid := pow_le_pow_left₀ expGridQuarter206_facts.1.le expGridQuarter206.valid k

/-- `exp (k/4) = (exp (1/4))^k`. -/
theorem exp_quarter_pow206 (k : ℕ) :
    Real.exp (((k : ℚ) / 4 : ℚ) : ℝ) = Real.exp ((1 / 4 : ℚ) : ℝ) ^ k := by
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Membership: `exp (k/4)` lies in the `k`-th quarter grid interval. -/
theorem mem_expGrid206 (k : ℕ) :
    (expGrid206 k).Mem (Real.exp (((k : ℚ) / 4 : ℚ) : ℝ)) := by
  rw [exp_quarter_pow206]
  constructor
  · have := pow_le_pow_left₀ (a := (expGridQuarter206.lo : ℝ)) (b := Real.exp ((1 / 4 : ℚ) : ℝ))
      (by exact_mod_cast expGridQuarter206_facts.1.le) mem_expGridQuarter206.1 k
    simpa [expGrid206] using this
  · have := pow_le_pow_left₀ (a := Real.exp ((1 / 4 : ℚ) : ℝ)) (b := (expGridQuarter206.hi : ℝ))
      (le_of_lt (Real.exp_pos _)) mem_expGridQuarter206.2 k
    simpa [expGrid206] using this

/-- Difference of powers: for `0 < x`, `0 ≤ y ≤ x`,
`x^k - y^k ≤ k·x^k·(x-y)/x`. -/
theorem pow_sub_pow_le206 {x y : ℚ} (hx : 0 < x) (hy : 0 ≤ y) (hyx : y ≤ x) :
    ∀ k : ℕ, x ^ k - y ^ k ≤ (k : ℚ) * x ^ k * (x - y) / x
  | 0 => by simp
  | k + 1 => by
      have hk := pow_sub_pow_le206 hx hy hyx k
      have hx0 : (0 : ℚ) ≤ x := hx.le
      have hxy : (0 : ℚ) ≤ x - y := by linarith
      have h1 : x ^ (k + 1) - y ^ (k + 1) = x * (x ^ k - y ^ k) + y ^ k * (x - y) := by
        ring
      have h2 : x * (x ^ k - y ^ k) ≤ (k : ℚ) * x ^ k * (x - y) := by
        calc x * (x ^ k - y ^ k) ≤ x * ((k : ℚ) * x ^ k * (x - y) / x) :=
              mul_le_mul_of_nonneg_left hk hx0
          _ = (k : ℚ) * x ^ k * (x - y) := by field_simp
      have h3 : y ^ k * (x - y) ≤ x ^ k * (x - y) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hyx k) hxy
      have h4 : ((k + 1 : ℕ) : ℚ) * x ^ (k + 1) * (x - y) / x
          = (k : ℚ) * x ^ k * (x - y) + x ^ k * (x - y) := by
        rw [pow_succ]
        have hk1 : ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 := by push_cast; ring
        rw [hk1]
        field_simp
      rw [h1, h4]
      linarith

/-- Width of the quarter grid: at most `1/1000` for `k ≤ 40`. -/
theorem expGrid_width206 (k : ℕ) (hk : k ≤ 40) :
    (expGrid206 k).hi - (expGrid206 k).lo ≤ 1 / 1000 := by
  obtain ⟨hx, _, hhi1, hhi, hwid⟩ := expGridQuarter206_facts
  have hxy : expGridQuarter206.lo ≤ expGridQuarter206.hi := expGridQuarter206.valid
  have hmain := pow_sub_pow_le206 (x := expGridQuarter206.hi) (y := expGridQuarter206.lo)
    (lt_of_lt_of_le hx hxy) hx.le hxy k
  have hkq : (k : ℚ) ≤ 40 := by exact_mod_cast hk
  have hpow : expGridQuarter206.hi ^ k ≤ (13 / 10) ^ 40 := by
    calc expGridQuarter206.hi ^ k ≤ expGridQuarter206.hi ^ 40 := pow_le_pow_right₀ hhi1 hk
      _ ≤ (13 / 10) ^ 40 :=
          pow_le_pow_left₀ (by linarith : (0 : ℚ) ≤ expGridQuarter206.hi) hhi 40
  have hnum : (k : ℚ) * expGridQuarter206.hi ^ k ≤ 40 * (13 / 10) ^ 40 :=
    mul_le_mul hkq hpow (by positivity) (by norm_num)
  have hden : (expGridQuarter206.hi - expGridQuarter206.lo) / expGridQuarter206.hi
      ≤ 1 / 10 ^ 10 := by
    rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one hhi1)]
    nlinarith
  calc (expGrid206 k).hi - (expGrid206 k).lo
      = expGridQuarter206.hi ^ k - expGridQuarter206.lo ^ k := rfl
    _ ≤ (k : ℚ) * expGridQuarter206.hi ^ k *
          (expGridQuarter206.hi - expGridQuarter206.lo) / expGridQuarter206.hi := hmain
    _ = ((k : ℚ) * expGridQuarter206.hi ^ k) *
          ((expGridQuarter206.hi - expGridQuarter206.lo) / expGridQuarter206.hi) := by ring
    _ ≤ (40 * (13 / 10) ^ 40) * (1 / 10 ^ 10) :=
        mul_le_mul hnum hden (by positivity) (by norm_num)
    _ ≤ 1 / 1000 := by norm_num

/-- **Validated quarter grid up to `k = 40`:** `lo ≤ exp (k/4) ≤ hi` with the
interval at most `1/1000` wide. -/
theorem expGrid_bounds206 (k : ℕ) (hk : k ≤ 40) :
    (expGrid206 k).lo ≤ Real.exp (((k : ℚ) / 4 : ℚ) : ℝ) ∧
      Real.exp (((k : ℚ) / 4 : ℚ) : ℝ) ≤ (expGrid206 k).hi ∧
      (expGrid206 k).hi - (expGrid206 k).lo ≤ 1 / 1000 :=
  ⟨(mem_expGrid206 k).1, (mem_expGrid206 k).2, expGrid_width206 k hk⟩

/-! ## 2. Bracketing and the logarithm grid -/

/-- Lower bound at the top of the grid: `1024 ≤ lo` of the 40-th grid point,
hence `1024 ≤ exp 10`. -/
theorem le_exp_ten206 : (1024 : ℚ) ≤ (expGrid206 40).lo := by
  have hlo : (5 / 4 : ℚ) ≤ expGridQuarter206.lo := expGridQuarter206_facts.2.1
  calc (1024 : ℚ) ≤ (5 / 4) ^ 40 := by norm_num
    _ ≤ expGridQuarter206.lo ^ 40 := pow_le_pow_left₀ (by norm_num) hlo 40
    _ = (expGrid206 40).lo := rfl

/-- **Bracketing:** every `2 ≤ n ≤ 1024` lies between two consecutive quarter
grid points `exp (k/4) ≤ n ≤ exp ((k+1)/4)` with `k ≤ 40`. -/
theorem exists_bracket206 (n : ℕ) (h2 : 2 ≤ n) (hN : n ≤ 1024) :
    ∃ k : ℕ, k ≤ 40 ∧ Real.exp (((k : ℚ) / 4 : ℚ) : ℝ) ≤ (n : ℝ) ∧
      (n : ℝ) ≤ Real.exp ((((k + 1 : ℕ) : ℚ) / 4 : ℚ) : ℝ) := by
  classical
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
  have hN' : (n : ℝ) ≤ 1024 := by exact_mod_cast hN
  have hexp10 : (1024 : ℝ) ≤ Real.exp ((((40 : ℕ) : ℚ) / 4 : ℚ) : ℝ) := by
    have hb := (expGrid_bounds206 40 (by norm_num)).1
    have hcast : (1024 : ℝ) ≤ ((expGrid206 40).lo : ℝ) := by exact_mod_cast le_exp_ten206
    exact hcast.trans hb
  have hQ39 : (n : ℝ) ≤ Real.exp ((((39 + 1 : ℕ) : ℚ) / 4 : ℚ) : ℝ) := by
    have h : (((39 + 1 : ℕ) : ℚ) / 4) = (((40 : ℕ) : ℚ) / 4) := by norm_num
    rw [h]
    exact hN'.trans hexp10
  have hQ : ∃ k, (n : ℝ) ≤ Real.exp ((((k + 1 : ℕ) : ℚ) / 4 : ℚ) : ℝ) := ⟨39, hQ39⟩
  have hlow : Real.exp (((((Nat.find hQ) : ℕ) : ℚ) / 4 : ℚ) : ℝ) ≤ (n : ℝ) := by
    rcases Nat.eq_zero_or_pos (Nat.find hQ) with h0 | hpos
    · rw [h0]
      have hexp : Real.exp ((((0 : ℕ) : ℚ) / 4 : ℚ) : ℝ) = 1 := by norm_num
      rw [hexp]
      linarith
    · have hlt : Nat.find hQ - 1 < Nat.find hQ := Nat.sub_lt hpos (by norm_num)
      have hmin := Nat.find_min hQ hlt
      have hpred : (Nat.find hQ - 1 + 1) = Nat.find hQ := Nat.sub_add_cancel hpos
      rw [hpred] at hmin
      exact (not_le.mp hmin).le
  exact ⟨Nat.find hQ, by
      have := Nat.find_le (h := hQ) hQ39
      omega,
    hlow, Nat.find_spec hQ⟩

/-- **Logarithm grid:** for every `2 ≤ n ≤ 1024`, `Real.log n` lies in a
rational interval of width `1/4`.

Bracketing `exp (k/4) ≤ n ≤ exp ((k+1)/4)` (`exists_bracket206`) puts
`log n` in `[k/4, (k+1)/4]` by `Real.le_log_iff_exp_le` /
`Real.log_le_iff_le_exp` (Phase 205, `exists_logRat_mem205_aux`). -/
theorem exists_logRat_mem206 (n : ℕ) (h2 : 2 ≤ n) (hN : n ≤ 1024) :
    ∃ I : RatInterval, I.Mem (Real.log n) ∧ I.hi - I.lo ≤ 1 / 4 := by
  obtain ⟨k, _hk, h1, h2'⟩ := exists_bracket206 n h2 hN
  exact exists_logRat_mem205_aux (n := n) (k := k) (by omega) h1 h2'

end ProofGen.Erdos479

