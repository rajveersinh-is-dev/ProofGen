module

public import ProofGen.Erdos479.Phase214LogTableFine

/-!
# Erdős 479: Phase 231 — a 1/32-width computable log table for `n ≤ 128`

Phase 214 (`Phase214LogTableFine.lean`) built the explicit computable
log table `logI214` for `n ≤ 128` of width `1/16`, following the
Phase 212 pattern one level down from its `1/4` table.

This file refines the table to width `1/32`, following the same
pattern one level down again:

* **Thirty-second grid.** `expStep231` is ONE order-5 Taylor enclosure
  `RatInterval.expRat (1/32) 5` of `exp (1/32)`
  (`= [3461956399/3355443200, 3461956401/3355443200]`, width
  `≈ 5.96 × 10⁻¹⁰`); `expGridThirtySecond231 k` is its `k`-th interval
  power `[(step).lo ^ k, (step).hi ^ k]`, mirroring
  `Phase214LogTableFine.expGridSixteenth214`.  Membership
  `mem_expGridThirtySecond231` holds for every `k`; the width is
  `≤ 1/10000` for `k ≤ 160` (`expGridThirtySecond231_width`).
* **Computable index.** `k231Raw` is an `if`-chain whose thresholds are
  the rational upper endpoints `(expGridThirtySecond231 k).hi` for the
  attained indices `⌊32·log n⌋` occurring for `2 ≤ n ≤ 128`
  (`155, 154, …, 103, 101, 100, 98, 97, 95, 94, 92, 90, 88, 86, 84, 82,
  79, 76, 73, 70, 66, 62, 57, 51, 44, 35, 22`); `k231 n = min 160
  (k231Raw n)`.  The cap is `160` since `⌊32·log 128⌋ = 155`.  Junk
  value `0` for `n = 1` (cell `[0, 1/32]`, which does contain
  `log 1 = 0`) and for `n > 128`.
* **Cell.** `logI231 n = [(k231 n)/32, (k231 n + 1)/32]` via
  `logCell231`, width exactly `1/32` (`logI231_width`), endpoints
  definitional (`rfl`).
* **Validation.** `logGrid_bounds_k231`: for `1 ≤ n ≤ 128`,
  `(expGridThirtySecond231 (k231 n)).hi ≤ n ≤
  (expGridThirtySecond231 (k231 n + 1)).lo` in `ℚ`, split into
  16-case chunks like Phase 214.  The per-case proof is
  `interval_cases` + `norm_num` unfolding the grid — **not** kernel
  `decide` (Phase 214 documented that `decide` on `ℚ` comparisons
  gets stuck in `Rat.instDecidableLe` reduction, whereas `norm_num`
  evaluates them directly; no `native_decide` is used either).
  Through `mem_expGridThirtySecond231` this gives
  `exp_bracket_k231` and the membership theorem `mem_logI231`:
  `(logI231 n).Mem (Real.log n)` for `1 ≤ n ≤ 128`.
* **Sanity.** `norm_num` certificates at `n = 128` unfolding
  `logI231`/`k231`, including the `cpowBox205` exponent-box endpoint
  (`cpowBox231_128_lo`), mirroring `cpowBox214_128_lo`.

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. The thirty-second grid from one Taylor enclosure of `exp (1/32)` -/

/-- Order-5 Taylor enclosure of `exp (1/32)`: the single step from
which the whole thirty-second grid is raised (mirroring Phase 214's
order-6 `expStep214`).  At order 5 the enclosure is already
`≈ 5.96 × 10⁻¹⁰` wide, more than enough for width `≤ 1/10000` at
`k ≤ 160` (true width at `k = 160` is `≈ 1.4 × 10⁻⁵`) while keeping
the rational powers small. -/
def expStep231 : RatInterval :=
  RatInterval.expRat (1 / 32) 5 (by norm_num) (by norm_num)

/-- `exp (1/32)` lies in `expStep231`. -/
theorem mem_expStep231 : expStep231.Mem (Real.exp ((1 / 32 : ℚ) : ℝ)) :=
  RatInterval.exp_mem_expRat (1 / 32) 5 (by norm_num) (by norm_num)

/-- Numerical facts about the `1/32`-step enclosure, checked by exact
rational arithmetic: positive, `≥ 1` on both ends, `≤ 129/125` on the
right, and `10⁻⁹`-narrow. -/
theorem expStep231_facts :
    (0 : ℚ) < expStep231.lo ∧ (1 : ℚ) ≤ expStep231.lo ∧
      (1 : ℚ) ≤ expStep231.hi ∧ expStep231.hi ≤ 129 / 125 ∧
      expStep231.hi - expStep231.lo ≤ 1 / 10 ^ 9 := by
  norm_num [expStep231, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem]

/-- The thirty-second grid: `[lo^k, hi^k]` from the `1/32`-step
enclosure, for `k ≤ 160`. -/
def expGridThirtySecond231 (k : ℕ) : RatInterval where
  lo := expStep231.lo ^ k
  hi := expStep231.hi ^ k
  valid := pow_le_pow_left₀ expStep231_facts.1.le expStep231.valid k

/-- `exp (k/32) = (exp (1/32))^k`. -/
theorem exp_thirtysecond_pow231 (k : ℕ) :
    Real.exp (((k : ℚ) / 32 : ℚ) : ℝ) = Real.exp ((1 / 32 : ℚ) : ℝ) ^ k := by
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Membership: `exp (k/32)` lies in the `k`-th thirty-second grid
interval (for every `k`). -/
theorem mem_expGridThirtySecond231 (k : ℕ) :
    (expGridThirtySecond231 k).Mem (Real.exp (((k : ℚ) / 32 : ℚ) : ℝ)) := by
  rw [exp_thirtysecond_pow231]
  constructor
  · have := pow_le_pow_left₀ (a := (expStep231.lo : ℝ)) (b := Real.exp ((1 / 32 : ℚ) : ℝ))
      (by exact_mod_cast expStep231_facts.1.le) mem_expStep231.1 k
    simpa [expGridThirtySecond231] using this
  · have := pow_le_pow_left₀ (a := Real.exp ((1 / 32 : ℚ) : ℝ)) (b := (expStep231.hi : ℝ))
      (le_of_lt (Real.exp_pos _)) mem_expStep231.2 k
    simpa [expGridThirtySecond231] using this

/-- Width of the thirty-second grid: at most `1/10000` for `k ≤ 160`
(the true width at `k = 160` is `≈ 1.4 × 10⁻⁵`), by Phase 206's
`pow_sub_pow_le206` applied to the `1/32` step. -/
theorem expGridThirtySecond231_width (k : ℕ) (hk : k ≤ 160) :
    (expGridThirtySecond231 k).hi - (expGridThirtySecond231 k).lo ≤ 1 / 10000 := by
  obtain ⟨hx, -, hhi1, hhi, hwid⟩ := expStep231_facts
  have hxy : expStep231.lo ≤ expStep231.hi := expStep231.valid
  have hmain := pow_sub_pow_le206 (x := expStep231.hi) (y := expStep231.lo)
    (lt_of_lt_of_le hx hxy) hx.le hxy k
  have hkq : (k : ℚ) ≤ 160 := by exact_mod_cast hk
  have hpow : expStep231.hi ^ k ≤ (129 / 125) ^ 160 := by
    calc expStep231.hi ^ k ≤ expStep231.hi ^ 160 := pow_le_pow_right₀ hhi1 hk
      _ ≤ (129 / 125) ^ 160 :=
          pow_le_pow_left₀ (by linarith : (0 : ℚ) ≤ expStep231.hi) hhi 160
  have hnum : (k : ℚ) * expStep231.hi ^ k ≤ 160 * (129 / 125) ^ 160 :=
    mul_le_mul hkq hpow (by positivity) (by norm_num)
  have hden : (expStep231.hi - expStep231.lo) / expStep231.hi
      ≤ 1 / 10 ^ 9 := by
    rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one hhi1)]
    nlinarith
  calc (expGridThirtySecond231 k).hi - (expGridThirtySecond231 k).lo
      = expStep231.hi ^ k - expStep231.lo ^ k := rfl
    _ ≤ (k : ℚ) * expStep231.hi ^ k *
          (expStep231.hi - expStep231.lo) / expStep231.hi := hmain
    _ = ((k : ℚ) * expStep231.hi ^ k) *
          ((expStep231.hi - expStep231.lo) / expStep231.hi) := by ring
    _ ≤ (160 * (129 / 125) ^ 160) * (1 / 10 ^ 9) :=
        mul_le_mul hnum hden (by positivity) (by norm_num)
    _ ≤ 1 / 10000 := by norm_num

/-- **Validated thirty-second grid up to `k = 160`:** `lo ≤ exp (k/32)
≤ hi` with width `≤ 1/10000`. -/
theorem expGridThirtySecond231_bounds (k : ℕ) (hk : k ≤ 160) :
    (expGridThirtySecond231 k).lo ≤ Real.exp (((k : ℚ) / 32 : ℚ) : ℝ) ∧
      Real.exp (((k : ℚ) / 32 : ℚ) : ℝ) ≤ (expGridThirtySecond231 k).hi ∧
      (expGridThirtySecond231 k).hi - (expGridThirtySecond231 k).lo ≤ 1 / 10000 :=
  ⟨(mem_expGridThirtySecond231 k).1, (mem_expGridThirtySecond231 k).2,
    expGridThirtySecond231_width k hk⟩

/-! ## 2. The computable index table to `n ≤ 128` -/

/-- **The computable thirty-second-grid index (rational thresholds):**
for `1 ≤ n ≤ 128`, `k231Raw n` is the largest attained index `k` with
`(expGridThirtySecond231 k).hi ≤ (n : ℚ)`, descending through the
indices `⌊32·log n⌋` that occur for `2 ≤ n ≤ 128` (`155, 154, …, 103,
101, 100, 98, 97, 95, 94, 92, 90, 88, 86, 84, 82, 79, 76, 73, 70, 66,
62, 57, 51, 44, 35, 22`).  Junk value `0` for `n = 1` (no threshold
met) and for `n > 128`.  A plain computable definition — no choice,
no `Nat.find` — with rational (not integer) thresholds, exactly the
validated grid's upper endpoints. -/
def k231Raw (n : ℕ) : ℕ :=
  if n ≤ 128 then
    if (expGridThirtySecond231 155).hi ≤ (n : ℚ) then 155
    else if (expGridThirtySecond231 154).hi ≤ (n : ℚ) then 154
    else if (expGridThirtySecond231 153).hi ≤ (n : ℚ) then 153
    else if (expGridThirtySecond231 152).hi ≤ (n : ℚ) then 152
    else if (expGridThirtySecond231 151).hi ≤ (n : ℚ) then 151
    else if (expGridThirtySecond231 150).hi ≤ (n : ℚ) then 150
    else if (expGridThirtySecond231 149).hi ≤ (n : ℚ) then 149
    else if (expGridThirtySecond231 148).hi ≤ (n : ℚ) then 148
    else if (expGridThirtySecond231 147).hi ≤ (n : ℚ) then 147
    else if (expGridThirtySecond231 146).hi ≤ (n : ℚ) then 146
    else if (expGridThirtySecond231 145).hi ≤ (n : ℚ) then 145
    else if (expGridThirtySecond231 144).hi ≤ (n : ℚ) then 144
    else if (expGridThirtySecond231 143).hi ≤ (n : ℚ) then 143
    else if (expGridThirtySecond231 142).hi ≤ (n : ℚ) then 142
    else if (expGridThirtySecond231 141).hi ≤ (n : ℚ) then 141
    else if (expGridThirtySecond231 140).hi ≤ (n : ℚ) then 140
    else if (expGridThirtySecond231 139).hi ≤ (n : ℚ) then 139
    else if (expGridThirtySecond231 138).hi ≤ (n : ℚ) then 138
    else if (expGridThirtySecond231 137).hi ≤ (n : ℚ) then 137
    else if (expGridThirtySecond231 136).hi ≤ (n : ℚ) then 136
    else if (expGridThirtySecond231 135).hi ≤ (n : ℚ) then 135
    else if (expGridThirtySecond231 134).hi ≤ (n : ℚ) then 134
    else if (expGridThirtySecond231 133).hi ≤ (n : ℚ) then 133
    else if (expGridThirtySecond231 132).hi ≤ (n : ℚ) then 132
    else if (expGridThirtySecond231 131).hi ≤ (n : ℚ) then 131
    else if (expGridThirtySecond231 130).hi ≤ (n : ℚ) then 130
    else if (expGridThirtySecond231 129).hi ≤ (n : ℚ) then 129
    else if (expGridThirtySecond231 128).hi ≤ (n : ℚ) then 128
    else if (expGridThirtySecond231 127).hi ≤ (n : ℚ) then 127
    else if (expGridThirtySecond231 126).hi ≤ (n : ℚ) then 126
    else if (expGridThirtySecond231 125).hi ≤ (n : ℚ) then 125
    else if (expGridThirtySecond231 124).hi ≤ (n : ℚ) then 124
    else if (expGridThirtySecond231 123).hi ≤ (n : ℚ) then 123
    else if (expGridThirtySecond231 122).hi ≤ (n : ℚ) then 122
    else if (expGridThirtySecond231 121).hi ≤ (n : ℚ) then 121
    else if (expGridThirtySecond231 120).hi ≤ (n : ℚ) then 120
    else if (expGridThirtySecond231 119).hi ≤ (n : ℚ) then 119
    else if (expGridThirtySecond231 118).hi ≤ (n : ℚ) then 118
    else if (expGridThirtySecond231 117).hi ≤ (n : ℚ) then 117
    else if (expGridThirtySecond231 116).hi ≤ (n : ℚ) then 116
    else if (expGridThirtySecond231 115).hi ≤ (n : ℚ) then 115
    else if (expGridThirtySecond231 114).hi ≤ (n : ℚ) then 114
    else if (expGridThirtySecond231 113).hi ≤ (n : ℚ) then 113
    else if (expGridThirtySecond231 112).hi ≤ (n : ℚ) then 112
    else if (expGridThirtySecond231 111).hi ≤ (n : ℚ) then 111
    else if (expGridThirtySecond231 110).hi ≤ (n : ℚ) then 110
    else if (expGridThirtySecond231 109).hi ≤ (n : ℚ) then 109
    else if (expGridThirtySecond231 108).hi ≤ (n : ℚ) then 108
    else if (expGridThirtySecond231 107).hi ≤ (n : ℚ) then 107
    else if (expGridThirtySecond231 106).hi ≤ (n : ℚ) then 106
    else if (expGridThirtySecond231 105).hi ≤ (n : ℚ) then 105
    else if (expGridThirtySecond231 104).hi ≤ (n : ℚ) then 104
    else if (expGridThirtySecond231 103).hi ≤ (n : ℚ) then 103
    else if (expGridThirtySecond231 101).hi ≤ (n : ℚ) then 101
    else if (expGridThirtySecond231 100).hi ≤ (n : ℚ) then 100
    else if (expGridThirtySecond231 98).hi ≤ (n : ℚ) then 98
    else if (expGridThirtySecond231 97).hi ≤ (n : ℚ) then 97
    else if (expGridThirtySecond231 95).hi ≤ (n : ℚ) then 95
    else if (expGridThirtySecond231 94).hi ≤ (n : ℚ) then 94
    else if (expGridThirtySecond231 92).hi ≤ (n : ℚ) then 92
    else if (expGridThirtySecond231 90).hi ≤ (n : ℚ) then 90
    else if (expGridThirtySecond231 88).hi ≤ (n : ℚ) then 88
    else if (expGridThirtySecond231 86).hi ≤ (n : ℚ) then 86
    else if (expGridThirtySecond231 84).hi ≤ (n : ℚ) then 84
    else if (expGridThirtySecond231 82).hi ≤ (n : ℚ) then 82
    else if (expGridThirtySecond231 79).hi ≤ (n : ℚ) then 79
    else if (expGridThirtySecond231 76).hi ≤ (n : ℚ) then 76
    else if (expGridThirtySecond231 73).hi ≤ (n : ℚ) then 73
    else if (expGridThirtySecond231 70).hi ≤ (n : ℚ) then 70
    else if (expGridThirtySecond231 66).hi ≤ (n : ℚ) then 66
    else if (expGridThirtySecond231 62).hi ≤ (n : ℚ) then 62
    else if (expGridThirtySecond231 57).hi ≤ (n : ℚ) then 57
    else if (expGridThirtySecond231 51).hi ≤ (n : ℚ) then 51
    else if (expGridThirtySecond231 44).hi ≤ (n : ℚ) then 44
    else if (expGridThirtySecond231 35).hi ≤ (n : ℚ) then 35
    else if (expGridThirtySecond231 22).hi ≤ (n : ℚ) then 22
    else 0
  else 0

/-- **The computable index:** `k231 n = min 160 (k231Raw n)`.  The cap
`160` bounds `⌊32·log 128⌋ = 155` with room to spare, is redundant on
the proved range, and makes the bound `k231 n ≤ 160` definitional.
Still a plain computable definition. -/
def k231 (n : ℕ) : ℕ :=
  min 160 (k231Raw n)

/-- Every value of the table is at most `160`, for *all* `n`, by
`Nat.min_le_left`. -/
theorem k231_le160 (n : ℕ) : k231 n ≤ 160 :=
  Nat.min_le_left _ _

/-- The table value at `n = 2` (`⌊32·log 2⌋ = 22`), by `norm_num`
unfolding the rational threshold chain (kernel `decide` does not
reduce the `ℚ` comparisons). -/
theorem k231_eval_two : k231 2 = 22 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]

/-- The table value at the top of the range (`⌊32·log 128⌋ = 155`), by
`norm_num`. -/
theorem k231_eval_128 : k231 128 = 155 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]

/-! ## 3. The explicit rational log interval -/

/-- The thirty-second cell `[k/32, (k+1)/32]` as an explicit rational
interval (the Phase 214 cell at denominator 32). -/
def logCell231 (k : ℕ) : RatInterval :=
  ⟨(k : ℚ) / 32, ((k + 1 : ℕ) : ℚ) / 32, by
    have hk : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast Nat.zero_le k
    push_cast
    linarith⟩

/-- **The computable log table:** `logI231 n = [(k231 n)/32,
((k231 n) + 1)/32]` with explicit rational endpoints.  Unlike
`logI207` this is a concrete definition: `(logI231 n).lo` and `.hi`
unfold by `rfl`/`norm_num` for every `n`. -/
def logI231 (n : ℕ) : RatInterval :=
  logCell231 (k231 n)

/-- `logI231` is the cell of its computable index. -/
theorem logI231_apply (n : ℕ) : logI231 n = logCell231 (k231 n) := rfl

/-- **Explicit lower endpoint:** `(logI231 n).lo = (k231 n)/32` in
`ℚ`, by `rfl` (definitionally unfoldable). -/
theorem logI231_lo (n : ℕ) : (logI231 n).lo = (k231 n : ℚ) / 32 := rfl

/-- **Explicit upper endpoint:** `(logI231 n).hi = ((k231 n + 1)/32)`
in `ℚ`, by `rfl`. -/
theorem logI231_hi (n : ℕ) :
    (logI231 n).hi = ((k231 n + 1 : ℕ) : ℚ) / 32 := rfl

/-- Every thirty-second cell has width exactly `1/32`. -/
theorem logCell231_width (k : ℕ) :
    (logCell231 k).hi - (logCell231 k).lo = 1 / 32 := by
  change ((k + 1 : ℕ) : ℚ) / 32 - (k : ℚ) / 32 = 1 / 32
  push_cast
  ring

/-- **`logI231 n` has width exactly `1/32`** (for every `n`, junk
included). -/
theorem logI231_width (n : ℕ) : (logI231 n).hi - (logI231 n).lo = 1 / 32 :=
  logCell231_width (k231 n)

/-- `logI231 n` has width `≤ 1/32`. -/
theorem logI231_width_le (n : ℕ) : (logI231 n).hi - (logI231 n).lo ≤ 1 / 32 := by
  rw [logI231_width]

/-! ## 4. Membership: the finite table check plus the grid -/

/-- Membership on a thirty-second cell from an `exp` bracket (the
`1/32` analogue of Phase 214's `mem_logCell214`). -/
theorem mem_logCell231 {n k : ℕ} (hn : 1 ≤ n)
    (h1 : Real.exp (((k : ℚ) / 32 : ℚ) : ℝ) ≤ (n : ℝ))
    (h2 : (n : ℝ) ≤ Real.exp ((((k + 1 : ℕ) : ℚ) / 32 : ℚ) : ℝ)) :
    (logCell231 k).Mem (Real.log n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · rw [Real.le_log_iff_exp_le hn0]
    exact h1
  · rw [Real.log_le_iff_le_exp hn0]
    exact h2

/-- Table check chunk `1 ≤ n ≤ 16` (see `logGrid_bounds_k231_low`):
`interval_cases` + `norm_num` unfolding the threshold chain and grid. -/
theorem logGrid_bounds_k231_1_16 (n : ℕ) (h1 : 1 ≤ n) (hN : n ≤ 16) :
    (expGridThirtySecond231 (k231 n)).hi ≤ (n : ℚ) ∧
      (n : ℚ) ≤ (expGridThirtySecond231 (k231 n + 1)).lo := by
  interval_cases n <;>
    norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
      RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]

/-- Table check chunk `17 ≤ n ≤ 32`. -/
theorem logGrid_bounds_k231_17_32 (n : ℕ) (h1 : 17 ≤ n) (hN : n ≤ 32) :
    (expGridThirtySecond231 (k231 n)).hi ≤ (n : ℚ) ∧
      (n : ℚ) ≤ (expGridThirtySecond231 (k231 n + 1)).lo := by
  interval_cases n <;>
    norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
      RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]

/-- Table check chunk `33 ≤ n ≤ 48`. -/
theorem logGrid_bounds_k231_33_48 (n : ℕ) (h1 : 33 ≤ n) (hN : n ≤ 48) :
    (expGridThirtySecond231 (k231 n)).hi ≤ (n : ℚ) ∧
      (n : ℚ) ≤ (expGridThirtySecond231 (k231 n + 1)).lo := by
  interval_cases n <;>
    norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
      RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]

/-- Table check chunk `49 ≤ n ≤ 64`. -/
theorem logGrid_bounds_k231_49_64 (n : ℕ) (h1 : 49 ≤ n) (hN : n ≤ 64) :
    (expGridThirtySecond231 (k231 n)).hi ≤ (n : ℚ) ∧
      (n : ℚ) ≤ (expGridThirtySecond231 (k231 n + 1)).lo := by
  interval_cases n <;>
    norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
      RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]

/-- **The finite table check, low half:** for `1 ≤ n ≤ 64`, the rational
thirty-second grid brackets `n` in the `k231 n` cell:
`(expGridThirtySecond231 (k231 n)).hi ≤ n ≤
(expGridThirtySecond231 (k231 n + 1)).lo` in `ℚ`.  Assembled from four
16-case chunks (a single 64-case `norm_num` proof exceeds the default
heartbeat limit; kernel `decide` does not reduce these `ℚ`
comparisons, and no `native_decide` is used). -/
theorem logGrid_bounds_k231_low (n : ℕ) (h1 : 1 ≤ n) (hN : n ≤ 64) :
    (expGridThirtySecond231 (k231 n)).hi ≤ (n : ℚ) ∧
      (n : ℚ) ≤ (expGridThirtySecond231 (k231 n + 1)).lo := by
  by_cases h : n ≤ 16
  · exact logGrid_bounds_k231_1_16 n h1 h
  by_cases h' : n ≤ 32
  · exact logGrid_bounds_k231_17_32 n (by omega) h'
  by_cases h'' : n ≤ 48
  · exact logGrid_bounds_k231_33_48 n (by omega) h''
  · exact logGrid_bounds_k231_49_64 n (by omega) hN

/-- Table check chunk `65 ≤ n ≤ 80`. -/
theorem logGrid_bounds_k231_65_80 (n : ℕ) (h1 : 65 ≤ n) (hN : n ≤ 80) :
    (expGridThirtySecond231 (k231 n)).hi ≤ (n : ℚ) ∧
      (n : ℚ) ≤ (expGridThirtySecond231 (k231 n + 1)).lo := by
  interval_cases n <;>
    norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
      RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]

/-- Table check chunk `81 ≤ n ≤ 96`. -/
theorem logGrid_bounds_k231_81_96 (n : ℕ) (h1 : 81 ≤ n) (hN : n ≤ 96) :
    (expGridThirtySecond231 (k231 n)).hi ≤ (n : ℚ) ∧
      (n : ℚ) ≤ (expGridThirtySecond231 (k231 n + 1)).lo := by
  interval_cases n <;>
    norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
      RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]

/-- Table check chunk `97 ≤ n ≤ 112`. -/
theorem logGrid_bounds_k231_97_112 (n : ℕ) (h1 : 97 ≤ n) (hN : n ≤ 112) :
    (expGridThirtySecond231 (k231 n)).hi ≤ (n : ℚ) ∧
      (n : ℚ) ≤ (expGridThirtySecond231 (k231 n + 1)).lo := by
  interval_cases n <;>
    norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
      RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]

/-- Table check chunk `113 ≤ n ≤ 128`. -/
theorem logGrid_bounds_k231_113_128 (n : ℕ) (h1 : 113 ≤ n) (hN : n ≤ 128) :
    (expGridThirtySecond231 (k231 n)).hi ≤ (n : ℚ) ∧
      (n : ℚ) ≤ (expGridThirtySecond231 (k231 n + 1)).lo := by
  interval_cases n <;>
    norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
      RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]

/-- **The finite table check, high half:** for `65 ≤ n ≤ 128`, the
rational thirty-second grid brackets `n` in the `k231 n` cell,
assembled from four 16-case chunks. -/
theorem logGrid_bounds_k231_high (n : ℕ) (h1 : 65 ≤ n) (hN : n ≤ 128) :
    (expGridThirtySecond231 (k231 n)).hi ≤ (n : ℚ) ∧
      (n : ℚ) ≤ (expGridThirtySecond231 (k231 n + 1)).lo := by
  by_cases h : n ≤ 80
  · exact logGrid_bounds_k231_65_80 n h1 h
  by_cases h' : n ≤ 96
  · exact logGrid_bounds_k231_81_96 n (by omega) h'
  by_cases h'' : n ≤ 112
  · exact logGrid_bounds_k231_97_112 n (by omega) h''
  · exact logGrid_bounds_k231_113_128 n (by omega) hN

/-- **The finite table check:** for `1 ≤ n ≤ 128`,
`(expGridThirtySecond231 (k231 n)).hi ≤ n ≤
(expGridThirtySecond231 (k231 n + 1)).lo` in `ℚ`. -/
theorem logGrid_bounds_k231 (n : ℕ) (h1 : 1 ≤ n) (hN : n ≤ 128) :
    (expGridThirtySecond231 (k231 n)).hi ≤ (n : ℚ) ∧
      (n : ℚ) ≤ (expGridThirtySecond231 (k231 n + 1)).lo := by
  rcases le_or_gt n 64 with h | h
  · exact logGrid_bounds_k231_low n h1 h
  · exact logGrid_bounds_k231_high n (by omega) hN

/-- **Bracketing by the computable index:**
`exp ((k231 n)/32) ≤ n ≤ exp ((k231 n + 1)/32)` for `1 ≤ n ≤ 128`, from
`logGrid_bounds_k231` through `mem_expGridThirtySecond231` (valid for
every index, so no `k`-bound is needed here). -/
theorem exp_bracket_k231 {n : ℕ} (h1 : 1 ≤ n) (hN : n ≤ 128) :
    Real.exp (((k231 n : ℚ) / 32 : ℚ) : ℝ) ≤ (n : ℝ) ∧
      (n : ℝ) ≤ Real.exp ((((k231 n + 1 : ℕ) : ℚ) / 32 : ℚ) : ℝ) := by
  obtain ⟨hlo, hhi⟩ := logGrid_bounds_k231 n h1 hN
  constructor
  · have hcast : ((expGridThirtySecond231 (k231 n)).hi : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hlo
    exact (mem_expGridThirtySecond231 (k231 n)).2.trans hcast
  · have hcast : (n : ℝ) ≤ ((expGridThirtySecond231 (k231 n + 1)).lo : ℝ) := by
      exact_mod_cast hhi
    exact hcast.trans (mem_expGridThirtySecond231 (k231 n + 1)).1

/-- **The computable log table is correct:** for `1 ≤ n ≤ 128`,
`Real.log n ∈ logI231 n`, i.e.
`(k231 n : ℚ)/32 ≤ log n ≤ ((k231 n + 1)/32 : ℚ)` after casting.
Width `1/32`, refining Phase 214's `1/16` table on the same range. -/
theorem mem_logI231 (n : ℕ) (h1 : 1 ≤ n) (hN : n ≤ 128) :
    (logI231 n).Mem (Real.log n) := by
  have hb := exp_bracket_k231 h1 hN
  exact mem_logCell231 h1 hb.1 hb.2

/-- Membership in the table range `2 ≤ n ≤ 128` (the target range). -/
theorem mem_logI231_of_two_le (n : ℕ) (h2 : 2 ≤ n) (hN : n ≤ 128) :
    (logI231 n).Mem (Real.log n) :=
  mem_logI231 n (by omega) hN

/-! ## 5. Existential forms and the exponent box -/

/-- **Bracketing with named witness:** every `2 ≤ n ≤ 128` satisfies
`exp (k/32) ≤ n ≤ exp ((k+1)/32)` for `k = k231 n ≤ 160`. -/
theorem exists_bracket231 (n : ℕ) (h2 : 2 ≤ n) (hN : n ≤ 128) :
    ∃ k : ℕ, k ≤ 160 ∧ k = k231 n ∧
      Real.exp (((k : ℚ) / 32 : ℚ) : ℝ) ≤ (n : ℝ) ∧
        (n : ℝ) ≤ Real.exp ((((k + 1 : ℕ) : ℚ) / 32 : ℚ) : ℝ) := by
  have hb := exp_bracket_k231 (by omega : 1 ≤ n) hN
  exact ⟨k231 n, k231_le160 n, rfl, hb.1, hb.2⟩

/-- **Log grid with named witness (`exists_logRat_mem231`):** for
`2 ≤ n ≤ 128` there is `k ≤ 160` with `k = k231 n` (the computable
table, not a choice) such that `Real.log n` lies in the explicit cell
`[k/32, (k+1)/32]`, that cell is `logI231 n`, and its width is
`≤ 1/32`. -/
theorem exists_logRat_mem231 (n : ℕ) (h2 : 2 ≤ n) (hN : n ≤ 128) :
    ∃ k : ℕ, k ≤ 160 ∧ k = k231 n ∧ (logCell231 k).Mem (Real.log n) ∧
      (((k : ℚ) / 32 : ℚ) : ℝ) ≤ Real.log n ∧
        Real.log n ≤ ((((k + 1 : ℕ) : ℚ) / 32 : ℚ) : ℝ) ∧
        (logCell231 k).hi - (logCell231 k).lo ≤ 1 / 32 ∧
        logCell231 k = logI231 n := by
  have hmem := mem_logI231_of_two_le n h2 hN
  refine ⟨k231 n, k231_le160 n, rfl, hmem, hmem.1, hmem.2, ?_, rfl⟩
  rw [logCell231_width]

/-- Existential interval form: `logI231 n` is a width-`≤ 1/32` rational
interval containing `Real.log n`, for `2 ≤ n ≤ 128`. -/
theorem exists_logRatInterval231 (n : ℕ) (h2 : 2 ≤ n) (hN : n ≤ 128) :
    ∃ I : RatInterval, I = logI231 n ∧ I.Mem (Real.log n) ∧
      I.hi - I.lo ≤ 1 / 32 :=
  ⟨logI231 n, rfl, mem_logI231_of_two_le n h2 hN, logI231_width_le n⟩

/-- **Drop-in exponent box:** the Phase 205 `cpowBox205` enclosure with
`logI231 n` substituted, now of width `1/32`.  Membership is
`mem_cpowBox205` fed with `mem_logI231`; the resulting interval
endpoints are computable rational expressions in `k231 n`. -/
theorem mem_cpowBox231 {si ti : RatInterval} {σ t : ℝ} {n : ℕ}
    (hσ : si.Mem σ) (ht : ti.Mem t) (h2 : 2 ≤ n) (hN : n ≤ 128) :
    (cpowBox205 si ti (logI231 n)).1.Mem (-σ * Real.log n) ∧
      (cpowBox205 si ti (logI231 n)).2.Mem (-t * Real.log n) :=
  mem_cpowBox205 hσ ht (mem_logI231_of_two_le n h2 hN)

/-! ## 6. Sanity certificates: evaluation through `logI231`

The concrete goals at `n = 128` are `norm_num` certificates unfolding
`logI231`/`k231` on numerals and checking the resulting rational
arithmetic (the `cpowBox205` endpoint is the Phase 214 operation:
impossible with the opaque `logI207` table). -/

/-- Concrete lower endpoint: `logI231 128 = [155/32, 39/8]`, by
`norm_num`. -/
theorem logI231_128_lo : (logI231 128).lo = 155 / 32 := by
  norm_num [logI231, logCell231, k231, k231Raw, expGridThirtySecond231, expStep231,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    Finset.sum_range_succ]

/-- Concrete upper endpoint: `logI231 128 = [155/32, 39/8]`, by
`norm_num`. -/
theorem logI231_128_hi : (logI231 128).hi = 39 / 8 := by
  norm_num [logI231, logCell231, k231, k231Raw, expGridThirtySecond231, expStep231,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    Finset.sum_range_succ]

/-- Concrete lower endpoint at the bottom of the table:
`logI231 2 = [11/16, 23/32]`, by `norm_num`. -/
theorem logI231_two_lo : (logI231 2).lo = 11 / 16 := by
  norm_num [logI231, logCell231, k231, k231Raw, expGridThirtySecond231, expStep231,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    Finset.sum_range_succ]

/-- Exponent-box endpoint certificate: for the box
`σ ∈ [1, 5/4]`, `t ∈ [-1/4, 1/4]` and `n = 128`, the real exponent box
`(cpowBox205 box box (logI231 128)).1` has lower endpoint
`-195/32` (the product `(-5/4)·(39/8)`), by `norm_num` unfolding the
whole computation through the computable `1/32` table. -/
theorem cpowBox231_128_lo :
    (cpowBox205 ⟨1, 5 / 4, by norm_num⟩ ⟨-1 / 4, 1 / 4, by norm_num⟩
      (logI231 128)).1.lo = -195 / 32 := by
  norm_num [cpowBox205, logI231, logCell231, k231, k231Raw, expGridThirtySecond231,
    expStep231, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    Finset.sum_range_succ, RatInterval.mul, RatInterval.neg]

end ProofGen.Erdos479
