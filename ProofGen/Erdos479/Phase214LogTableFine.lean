module

public import ProofGen.Erdos479.Phase212LogTable128

/-!
# Erdős 479: Phase 214 — a 1/16-width computable log table for `n ≤ 128`

Phase 212 (`Phase212LogTable128.lean`) built the explicit computable
log table `logI212` for `n ≤ 128` of width `1/4`: a threshold `if`-chain
`k212Raw` with integer thresholds, the capped index
`k212 n = min 32 (k212Raw n)`, and the rational cell
`logI212 n = [(k212 n)/4, (k212 n + 1)/4]`, validated against the
Phase 206 quarter grid `expGrid206` through an integer grid
`logGridLo212`/`logGridHi212` (`k ≤ 21`).

This file refines the table to width `1/16` (Tier A), following the
same pattern one level down:

* **Sixteenth grid.** `expStep214` is ONE order-6 Taylor enclosure
  `RatInterval.expRat (1/16) 6` of `exp (1/16)`
  (`= [77151974969/72477573120, 77151974983/72477573120]`, width
  `≈ 1.94 × 10⁻¹⁰`); `expGridSixteenth214 k` is its `k`-th interval
  power `[(step).lo ^ k, (step).hi ^ k]`, mirroring
  `Phase206LogGrid.expGrid206`.  Membership `mem_expGridSixteenth214`
  holds for every `k`; the width is `≤ 1/10000` for `k ≤ 80`
  (`expGridSixteenth214_width`, hence in particular for `k ≤ 40` as
  required by the brief, and for the `k ≤ 78` actually needed here:
  `⌊16·log 128⌋ = 77`).
* **Computable index.** `k214Raw` is an `if`-chain whose thresholds are
  the rational upper endpoints `(expGridSixteenth214 k).hi` for the
  attained indices `77, 76, …, 41, 39, 38, 36, 35, 33, 31, 28, 25, 22,
  17, 11` (the values `⌊16·log n⌋` occurring for `2 ≤ n ≤ 128`);
  `k214 n = min 80 (k214Raw n)`.  **Correction to the brief:** the
  brief's cap `min 40` (and `k214_le40`) cannot work on `n ≤ 128`,
  since `⌊16·log 128⌋ = 77 > 40` — a cap of 40 covers only
  `n ≤ e^{41/16} ≈ 13`.  The cap is therefore `80`
  (`k214_le80`, definitional by `Nat.min_le_left`, exactly as
  Phase 212's redundant cap `32` bounds its `≤ 19` range).
  Junk value `0` for `n = 1` (cell `[0, 1/16]`, which does contain
  `log 1 = 0`) and for `n > 128`.
* **Cell.** `logI214 n = [(k214 n)/16, (k214 n + 1)/16]` via
  `logCell214`, width exactly `1/16` (`logI214_width`), endpoints
  definitional (`rfl`).
* **Validation.** `logGrid_bounds_k214`: for `1 ≤ n ≤ 128`,
  `(expGridSixteenth214 (k214 n)).hi ≤ n ≤
  (expGridSixteenth214 (k214 n + 1)).lo` in `ℚ`, split into two
  64-case halves (`logGrid_bounds_k214_low`/`_high`) like Phase 212.
  The per-case proof is `interval_cases` + `norm_num` unfolding the
  grid — **not** kernel `decide`: `decide` on `ℚ` inequalities gets
  stuck in `Rat.instDecidableLe` reduction (the kernel does not
  reduce Mathlib `Rat` literals/powers under `decide`'s
  transparency), whereas `norm_num` evaluates the same rational
  comparisons directly.  Through `mem_expGridSixteenth214` this gives
  `exp_bracket_k214` and the membership theorem `mem_logI214`:
  `(logI214 n).Mem (Real.log n)` for `1 ≤ n ≤ 128`.
* **Sanity.** `norm_num` certificates at `n = 128` unfolding
  `logI214`/`k214`, including the `cpowBox205` exponent-box endpoint
  (`cpowBox214_128_lo`), mirroring `cpowBox212_128_lo`.

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. The sixteenth grid from one Taylor enclosure of `exp (1/16)` -/

/-- Order-6 Taylor enclosure of `exp (1/16)`: the single step from
which the whole sixteenth grid is raised (mirroring Phase 206's
order-14 `expGridQuarter206`).  At order 6 the enclosure is already
`≈ 1.94 × 10⁻¹⁰` wide, more than enough for width `≤ 1/10000` at
`k ≤ 80` while keeping the rational powers small. -/
def expStep214 : RatInterval :=
  RatInterval.expRat (1 / 16) 6 (by norm_num) (by norm_num)

/-- `exp (1/16)` lies in `expStep214`. -/
theorem mem_expStep214 : expStep214.Mem (Real.exp ((1 / 16 : ℚ) : ℝ)) :=
  RatInterval.exp_mem_expRat (1 / 16) 6 (by norm_num) (by norm_num)

/-- Numerical facts about the `1/16`-step enclosure, checked by exact
rational arithmetic: positive, `≥ 1` on both ends, `≤ 107/100` on the
right, and `10⁻⁹`-narrow. -/
theorem expStep214_facts :
    (0 : ℚ) < expStep214.lo ∧ (1 : ℚ) ≤ expStep214.lo ∧
      (1 : ℚ) ≤ expStep214.hi ∧ expStep214.hi ≤ 107 / 100 ∧
      expStep214.hi - expStep214.lo ≤ 1 / 10 ^ 9 := by
  norm_num [expStep214, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem]

/-- The sixteenth grid: `[lo^k, hi^k]` from the `1/16`-step enclosure,
for `k ≤ 80` (a fortiori the brief's `k ≤ 40`). -/
def expGridSixteenth214 (k : ℕ) : RatInterval where
  lo := expStep214.lo ^ k
  hi := expStep214.hi ^ k
  valid := pow_le_pow_left₀ expStep214_facts.1.le expStep214.valid k

/-- `exp (k/16) = (exp (1/16))^k`. -/
theorem exp_sixteenth_pow214 (k : ℕ) :
    Real.exp (((k : ℚ) / 16 : ℚ) : ℝ) = Real.exp ((1 / 16 : ℚ) : ℝ) ^ k := by
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Membership: `exp (k/16)` lies in the `k`-th sixteenth grid interval
(for every `k`). -/
theorem mem_expGridSixteenth214 (k : ℕ) :
    (expGridSixteenth214 k).Mem (Real.exp (((k : ℚ) / 16 : ℚ) : ℝ)) := by
  rw [exp_sixteenth_pow214]
  constructor
  · have := pow_le_pow_left₀ (a := (expStep214.lo : ℝ)) (b := Real.exp ((1 / 16 : ℚ) : ℝ))
      (by exact_mod_cast expStep214_facts.1.le) mem_expStep214.1 k
    simpa [expGridSixteenth214] using this
  · have := pow_le_pow_left₀ (a := Real.exp ((1 / 16 : ℚ) : ℝ)) (b := (expStep214.hi : ℝ))
      (le_of_lt (Real.exp_pos _)) mem_expStep214.2 k
    simpa [expGridSixteenth214] using this

/-- Width of the sixteenth grid: at most `1/10000` for `k ≤ 80`
(the true width at `k = 80` is `≈ 2.2 × 10⁻⁶`), by Phase 206's
`pow_sub_pow_le206` applied to the `1/16` step. -/
theorem expGridSixteenth214_width (k : ℕ) (hk : k ≤ 80) :
    (expGridSixteenth214 k).hi - (expGridSixteenth214 k).lo ≤ 1 / 10000 := by
  obtain ⟨hx, -, hhi1, hhi, hwid⟩ := expStep214_facts
  have hxy : expStep214.lo ≤ expStep214.hi := expStep214.valid
  have hmain := pow_sub_pow_le206 (x := expStep214.hi) (y := expStep214.lo)
    (lt_of_lt_of_le hx hxy) hx.le hxy k
  have hkq : (k : ℚ) ≤ 80 := by exact_mod_cast hk
  have hpow : expStep214.hi ^ k ≤ (107 / 100) ^ 80 := by
    calc expStep214.hi ^ k ≤ expStep214.hi ^ 80 := pow_le_pow_right₀ hhi1 hk
      _ ≤ (107 / 100) ^ 80 :=
          pow_le_pow_left₀ (by linarith : (0 : ℚ) ≤ expStep214.hi) hhi 80
  have hnum : (k : ℚ) * expStep214.hi ^ k ≤ 80 * (107 / 100) ^ 80 :=
    mul_le_mul hkq hpow (by positivity) (by norm_num)
  have hden : (expStep214.hi - expStep214.lo) / expStep214.hi
      ≤ 1 / 10 ^ 9 := by
    rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one hhi1)]
    nlinarith
  calc (expGridSixteenth214 k).hi - (expGridSixteenth214 k).lo
      = expStep214.hi ^ k - expStep214.lo ^ k := rfl
    _ ≤ (k : ℚ) * expStep214.hi ^ k *
          (expStep214.hi - expStep214.lo) / expStep214.hi := hmain
    _ = ((k : ℚ) * expStep214.hi ^ k) *
          ((expStep214.hi - expStep214.lo) / expStep214.hi) := by ring
    _ ≤ (80 * (107 / 100) ^ 80) * (1 / 10 ^ 9) :=
        mul_le_mul hnum hden (by positivity) (by norm_num)
    _ ≤ 1 / 10000 := by norm_num

/-- Width `≤ 1/10000` on the brief's range `k ≤ 40` (a corollary of
the `k ≤ 80` statement). -/
theorem expGridSixteenth214_width40 (k : ℕ) (hk : k ≤ 40) :
    (expGridSixteenth214 k).hi - (expGridSixteenth214 k).lo ≤ 1 / 10000 :=
  expGridSixteenth214_width k (by omega)

/-- **Validated sixteenth grid up to `k = 80`:** `lo ≤ exp (k/16) ≤ hi`
with width `≤ 1/10000`. -/
theorem expGridSixteenth214_bounds (k : ℕ) (hk : k ≤ 80) :
    (expGridSixteenth214 k).lo ≤ Real.exp (((k : ℚ) / 16 : ℚ) : ℝ) ∧
      Real.exp (((k : ℚ) / 16 : ℚ) : ℝ) ≤ (expGridSixteenth214 k).hi ∧
      (expGridSixteenth214 k).hi - (expGridSixteenth214 k).lo ≤ 1 / 10000 :=
  ⟨(mem_expGridSixteenth214 k).1, (mem_expGridSixteenth214 k).2,
    expGridSixteenth214_width k hk⟩

/-- The brief's `k ≤ 40` form of the validated grid bound. -/
theorem expGridSixteenth214_bounds40 (k : ℕ) (hk : k ≤ 40) :
    (expGridSixteenth214 k).lo ≤ Real.exp (((k : ℚ) / 16 : ℚ) : ℝ) ∧
      Real.exp (((k : ℚ) / 16 : ℚ) : ℝ) ≤ (expGridSixteenth214 k).hi ∧
      (expGridSixteenth214 k).hi - (expGridSixteenth214 k).lo ≤ 1 / 10000 :=
  expGridSixteenth214_bounds k (by omega)

/-! ## 2. The computable index table to `n ≤ 128` -/

/-- **The computable sixteenth-grid index (rational thresholds):** for
`1 ≤ n ≤ 128`, `k214Raw n` is the largest attained index `k` with
`(expGridSixteenth214 k).hi ≤ (n : ℚ)`, descending through the indices
`⌊16·log n⌋` that occur for `2 ≤ n ≤ 128` (`77, 76, …, 41, 39, 38, 36,
35, 33, 31, 28, 25, 22, 17, 11`).  Junk value `0` for `n = 1` (no
threshold met) and for `n > 128`.  A plain computable definition —
no choice, no `Nat.find` — with rational (not integer) thresholds,
exactly the validated grid's upper endpoints. -/
def k214Raw (n : ℕ) : ℕ :=
  if n ≤ 128 then
    if (expGridSixteenth214 77).hi ≤ (n : ℚ) then 77
    else if (expGridSixteenth214 76).hi ≤ (n : ℚ) then 76
    else if (expGridSixteenth214 75).hi ≤ (n : ℚ) then 75
    else if (expGridSixteenth214 74).hi ≤ (n : ℚ) then 74
    else if (expGridSixteenth214 73).hi ≤ (n : ℚ) then 73
    else if (expGridSixteenth214 72).hi ≤ (n : ℚ) then 72
    else if (expGridSixteenth214 71).hi ≤ (n : ℚ) then 71
    else if (expGridSixteenth214 70).hi ≤ (n : ℚ) then 70
    else if (expGridSixteenth214 69).hi ≤ (n : ℚ) then 69
    else if (expGridSixteenth214 68).hi ≤ (n : ℚ) then 68
    else if (expGridSixteenth214 67).hi ≤ (n : ℚ) then 67
    else if (expGridSixteenth214 66).hi ≤ (n : ℚ) then 66
    else if (expGridSixteenth214 65).hi ≤ (n : ℚ) then 65
    else if (expGridSixteenth214 64).hi ≤ (n : ℚ) then 64
    else if (expGridSixteenth214 63).hi ≤ (n : ℚ) then 63
    else if (expGridSixteenth214 62).hi ≤ (n : ℚ) then 62
    else if (expGridSixteenth214 61).hi ≤ (n : ℚ) then 61
    else if (expGridSixteenth214 60).hi ≤ (n : ℚ) then 60
    else if (expGridSixteenth214 59).hi ≤ (n : ℚ) then 59
    else if (expGridSixteenth214 58).hi ≤ (n : ℚ) then 58
    else if (expGridSixteenth214 57).hi ≤ (n : ℚ) then 57
    else if (expGridSixteenth214 56).hi ≤ (n : ℚ) then 56
    else if (expGridSixteenth214 55).hi ≤ (n : ℚ) then 55
    else if (expGridSixteenth214 54).hi ≤ (n : ℚ) then 54
    else if (expGridSixteenth214 53).hi ≤ (n : ℚ) then 53
    else if (expGridSixteenth214 52).hi ≤ (n : ℚ) then 52
    else if (expGridSixteenth214 51).hi ≤ (n : ℚ) then 51
    else if (expGridSixteenth214 50).hi ≤ (n : ℚ) then 50
    else if (expGridSixteenth214 49).hi ≤ (n : ℚ) then 49
    else if (expGridSixteenth214 48).hi ≤ (n : ℚ) then 48
    else if (expGridSixteenth214 47).hi ≤ (n : ℚ) then 47
    else if (expGridSixteenth214 46).hi ≤ (n : ℚ) then 46
    else if (expGridSixteenth214 45).hi ≤ (n : ℚ) then 45
    else if (expGridSixteenth214 44).hi ≤ (n : ℚ) then 44
    else if (expGridSixteenth214 43).hi ≤ (n : ℚ) then 43
    else if (expGridSixteenth214 42).hi ≤ (n : ℚ) then 42
    else if (expGridSixteenth214 41).hi ≤ (n : ℚ) then 41
    else if (expGridSixteenth214 39).hi ≤ (n : ℚ) then 39
    else if (expGridSixteenth214 38).hi ≤ (n : ℚ) then 38
    else if (expGridSixteenth214 36).hi ≤ (n : ℚ) then 36
    else if (expGridSixteenth214 35).hi ≤ (n : ℚ) then 35
    else if (expGridSixteenth214 33).hi ≤ (n : ℚ) then 33
    else if (expGridSixteenth214 31).hi ≤ (n : ℚ) then 31
    else if (expGridSixteenth214 28).hi ≤ (n : ℚ) then 28
    else if (expGridSixteenth214 25).hi ≤ (n : ℚ) then 25
    else if (expGridSixteenth214 22).hi ≤ (n : ℚ) then 22
    else if (expGridSixteenth214 17).hi ≤ (n : ℚ) then 17
    else if (expGridSixteenth214 11).hi ≤ (n : ℚ) then 11
    else 0
  else 0

/-- **The computable index:** `k214 n = min 80 (k214Raw n)`.  The cap
`80` replaces the brief's `40`, which is impossible on `n ≤ 128`
(`⌊16·log 128⌋ = 77`); the cap is redundant on the proved range, and
makes the bound `k214 n ≤ 80` definitional.  Still a plain computable
definition. -/
def k214 (n : ℕ) : ℕ :=
  min 80 (k214Raw n)

/-- Every value of the table is at most `80`, for *all* `n`, by
`Nat.min_le_left`. -/
theorem k214_le80 (n : ℕ) : k214 n ≤ 80 :=
  Nat.min_le_left _ _

/-- The table value at `n = 2` (`⌊16·log 2⌋ = 11`), by `norm_num`
unfolding the rational threshold chain (kernel `decide` does not
reduce the `ℚ` comparisons). -/
theorem k214_eval_two : k214 2 = 11 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]

/-- The table value at the top of the range (`⌊16·log 128⌋ = 77`), by
`norm_num`. -/
theorem k214_eval_128 : k214 128 = 77 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]

/-! ## 3. The explicit rational log interval -/

/-- The sixteenth cell `[k/16, (k+1)/16]` as an explicit rational
interval (the Phase 211/212 cell at denominator 16). -/
def logCell214 (k : ℕ) : RatInterval :=
  ⟨(k : ℚ) / 16, ((k + 1 : ℕ) : ℚ) / 16, by
    have hk : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast Nat.zero_le k
    push_cast
    linarith⟩

/-- **The computable log table:** `logI214 n = [(k214 n)/16,
((k214 n) + 1)/16]` with explicit rational endpoints.  Unlike
`logI207` this is a concrete definition: `(logI214 n).lo` and `.hi`
unfold by `rfl`/`norm_num` for every `n`. -/
def logI214 (n : ℕ) : RatInterval :=
  logCell214 (k214 n)

/-- `logI214` is the cell of its computable index. -/
theorem logI214_apply (n : ℕ) : logI214 n = logCell214 (k214 n) := rfl

/-- **Explicit lower endpoint:** `(logI214 n).lo = (k214 n)/16` in
`ℚ`, by `rfl` (definitionally unfoldable). -/
theorem logI214_lo (n : ℕ) : (logI214 n).lo = (k214 n : ℚ) / 16 := rfl

/-- **Explicit upper endpoint:** `(logI214 n).hi = ((k214 n + 1)/16)`
in `ℚ`, by `rfl`. -/
theorem logI214_hi (n : ℕ) :
    (logI214 n).hi = ((k214 n + 1 : ℕ) : ℚ) / 16 := rfl

/-- Every sixteenth cell has width exactly `1/16`. -/
theorem logCell214_width (k : ℕ) :
    (logCell214 k).hi - (logCell214 k).lo = 1 / 16 := by
  show ((k + 1 : ℕ) : ℚ) / 16 - (k : ℚ) / 16 = 1 / 16
  push_cast
  ring

/-- **`logI214 n` has width exactly `1/16`** (for every `n`, junk
included). -/
theorem logI214_width (n : ℕ) : (logI214 n).hi - (logI214 n).lo = 1 / 16 :=
  logCell214_width (k214 n)

/-- `logI214 n` has width `≤ 1/16`. -/
theorem logI214_width_le (n : ℕ) : (logI214 n).hi - (logI214 n).lo ≤ 1 / 16 := by
  rw [logI214_width]

/-! ## 4. Membership: the finite table check plus the grid -/

/-- Membership on a sixteenth cell from an `exp` bracket (the `1/16`
analogue of Phase 211's `mem_logCell211`). -/
theorem mem_logCell214 {n k : ℕ} (hn : 1 ≤ n)
    (h1 : Real.exp (((k : ℚ) / 16 : ℚ) : ℝ) ≤ (n : ℝ))
    (h2 : (n : ℝ) ≤ Real.exp ((((k + 1 : ℕ) : ℚ) / 16 : ℚ) : ℝ)) :
    (logCell214 k).Mem (Real.log n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · rw [Real.le_log_iff_exp_le hn0]
    exact h1
  · rw [Real.log_le_iff_le_exp hn0]
    exact h2

/-- Table check chunk `1 ≤ n ≤ 16` (see `logGrid_bounds_k214_low`):
`interval_cases` + `norm_num` unfolding the threshold chain and grid. -/
theorem logGrid_bounds_k214_1_16 (n : ℕ) (h1 : 1 ≤ n) (hN : n ≤ 16) :
    (expGridSixteenth214 (k214 n)).hi ≤ (n : ℚ) ∧
      (n : ℚ) ≤ (expGridSixteenth214 (k214 n + 1)).lo := by
  interval_cases n <;>
    norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
      RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]

/-- Table check chunk `17 ≤ n ≤ 32`. -/
theorem logGrid_bounds_k214_17_32 (n : ℕ) (h1 : 17 ≤ n) (hN : n ≤ 32) :
    (expGridSixteenth214 (k214 n)).hi ≤ (n : ℚ) ∧
      (n : ℚ) ≤ (expGridSixteenth214 (k214 n + 1)).lo := by
  interval_cases n <;>
    norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
      RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]

/-- Table check chunk `33 ≤ n ≤ 48`. -/
theorem logGrid_bounds_k214_33_48 (n : ℕ) (h1 : 33 ≤ n) (hN : n ≤ 48) :
    (expGridSixteenth214 (k214 n)).hi ≤ (n : ℚ) ∧
      (n : ℚ) ≤ (expGridSixteenth214 (k214 n + 1)).lo := by
  interval_cases n <;>
    norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
      RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]

/-- Table check chunk `49 ≤ n ≤ 64`. -/
theorem logGrid_bounds_k214_49_64 (n : ℕ) (h1 : 49 ≤ n) (hN : n ≤ 64) :
    (expGridSixteenth214 (k214 n)).hi ≤ (n : ℚ) ∧
      (n : ℚ) ≤ (expGridSixteenth214 (k214 n + 1)).lo := by
  interval_cases n <;>
    norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
      RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]

/-- **The finite table check, low half:** for `1 ≤ n ≤ 64`, the rational
sixteenth grid brackets `n` in the `k214 n` cell:
`(expGridSixteenth214 (k214 n)).hi ≤ n ≤
(expGridSixteenth214 (k214 n + 1)).lo` in `ℚ`.  Assembled from four
16-case chunks (a single 64-case `norm_num` proof exceeds the default
heartbeat limit; kernel `decide` does not reduce these `ℚ`
comparisons, and no `native_decide` is used). -/
theorem logGrid_bounds_k214_low (n : ℕ) (h1 : 1 ≤ n) (hN : n ≤ 64) :
    (expGridSixteenth214 (k214 n)).hi ≤ (n : ℚ) ∧
      (n : ℚ) ≤ (expGridSixteenth214 (k214 n + 1)).lo := by
  by_cases h : n ≤ 16
  · exact logGrid_bounds_k214_1_16 n h1 h
  by_cases h' : n ≤ 32
  · exact logGrid_bounds_k214_17_32 n (by omega) h'
  by_cases h'' : n ≤ 48
  · exact logGrid_bounds_k214_33_48 n (by omega) h''
  · exact logGrid_bounds_k214_49_64 n (by omega) hN

/-- Table check chunk `65 ≤ n ≤ 80`. -/
theorem logGrid_bounds_k214_65_80 (n : ℕ) (h1 : 65 ≤ n) (hN : n ≤ 80) :
    (expGridSixteenth214 (k214 n)).hi ≤ (n : ℚ) ∧
      (n : ℚ) ≤ (expGridSixteenth214 (k214 n + 1)).lo := by
  interval_cases n <;>
    norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
      RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]

/-- Table check chunk `81 ≤ n ≤ 96`. -/
theorem logGrid_bounds_k214_81_96 (n : ℕ) (h1 : 81 ≤ n) (hN : n ≤ 96) :
    (expGridSixteenth214 (k214 n)).hi ≤ (n : ℚ) ∧
      (n : ℚ) ≤ (expGridSixteenth214 (k214 n + 1)).lo := by
  interval_cases n <;>
    norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
      RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]

/-- Table check chunk `97 ≤ n ≤ 112`. -/
theorem logGrid_bounds_k214_97_112 (n : ℕ) (h1 : 97 ≤ n) (hN : n ≤ 112) :
    (expGridSixteenth214 (k214 n)).hi ≤ (n : ℚ) ∧
      (n : ℚ) ≤ (expGridSixteenth214 (k214 n + 1)).lo := by
  interval_cases n <;>
    norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
      RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]

/-- Table check chunk `113 ≤ n ≤ 128`. -/
theorem logGrid_bounds_k214_113_128 (n : ℕ) (h1 : 113 ≤ n) (hN : n ≤ 128) :
    (expGridSixteenth214 (k214 n)).hi ≤ (n : ℚ) ∧
      (n : ℚ) ≤ (expGridSixteenth214 (k214 n + 1)).lo := by
  interval_cases n <;>
    norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
      RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]

/-- **The finite table check, high half:** for `65 ≤ n ≤ 128`, the
rational sixteenth grid brackets `n` in the `k214 n` cell, assembled
from four 16-case chunks. -/
theorem logGrid_bounds_k214_high (n : ℕ) (h1 : 65 ≤ n) (hN : n ≤ 128) :
    (expGridSixteenth214 (k214 n)).hi ≤ (n : ℚ) ∧
      (n : ℚ) ≤ (expGridSixteenth214 (k214 n + 1)).lo := by
  by_cases h : n ≤ 80
  · exact logGrid_bounds_k214_65_80 n h1 h
  by_cases h' : n ≤ 96
  · exact logGrid_bounds_k214_81_96 n (by omega) h'
  by_cases h'' : n ≤ 112
  · exact logGrid_bounds_k214_97_112 n (by omega) h''
  · exact logGrid_bounds_k214_113_128 n (by omega) hN

/-- **The finite table check:** for `1 ≤ n ≤ 128`,
`(expGridSixteenth214 (k214 n)).hi ≤ n ≤
(expGridSixteenth214 (k214 n + 1)).lo` in `ℚ`. -/
theorem logGrid_bounds_k214 (n : ℕ) (h1 : 1 ≤ n) (hN : n ≤ 128) :
    (expGridSixteenth214 (k214 n)).hi ≤ (n : ℚ) ∧
      (n : ℚ) ≤ (expGridSixteenth214 (k214 n + 1)).lo := by
  rcases le_or_gt n 64 with h | h
  · exact logGrid_bounds_k214_low n h1 h
  · exact logGrid_bounds_k214_high n (by omega) hN

/-- **Bracketing by the computable index:**
`exp ((k214 n)/16) ≤ n ≤ exp ((k214 n + 1)/16)` for `1 ≤ n ≤ 128`, from
`logGrid_bounds_k214` through `mem_expGridSixteenth214` (valid for
every index, so no `k`-bound is needed here). -/
theorem exp_bracket_k214 {n : ℕ} (h1 : 1 ≤ n) (hN : n ≤ 128) :
    Real.exp (((k214 n : ℚ) / 16 : ℚ) : ℝ) ≤ (n : ℝ) ∧
      (n : ℝ) ≤ Real.exp ((((k214 n + 1 : ℕ) : ℚ) / 16 : ℚ) : ℝ) := by
  obtain ⟨hlo, hhi⟩ := logGrid_bounds_k214 n h1 hN
  constructor
  · have hcast : ((expGridSixteenth214 (k214 n)).hi : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hlo
    exact (mem_expGridSixteenth214 (k214 n)).2.trans hcast
  · have hcast : (n : ℝ) ≤ ((expGridSixteenth214 (k214 n + 1)).lo : ℝ) := by
      exact_mod_cast hhi
    exact hcast.trans (mem_expGridSixteenth214 (k214 n + 1)).1

/-- **The computable log table is correct:** for `1 ≤ n ≤ 128`,
`Real.log n ∈ logI214 n`, i.e.
`(k214 n : ℚ)/16 ≤ log n ≤ ((k214 n + 1)/16 : ℚ)` after casting.
Width `1/16`, refining Phase 212's `1/4` table on the same range. -/
theorem mem_logI214 (n : ℕ) (h1 : 1 ≤ n) (hN : n ≤ 128) :
    (logI214 n).Mem (Real.log n) := by
  have hb := exp_bracket_k214 h1 hN
  exact mem_logCell214 h1 hb.1 hb.2

/-- Membership in the table range `2 ≤ n ≤ 128` (the target range). -/
theorem mem_logI214_of_two_le (n : ℕ) (h2 : 2 ≤ n) (hN : n ≤ 128) :
    (logI214 n).Mem (Real.log n) :=
  mem_logI214 n (by omega) hN

/-! ## 5. Existential forms and the exponent box -/

/-- **Bracketing with named witness:** every `2 ≤ n ≤ 128` satisfies
`exp (k/16) ≤ n ≤ exp ((k+1)/16)` for `k = k214 n ≤ 80`. -/
theorem exists_bracket214 (n : ℕ) (h2 : 2 ≤ n) (hN : n ≤ 128) :
    ∃ k : ℕ, k ≤ 80 ∧ k = k214 n ∧
      Real.exp (((k : ℚ) / 16 : ℚ) : ℝ) ≤ (n : ℝ) ∧
        (n : ℝ) ≤ Real.exp ((((k + 1 : ℕ) : ℚ) / 16 : ℚ) : ℝ) := by
  have hb := exp_bracket_k214 (by omega : 1 ≤ n) hN
  exact ⟨k214 n, k214_le80 n, rfl, hb.1, hb.2⟩

/-- **Log grid with named witness (`exists_logRat_mem214`):** for
`2 ≤ n ≤ 128` there is `k ≤ 80` with `k = k214 n` (the computable
table, not a choice) such that `Real.log n` lies in the explicit cell
`[k/16, (k+1)/16]`, that cell is `logI214 n`, and its width is
`≤ 1/16`. -/
theorem exists_logRat_mem214 (n : ℕ) (h2 : 2 ≤ n) (hN : n ≤ 128) :
    ∃ k : ℕ, k ≤ 80 ∧ k = k214 n ∧ (logCell214 k).Mem (Real.log n) ∧
      (((k : ℚ) / 16 : ℚ) : ℝ) ≤ Real.log n ∧
        Real.log n ≤ ((((k + 1 : ℕ) : ℚ) / 16 : ℚ) : ℝ) ∧
        (logCell214 k).hi - (logCell214 k).lo ≤ 1 / 16 ∧
        logCell214 k = logI214 n := by
  have hmem := mem_logI214_of_two_le n h2 hN
  refine ⟨k214 n, k214_le80 n, rfl, hmem, hmem.1, hmem.2, ?_, rfl⟩
  rw [logCell214_width]

/-- Existential interval form: `logI214 n` is a width-`≤ 1/16` rational
interval containing `Real.log n`, for `2 ≤ n ≤ 128`. -/
theorem exists_logRatInterval214 (n : ℕ) (h2 : 2 ≤ n) (hN : n ≤ 128) :
    ∃ I : RatInterval, I = logI214 n ∧ I.Mem (Real.log n) ∧
      I.hi - I.lo ≤ 1 / 16 :=
  ⟨logI214 n, rfl, mem_logI214_of_two_le n h2 hN, logI214_width_le n⟩

/-- **Drop-in exponent box:** the Phase 205 `cpowBox205` enclosure with
`logI214 n` substituted, now of width `1/16`.  Membership is
`mem_cpowBox205` fed with `mem_logI214`; the resulting interval
endpoints are computable rational expressions in `k214 n`. -/
theorem mem_cpowBox214 {si ti : RatInterval} {σ t : ℝ} {n : ℕ}
    (hσ : si.Mem σ) (ht : ti.Mem t) (h2 : 2 ≤ n) (hN : n ≤ 128) :
    (cpowBox205 si ti (logI214 n)).1.Mem (-σ * Real.log n) ∧
      (cpowBox205 si ti (logI214 n)).2.Mem (-t * Real.log n) :=
  mem_cpowBox205 hσ ht (mem_logI214_of_two_le n h2 hN)

/-! ## 6. Sanity certificates: evaluation through `logI214`

The concrete goals at `n = 128` are `norm_num` certificates unfolding
`logI214`/`k214` on numerals and checking the resulting rational
arithmetic (the `cpowBox205` endpoint is the Phase 212 operation:
impossible with the opaque `logI207` table). -/

/-- Concrete lower endpoint: `logI214 128 = [77/16, 39/8]`, by
`norm_num`. -/
theorem logI214_128_lo : (logI214 128).lo = 77 / 16 := by
  norm_num [logI214, logCell214, k214, k214Raw, expGridSixteenth214, expStep214,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    Finset.sum_range_succ]

/-- Concrete upper endpoint: `logI214 128 = [77/16, 39/8]`, by
`norm_num`. -/
theorem logI214_128_hi : (logI214 128).hi = 39 / 8 := by
  norm_num [logI214, logCell214, k214, k214Raw, expGridSixteenth214, expStep214,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    Finset.sum_range_succ]

/-- Concrete lower endpoint at the bottom of the table:
`logI214 2 = [11/16, 3/4]`, by `norm_num`. -/
theorem logI214_two_lo : (logI214 2).lo = 11 / 16 := by
  norm_num [logI214, logCell214, k214, k214Raw, expGridSixteenth214, expStep214,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    Finset.sum_range_succ]

/-- Exponent-box endpoint certificate: for the box
`σ ∈ [1, 5/4]`, `t ∈ [-1/4, 1/4]` and `n = 128`, the real exponent box
`(cpowBox205 box box (logI214 128)).1` has lower endpoint
`-195/32` (the product `(-5/4)·(39/8)`), by `norm_num` unfolding the
whole computation through the computable `1/16` table. -/
theorem cpowBox214_128_lo :
    (cpowBox205 ⟨1, 5 / 4, by norm_num⟩ ⟨-1 / 4, 1 / 4, by norm_num⟩
      (logI214 128)).1.lo = -195 / 32 := by
  norm_num [cpowBox205, logI214, logCell214, k214, k214Raw, expGridSixteenth214,
    expStep214, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    Finset.sum_range_succ, RatInterval.mul, RatInterval.neg]

end ProofGen.Erdos479
