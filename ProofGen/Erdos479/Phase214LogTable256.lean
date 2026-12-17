module

public import ProofGen.Erdos479.Phase212LogTable128

/-!
# Erdős 479: Phase 214 — a computable logarithm table for `n ≤ 256`

## What this file does

Phase 212 (`Phase212LogTable128.lean`) built the explicit computable
log table `logI212` for `n ≤ 128`: threshold chain `k212Raw`, capped
index `k212 n = min 32 (k212Raw n)`, cell
`logI212 n = [(k212 n)/4, (k212 n + 1)/4]`, validated against the
integer grid `logGridLo212`/`logGridHi212` (proved for `k ≤ 21`).

This file extends the table to `n ≤ 256` (Tier A), following the
Phase 212 pattern exactly:

* `logGridLo214`/`logGridHi214` extend the Phase 212 integer grids
  to `k ≤ 45` with values `244/245, 314/315, …, 76879/76880` at
  `k = 22, 23, …, 45` (the last entry uses the `10⁻⁸` bounds below,
  so every entry is consecutive).  They are validated
  (`expGrid_bounds214`) against `expGrid206` through the tight
  quarter bounds `128402541/100000000 = 1.28402541 ≤
  expGridQuarter206.lo` and `expGridQuarter206.hi ≤
  128402542/100000000 = 1.28402542` (`quarter_bounds214`, exact
  rational arithmetic on the order-14 Taylor enclosure; the true
  value is `1.28402541668…`).  Membership `exp (k/4) ∈
  expGrid206 k` holds for every `k` (`mem_expGrid206`), so no
  `k ≤ 40` width restriction is needed for the two-sided bound;
  the rational-grid width `≤ 1/1000` is separately proved honestly
  to `k ≤ 45` (`expGrid206_width_le45`, adapting Phase 206).
* `k214bRaw` is the Phase 212 threshold chain with three new
  thresholds prepended: `245 → 22`, `191 → 21`, `149 → 20` (the
  `20` cell was unreachable in Phase 212's range `n ≤ 128`).  These
  are the integer upper bounds `Hi214 22 = 245`, `Hi214 21 = 191`,
  `Hi214 20 = 149`.  The
  capped index is `k214b n = min 45 (k214bRaw n)`; the cap is
  redundant on `n ≤ 256`, where in fact `k214b n ≤ 22`
  (`k214b_le22_of_le256`).
* `logI214b n = [(k214b n)/4, (k214b n + 1)/4]` (via
  `logCell214b`, the Phase 212 cell), width exactly `1/4`,
  endpoints definitional (`rfl`).
* The finite table check `logGrid_bounds_k214b`:
  `logGridHi214 (k214b n) ≤ n ≤ logGridLo214 (k214b n + 1)` for
  `1 ≤ n ≤ 256`, by `interval_cases` + kernel `decide` (split into
  four 64-case lemmas; no `native_decide`).  Through
  `expGrid_bounds214` this gives `exp_bracket_k214b` and the
  membership theorem `mem_logI214b`: `(logI214b n).Mem
  (Real.log n)` for `1 ≤ n ≤ 256`.
* Sanity certificates at `n = 256` unfolding `logI214b`/`k214b` by
  `norm_num`.

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. The integer grid to `k ≤ 45` -/

/-- Integer lower bounds on the quarter grid, for `k ≤ 45`: the
Phase 212 values for `k ≤ 21`, extended by
`244, 314, 403, 518, 665, 854, 1096, 1408, 1808, 2321, 2980, 3827,
4914, 6310, 8103, 10404, 13359, 17154, 22026, 28282, 36315, 46630,
59874, 76879` at `k = 22, …, 45`.  Junk value `0` for `k ≥ 46`. -/
def logGridLo214 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 2
  | 5 => 3
  | 6 => 4
  | 7 => 5
  | 8 => 7
  | 9 => 9
  | 10 => 12
  | 11 => 15
  | 12 => 20
  | 13 => 25
  | 14 => 33
  | 15 => 42
  | 16 => 54
  | 17 => 70
  | 18 => 90
  | 19 => 115
  | 20 => 148
  | 21 => 190
  | 22 => 244
  | 23 => 314
  | 24 => 403
  | 25 => 518
  | 26 => 665
  | 27 => 854
  | 28 => 1096
  | 29 => 1408
  | 30 => 1808
  | 31 => 2321
  | 32 => 2980
  | 33 => 3827
  | 34 => 4914
  | 35 => 6310
  | 36 => 8103
  | 37 => 10404
  | 38 => 13359
  | 39 => 17154
  | 40 => 22026
  | 41 => 28282
  | 42 => 36315
  | 43 => 46630
  | 44 => 59874
  | 45 => 76879
  | _ => 0

/-- Integer upper bounds on the quarter grid, for `k ≤ 45`: the
Phase 212 values for `k ≤ 21`, extended by
`245, 315, 404, 519, 666, 855, 1097, 1409, 1809, 2322, 2981, 3828,
4915, 6311, 8104, 10405, 13360, 17155, 22027, 28283, 36316, 46631,
59875, 76880` at `k = 22, …, 45`.  Junk value `0` for `k ≥ 46`. -/
def logGridHi214 : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 2
  | 3 => 3
  | 4 => 3
  | 5 => 4
  | 6 => 5
  | 7 => 6
  | 8 => 8
  | 9 => 10
  | 10 => 13
  | 11 => 16
  | 12 => 21
  | 13 => 26
  | 14 => 34
  | 15 => 43
  | 16 => 55
  | 17 => 71
  | 18 => 91
  | 19 => 116
  | 20 => 149
  | 21 => 191
  | 22 => 245
  | 23 => 315
  | 24 => 404
  | 25 => 519
  | 26 => 666
  | 27 => 855
  | 28 => 1097
  | 29 => 1409
  | 30 => 1809
  | 31 => 2322
  | 32 => 2981
  | 33 => 3828
  | 34 => 4915
  | 35 => 6311
  | 36 => 8104
  | 37 => 10405
  | 38 => 13360
  | 39 => 17155
  | 40 => 22027
  | 41 => 28283
  | 42 => 36316
  | 43 => 46631
  | 44 => 59875
  | 45 => 76880
  | _ => 0

/-- **Tight quarter bounds:** the Phase 206 order-14 Taylor
enclosure of `exp (1/4)` lies between `128402541/100000000 =
1.28402541` and `128402542/100000000 = 1.28402542` (the true value
is `1.28402541668…`), by exact rational arithmetic.  These are
strong enough that their powers dominate/cap every
`logGridLo214`/`logGridHi214` value at `k ≤ 45` (see
`grid214_rat_bounds`). -/
theorem quarter_bounds214 :
    (128402541 / 100000000 : ℚ) ≤ expGridQuarter206.lo ∧
      expGridQuarter206.hi ≤ (128402542 / 100000000 : ℚ) := by
  norm_num [expGridQuarter206, RatInterval.expRat, RatInterval.expTaylor,
    RatInterval.expRem]

/-- The integer grid bounds against the tight quarter bounds, low
part: for `k ≤ 23`, `logGridLo214 k ≤ (128402541/100000000)^k` and
`(128402542/100000000)^k ≤ logGridHi214 k` in `ℚ`, by exact
rational arithmetic on each numeral. -/
theorem grid214_num_bounds_low (k : ℕ) (hk : k ≤ 23) :
    ((logGridLo214 k : ℕ) : ℚ) ≤ (128402541 / 100000000 : ℚ) ^ k ∧
      (128402542 / 100000000 : ℚ) ^ k ≤ ((logGridHi214 k : ℕ) : ℚ) := by
  interval_cases k <;> norm_num [logGridLo214, logGridHi214]

/-- The integer grid bounds against the tight quarter bounds, high
part: for `24 ≤ k ≤ 45`, `logGridLo214 k ≤
(128402541/100000000)^k` and `(128402542/100000000)^k ≤
logGridHi214 k` in `ℚ`, by exact rational arithmetic on each
numeral. -/
theorem grid214_num_bounds_high (k : ℕ) (hk1 : 24 ≤ k) (hk : k ≤ 45) :
    ((logGridLo214 k : ℕ) : ℚ) ≤ (128402541 / 100000000 : ℚ) ^ k ∧
      (128402542 / 100000000 : ℚ) ^ k ≤ ((logGridHi214 k : ℕ) : ℚ) := by
  interval_cases k <;> norm_num [logGridLo214, logGridHi214]

/-- The integer grid bounds against the Phase 206 rational grid:
for `k ≤ 45`, `logGridLo214 k ≤ (expGrid206 k).lo` and
`(expGrid206 k).hi ≤ logGridHi214 k` in `ℚ`. -/
theorem grid214_rat_bounds (k : ℕ) (hk : k ≤ 45) :
    ((logGridLo214 k : ℕ) : ℚ) ≤ (expGrid206 k).lo ∧
      (expGrid206 k).hi ≤ ((logGridHi214 k : ℕ) : ℚ) := by
  have hq := quarter_bounds214
  have hnum : ((logGridLo214 k : ℕ) : ℚ) ≤ (128402541 / 100000000 : ℚ) ^ k ∧
      (128402542 / 100000000 : ℚ) ^ k ≤ ((logGridHi214 k : ℕ) : ℚ) := by
    rcases le_or_gt k 23 with h | h
    · exact grid214_num_bounds_low k h
    · exact grid214_num_bounds_high k (by omega) hk
  constructor
  · calc ((logGridLo214 k : ℕ) : ℚ) ≤ (128402541 / 100000000 : ℚ) ^ k := hnum.1
      _ ≤ expGridQuarter206.lo ^ k :=
          pow_le_pow_left₀ (by norm_num) hq.1 k
      _ = (expGrid206 k).lo := rfl
  · calc (expGrid206 k).hi = expGridQuarter206.hi ^ k := rfl
      _ ≤ (128402542 / 100000000 : ℚ) ^ k :=
          pow_le_pow_left₀
            (expGridQuarter206_facts.1.le.trans expGridQuarter206.valid) hq.2 k
      _ ≤ ((logGridHi214 k : ℕ) : ℚ) := hnum.2

/-- **Validated integer grid to `k ≤ 45`:** `logGridLo214 k ≤
exp (k/4) ≤ logGridHi214 k`, from `grid214_rat_bounds` through
Phase 206's `mem_expGrid206` (valid for every `k`, unlike the
`k ≤ 40` width statement). -/
theorem expGrid_bounds214 (k : ℕ) (hk : k ≤ 45) :
    ((logGridLo214 k : ℕ) : ℝ) ≤ Real.exp (((k : ℚ) / 4 : ℚ) : ℝ) ∧
      Real.exp (((k : ℚ) / 4 : ℚ) : ℝ) ≤ ((logGridHi214 k : ℕ) : ℝ) := by
  obtain ⟨hlo, hhi⟩ := grid214_rat_bounds k hk
  obtain ⟨hb1, hb2⟩ := mem_expGrid206 k
  constructor
  · have hcast : ((logGridLo214 k : ℕ) : ℝ) ≤ ((expGrid206 k).lo : ℝ) := by
      exact_mod_cast hlo
    exact hcast.trans hb1
  · have hcast : ((expGrid206 k).hi : ℝ) ≤ ((logGridHi214 k : ℕ) : ℝ) := by
      exact_mod_cast hhi
    exact hb2.trans hcast

/-- `exp (k/4) ≤ n` from the validated grid (the `214` analogue of
`exp_le_of_grid212`). -/
theorem exp_le_of_grid214 {k n : ℕ} (hk : k ≤ 45) (hkn : logGridHi214 k ≤ n) :
    Real.exp (((k : ℚ) / 4 : ℚ) : ℝ) ≤ n := by
  have h : ((logGridHi214 k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  exact (expGrid_bounds214 k hk).2.trans h

/-- `n ≤ exp (k/4)` from the validated grid (the `214` analogue of
`le_exp_of_grid212`). -/
theorem le_exp_of_grid214 {k n : ℕ} (hk : k ≤ 45) (hkn : n ≤ logGridLo214 k) :
    (n : ℝ) ≤ Real.exp (((k : ℚ) / 4 : ℚ) : ℝ) := by
  have h : (n : ℝ) ≤ ((logGridLo214 k : ℕ) : ℝ) := by exact_mod_cast hkn
  exact h.trans (expGrid_bounds214 k hk).1

/-- **Rational grid width to `k ≤ 45`:** the Phase 206 rational
grid interval at `k ≤ 45` is at most `1/1000` wide.  This adapts
Phase 206's `expGrid_width206` proof (which stops at `k ≤ 40`)
with `45` in place of `40`: the crude bound
`45·(13/10)^45·10⁻¹⁰ ≤ 1/1000` is checked by `norm_num`, so the
width claim is honest on the whole extended range. -/
theorem expGrid206_width_le45 (k : ℕ) (hk : k ≤ 45) :
    (expGrid206 k).hi - (expGrid206 k).lo ≤ 1 / 1000 := by
  obtain ⟨hx, _, hhi1, hhi, hwid⟩ := expGridQuarter206_facts
  have hxy : expGridQuarter206.lo ≤ expGridQuarter206.hi := expGridQuarter206.valid
  have hmain := pow_sub_pow_le206 (x := expGridQuarter206.hi) (y := expGridQuarter206.lo)
    (lt_of_lt_of_le hx hxy) hx.le hxy k
  have hkq : (k : ℚ) ≤ 45 := by exact_mod_cast hk
  have hpow : expGridQuarter206.hi ^ k ≤ (13 / 10) ^ 45 := by
    calc expGridQuarter206.hi ^ k ≤ expGridQuarter206.hi ^ 45 := pow_le_pow_right₀ hhi1 hk
      _ ≤ (13 / 10) ^ 45 :=
          pow_le_pow_left₀ (by linarith : (0 : ℚ) ≤ expGridQuarter206.hi) hhi 45
  have hnum : (k : ℚ) * expGridQuarter206.hi ^ k ≤ 45 * (13 / 10) ^ 45 :=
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
    _ ≤ (45 * (13 / 10) ^ 45) * (1 / 10 ^ 10) :=
        mul_le_mul hnum hden (by positivity) (by norm_num)
    _ ≤ 1 / 1000 := by norm_num

/-! ## 2. The computable index table to `n ≤ 256` -/

/-- **The computable quarter-grid index:** for `2 ≤ n ≤ 256`,
`k214b n` is `⌊4·log n⌋`, defined by descending thresholds
`245, 191, 149, 116, 91, 71, 55, 43, 34, 26, 21, 16, 13, 10, 8, 6,
5, 4, 3, 2` (the values `logGridHi214 k` for `k = 22, 21, …, 4, 2`;
the first three extend the Phase 212 chain, the rest are Phase
212's).

Junk value `0` for `n = 0, 1` and for `n > 256`.  A plain
computable definition — no choice, no `Nat.find` — so the kernel
evaluates `k214b` on numerals. -/
def k214bRaw (n : ℕ) : ℕ :=
  if n ≤ 256 then
    if 245 ≤ n then 22
    else if 191 ≤ n then 21
    else if 149 ≤ n then 20
    else if 116 ≤ n then 19
    else if 91 ≤ n then 18
    else if 71 ≤ n then 17
    else if 55 ≤ n then 16
    else if 43 ≤ n then 15
    else if 34 ≤ n then 14
    else if 26 ≤ n then 13
    else if 21 ≤ n then 12
    else if 16 ≤ n then 11
    else if 13 ≤ n then 10
    else if 10 ≤ n then 9
    else if 8 ≤ n then 8
    else if 6 ≤ n then 7
    else if 5 ≤ n then 6
    else if 4 ≤ n then 5
    else if 3 ≤ n then 4
    else if 2 ≤ n then 2
    else 0
  else 0

/-- **The computable index:** `k214b n = min 45 (k214bRaw n)`.  The
cap is redundant on the proved range `n ≤ 256` (there
`k214b n ≤ 22`; see `k214b_le22_of_le256`), and it makes the bound
`k214b n ≤ 45` definitional.  Still a plain computable
definition. -/
def k214b (n : ℕ) : ℕ :=
  min 45 (k214bRaw n)

/-- Every value of the table is at most `45`, for *all* `n`, by
`Nat.min_le_left`. -/
theorem k214b_le45 (n : ℕ) : k214b n ≤ 45 :=
  Nat.min_le_left _ _

/-- On the proved range the capped index is at most `22`, block
`n ≤ 64`, by kernel evaluation on each numeral. -/
theorem k214b_le22_b1 {n : ℕ} (h : n ≤ 64) : k214b n ≤ 22 := by
  interval_cases n <;> decide

/-- On the proved range the capped index is at most `22`, block
`65 ≤ n ≤ 128`, by kernel evaluation on each numeral. -/
theorem k214b_le22_b2 {n : ℕ} (h1 : 65 ≤ n) (h : n ≤ 128) : k214b n ≤ 22 := by
  interval_cases n <;> decide

/-- On the proved range the capped index is at most `22`, block
`129 ≤ n ≤ 192`, by kernel evaluation on each numeral. -/
theorem k214b_le22_b3 {n : ℕ} (h1 : 129 ≤ n) (h : n ≤ 192) : k214b n ≤ 22 := by
  interval_cases n <;> decide

/-- On the proved range the capped index is at most `22`, block
`193 ≤ n ≤ 256`, by kernel evaluation on each numeral. -/
theorem k214b_le22_b4 {n : ℕ} (h1 : 193 ≤ n) (h : n ≤ 256) : k214b n ≤ 22 := by
  interval_cases n <;> decide

/-- On the proved range the capped index is at most `22`
(`⌊4·log 256⌋ = 22`). -/
theorem k214b_le22_of_le256 {n : ℕ} (h : n ≤ 256) : k214b n ≤ 22 := by
  rcases le_or_gt n 64 with h64 | h64
  · exact k214b_le22_b1 h64
  · rcases le_or_gt n 128 with h128 | h128
    · exact k214b_le22_b2 (by omega) h128
    · rcases le_or_gt n 192 with h192 | h192
      · exact k214b_le22_b3 (by omega) h192
      · exact k214b_le22_b4 (by omega) h

/-- The table value at sample points, by kernel evaluation. -/
theorem k214b_eval_two : k214b 2 = 2 := by decide

/-- The table value at `n = 37` (`⌊4 log 37⌋ = 14`, agreeing with
Phases 211/212), by kernel evaluation. -/
theorem k214b_eval_37 : k214b 37 = 14 := by decide

/-- The table value at `n = 128` (`⌊4 log 128⌋ = 19`, agreeing
with Phase 212), by kernel evaluation. -/
theorem k214b_eval_128 : k214b 128 = 19 := by decide

/-- The table value at the top of the range (`⌊4 log 256⌋ = 22`). -/
theorem k214b_eval_256 : k214b 256 = 22 := by decide

/-! ## 3. The explicit rational log interval -/

/-- The quarter cell `[k/4, (k+1)/4]` as an explicit rational
interval (the Phase 212 cell). -/
def logCell214b (k : ℕ) : RatInterval :=
  logCell212 k

/-- **The computable log table:** `logI214b n = [(k214b n)/4,
((k214b n) + 1)/4]` with explicit rational endpoints.  Unlike
`logI207` this is a concrete definition: `(logI214b n).lo` and
`.hi` unfold by `rfl`/`norm_num` for every `n`, and evaluate in
the kernel for numerals. -/
def logI214b (n : ℕ) : RatInterval :=
  logCell214b (k214b n)

/-- `logI214b` is the cell of its computable index. -/
theorem logI214b_apply (n : ℕ) : logI214b n = logCell214b (k214b n) := rfl

/-- **Explicit lower endpoint:** `(logI214b n).lo = (k214b n)/4`
in `ℚ`, by `rfl` (definitionally unfoldable). -/
theorem logI214b_lo (n : ℕ) : (logI214b n).lo = (k214b n : ℚ) / 4 := rfl

/-- **Explicit upper endpoint:** `(logI214b n).hi =
((k214b n + 1)/4)` in `ℚ`, by `rfl`. -/
theorem logI214b_hi (n : ℕ) :
    (logI214b n).hi = ((k214b n + 1 : ℕ) : ℚ) / 4 := rfl

/-- Every quarter cell has width exactly `1/4`. -/
theorem logCell214b_width (k : ℕ) :
    (logCell214b k).hi - (logCell214b k).lo = 1 / 4 :=
  logCell212_width k

/-- **`logI214b n` has width exactly `1/4`** (for every `n`, junk
included). -/
theorem logI214b_width (n : ℕ) : (logI214b n).hi - (logI214b n).lo = 1 / 4 :=
  logCell214b_width (k214b n)

/-- `logI214b n` has width `≤ 1/4`. -/
theorem logI214b_width_le (n : ℕ) : (logI214b n).hi - (logI214b n).lo ≤ 1 / 4 := by
  rw [logI214b_width]

/-! ## 4. Membership: the finite table check plus the grid -/

/-- Membership on a quarter cell from an `exp` bracket (reusing
Phase 212's `mem_logCell212`). -/
theorem mem_logCell214b {n k : ℕ} (hn : 1 ≤ n)
    (h1 : Real.exp (((k : ℚ) / 4 : ℚ) : ℝ) ≤ (n : ℝ))
    (h2 : (n : ℝ) ≤ Real.exp ((((k + 1 : ℕ) : ℚ) / 4 : ℚ) : ℝ)) :
    (logCell214b k).Mem (Real.log n) :=
  mem_logCell212 hn h1 h2

/-- **The finite table check, block 1:** for `1 ≤ n ≤ 64`, the
integer grid bounds bracket `n` in the `k214b n` cell:
`logGridHi214 (k214b n) ≤ n ≤ logGridLo214 (k214b n + 1)`.
Decidable `ℕ` inequalities by `interval_cases` + kernel `decide`
(no `native_decide`). -/
theorem logGrid_bounds_k214b_b1 (n : ℕ) (h1 : 1 ≤ n) (hN : n ≤ 64) :
    logGridHi214 (k214b n) ≤ n ∧ n ≤ logGridLo214 (k214b n + 1) := by
  interval_cases n <;> decide

/-- **The finite table check, block 2:** for `65 ≤ n ≤ 128`, the
integer grid bounds bracket `n` in the `k214b n` cell. -/
theorem logGrid_bounds_k214b_b2 (n : ℕ) (h1 : 65 ≤ n) (hN : n ≤ 128) :
    logGridHi214 (k214b n) ≤ n ∧ n ≤ logGridLo214 (k214b n + 1) := by
  interval_cases n <;> decide

/-- **The finite table check, block 3:** for `129 ≤ n ≤ 192`, the
integer grid bounds bracket `n` in the `k214b n` cell (cells `19`
and `20`). -/
theorem logGrid_bounds_k214b_b3 (n : ℕ) (h1 : 129 ≤ n) (hN : n ≤ 192) :
    logGridHi214 (k214b n) ≤ n ∧ n ≤ logGridLo214 (k214b n + 1) := by
  interval_cases n <;> decide

/-- **The finite table check, block 4:** for `193 ≤ n ≤ 256`, the
integer grid bounds bracket `n` in the `k214b n` cell (cells `21`
and `22`; this is the new range beyond Phase 212). -/
theorem logGrid_bounds_k214b_b4 (n : ℕ) (h1 : 193 ≤ n) (hN : n ≤ 256) :
    logGridHi214 (k214b n) ≤ n ∧ n ≤ logGridLo214 (k214b n + 1) := by
  interval_cases n <;> decide

/-- **The finite table check:** for `1 ≤ n ≤ 256`,
`logGridHi214 (k214b n) ≤ n ≤ logGridLo214 (k214b n + 1)`. -/
theorem logGrid_bounds_k214b (n : ℕ) (h1 : 1 ≤ n) (hN : n ≤ 256) :
    logGridHi214 (k214b n) ≤ n ∧ n ≤ logGridLo214 (k214b n + 1) := by
  rcases le_or_gt n 64 with h | h
  · exact logGrid_bounds_k214b_b1 n h1 h
  · rcases le_or_gt n 128 with h128 | h128
    · exact logGrid_bounds_k214b_b2 n (by omega) h128
    · rcases le_or_gt n 192 with h192 | h192
      · exact logGrid_bounds_k214b_b3 n (by omega) h192
      · exact logGrid_bounds_k214b_b4 n (by omega) hN

/-- **Bracketing against the Phase 206 rational grid:** for
`1 ≤ n ≤ 256`, `(expGrid206 (k214b n)).hi ≤ n ≤
(expGrid206 (k214b n + 1)).lo` in `ℚ`, from the integer table
check through `grid214_rat_bounds`. -/
theorem expGrid206_bounds_k214b (n : ℕ) (h1 : 1 ≤ n) (hN : n ≤ 256) :
    (expGrid206 (k214b n)).hi ≤ (n : ℚ) ∧
      (n : ℚ) ≤ (expGrid206 (k214b n + 1)).lo := by
  obtain ⟨hlo, hhi⟩ := logGrid_bounds_k214b n h1 hN
  have hk22 := k214b_le22_of_le256 hN
  obtain ⟨-, hr2⟩ := grid214_rat_bounds (k214b n) (by omega)
  obtain ⟨hr3, -⟩ := grid214_rat_bounds (k214b n + 1) (by omega)
  constructor
  · refine hr2.trans ?_
    exact_mod_cast hlo
  · refine (by exact_mod_cast hhi : (n : ℚ) ≤ ((logGridLo214 (k214b n + 1) : ℕ) : ℚ)).trans hr3

/-- **Bracketing by the computable index:**
`exp ((k214b n)/4) ≤ n ≤ exp ((k214b n + 1)/4)` for
`1 ≤ n ≤ 256`, from `logGrid_bounds_k214b` through
`exp_le_of_grid214`/`le_exp_of_grid214`. -/
theorem exp_bracket_k214b {n : ℕ} (h1 : 1 ≤ n) (hN : n ≤ 256) :
    Real.exp (((k214b n : ℚ) / 4 : ℚ) : ℝ) ≤ (n : ℝ) ∧
      (n : ℝ) ≤ Real.exp ((((k214b n + 1 : ℕ) : ℚ) / 4 : ℚ) : ℝ) := by
  obtain ⟨hlo, hhi⟩ := logGrid_bounds_k214b n h1 hN
  have hk22 := k214b_le22_of_le256 hN
  exact ⟨exp_le_of_grid214 (k := k214b n) (n := n) (by omega) hlo,
    le_exp_of_grid214 (k := k214b n + 1) (n := n) (by omega) hhi⟩

/-- **The computable log table is correct:** for `1 ≤ n ≤ 256`,
`Real.log n ∈ logI214b n`, i.e. `(k214b n : ℚ)/4 ≤ log n ≤
((k214b n + 1)/4 : ℚ)` after casting. -/
theorem mem_logI214b (n : ℕ) (h1 : 1 ≤ n) (hN : n ≤ 256) :
    (logI214b n).Mem (Real.log n) := by
  have hb := exp_bracket_k214b h1 hN
  exact mem_logCell214b h1 hb.1 hb.2

/-- Membership in the table range `2 ≤ n ≤ 256` (the target
range). -/
theorem mem_logI214b_of_two_le (n : ℕ) (h2 : 2 ≤ n) (hN : n ≤ 256) :
    (logI214b n).Mem (Real.log n) :=
  mem_logI214b n (by omega) hN

/-! ## 5. Existential forms and the exponent box -/

/-- **Bracketing with named witness:** every `2 ≤ n ≤ 256`
satisfies `exp (k/4) ≤ n ≤ exp ((k+1)/4)` for `k = k214b n ≤ 45`
(in fact `≤ 22`). -/
theorem exists_bracket214b (n : ℕ) (h2 : 2 ≤ n) (hN : n ≤ 256) :
    ∃ k : ℕ, k ≤ 45 ∧ k = k214b n ∧
      Real.exp (((k : ℚ) / 4 : ℚ) : ℝ) ≤ (n : ℝ) ∧
        (n : ℝ) ≤ Real.exp ((((k + 1 : ℕ) : ℚ) / 4 : ℚ) : ℝ) := by
  have hb := exp_bracket_k214b (by omega : 1 ≤ n) hN
  exact ⟨k214b n, k214b_le45 n, rfl, hb.1, hb.2⟩

/-- **Log grid with named witness (`exists_logRat_mem214b`):** for
`2 ≤ n ≤ 256` there is `k ≤ 45` with `k = k214b n` (the computable
table, not a choice) such that `Real.log n` lies in the explicit
cell `[k/4, (k+1)/4]`, that cell is `logI214b n`, and its width is
`≤ 1/4`. -/
theorem exists_logRat_mem214b (n : ℕ) (h2 : 2 ≤ n) (hN : n ≤ 256) :
    ∃ k : ℕ, k ≤ 45 ∧ k = k214b n ∧ (logCell214b k).Mem (Real.log n) ∧
      (((k : ℚ) / 4 : ℚ) : ℝ) ≤ Real.log n ∧
        Real.log n ≤ ((((k + 1 : ℕ) : ℚ) / 4 : ℚ) : ℝ) ∧
        (logCell214b k).hi - (logCell214b k).lo ≤ 1 / 4 ∧
        logCell214b k = logI214b n := by
  have hmem := mem_logI214b_of_two_le n h2 hN
  refine ⟨k214b n, k214b_le45 n, rfl, hmem, hmem.1, hmem.2, ?_, rfl⟩
  rw [logCell214b_width]

/-- Existential interval form: `logI214b n` is a width-`≤ 1/4`
rational interval containing `Real.log n`, for `2 ≤ n ≤ 256`. -/
theorem exists_logRatInterval214b (n : ℕ) (h2 : 2 ≤ n) (hN : n ≤ 256) :
    ∃ I : RatInterval, I = logI214b n ∧ I.Mem (Real.log n) ∧
      I.hi - I.lo ≤ 1 / 4 :=
  ⟨logI214b n, rfl, mem_logI214b_of_two_le n h2 hN, logI214b_width_le n⟩

/-- **Drop-in exponent box:** the Phase 205 `cpowBox205`
enclosure with `logI214b n` substituted for the (opaque)
`logI207 n`, now for `n ≤ 256`.  Membership is `mem_cpowBox205`
fed with `mem_logI214b`; the point of the substitution is that
the resulting interval endpoints are kernel-computable rational
expressions in `k214b n`. -/
theorem mem_cpowBox214b {si ti : RatInterval} {σ t : ℝ} {n : ℕ}
    (hσ : si.Mem σ) (ht : ti.Mem t) (h2 : 2 ≤ n) (hN : n ≤ 256) :
    (cpowBox205 si ti (logI214b n)).1.Mem (-σ * Real.log n) ∧
      (cpowBox205 si ti (logI214b n)).2.Mem (-t * Real.log n) :=
  mem_cpowBox205 hσ ht (mem_logI214b_of_two_le n h2 hN)

/-! ## 6. Sanity certificates: kernel evaluation through `logI214b`

The concrete goals at `n = 256` are exactly what was impossible
with the opaque `logI207` table (and beyond Phase 212's range):
`norm_num` unfolds `logI214b`/`k214b` on numerals and checks the
resulting rational arithmetic. -/

/-- Concrete lower endpoint: `logI214b 256 = [11/2, 23/4]`, by
`norm_num`. -/
theorem logI214b_256_lo : (logI214b 256).lo = 11 / 2 := by
  norm_num [logI214b, logCell214b, logCell212, logCell211, k214b, k214bRaw]

/-- Concrete upper endpoint: `logI214b 256 = [11/2, 23/4]`, by
`norm_num`. -/
theorem logI214b_256_hi : (logI214b 256).hi = 23 / 4 := by
  norm_num [logI214b, logCell214b, logCell212, logCell211, k214b, k214bRaw]

/-- Concrete endpoints in the overlap with Phase 212:
`logI214b 128 = [19/4, 5]`, by `norm_num`. -/
theorem logI214b_128_lo : (logI214b 128).lo = 19 / 4 := by
  norm_num [logI214b, logCell214b, logCell212, logCell211, k214b, k214bRaw]

/-- Concrete endpoints in the overlap with Phase 211:
`logI214b 37 = [7/2, 15/4]`, by `norm_num`. -/
theorem logI214b_37_lo : (logI214b 37).lo = 7 / 2 := by
  norm_num [logI214b, logCell214b, logCell212, logCell211, k214b, k214bRaw]

/-- Interval-addition certificate through the extended table:
`(logI214b 256 + logI214b 2).lo = 11/2 + 1/2 = 6`, by
`norm_num`. -/
theorem logI214b_add_256_2_lo : ((logI214b 256).add (logI214b 2)).lo = 6 := by
  norm_num [logI214b, logCell214b, logCell212, logCell211, k214b, k214bRaw,
    RatInterval.add]

/-- Exponent-box endpoint certificate: for the box
`σ ∈ [1, 5/4]`, `t ∈ [-1/4, 1/4]` and `n = 256`, the real
exponent box `(cpowBox205 box box (logI214b 256)).1` has lower
endpoint `-115/16` (the product `(-5/4)·(23/4)`), by `norm_num`
unfolding the whole computation through the computable table.
This is the operation that does not reduce for `5 ≤ n ≤ 1024`
with `logI207` (Phase 210) and needs `n ≤ 256` for the `K = 128`
certificates. -/
theorem cpowBox214b_256_lo :
    (cpowBox205 ⟨1, 5 / 4, by norm_num⟩ ⟨-1 / 4, 1 / 4, by norm_num⟩
      (logI214b 256)).1.lo = -115 / 16 := by
  norm_num [cpowBox205, logI214b, logCell214b, logCell212, logCell211, k214b,
    k214bRaw, RatInterval.mul, RatInterval.neg]

end ProofGen.Erdos479
