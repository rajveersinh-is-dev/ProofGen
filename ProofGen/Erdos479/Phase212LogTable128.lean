module

public import ProofGen.Erdos479.Phase211ComputableLog

/-!
# Erdős 479: Phase 212 — a computable logarithm table for `n ≤ 128`

## What this file does

Phase 211 (`Phase211ComputableLog.lean`) built the explicit computable
log table `logI211` for `n ≤ 64`: a threshold `if`-chain `k211Raw`, the
capped index `k211 n = min 16 (k211Raw n)`, and the rational cell
`logI211 n = [(k211 n)/4, (k211 n + 1)/4]`, validated against the
Phase 205 integer grid `logGridLo205`/`logGridHi205` (proved for
`k ≤ 17`).  Phase 211 explicitly records that the Phase 210 box
certificates need `n ≤ 128` (`K = 64` kernel certificates), beyond its
table.

This file extends the table to `n ≤ 128` (Tier A), following the
Phase 211 pattern exactly:

* `k212Raw` is the Phase 211 threshold chain with three new thresholds
  prepended: `116 → 19`, `91 → 18`, `71 → 17`.  These are integer upper
  bounds on `exp (k/4)` from the Phase 206 grid (`expGrid206`, proved
  for `k ≤ 40`): `⌈exp (19/4)⌉`-type bounds `Hi212 19 = 116`,
  `Hi212 18 = 91`, `Hi212 17 = 71` (the last agreeing with
  `logGridHi205 17 = 71`).  The capped index is
  `k212 n = min 32 (k212Raw n)`; the cap is redundant on `n ≤ 128`,
  where in fact `k212 n ≤ 19` (`k212_le19_of_le128`).
* `logGridLo212`/`logGridHi212` extend the Phase 205 integer grids to
  `k ≤ 21` with `Lo212/Hi212 = 90/91, 115/116, 148/149, 190/191` at
  `k = 18, 19, 20, 21`.  They are validated (`expGrid_bounds212`)
  against `expGrid206` through the tight quarter bounds
  `64201/50000 ≤ expGridQuarter206.lo` and
  `expGridQuarter206.hi ≤ 12841/10000` (`quarter_bounds212`, exact
  rational arithmetic on the order-14 Taylor enclosure), of which the
  relevant powers dominate/cap every grid value at `k ≤ 21`.
* `logI212 n = [(k212 n)/4, (k212 n + 1)/4]` (via `logCell212`, the
  Phase 211 cell), width exactly `1/4`, endpoints definitional (`rfl`).
* The finite table check `logGrid_bounds_k212`:
  `logGridHi212 (k212 n) ≤ n ≤ logGridLo212 (k212 n + 1)` for
  `1 ≤ n ≤ 128`, by `interval_cases` + kernel `decide` (split into two
  64-case lemmas; no `native_decide`).  Through `expGrid_bounds212`
  this gives `exp_bracket_k212` and the membership theorem
  `mem_logI212`: `(logI212 n).Mem (Real.log n)` for `1 ≤ n ≤ 128`.
* Sanity certificates at `n = 128` unfolding `logI212`/`k212` by
  `norm_num`, including the `cpowBox205` exponent-box endpoint
  (`cpowBox212_128_lo`), the operation that was impossible with the
  opaque `logI207` table.

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. The integer grid to `k ≤ 21` -/

/-- Integer lower bounds `⌊exp (k/4)⌋` on the quarter grid, for
`k ≤ 21`: the Phase 205 values for `k ≤ 17`, extended by
`90, 115, 148, 190` at `k = 18, 19, 20, 21`.  Junk value `0` for
`k ≥ 22` (no bounds claimed there). -/
def logGridLo212 : ℕ → ℕ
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
  | _ => 0

/-- Integer upper bounds `⌈exp (k/4)⌉` on the quarter grid, for
`k ≤ 21`: the Phase 205 values for `k ≤ 17`, extended by
`91, 116, 149, 191` at `k = 18, 19, 20, 21`.  Junk value `0` for
`k ≥ 22`. -/
def logGridHi212 : ℕ → ℕ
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
  | _ => 0

/-- **Tight quarter bounds:** the Phase 206 order-14 Taylor enclosure
of `exp (1/4)` lies between `64201/50000 = 1.28402` and
`12841/10000 = 1.2841` (the true value is `1.28402541668…`), by exact
rational arithmetic.  These are strong enough that their powers
dominate/cap every `logGridLo212`/`logGridHi212` value at `k ≤ 21`
(see `grid212_rat_bounds`). -/
theorem quarter_bounds212 :
    (64201 / 50000 : ℚ) ≤ expGridQuarter206.lo ∧
      expGridQuarter206.hi ≤ (12841 / 10000 : ℚ) := by
  norm_num [expGridQuarter206, RatInterval.expRat, RatInterval.expTaylor,
    RatInterval.expRem]

/-- The integer grid bounds against the Phase 206 rational grid: for
`k ≤ 21`, `logGridLo212 k ≤ (expGrid206 k).lo` and
`(expGrid206 k).hi ≤ logGridHi212 k` in `ℚ`. -/
theorem grid212_rat_bounds (k : ℕ) (hk : k ≤ 21) :
    ((logGridLo212 k : ℕ) : ℚ) ≤ (expGrid206 k).lo ∧
      (expGrid206 k).hi ≤ ((logGridHi212 k : ℕ) : ℚ) := by
  have hq := quarter_bounds212
  have hnum : ((logGridLo212 k : ℕ) : ℚ) ≤ (64201 / 50000 : ℚ) ^ k ∧
      (12841 / 10000 : ℚ) ^ k ≤ ((logGridHi212 k : ℕ) : ℚ) := by
    interval_cases k <;> norm_num [logGridLo212, logGridHi212]
  constructor
  · calc ((logGridLo212 k : ℕ) : ℚ) ≤ (64201 / 50000 : ℚ) ^ k := hnum.1
      _ ≤ expGridQuarter206.lo ^ k :=
          pow_le_pow_left₀ (by norm_num) hq.1 k
      _ = (expGrid206 k).lo := rfl
  · calc (expGrid206 k).hi = expGridQuarter206.hi ^ k := rfl
      _ ≤ (12841 / 10000 : ℚ) ^ k :=
          pow_le_pow_left₀
            (expGridQuarter206_facts.1.le.trans expGridQuarter206.valid) hq.2 k
      _ ≤ ((logGridHi212 k : ℕ) : ℚ) := hnum.2

/-- **Validated integer grid to `k ≤ 21`:** `logGridLo212 k ≤ exp (k/4)
≤ logGridHi212 k`, from `grid212_rat_bounds` through Phase 206's
`expGrid_bounds206`. -/
theorem expGrid_bounds212 (k : ℕ) (hk : k ≤ 21) :
    ((logGridLo212 k : ℕ) : ℝ) ≤ Real.exp (((k : ℚ) / 4 : ℚ) : ℝ) ∧
      Real.exp (((k : ℚ) / 4 : ℚ) : ℝ) ≤ ((logGridHi212 k : ℕ) : ℝ) := by
  obtain ⟨hlo, hhi⟩ := grid212_rat_bounds k hk
  obtain ⟨hb1, hb2, -⟩ := expGrid_bounds206 k (by omega)
  constructor
  · have hcast : ((logGridLo212 k : ℕ) : ℝ) ≤ ((expGrid206 k).lo : ℝ) := by
      exact_mod_cast hlo
    exact hcast.trans hb1
  · have hcast : ((expGrid206 k).hi : ℝ) ≤ ((logGridHi212 k : ℕ) : ℝ) := by
      exact_mod_cast hhi
    exact hb2.trans hcast

/-- `exp (k/4) ≤ n` from the validated grid (the `212` analogue of
`exp_le_of_grid205`). -/
theorem exp_le_of_grid212 {k n : ℕ} (hk : k ≤ 21) (hkn : logGridHi212 k ≤ n) :
    Real.exp (((k : ℚ) / 4 : ℚ) : ℝ) ≤ n := by
  have h : ((logGridHi212 k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  exact (expGrid_bounds212 k hk).2.trans h

/-- `n ≤ exp (k/4)` from the validated grid (the `212` analogue of
`le_exp_of_grid205`). -/
theorem le_exp_of_grid212 {k n : ℕ} (hk : k ≤ 21) (hkn : n ≤ logGridLo212 k) :
    (n : ℝ) ≤ Real.exp (((k : ℚ) / 4 : ℚ) : ℝ) := by
  have h : (n : ℝ) ≤ ((logGridLo212 k : ℕ) : ℝ) := by exact_mod_cast hkn
  exact h.trans (expGrid_bounds212 k hk).1

/-! ## 2. The computable index table to `n ≤ 128` -/

/-- **The computable quarter-grid index:** for `2 ≤ n ≤ 128`, `k212 n`
is `⌊4·log n⌋`, defined by descending thresholds
`116, 91, 71, 55, 43, 34, 26, 21, 16, 13, 10, 8, 6, 5, 4, 3, 2`
(the values `logGridHi212 k` for `k = 19, 18, …, 4, 2`; the first
three extend the Phase 211 chain, the rest are Phase 211's).

Junk value `0` for `n = 0, 1` and for `n > 128`.  A plain computable
definition — no choice, no `Nat.find` — so the kernel evaluates
`k212` on numerals. -/
def k212Raw (n : ℕ) : ℕ :=
  if n ≤ 128 then
    if 116 ≤ n then 19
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

/-- **The computable index:** `k212 n = min 32 (k212Raw n)`.  The cap
is redundant on the proved range `n ≤ 128` (there `k212 n ≤ 19`; see
`k212_le19_of_le128`), and it makes the bound `k212 n ≤ 32`
definitional.  Still a plain computable definition. -/
def k212 (n : ℕ) : ℕ :=
  min 32 (k212Raw n)

/-- Every value of the table is at most `32`, for *all* `n`, by
`Nat.min_le_left`. -/
theorem k212_le32 (n : ℕ) : k212 n ≤ 32 :=
  Nat.min_le_left _ _

/-- On the proved range the capped index is at most `19`, low half
(`n ≤ 64`), by kernel evaluation on each numeral. -/
theorem k212_le19_low {n : ℕ} (h : n ≤ 64) : k212 n ≤ 19 := by
  interval_cases n <;> decide

/-- On the proved range the capped index is at most `19`, high half
(`65 ≤ n ≤ 128`), by kernel evaluation on each numeral. -/
theorem k212_le19_high {n : ℕ} (h1 : 65 ≤ n) (h : n ≤ 128) : k212 n ≤ 19 := by
  interval_cases n <;> decide

/-- On the proved range the capped index is at most `19`
(`⌊4·log 128⌋ = 19`). -/
theorem k212_le19_of_le128 {n : ℕ} (h : n ≤ 128) : k212 n ≤ 19 := by
  rcases le_or_gt n 64 with h64 | h64
  · exact k212_le19_low h64
  · exact k212_le19_high (by omega) h

/-- The table value at sample points, by kernel evaluation. -/
theorem k212_eval_two : k212 2 = 2 := by decide

/-- The table value at `n = 37` (`⌊4 log 37⌋ = 14`, agreeing with
Phase 211), by kernel evaluation. -/
theorem k212_eval_37 : k212 37 = 14 := by decide

/-- The table value at the top of the range (`⌊4 log 128⌋ = 19`). -/
theorem k212_eval_128 : k212 128 = 19 := by decide

/-! ## 3. The explicit rational log interval -/

/-- The quarter cell `[k/4, (k+1)/4]` as an explicit rational
interval (the Phase 211 cell). -/
def logCell212 (k : ℕ) : RatInterval :=
  logCell211 k

/-- **The computable log table:** `logI212 n = [(k212 n)/4,
((k212 n) + 1)/4]` with explicit rational endpoints.  Unlike
`logI207` this is a concrete definition: `(logI212 n).lo` and `.hi`
unfold by `rfl`/`norm_num` for every `n`, and evaluate in the kernel
for numerals. -/
def logI212 (n : ℕ) : RatInterval :=
  logCell212 (k212 n)

/-- `logI212` is the cell of its computable index. -/
theorem logI212_apply (n : ℕ) : logI212 n = logCell212 (k212 n) := rfl

/-- **Explicit lower endpoint:** `(logI212 n).lo = (k212 n)/4` in
`ℚ`, by `rfl` (definitionally unfoldable). -/
theorem logI212_lo (n : ℕ) : (logI212 n).lo = (k212 n : ℚ) / 4 := rfl

/-- **Explicit upper endpoint:** `(logI212 n).hi = ((k212 n + 1)/4)`
in `ℚ`, by `rfl`. -/
theorem logI212_hi (n : ℕ) :
    (logI212 n).hi = ((k212 n + 1 : ℕ) : ℚ) / 4 := rfl

/-- Every quarter cell has width exactly `1/4`. -/
theorem logCell212_width (k : ℕ) :
    (logCell212 k).hi - (logCell212 k).lo = 1 / 4 :=
  logCell211_width k

/-- **`logI212 n` has width exactly `1/4`** (for every `n`, junk
included). -/
theorem logI212_width (n : ℕ) : (logI212 n).hi - (logI212 n).lo = 1 / 4 :=
  logCell212_width (k212 n)

/-- `logI212 n` has width `≤ 1/4`. -/
theorem logI212_width_le (n : ℕ) : (logI212 n).hi - (logI212 n).lo ≤ 1 / 4 := by
  rw [logI212_width]

/-! ## 4. Membership: the finite table check plus the grid -/

/-- Membership on a quarter cell from an `exp` bracket (reusing
Phase 211's `mem_logCell211`). -/
theorem mem_logCell212 {n k : ℕ} (hn : 1 ≤ n)
    (h1 : Real.exp (((k : ℚ) / 4 : ℚ) : ℝ) ≤ (n : ℝ))
    (h2 : (n : ℝ) ≤ Real.exp ((((k + 1 : ℕ) : ℚ) / 4 : ℚ) : ℝ)) :
    (logCell212 k).Mem (Real.log n) :=
  mem_logCell211 hn h1 h2

/-- **The finite table check, low half:** for `1 ≤ n ≤ 64`, the
integer grid bounds bracket `n` in the `k212 n` cell:
`logGridHi212 (k212 n) ≤ n ≤ logGridLo212 (k212 n + 1)`.  Decidable
`ℕ` inequalities by `interval_cases` + kernel `decide` (no
`native_decide`). -/
theorem logGrid_bounds_k212_low (n : ℕ) (h1 : 1 ≤ n) (hN : n ≤ 64) :
    logGridHi212 (k212 n) ≤ n ∧ n ≤ logGridLo212 (k212 n + 1) := by
  interval_cases n <;> decide

/-- **The finite table check, high half:** for `65 ≤ n ≤ 128`, the
integer grid bounds bracket `n` in the `k212 n` cell (this is the new
range: cells `16` up to `n = 70`, then `17, 18, 19`). -/
theorem logGrid_bounds_k212_high (n : ℕ) (h1 : 65 ≤ n) (hN : n ≤ 128) :
    logGridHi212 (k212 n) ≤ n ∧ n ≤ logGridLo212 (k212 n + 1) := by
  interval_cases n <;> decide

/-- **The finite table check:** for `1 ≤ n ≤ 128`,
`logGridHi212 (k212 n) ≤ n ≤ logGridLo212 (k212 n + 1)`. -/
theorem logGrid_bounds_k212 (n : ℕ) (h1 : 1 ≤ n) (hN : n ≤ 128) :
    logGridHi212 (k212 n) ≤ n ∧ n ≤ logGridLo212 (k212 n + 1) := by
  rcases le_or_gt n 64 with h | h
  · exact logGrid_bounds_k212_low n h1 h
  · exact logGrid_bounds_k212_high n (by omega) hN

/-- **Bracketing against the Phase 206 rational grid:** for
`1 ≤ n ≤ 128`, `(expGrid206 (k212 n)).hi ≤ n ≤ (expGrid206 (k212 n + 1)).lo`
in `ℚ`, from the integer table check through `grid212_rat_bounds`. -/
theorem expGrid206_bounds_k212 (n : ℕ) (h1 : 1 ≤ n) (hN : n ≤ 128) :
    (expGrid206 (k212 n)).hi ≤ (n : ℚ) ∧
      (n : ℚ) ≤ (expGrid206 (k212 n + 1)).lo := by
  obtain ⟨hlo, hhi⟩ := logGrid_bounds_k212 n h1 hN
  have hk19 := k212_le19_of_le128 hN
  obtain ⟨-, hr2⟩ := grid212_rat_bounds (k212 n) (by omega)
  obtain ⟨hr3, -⟩ := grid212_rat_bounds (k212 n + 1) (by omega)
  constructor
  · refine hr2.trans ?_
    exact_mod_cast hlo
  · refine (by exact_mod_cast hhi : (n : ℚ) ≤ ((logGridLo212 (k212 n + 1) : ℕ) : ℚ)).trans hr3

/-- **Bracketing by the computable index:**
`exp ((k212 n)/4) ≤ n ≤ exp ((k212 n + 1)/4)` for `1 ≤ n ≤ 128`, from
`logGrid_bounds_k212` through `exp_le_of_grid212`/`le_exp_of_grid212`. -/
theorem exp_bracket_k212 {n : ℕ} (h1 : 1 ≤ n) (hN : n ≤ 128) :
    Real.exp (((k212 n : ℚ) / 4 : ℚ) : ℝ) ≤ (n : ℝ) ∧
      (n : ℝ) ≤ Real.exp ((((k212 n + 1 : ℕ) : ℚ) / 4 : ℚ) : ℝ) := by
  obtain ⟨hlo, hhi⟩ := logGrid_bounds_k212 n h1 hN
  have hk19 := k212_le19_of_le128 hN
  exact ⟨exp_le_of_grid212 (k := k212 n) (n := n) (by omega) hlo,
    le_exp_of_grid212 (k := k212 n + 1) (n := n) (by omega) hhi⟩

/-- **The computable log table is correct:** for `1 ≤ n ≤ 128`,
`Real.log n ∈ logI212 n`, i.e.
`(k212 n : ℚ)/4 ≤ log n ≤ ((k212 n + 1)/4 : ℚ)` after casting. -/
theorem mem_logI212 (n : ℕ) (h1 : 1 ≤ n) (hN : n ≤ 128) :
    (logI212 n).Mem (Real.log n) := by
  have hb := exp_bracket_k212 h1 hN
  exact mem_logCell212 h1 hb.1 hb.2

/-- Membership in the table range `2 ≤ n ≤ 128` (the target range). -/
theorem mem_logI212_of_two_le (n : ℕ) (h2 : 2 ≤ n) (hN : n ≤ 128) :
    (logI212 n).Mem (Real.log n) :=
  mem_logI212 n (by omega) hN

/-! ## 5. Existential forms and the exponent box -/

/-- **Bracketing with named witness:** every `2 ≤ n ≤ 128` satisfies
`exp (k/4) ≤ n ≤ exp ((k+1)/4)` for `k = k212 n ≤ 32` (in fact
`≤ 19`). -/
theorem exists_bracket212 (n : ℕ) (h2 : 2 ≤ n) (hN : n ≤ 128) :
    ∃ k : ℕ, k ≤ 32 ∧ k = k212 n ∧
      Real.exp (((k : ℚ) / 4 : ℚ) : ℝ) ≤ (n : ℝ) ∧
        (n : ℝ) ≤ Real.exp ((((k + 1 : ℕ) : ℚ) / 4 : ℚ) : ℝ) := by
  have hb := exp_bracket_k212 (by omega : 1 ≤ n) hN
  exact ⟨k212 n, k212_le32 n, rfl, hb.1, hb.2⟩

/-- **Log grid with named witness (`exists_logRat_mem212`):** for
`2 ≤ n ≤ 128` there is `k ≤ 32` with `k = k212 n` (the computable
table, not a choice) such that `Real.log n` lies in the explicit cell
`[k/4, (k+1)/4]`, that cell is `logI212 n`, and its width is `≤ 1/4`. -/
theorem exists_logRat_mem212 (n : ℕ) (h2 : 2 ≤ n) (hN : n ≤ 128) :
    ∃ k : ℕ, k ≤ 32 ∧ k = k212 n ∧ (logCell212 k).Mem (Real.log n) ∧
      (((k : ℚ) / 4 : ℚ) : ℝ) ≤ Real.log n ∧
        Real.log n ≤ ((((k + 1 : ℕ) : ℚ) / 4 : ℚ) : ℝ) ∧
        (logCell212 k).hi - (logCell212 k).lo ≤ 1 / 4 ∧
        logCell212 k = logI212 n := by
  have hmem := mem_logI212_of_two_le n h2 hN
  refine ⟨k212 n, k212_le32 n, rfl, hmem, hmem.1, hmem.2, ?_, rfl⟩
  rw [logCell212_width]

/-- Existential interval form: `logI212 n` is a width-`≤ 1/4` rational
interval containing `Real.log n`, for `2 ≤ n ≤ 128`. -/
theorem exists_logRatInterval212 (n : ℕ) (h2 : 2 ≤ n) (hN : n ≤ 128) :
    ∃ I : RatInterval, I = logI212 n ∧ I.Mem (Real.log n) ∧
      I.hi - I.lo ≤ 1 / 4 :=
  ⟨logI212 n, rfl, mem_logI212_of_two_le n h2 hN, logI212_width_le n⟩

/-- **Drop-in exponent box:** the Phase 205 `cpowBox205` enclosure with
`logI212 n` substituted for the (opaque) `logI207 n`, now for
`n ≤ 128`.  Membership is `mem_cpowBox205` fed with `mem_logI212`; the
point of the substitution is that the resulting interval endpoints
are kernel-computable rational expressions in `k212 n`. -/
theorem mem_cpowBox212 {si ti : RatInterval} {σ t : ℝ} {n : ℕ}
    (hσ : si.Mem σ) (ht : ti.Mem t) (h2 : 2 ≤ n) (hN : n ≤ 128) :
    (cpowBox205 si ti (logI212 n)).1.Mem (-σ * Real.log n) ∧
      (cpowBox205 si ti (logI212 n)).2.Mem (-t * Real.log n) :=
  mem_cpowBox205 hσ ht (mem_logI212_of_two_le n h2 hN)

/-! ## 6. Sanity certificates: kernel evaluation through `logI212`

The concrete goals at `n = 128` are exactly what was impossible with
the opaque `logI207` table (and beyond Phase 211's range):
`norm_num` unfolds `logI212`/`k212` on numerals and checks the
resulting rational arithmetic. -/

/-- Concrete lower endpoint: `logI212 128 = [19/4, 5]`, by `norm_num`. -/
theorem logI212_128_lo : (logI212 128).lo = 19 / 4 := by
  norm_num [logI212, logCell212, logCell211, k212, k212Raw]

/-- Concrete upper endpoint: `logI212 128 = [19/4, 5]`, by `norm_num`. -/
theorem logI212_128_hi : (logI212 128).hi = 5 := by
  norm_num [logI212, logCell212, logCell211, k212, k212Raw]

/-- Concrete endpoints in the overlap with Phase 211:
`logI212 37 = [7/2, 15/4]`, by `norm_num`. -/
theorem logI212_37_lo : (logI212 37).lo = 7 / 2 := by
  norm_num [logI212, logCell212, logCell211, k212, k212Raw]

/-- Interval-addition certificate through the extended table:
`(logI212 128 + logI212 2).lo = 19/4 + 1/2 = 21/4`, by `norm_num`. -/
theorem logI212_add_128_2_lo : ((logI212 128).add (logI212 2)).lo = 21 / 4 := by
  norm_num [logI212, logCell212, logCell211, k212, k212Raw, RatInterval.add]

/-- Exponent-box endpoint certificate: for the box
`σ ∈ [1, 5/4]`, `t ∈ [-1/4, 1/4]` and `n = 128`, the real exponent box
`(cpowBox205 box box (logI212 128)).1` has lower endpoint `-25/4`
(the product `(-5/4)·5`), by `norm_num` unfolding the whole
computation through the computable table.  This is the operation that
does not reduce for `5 ≤ n ≤ 1024` with `logI207` (Phase 210) and
needs `n ≤ 128` for the `K = 64` certificates. -/
theorem cpowBox212_128_lo :
    (cpowBox205 ⟨1, 5 / 4, by norm_num⟩ ⟨-1 / 4, 1 / 4, by norm_num⟩
      (logI212 128)).1.lo = -25 / 4 := by
  norm_num [cpowBox205, logI212, logCell212, logCell211, k212, k212Raw,
    RatInterval.mul, RatInterval.neg]

end ProofGen.Erdos479
