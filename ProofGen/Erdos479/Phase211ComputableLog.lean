module

public import ProofGen.Erdos479.Phase206LogGrid

/-!
# Erdős 479: Phase 211 — a computable logarithm table for `n ≤ 64`

## The blocker this file removes

Phase 207's `logI207` (`Phase207MiddlePrep.lean`, lines 170–177) is
`Classical.choose (exists_logRat_mem206 …)` for `5 ≤ n ≤ 1024`.  It is
correct (`mem_logI207`) but noncomputable and opaque: the kernel cannot
unfold it, so `norm_num` cannot evaluate enclosures built from it.
Phase 210 (`Phase210LargeKEnclosure.lean`, lines 28–35) records exactly
this: "`logI207 n` … hence noncomputable and opaque to the kernel:
`pairBox208` … does not reduce under `norm_num` for `k ≥ 2`."

## The fix (Tier A for `n ≤ 64`)

`k211Raw n` below is an ordinary computable `ℕ → ℕ` definition: a threshold
`if`-chain (no `Classical.choose`, no `Nat.find`, no choice at all), and
`k211 n = min 16 (k211Raw n)` (the cap is redundant on `n ≤ 64`).
For `2 ≤ n ≤ 64` it is `⌊4·log n⌋`, taking only the values
`2, 4, 5, …, 16` that actually occur (e.g. no integer has
`⌊4·log n⌋ = 3`, since `e^{3/4} ≈ 2.12` and `e^1 ≈ 2.72` bracket no
integer).  The thresholds `55, 43, 34, 26, 21, 16, 13, 10, 8, 6, 5, 4, 3, 2`
are exactly the values `logGridHi205 k` of Phase 205: `k211 n` is the
cell index whose Phase 205 integer upper grid bound first reaches `n`.

`logI211 n` is then the explicit rational interval
`[(k211 n)/4, (k211 n + 1)/4]` (`logI211_lo`, `logI211_hi` are `rfl`), so
concrete endpoint goals for concrete `n` reduce by `norm_num`/`decide`
in the kernel — see the sanity certificates in §5 (e.g.
`logI211_mul_10` evaluates `(logI211 10).mul (logI211 10)` exactly).

## Correctness (no new analysis)

The validation reuses Phase 205's already-proved quarter grid
`expGrid_bounds205` (`logGridLo205 k ≤ exp (k/4) ≤ logGridHi205 k` for
`k ≤ 17`, via the Taylor enclosure `exp_mem_expGrid205`).  The only new
finite check is the pure-`ℕ` table inequality
`logGrid_bounds_k211`: `logGridHi205 (k211 n) ≤ n ≤ logGridLo205 (k211 n + 1)`
for `1 ≤ n ≤ 64`, proved by `interval_cases n` + `decide` (kernel
evaluation of decidable `ℕ` inequalities; no `native_decide`).  Feeding
that through `exp_le_of_grid205`/`le_exp_of_grid205` gives the bracketing
`exp_bracket_k211`, and `Real.le_log_iff_exp_le` /
`Real.log_le_iff_le_exp` give `mem_logI211`.

`exists_logRat_mem211` is the Phase 205 statement with the existential
witness *named*: the witness is `k211 n` (and `k211 n ≤ 16 ≤ 24`), so
downstream code can compute with it instead of choosing.

## Scope and non-claims

* Only `n ≤ 64`.  Outside that range `k211 n = 0` (junk interval
  `[0, 1/4]`); no membership is claimed there.  Extending the table
  beyond 64 would need a fresh threshold table against the Phase 206
  grid (`expGrid206`, which already covers `k ≤ 40`, i.e. `n ≤ 1024`);
  that extension is **not** done here.
* No Phase 210 box certificate is re-proved here: those enclosures sum
  pairs up to `n ≤ 128` (`K = 64`), beyond this table.  §5 certifies
  small concrete interval arithmetic over `logI211` instead, which is
  the capability Phase 210 lacked.  A drop-in exponent-box API is
  `mem_cpowBox211` (the `cpowBox205` enclosure with `logI211`
  substituted, membership proved from `mem_logI211`).

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. The computable index table -/

/-- **The computable quarter-grid index:** for `2 ≤ n ≤ 64`, `k211 n` is
`⌊4·log n⌋ ∈ {2, 4, 5, …, 16}`, defined by descending thresholds.

The thresholds are the Phase 205 integer upper grid bounds
`logGridHi205 k` (`55, 43, 34, 26, 21, 16, 13, 10, 8, 6, 5, 4, 3, 2` for
`k = 16, 15, …, 4, 2`): `n` lies in cell `k` iff it first reaches the
`k`-th upper bound.  Three indices never occur for integers
(`k = 0, 1, 3` would need an integer in `[logGridHi205 (k-1), …)`-type
gaps with coinciding bounds, cf. `logGridHi205 2 = logGridHi205 3` after
rounding — in fact `⌊4 log n⌋` simply skips them: `n = 2 ↦ 2`, `n = 3 ↦ 4`).

Junk value `0` for `n = 0, 1` (as an index; the interval `[0, 1/4]` still
contains `log 1 = 0`) and for `n > 64`.  This is a plain computable
definition — no choice, no `Nat.find` — so the kernel evaluates
`k211` on numerals. -/
def k211Raw (n : ℕ) : ℕ :=
  if n ≤ 64 then
    if 55 ≤ n then 16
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

/-- **The computable index:** `k211 n = min 16 (k211Raw n)`.  The cap is
redundant on the proved range `n ≤ 64` (the table check
`logGrid_bounds_k211` below verifies the capped values directly), and it
makes the bound `k211 n ≤ 16` definitional rather than a 16-way case
split.  Still a plain computable definition. -/
def k211 (n : ℕ) : ℕ :=
  min 16 (k211Raw n)

/-- Every value of the table is at most `16` (hence at most `24`, the
bound in the target statement), for *all* `n`, by `Nat.min_le_left`. -/
theorem k211_le16 (n : ℕ) : k211 n ≤ 16 :=
  Nat.min_le_left _ _

/-- The table values at sample points, by kernel evaluation. -/
theorem k211_eval_two : k211 2 = 2 := by decide

/-- The table value at `n = 37` (`⌊4 log 37⌋ = 14`), by kernel evaluation. -/
theorem k211_eval_37 : k211 37 = 14 := by decide

/-- The table value at the top of the range (`⌊4 log 64⌋ = 16`). -/
theorem k211_eval_64 : k211 64 = 16 := by decide

/-! ## 2. The explicit rational log interval -/

/-- The quarter cell `[k/4, (k+1)/4]` as an explicit rational interval. -/
def logCell211 (k : ℕ) : RatInterval :=
  ⟨(k : ℚ) / 4, ((k + 1 : ℕ) : ℚ) / 4, by
    have hk : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast Nat.zero_le k
    push_cast
    linarith⟩

/-- **The computable log table:** `logI211 n = [(k211 n)/4, (k211 n + 1)/4]`
with explicit rational endpoints.  Unlike `logI207` this is a concrete
definition: `(logI211 n).lo` and `.hi` unfold by `rfl`/`norm_num` for
every `n`, and evaluate in the kernel for numerals. -/
def logI211 (n : ℕ) : RatInterval :=
  logCell211 (k211 n)

/-- Alias emphasising the table reading: `logTable211 n` is the same
explicit interval as `logI211 n`. -/
def logTable211 (n : ℕ) : RatInterval :=
  logI211 n

/-- `logI211` is the cell of its computable index. -/
theorem logI211_apply (n : ℕ) : logI211 n = logCell211 (k211 n) := rfl

/-- **Explicit lower endpoint:** `(logI211 n).lo = (k211 n)/4` in `ℚ`,
by `rfl` (definitionally unfoldable). -/
theorem logI211_lo (n : ℕ) : (logI211 n).lo = (k211 n : ℚ) / 4 := rfl

/-- **Explicit upper endpoint:** `(logI211 n).hi = ((k211 n + 1)/4)` in `ℚ`,
by `rfl`. -/
theorem logI211_hi (n : ℕ) :
    (logI211 n).hi = ((k211 n + 1 : ℕ) : ℚ) / 4 := rfl

/-- **Explicit form:** `logI211 n` is definitionally the anonymous-constructor
interval `{ lo := (k211 n)/4, hi := (k211 n + 1)/4 }` over `ℚ`
(proof irrelevance identifies the `valid` fields). -/
theorem logI211_apply_explicit (n : ℕ) :
    logI211 n = ⟨(k211 n : ℚ) / 4, ((k211 n + 1 : ℕ) : ℚ) / 4, by
      have _hk : (0 : ℚ) ≤ (k211 n : ℚ) := by exact_mod_cast Nat.zero_le (k211 n)
      push_cast
      linarith⟩ := rfl

/-- The table alias agrees with `logI211`. -/
theorem logTable211_eq (n : ℕ) : logTable211 n = logI211 n := rfl

/-- Every quarter cell has width exactly `1/4`. -/
theorem logCell211_width (k : ℕ) :
    (logCell211 k).hi - (logCell211 k).lo = 1 / 4 := by
  show ((k + 1 : ℕ) : ℚ) / 4 - (k : ℚ) / 4 = 1 / 4
  push_cast
  ring

/-- **`logI211 n` has width exactly `1/4`** (for every `n`, junk included). -/
theorem logI211_width (n : ℕ) : (logI211 n).hi - (logI211 n).lo = 1 / 4 :=
  logCell211_width (k211 n)

/-- `logI211 n` has width `≤ 1/4`. -/
theorem logI211_width_le (n : ℕ) : (logI211 n).hi - (logI211 n).lo ≤ 1 / 4 := by
  rw [logI211_width]

/-! ## 3. Membership: the finite table check plus the Phase 205 grid -/

/-- Membership on a quarter cell from an `exp` bracket (the `1/4` analogue of
Phase 207's `mem_logGrid16I207`). -/
theorem mem_logCell211 {n k : ℕ} (hn : 1 ≤ n)
    (h1 : Real.exp (((k : ℚ) / 4 : ℚ) : ℝ) ≤ (n : ℝ))
    (h2 : (n : ℝ) ≤ Real.exp ((((k + 1 : ℕ) : ℚ) / 4 : ℚ) : ℝ)) :
    (logCell211 k).Mem (Real.log n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · rw [Real.le_log_iff_exp_le hn0]
    exact h1
  · rw [Real.log_le_iff_le_exp hn0]
    exact h2

/-- **The finite table check:** for `1 ≤ n ≤ 64`, the Phase 205 integer grid
bounds bracket `n` in the `k211 n` cell:
`logGridHi205 (k211 n) ≤ n ≤ logGridLo205 (k211 n + 1)`.
This is a decidable statement about `ℕ` values only, proved by
`interval_cases n` and kernel `decide` on each of the 64 numerals
(no `native_decide`). -/
theorem logGrid_bounds_k211 (n : ℕ) (h1 : 1 ≤ n) (hN : n ≤ 64) :
    logGridHi205 (k211 n) ≤ n ∧ n ≤ logGridLo205 (k211 n + 1) := by
  interval_cases n <;> decide

/-- **Bracketing by the computable index:**
`exp ((k211 n)/4) ≤ n ≤ exp ((k211 n + 1)/4)` for `1 ≤ n ≤ 64`, from
`logGrid_bounds_k211` through Phase 205's `exp_le_of_grid205` /
`le_exp_of_grid205` (which rest on `expGrid_bounds205`). -/
theorem exp_bracket_k211 {n : ℕ} (h1 : 1 ≤ n) (hN : n ≤ 64) :
    Real.exp (((k211 n : ℚ) / 4 : ℚ) : ℝ) ≤ (n : ℝ) ∧
      (n : ℝ) ≤ Real.exp ((((k211 n + 1 : ℕ) : ℚ) / 4 : ℚ) : ℝ) := by
  obtain ⟨hlo, hhi⟩ := logGrid_bounds_k211 n h1 hN
  have hk16 := k211_le16 n
  exact ⟨exp_le_of_grid205 (k := k211 n) (n := n) (by omega) hlo,
    le_exp_of_grid205 (k := k211 n + 1) (n := n) (by omega) hhi⟩

/-- **The computable log table is correct:** for `1 ≤ n ≤ 64`,
`Real.log n ∈ logI211 n`, i.e.
`(k211 n : ℚ)/4 ≤ log n ≤ ((k211 n + 1)/4 : ℚ)` after casting. -/
theorem mem_logI211 (n : ℕ) (h1 : 1 ≤ n) (hN : n ≤ 64) :
    (logI211 n).Mem (Real.log n) := by
  have hb := exp_bracket_k211 h1 hN
  exact mem_logCell211 h1 hb.1 hb.2

/-- Membership in the table range `2 ≤ n ≤ 64` (the target range). -/
theorem mem_logI211_of_two_le (n : ℕ) (h2 : 2 ≤ n) (hN : n ≤ 64) :
    (logI211 n).Mem (Real.log n) :=
  mem_logI211 n (by omega) hN

/-! ## 4. Existential forms with the named witness -/

/-- **Bracketing with named witness:** every `2 ≤ n ≤ 64` satisfies
`exp (k/4) ≤ n ≤ exp ((k+1)/4)` for `k = k211 n ≤ 24` (in fact `≤ 16`). -/
theorem exists_bracket211 (n : ℕ) (h2 : 2 ≤ n) (hN : n ≤ 64) :
    ∃ k : ℕ, k ≤ 24 ∧ k = k211 n ∧
      Real.exp (((k : ℚ) / 4 : ℚ) : ℝ) ≤ (n : ℝ) ∧
        (n : ℝ) ≤ Real.exp ((((k + 1 : ℕ) : ℚ) / 4 : ℚ) : ℝ) := by
  have hb := exp_bracket_k211 (by omega : 1 ≤ n) hN
  exact ⟨k211 n, by have := k211_le16 n; omega, rfl, hb.1, hb.2⟩

/-- **Log grid with named witness (`exists_logRat_mem211`):** for
`2 ≤ n ≤ 64` there is `k ≤ 24` with `k = k211 n` (the computable table,
not a choice) such that `Real.log n` lies in the explicit cell
`[k/4, (k+1)/4]`, that cell is `logI211 n`, and its width is `≤ 1/4`. -/
theorem exists_logRat_mem211 (n : ℕ) (h2 : 2 ≤ n) (hN : n ≤ 64) :
    ∃ k : ℕ, k ≤ 24 ∧ k = k211 n ∧ (logCell211 k).Mem (Real.log n) ∧
      (((k : ℚ) / 4 : ℚ) : ℝ) ≤ Real.log n ∧
        Real.log n ≤ ((((k + 1 : ℕ) : ℚ) / 4 : ℚ) : ℝ) ∧
        (logCell211 k).hi - (logCell211 k).lo ≤ 1 / 4 ∧
        logCell211 k = logI211 n := by
  have hmem := mem_logI211_of_two_le n h2 hN
  refine ⟨k211 n, by have := k211_le16 n; omega, rfl, hmem, hmem.1, hmem.2,
    ?_, rfl⟩
  rw [logCell211_width]

/-- Existential interval form: `logI211 n` is a width-`≤ 1/4` rational
interval containing `Real.log n`, for `2 ≤ n ≤ 64`. -/
theorem exists_logRatInterval211 (n : ℕ) (h2 : 2 ≤ n) (hN : n ≤ 64) :
    ∃ I : RatInterval, I = logI211 n ∧ I.Mem (Real.log n) ∧
      I.hi - I.lo ≤ 1 / 4 :=
  ⟨logI211 n, rfl, mem_logI211_of_two_le n h2 hN, logI211_width_le n⟩

/-- **Drop-in exponent box:** the Phase 205 `cpowBox205` enclosure with
`logI211 n` substituted for the (opaque) `logI207 n`.  Membership is
`mem_cpowBox205` fed with `mem_logI211`; the point of the substitution
is that the resulting interval endpoints are now kernel-computable
rational expressions in `k211 n`. -/
theorem mem_cpowBox211 {si ti : RatInterval} {σ t : ℝ} {n : ℕ}
    (hσ : si.Mem σ) (ht : ti.Mem t) (h2 : 2 ≤ n) (hN : n ≤ 64) :
    (cpowBox205 si ti (logI211 n)).1.Mem (-σ * Real.log n) ∧
      (cpowBox205 si ti (logI211 n)).2.Mem (-t * Real.log n) :=
  mem_cpowBox205 hσ ht (mem_logI211_of_two_le n h2 hN)

/-! ## 5. Sanity certificates: kernel evaluation through `logI211`

These concrete goals are exactly what was impossible with the opaque
`logI207` table: `norm_num` unfolds `logI211`/`k211` on numerals and
checks the resulting rational arithmetic.  They are small certificates,
not a re-proof of any Phase 210 box (which needs `n ≤ 128`). -/

/-- Concrete lower endpoint: `logI211 37 = [7/2, 15/4]`, by `norm_num`. -/
theorem logI211_37_lo : (logI211 37).lo = 7 / 2 := by
  norm_num [logI211, logCell211, k211, k211Raw]

/-- Concrete upper endpoint: `logI211 37 = [7/2, 15/4]`, by `norm_num`. -/
theorem logI211_37_hi : (logI211 37).hi = 15 / 4 := by
  norm_num [logI211, logCell211, k211, k211Raw]

/-- Concrete endpoints at the top of the table: `logI211 64 = [4, 17/4]`. -/
theorem logI211_64_lo : (logI211 64).lo = 4 := by
  norm_num [logI211, logCell211, k211, k211Raw]

/-- Concrete endpoints at the top of the table: `logI211 64 = [4, 17/4]`. -/
theorem logI211_64_hi : (logI211 64).hi = 17 / 4 := by
  norm_num [logI211, logCell211, k211, k211Raw]

/-- Interval-addition certificate through the table:
`(logI211 8 + logI211 10).lo = 2 + 9/4 = 17/4`, by `norm_num` unfolding
`logI211`, `logCell211`, `k211` and `RatInterval.add`. -/
theorem logI211_add_8_10_lo : ((logI211 8).add (logI211 10)).lo = 17 / 4 := by
  norm_num [logI211, logCell211, k211, k211Raw, RatInterval.add]

/-- Interval-multiplication certificate through the table:
`(logI211 10 · logI211 10) = [81/16, 25/4]`, by `norm_num` unfolding
`logI211`, `logCell211`, `k211` and `RatInterval.mul`
(min/max of the four endpoint products included). -/
theorem logI211_mul_10 :
    ((logI211 10).mul (logI211 10)).lo = 81 / 16 ∧
      ((logI211 10).mul (logI211 10)).hi = 25 / 4 := by
  norm_num [logI211, logCell211, k211, k211Raw, RatInterval.mul]

/-- Exponent-box endpoint certificate: for the box
`σ ∈ [1, 5/4]`, `t ∈ [-1/4, 1/4]` and `n = 37`, the real exponent box
`(cpowBox205 box box (logI211 37)).1` has lower endpoint `-75/16`
(the product `(-5/4)·(15/4)`), by `norm_num` unfolding the whole
computation through the computable table.  This is the operation that
does not reduce for `5 ≤ n ≤ 1024` with `logI207` (Phase 210, lines
28–35). -/
theorem cpowBox211_37_lo :
    (cpowBox205 ⟨1, 5 / 4, by norm_num⟩ ⟨-1 / 4, 1 / 4, by norm_num⟩
      (logI211 37)).1.lo = -75 / 16 := by
  norm_num [cpowBox205, logI211, logCell211, k211, k211Raw, RatInterval.mul,
    RatInterval.neg]

end ProofGen.Erdos479
