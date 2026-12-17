module

public import ProofGen.Erdos479.Phase231LogTable32
public import ProofGen.Erdos479.Phase215KernelBoxesFine

/-!
# Erdős 479: Phase 232 — finer (1/32 log-width) kernel-certified eta boxes

This file re-runs the Phase 215/216/217 kernel box method at `K = 64`
with the Phase 231 log table `logI231` (width `1/32`, `n ≤ 128`) in
place of `logI214` (width `1/16`):

* `logPair232 k`: hull of `logI231` at `2k+1` and `2k+2`
  (`mem_logPair232` for `k < 64`, i.e. `n ≤ 128`);
* `pairBox232 si ti k`: the Phase 208/213/215 correlated pair box
  `s · ∫_{2k+1}^{2k+2} x^{-s-1} dx`, driven by `logPair232`;
* `partialReal232 si ti 64`: `sumRange206` over the 64 pairs;
* certificates by exact-rational `norm_num` on eight-pair chunks
  (stack-safe, Phase 216/217 pattern), minus a per-box tail
  (`tail_le215_threeq` of Phase 215, there `Re s ≥ 3/4`).

## Screening (exact `Fraction` mirror, evidence only)

An exact-rational `Fraction` mirror of the Phase 215 interval
operations (`add/neg/sub/mul/pow` with min/max endpoint products,
`expTaylor/expRem/expRat` at order 10 after `expScale` range
reduction, i.e. `expAll208`; `cosTaylorRat/sinTaylorRat` with
`cosRem/sinRem` at order 10 in the midpoint-Lipschitz
`cosRatLip`/`sinRatLip`) was first validated against the quoted
Phase 215/216B/217 partial real lower endpoints at the `1/16` table:
it reproduces `0.241564 (215a), 0.070082 (215b), 0.221882 (215c),
0.101969 (215d)`, the Phase 216B endpoints
`-0.190142, -0.181701, -0.232838, -0.092781`, and the Phase 217
endpoints `0.195146, 0.082430`.  Re-running the identical operations
with `logPair232` (the `1/32` table; every value quoted below was
re-evaluated with the exact `Fraction` mirror) gives, for the four
previously negative Phase 216B boxes in `t ∈ [5/4, 11/8]`, partial
lower endpoints improving by `≈ 0.04` but still negative after tail:

* 216B1 `[1/2, 33/64] × [5/4, 21/16]`: partial `≈ -0.144374`,
  lower (tail `91/352`) `≈ -0.402897`;
* 216B2 `[33/64, 17/32] × [5/4, 21/16]`: partial `≈ -0.136435`,
  lower (tail `91/352`) `≈ -0.394958`;
* 216B3 `[1/2, 33/64] × [21/16, 11/8]`: partial `≈ -0.184387`,
  lower (tail `47/176`) `≈ -0.451432`;
* 216B4 `[3/4, 49/64] × [5/4, 21/16]`: partial `≈ -0.053264`,
  lower (tail `49/768`) `≈ -0.117066`.

On the fine `1/64` grid (`σ`-boxes `si_i = [(32+i)/64, (33+i)/64]`,
`t`-boxes `tj_j = [j/64, (j+1)/64]`), screening the identical
operations over `t ∈ [9/8, 2]` (`tj_72`–`tj_127`, 1792 boxes; the
full-grid scan was run in floating point with the same operations
and validated to reproduce every exact value quoted here to six
decimals, and the strip-boundary boxes below were re-evaluated
exactly) gives: `tj_72` (`t ∈ [9/8, 73/64]`) has `si 16–31`
positive (best `si31`, lower `≈ 0.025235`); `tj_73`
(`t ∈ [73/64, 37/32]`) has `si 17–31` positive (best `si31`,
lower `≈ 0.017518`); `tj_74` (`t ∈ [37/32, 75/64]`) has `si 23–31`
positive (best `si31`, lower `≈ 0.009115`); `tj_75` has only the
marginal `si30–31` (`si31` exact partial `≈ 0.065755`, tail
`25/384 ≈ 0.065104`, screened lower `≈ +0.000651`, but its
`/1000`-floored chunk sum `61/1000` minus tail is `≈ -0.004104`,
so it is **not** certified here); `tj_76`–`tj_127` have **no**
positive box (best lower endpoint falls from `≈ -0.007870` at
`tj_76, si31` to `≈ -0.492281` at `tj_127, si31`).  In particular
no box with `t ≥ 5/4` (`tj_80`–`tj_127`) screens positive: the
best such box, `tj_80 × si31 = [63/64, 1] × [5/4, 81/64]`, has
exact partial `≈ 0.026565`, tail `13/192 ≈ 0.067708`, lower
`≈ -0.041143`.

So, per the fallback in the briefing, the three boxes certified
here (Tier A: ≥ 2 new positive boxes) are the comfortably positive
`si31` boxes at `tj_72`–`tj_74`, all in `t ∈ [9/8, 75/64]`, all of
which were **negative** at the `1/16` table (Phase 217 found no
positive box at its `ti_20`–`ti_27`, i.e. `tj_72`–`tj_79`; best
lower `≈ -0.0061` at `tj_72`):

* box 1: `[63/64, 1] × [9/8, 73/64]`, exact partial `≈ 0.089037`,
  tail `49/768 ≈ 0.063802`, lower `≈ 0.025235`; certified
  `c = 1/50` from the `/1000`-floored chunk partial bound `21/250`;
* box 2: `[63/64, 1] × [73/64, 37/32]`, exact partial `≈ 0.081320`,
  tail `49/768`, lower `≈ 0.017518`; certified `c = 1/100` from
  the floored chunk partial bound `39/500`;
* box 3: `[63/64, 1] × [37/32, 75/64]`, exact partial `≈ 0.073568`,
  tail `33/512 ≈ 0.064453`, lower `≈ 0.009115`; certified
  `c = 1/250` from the floored chunk partial bound `69/1000`.

None of the three boxes is contained in a previously certified box
(Phase 217 certified at `si31` only `tj_69`–`tj_70`-equivalent
`t ≤ 35/32` strips, and the Phase 215/216 boxes lie at smaller
`t` or disjoint `σ` strips).  The assembly
`eta_lower_certified_region232` uses `min (1/50) (1/100) (1/250)
= 1/250` on the union of the three boxes — which is the single
rectangle `[63/64, 1] × [9/8, 75/64]`, the three `t`-strips being
adjacent.

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Finset MeasureTheory
open scoped Topology Interval

/-! ## 1. The computable log hull over `[2k+1, 2k+2]` (1/32 table) -/

/-- `k231 n = 0` for `n > 128` (junk range of the Phase 231 table), by
unfolding the threshold chain. -/
theorem k231_eq_zero_of_gt128 {n : ℕ} (hn : 128 < n) : k231 n = 0 := by
  unfold k231 k231Raw
  rw [ite_eq_right (by omega : ¬ n ≤ 128)]
  norm_num

/-- **Log hull over the unit interval `[2k+1, 2k+2]`, from `logI231`:**
lower endpoint `(logI231 (2k+1)).lo`, upper endpoint
`(logI231 (2k+2)).hi`.  No `dite` in the data: for `2k+2 > 128` both
`logI231` values are the junk cell `[0, 1/32]`, so the hull is
`[0, 1/32]` and validity is immediate. -/
def logPair232 (k : ℕ) : RatInterval where
  lo := (logI231 (2 * k + 1)).lo
  hi := (logI231 (2 * k + 2)).hi
  valid := by
    by_cases h : 2 * k + 2 ≤ 128
    · have hm1 := mem_logI231 (2 * k + 1) (by omega) (by omega)
      have hm2 := mem_logI231 (2 * k + 2) (by omega) (by omega)
      have hle : ((logI231 (2 * k + 1)).lo : ℝ) ≤ ((logI231 (2 * k + 2)).hi : ℝ) :=
        hm1.1.trans ((Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * k + 1))
          (by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2))).trans hm2.2)
      exact_mod_cast hle
    · have e1 : (logI231 (2 * k + 1)).lo = 0 := by
        rw [logI231_lo, k231_eq_zero_of_gt128 (by omega)]
        norm_num
      have e2 : (logI231 (2 * k + 2)).hi = 1 / 32 := by
        rw [logI231_hi, k231_eq_zero_of_gt128 (by omega)]
        norm_num
      rw [e1, e2]
      norm_num

/-- Lower endpoint of `logPair232` is definitionally `(logI231 (2k+1)).lo`. -/
theorem logPair232_lo (k : ℕ) : (logPair232 k).lo = (logI231 (2 * k + 1)).lo := rfl

/-- Upper endpoint of `logPair232` is definitionally `(logI231 (2k+2)).hi`. -/
theorem logPair232_hi (k : ℕ) : (logPair232 k).hi = (logI231 (2 * k + 2)).hi := rfl

/-- **Membership:** `log x ∈ logPair232 k` for `x ∈ [2k+1, 2k+2]`, `k < 64`,
by monotonicity of `log` and `mem_logI231` at the endpoints. -/
theorem mem_logPair232 {k : ℕ} (hk : k < 64) {x : ℝ}
    (hx1 : (((2 * k + 1 : ℕ)) : ℝ) ≤ x) (hx2 : x ≤ (((2 * k + 2 : ℕ)) : ℝ)) :
    (logPair232 k).Mem (Real.log x) := by
  have hm1 := mem_logI231 (2 * k + 1) (by omega) (by omega)
  have hm2 := mem_logI231 (2 * k + 2) (by omega) (by omega)
  have hxpos : 0 < x :=
    lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < 2 * k + 1)) hx1
  constructor
  · exact hm1.1.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * k + 1)) hx1)
  · exact (Real.log_le_log hxpos hx2).trans hm2.2

/-- Lower endpoint of `logPair232 k` is nonnegative for `k < 64`:
`(logI231 n).lo = (k231 n)/32 ≥ 0`. -/
theorem logPair232_lo_nonneg {k : ℕ} (_hk : k < 64) : 0 ≤ (logPair232 k).lo := by
  rw [logPair232_lo, logI231_lo]
  positivity

/-- Upper endpoint of `logPair232 k` is at most `161/32` for `k < 64`:
`(logI231 n).hi = (k231 n + 1)/32 ≤ 161/32` since `k231 n ≤ 160`. -/
theorem logPair232_hi_le {k : ℕ} (_hk : k < 64) : (logPair232 k).hi ≤ 161 / 32 := by
  have h160 := k231_le160 (2 * k + 2)
  rw [logPair232_hi, logI231_hi]
  have h161 : (((k231 (2 * k + 2) + 1 : ℕ)) : ℚ) ≤ 161 := by
    exact_mod_cast (by omega : k231 (2 * k + 2) + 1 ≤ 161)
  linarith

/-! ## 1b. Concrete `k231` values (amortised table lookup for the certificates)

The box certificates of §5 need `(logI231 n).lo/.hi` for every
`n ≤ 128`.  Unfolding `k231Raw` inside each certificate re-evaluates
the rational threshold chain for every pair.  Instead the 128 values
`k231 n = ⌊32·log n⌋` are proved once here by `norm_num` (the Phase
231 pattern of `k231_eval_two`/`k231_eval_128`), and the certificates
rewrite with these lemmas. -/
theorem k231_eq_1 : k231 1 = 0 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_2 : k231 2 = 22 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_3 : k231 3 = 35 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_4 : k231 4 = 44 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_5 : k231 5 = 51 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_6 : k231 6 = 57 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_7 : k231 7 = 62 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_8 : k231 8 = 66 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_9 : k231 9 = 70 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_10 : k231 10 = 73 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_11 : k231 11 = 76 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_12 : k231 12 = 79 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_13 : k231 13 = 82 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_14 : k231 14 = 84 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_15 : k231 15 = 86 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_16 : k231 16 = 88 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_17 : k231 17 = 90 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_18 : k231 18 = 92 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_19 : k231 19 = 94 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_20 : k231 20 = 95 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_21 : k231 21 = 97 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_22 : k231 22 = 98 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_23 : k231 23 = 100 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_24 : k231 24 = 101 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_25 : k231 25 = 103 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_26 : k231 26 = 104 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_27 : k231 27 = 105 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_28 : k231 28 = 106 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_29 : k231 29 = 107 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_30 : k231 30 = 108 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_31 : k231 31 = 109 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_32 : k231 32 = 110 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_33 : k231 33 = 111 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_34 : k231 34 = 112 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_35 : k231 35 = 113 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_36 : k231 36 = 114 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_37 : k231 37 = 115 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_38 : k231 38 = 116 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_39 : k231 39 = 117 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_40 : k231 40 = 118 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_41 : k231 41 = 118 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_42 : k231 42 = 119 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_43 : k231 43 = 120 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_44 : k231 44 = 121 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_45 : k231 45 = 121 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_46 : k231 46 = 122 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_47 : k231 47 = 123 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_48 : k231 48 = 123 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_49 : k231 49 = 124 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_50 : k231 50 = 125 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_51 : k231 51 = 125 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_52 : k231 52 = 126 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_53 : k231 53 = 127 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_54 : k231 54 = 127 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_55 : k231 55 = 128 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_56 : k231 56 = 128 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_57 : k231 57 = 129 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_58 : k231 58 = 129 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_59 : k231 59 = 130 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_60 : k231 60 = 131 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_61 : k231 61 = 131 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_62 : k231 62 = 132 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_63 : k231 63 = 132 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_64 : k231 64 = 133 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_65 : k231 65 = 133 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_66 : k231 66 = 134 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_67 : k231 67 = 134 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_68 : k231 68 = 135 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_69 : k231 69 = 135 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_70 : k231 70 = 135 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_71 : k231 71 = 136 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_72 : k231 72 = 136 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_73 : k231 73 = 137 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_74 : k231 74 = 137 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_75 : k231 75 = 138 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_76 : k231 76 = 138 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_77 : k231 77 = 139 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_78 : k231 78 = 139 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_79 : k231 79 = 139 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_80 : k231 80 = 140 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_81 : k231 81 = 140 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_82 : k231 82 = 141 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_83 : k231 83 = 141 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_84 : k231 84 = 141 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_85 : k231 85 = 142 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_86 : k231 86 = 142 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_87 : k231 87 = 142 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_88 : k231 88 = 143 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_89 : k231 89 = 143 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_90 : k231 90 = 143 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_91 : k231 91 = 144 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_92 : k231 92 = 144 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_93 : k231 93 = 145 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_94 : k231 94 = 145 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_95 : k231 95 = 145 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_96 : k231 96 = 146 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_97 : k231 97 = 146 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_98 : k231 98 = 146 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_99 : k231 99 = 147 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_100 : k231 100 = 147 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_101 : k231 101 = 147 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_102 : k231 102 = 147 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_103 : k231 103 = 148 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_104 : k231 104 = 148 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_105 : k231 105 = 148 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_106 : k231 106 = 149 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_107 : k231 107 = 149 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_108 : k231 108 = 149 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_109 : k231 109 = 150 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_110 : k231 110 = 150 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_111 : k231 111 = 150 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_112 : k231 112 = 150 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_113 : k231 113 = 151 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_114 : k231 114 = 151 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_115 : k231 115 = 151 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_116 : k231 116 = 152 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_117 : k231 117 = 152 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_118 : k231 118 = 152 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_119 : k231 119 = 152 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_120 : k231 120 = 153 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_121 : k231 121 = 153 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_122 : k231 122 = 153 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_123 : k231 123 = 153 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_124 : k231 124 = 154 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_125 : k231 125 = 154 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_126 : k231 126 = 154 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_127 : k231 127 = 155 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k231_eq_128 : k231 128 = 155 := by
  norm_num [k231, k231Raw, expGridThirtySecond231, expStep231, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]

/-! ## 2. The correlated pair box with `logI231` -/

/-- Real-exponent box `-(σ+1)·L` of the integrand `x^{-s-1}`, `L ∈ logPair232 k`. -/
def expReBox232 (si : RatInterval) (k : ℕ) : RatInterval :=
  (si.add RatInterval.one).neg.mul (logPair232 k)

/-- Imaginary-exponent box `-t·L` of the integrand. -/
def expImBox232 (ti : RatInterval) (k : ℕ) : RatInterval :=
  ti.neg.mul (logPair232 k)

/-- Enclosure of `x^{-s-1}` (real and imaginary parts) for `x ∈ [2k+1, 2k+2]`
and `s` in `si × ti`, via `expAll208` and the `cos`/`sin` Lipschitz boxes. -/
def integrandBox232 (si ti : RatInterval) (k : ℕ) : RatInterval × RatInterval :=
  ((RatInterval.expAll208 (expReBox232 si k)).mul
      (RatInterval.cosRatLip (expImBox232 ti k) 10),
    (RatInterval.expAll208 (expReBox232 si k)).mul
      (RatInterval.sinRatLip (expImBox232 ti k) 10))

/-- The integral box over the unit interval `[2k+1, 2k+2]` (length `1`, so the
integral box is the integrand box itself). -/
def integralBox232 (si ti : RatInterval) (k : ℕ) : RatInterval × RatInterval :=
  integrandBox232 si ti k

/-- **Membership for the integrand box:** for `x > 0` with
`log x ∈ logPair232 k` and `s ∈ si × ti`, the box encloses `x^{-s-1}`. -/
theorem mem_integrandBox232 {si ti : RatInterval} {s : ℂ} {x : ℝ} {k : ℕ}
    (hx : 0 < x) (hσ : si.Mem s.re) (ht : ti.Mem s.im)
    (hlog : (logPair232 k).Mem (Real.log x)) :
    (integrandBox232 si ti k).1.Mem (((x : ℂ)) ^ (-s - 1)).re ∧
      (integrandBox232 si ti k).2.Mem (((x : ℂ)) ^ (-s - 1)).im := by
  have hU : (expReBox232 si k).Mem (-(s.re + 1) * Real.log x) :=
    RatInterval.mem_mul
      (RatInterval.mem_neg (RatInterval.mem_add hσ RatInterval.mem_one)) hlog
  have hV : (expImBox232 ti k).Mem (-s.im * Real.log x) :=
    RatInterval.mem_mul (RatInterval.mem_neg ht) hlog
  have hce := RatInterval.cexp_mem_cexpAll208 hU hV
  have hform : ((x : ℂ)) ^ (-s - 1) =
      Complex.exp (((-(s.re + 1) * Real.log x : ℝ) : ℂ) +
        ((-s.im * Real.log x : ℝ) : ℂ) * Complex.I) := by
    have h := cpow_real_eq_exp208 hx (s + 1)
    rw [show (-s - 1) = -(s + 1) by ring]
    simpa using h
  rw [hform]
  exact hce

/-- **The correlated pair box (Phase 232 version):** `s · ∫_{2k+1}^{2k+2}
x^{-s-1} dx` enclosed by multiplying the `s`-box with the integral box:
`Re = σ·Jre - t·Jim`, `Im = σ·Jim + t·Jre`, with the computable
`logPair232` (hence `logI231`, width `1/32`) in place of Phase 215's
`logPair215`. -/
def pairBox232 (si ti : RatInterval) (k : ℕ) : RatInterval × RatInterval :=
  ((si.mul (integralBox232 si ti k).1).sub (ti.mul (integralBox232 si ti k).2),
    (si.mul (integralBox232 si ti k).2).add (ti.mul (integralBox232 si ti k).1))

/-- **Membership for the correlated pair box:** for `k < 64`, `1/2 ≤ si.lo`
(hence `0 < Re s`), and `s ∈ si × ti`, `pairBox232 si ti k` encloses the
paired eta term `(2k+1)^{-s} - (2k+2)^{-s}`.  Adapted from
`mem_pairBox215`. -/
theorem mem_pairBox232 (si ti : RatInterval) (h1 : (1 / 2 : ℚ) ≤ si.lo)
    (s : ℂ) (hσ : si.Mem s.re) (ht : ti.Mem s.im) {k : ℕ} (hk : k < 64) :
    (pairBox232 si ti k).1.Mem (etaPair203 s k).re ∧
      (pairBox232 si ti k).2.Mem (etaPair203 s k).im := by
  have hσpos : (0 : ℝ) < s.re := by
    have h2 : ((1 / 2 : ℚ) : ℝ) ≤ ((si.lo : ℚ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith [hσ.1, h2]
  set a : ℝ := (((2 * k + 1 : ℕ)) : ℝ) with ha_def
  set b : ℝ := (((2 * k + 2 : ℕ)) : ℝ) with hb_def
  have hab : a ≤ b := by
    rw [ha_def, hb_def]
    exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2)
  have hlen : b - a = 1 := by
    rw [ha_def, hb_def]
    push_cast
    ring
  have hcont : ContinuousOn (fun x : ℝ => ((x : ℂ)) ^ (-s - 1)) (Set.Icc a b) := by
    have h := continuousOn_cpow208 (s := s) (a := a) (by
      rw [ha_def]; exact_mod_cast (by omega : 0 < 2 * k + 1))
    have hb2 : b = a + 1 := by
      rw [ha_def, hb_def]; push_cast; ring
    rw [hb2]
    exact h
  have hInt : IntervalIntegrable (fun x : ℝ => ((x : ℂ)) ^ (-s - 1)) volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hIntRe : IntervalIntegrable (fun x : ℝ => (((x : ℂ)) ^ (-s - 1)).re) volume a b :=
    (Complex.continuous_re.comp_continuousOn hcont).intervalIntegrable_of_Icc hab
  have hIntIm : IntervalIntegrable (fun x : ℝ => (((x : ℂ)) ^ (-s - 1)).im) volume a b :=
    (Complex.continuous_im.comp_continuousOn hcont).intervalIntegrable_of_Icc hab
  have hmemInt : ∀ x ∈ Set.Icc a b,
      (integrandBox232 si ti k).1.Mem (((x : ℂ)) ^ (-s - 1)).re ∧
        (integrandBox232 si ti k).2.Mem (((x : ℂ)) ^ (-s - 1)).im := by
    intro x hx
    have hxpos : 0 < x := by
      have h1 : (0 : ℝ) < a := by
        rw [ha_def]; exact_mod_cast (by omega : 0 < 2 * k + 1)
      linarith [hx.1]
    have hlog : (logPair232 k).Mem (Real.log x) :=
      mem_logPair232 hk hx.1 hx.2
    exact mem_integrandBox232 hxpos hσ ht hlog
  have hJre : (integralBox232 si ti k).1.Mem ((∫ x in a..b, ((x : ℂ)) ^ (-s - 1)).re) := by
    have hre : (∫ x in a..b, ((x : ℂ)) ^ (-s - 1)).re =
        ∫ x in a..b, (((x : ℂ)) ^ (-s - 1)).re := by
      simpa using (intervalIntegral.intervalIntegral_re hInt).symm
    rw [hre]
    exact mem_intervalIntegral208 hab hIntRe (fun x hx => (hmemInt x hx).1) hlen
  have hJim : (integralBox232 si ti k).2.Mem ((∫ x in a..b, ((x : ℂ)) ^ (-s - 1)).im) := by
    have him : (∫ x in a..b, ((x : ℂ)) ^ (-s - 1)).im =
        ∫ x in a..b, (((x : ℂ)) ^ (-s - 1)).im := by
      simpa using (intervalIntegral.intervalIntegral_im hInt).symm
    rw [him]
    exact mem_intervalIntegral208 hab hIntIm (fun x hx => (hmemInt x hx).2) hlen
  have hform := etaPair_eq_s_mul_integral208 s hσpos k
  constructor
  · have hre : (etaPair203 s k).re =
        s.re * (∫ x in a..b, ((x : ℂ)) ^ (-s - 1)).re -
          s.im * (∫ x in a..b, ((x : ℂ)) ^ (-s - 1)).im := by
      rw [hform, Complex.mul_re]
    rw [hre]
    exact RatInterval.mem_sub (RatInterval.mem_mul hσ hJre) (RatInterval.mem_mul ht hJim)
  · have him : (etaPair203 s k).im =
        s.re * (∫ x in a..b, ((x : ℂ)) ^ (-s - 1)).im +
          s.im * (∫ x in a..b, ((x : ℂ)) ^ (-s - 1)).re := by
      rw [hform, Complex.mul_im]
    rw [him]
    exact RatInterval.mem_add (RatInterval.mem_mul hσ hJim) (RatInterval.mem_mul ht hJre)

/-- Real part of the correlated partial-sum box over `K` pairs. -/
def partialReal232 (si ti : RatInterval) (K : ℕ) : RatInterval :=
  RatInterval.sumRange206 (fun k => (pairBox232 si ti k).1) K

/-- Imaginary part of the correlated partial-sum box over `K` pairs. -/
def partialIm232 (si ti : RatInterval) (K : ℕ) : RatInterval :=
  RatInterval.sumRange206 (fun k => (pairBox232 si ti k).2) K

/-- **Membership for the correlated partial sum** for `K ≤ 64`. -/
theorem mem_partial232 (si ti : RatInterval) (h1 : (1 / 2 : ℚ) ≤ si.lo)
    (s : ℂ) (hσ : si.Mem s.re) (ht : ti.Mem s.im) (K : ℕ) (hK : K ≤ 64) :
    (partialReal232 si ti K).Mem (∑ k ∈ Finset.range K, (etaPair203 s k).re) ∧
      (partialIm232 si ti K).Mem (∑ k ∈ Finset.range K, (etaPair203 s k).im) :=
  ⟨RatInterval.mem_sumRange206 _ _ K
      fun k hk => (mem_pairBox232 si ti h1 s hσ ht (by omega)).1,
    RatInterval.mem_sumRange206 _ _ K
      fun k hk => (mem_pairBox232 si ti h1 s hσ ht (by omega)).2⟩

/-! ## 3. Chunk infrastructure: splitting `sumRange206` lower endpoints -/

/-- Successor step for the lower endpoint of `sumRange206`. -/
theorem sumRange206_s232_succ_lo (f : ℕ → RatInterval) (N : ℕ) :
    (RatInterval.sumRange206 f (N + 1)).lo =
      (RatInterval.sumRange206 f N).lo + (f N).lo := rfl

/-- Empty-sum lower endpoint: `(sumRange206 f 0).lo = 0`. -/
theorem sumRange206_s232_zero_lo (f : ℕ → RatInterval) :
    (RatInterval.sumRange206 f 0).lo = 0 := rfl

/-- **Splitting lemma:** the lower endpoint of `sumRange206 f (m + n)`
is the lower endpoint of the length-`m` prefix plus the lower endpoint
of the length-`n` shifted chunk. -/
theorem sumRange206_lo_add232 (f : ℕ → RatInterval) (m n : ℕ) :
    (RatInterval.sumRange206 f (m + n)).lo =
      (RatInterval.sumRange206 f m).lo +
        (RatInterval.sumRange206 (fun i => f (m + i)) n).lo := by
  induction n with
  | zero =>
      simp [sumRange206_s232_zero_lo]
  | succ n ih =>
      have e1 : m + (n + 1) = (m + n) + 1 := by omega
      rw [e1, sumRange206_s232_succ_lo, sumRange206_s232_succ_lo
        (fun i => f (m + i)) n, ih]
      ring

/-- **Eight-chunk iteration:** the lower endpoint of `sumRange206 f (8*c)`
is the sum of the `c` chunk lower endpoints of length `8`. -/
theorem sumRange206_lo_chunk8_232 (f : ℕ → RatInterval) :
    ∀ c : ℕ, (RatInterval.sumRange206 f (8 * c)).lo =
      ∑ i ∈ Finset.range c,
        (RatInterval.sumRange206 (fun j => f (8 * i + j)) 8).lo := by
  intro c
  induction c with
  | zero => simp [sumRange206_s232_zero_lo]
  | succ c ih =>
      rw [Finset.sum_range_succ, ← ih]
      have e : 8 * (c + 1) = 8 * c + 8 := by ring
      rw [e, sumRange206_lo_add232]

/-- One chunk of eight consecutive correlated pair boxes (real part),
starting at pair `start`. -/
def chunkReal232 (si ti : RatInterval) (start : ℕ) : RatInterval :=
  RatInterval.sumRange206 (fun i => (pairBox232 si ti (start + i)).1) 8

/-- The `K = 64` partial real lower endpoint is the sum of the eight
chunk lower endpoints. -/
theorem partialReal232_lo_eq_chunks232 (si ti : RatInterval) :
    (partialReal232 si ti 64).lo =
      (chunkReal232 si ti 0).lo + (chunkReal232 si ti 8).lo +
        (chunkReal232 si ti 16).lo + (chunkReal232 si ti 24).lo +
        (chunkReal232 si ti 32).lo + (chunkReal232 si ti 40).lo +
        (chunkReal232 si ti 48).lo + (chunkReal232 si ti 56).lo := by
  have h := sumRange206_lo_chunk8_232 (fun k => (pairBox232 si ti k).1) 8
  simp only [Finset.sum_range_succ, chunkReal232, partialReal232] at h ⊢
  norm_num at h ⊢
  linarith [h]

/-- Helper: from a lower bound `c + t` on the partial-enclosure real lower
endpoint and a tail bound `t`, conclude `c ≤ ‖η(s)‖` on `si × ti`
(Phase 232 version of `eta_norm_ge215_of_partial`). -/
theorem eta_norm_ge232_of_partial (si ti : RatInterval) (h1 : (1 / 2 : ℚ) ≤ si.lo)
    (s : ℂ) (hσ : si.Mem s.re) (ht : ti.Mem s.im) {c t : ℝ}
    (hlo : c + t ≤ ((partialReal232 si ti 64).lo : ℝ))
    (htail : ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ t) :
    c ≤ ‖dirichletEta s‖ := by
  have hpart := (mem_partial232 si ti h1 s hσ ht 64 (by norm_num)).1
  have htailre : |(dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k).re| ≤ t :=
    (Complex.abs_re_le_norm _).trans htail
  have hre : (dirichletEta s).re
      = (∑ k ∈ Finset.range 64, (etaPair203 s k).re)
        + (dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k).re := by
    rw [← re_sum206, ← Complex.add_re]
    ring_nf
  calc c ≤ ((partialReal232 si ti 64).lo : ℝ) - t := by linarith [hlo]
    _ ≤ (∑ k ∈ Finset.range 64, (etaPair203 s k).re) - t := by linarith [hpart.1]
    _ ≤ (dirichletEta s).re := by
        have h2 := (abs_le.mp htailre).1
        linarith [hre, h2]
    _ ≤ |(dirichletEta s).re| := le_abs_self _
    _ ≤ ‖dirichletEta s‖ := Complex.abs_re_le_norm _

/-! ## 4. The three boxes -/

/-- σ-box of all three boxes (`si31`): `[63/64, 1]`. -/
def boxS232 : RatInterval := ⟨63 / 64, 1, by norm_num⟩

/-- t-box of box 1 (`tj_72`): `[9/8, 73/64]`. -/
def boxT232_1 : RatInterval := ⟨9 / 8, 73 / 64, by norm_num⟩

/-- t-box of box 2 (`tj_73`): `[73/64, 37/32]`. -/
def boxT232_2 : RatInterval := ⟨73 / 64, 37 / 32, by norm_num⟩

/-- t-box of box 3 (`tj_74`): `[37/32, 75/64]`. -/
def boxT232_3 : RatInterval := ⟨37 / 32, 75 / 64, by norm_num⟩

theorem boxS232_lo : ((boxS232.lo : ℚ) : ℝ) = (63 / 64 : ℝ) := by norm_num [boxS232]
theorem boxS232_hi : ((boxS232.hi : ℚ) : ℝ) = (1 : ℝ) := by norm_num [boxS232]
theorem boxT232_1_lo : ((boxT232_1.lo : ℚ) : ℝ) = (9 / 8 : ℝ) := by norm_num [boxT232_1]
theorem boxT232_1_hi : ((boxT232_1.hi : ℚ) : ℝ) = (73 / 64 : ℝ) := by norm_num [boxT232_1]
theorem boxT232_2_lo : ((boxT232_2.lo : ℚ) : ℝ) = (73 / 64 : ℝ) := by norm_num [boxT232_2]
theorem boxT232_2_hi : ((boxT232_2.hi : ℚ) : ℝ) = (37 / 32 : ℝ) := by norm_num [boxT232_2]
theorem boxT232_3_lo : ((boxT232_3.lo : ℚ) : ℝ) = (37 / 32 : ℝ) := by norm_num [boxT232_3]
theorem boxT232_3_hi : ((boxT232_3.hi : ℚ) : ℝ) = (75 / 64 : ℝ) := by norm_num [boxT232_3]

/-! ## 5. Chunk certificates: eight pairs at a time -/

/- Each lemma below is a separate exact-rational `norm_num` proof on
   eight pairs only, with only the sixteen `k231_eq_*` values for the
   indices the chunk's log hulls need (in the Phase 217 pattern, with
   `chunkReal232`).  Bounds are the exact chunk lower endpoints
   floored to `/1000` (from the exact `Fraction` screening mirror). -/

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box 1, chunk 0 (pairs 0–7):**
real-part lower endpoint of this eight-pair chunk on `boxS232 × boxT232_1` is at
least `(129 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk232_1_0 :
    (129 / 1000 : ℚ) ≤ (chunkReal232 boxS232 boxT232_1 0).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal232, pairBox232,
    integralBox232, integrandBox232, expReBox232, expImBox232, logPair232_lo,
    logPair232_hi, logI231_lo, logI231_hi,
    k231_eq_1, k231_eq_2, k231_eq_3, k231_eq_4, k231_eq_5, k231_eq_6, k231_eq_7, k231_eq_8, k231_eq_9, k231_eq_10, k231_eq_11, k231_eq_12, k231_eq_13, k231_eq_14, k231_eq_15, k231_eq_16,
    boxS232, boxT232_1, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box 1, chunk 1 (pairs 8–15):**
real-part lower endpoint of this eight-pair chunk on `boxS232 × boxT232_1` is at
least `(-1 / 40 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk232_1_1 :
    (-1 / 40 : ℚ) ≤ (chunkReal232 boxS232 boxT232_1 8).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal232, pairBox232,
    integralBox232, integrandBox232, expReBox232, expImBox232, logPair232_lo,
    logPair232_hi, logI231_lo, logI231_hi,
    k231_eq_17, k231_eq_18, k231_eq_19, k231_eq_20, k231_eq_21, k231_eq_22, k231_eq_23, k231_eq_24, k231_eq_25, k231_eq_26, k231_eq_27, k231_eq_28, k231_eq_29, k231_eq_30, k231_eq_31, k231_eq_32,
    boxS232, boxT232_1, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box 1, chunk 2 (pairs 16–23):**
real-part lower endpoint of this eight-pair chunk on `boxS232 × boxT232_1` is at
least `(-1 / 100 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk232_1_2 :
    (-1 / 100 : ℚ) ≤ (chunkReal232 boxS232 boxT232_1 16).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal232, pairBox232,
    integralBox232, integrandBox232, expReBox232, expImBox232, logPair232_lo,
    logPair232_hi, logI231_lo, logI231_hi,
    k231_eq_33, k231_eq_34, k231_eq_35, k231_eq_36, k231_eq_37, k231_eq_38, k231_eq_39, k231_eq_40, k231_eq_41, k231_eq_42, k231_eq_43, k231_eq_44, k231_eq_45, k231_eq_46, k231_eq_47, k231_eq_48,
    boxS232, boxT232_1, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box 1, chunk 3 (pairs 24–31):**
real-part lower endpoint of this eight-pair chunk on `boxS232 × boxT232_1` is at
least `(-1 / 250 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk232_1_3 :
    (-1 / 250 : ℚ) ≤ (chunkReal232 boxS232 boxT232_1 24).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal232, pairBox232,
    integralBox232, integrandBox232, expReBox232, expImBox232, logPair232_lo,
    logPair232_hi, logI231_lo, logI231_hi,
    k231_eq_49, k231_eq_50, k231_eq_51, k231_eq_52, k231_eq_53, k231_eq_54, k231_eq_55, k231_eq_56, k231_eq_57, k231_eq_58, k231_eq_59, k231_eq_60, k231_eq_61, k231_eq_62, k231_eq_63, k231_eq_64,
    boxS232, boxT232_1, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box 1, chunk 4 (pairs 32–39):**
real-part lower endpoint of this eight-pair chunk on `boxS232 × boxT232_1` is at
least `(-1 / 500 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk232_1_4 :
    (-1 / 500 : ℚ) ≤ (chunkReal232 boxS232 boxT232_1 32).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal232, pairBox232,
    integralBox232, integrandBox232, expReBox232, expImBox232, logPair232_lo,
    logPair232_hi, logI231_lo, logI231_hi,
    k231_eq_65, k231_eq_66, k231_eq_67, k231_eq_68, k231_eq_69, k231_eq_70, k231_eq_71, k231_eq_72, k231_eq_73, k231_eq_74, k231_eq_75, k231_eq_76, k231_eq_77, k231_eq_78, k231_eq_79, k231_eq_80,
    boxS232, boxT232_1, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box 1, chunk 5 (pairs 40–47):**
real-part lower endpoint of this eight-pair chunk on `boxS232 × boxT232_1` is at
least `(-1 / 500 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk232_1_5 :
    (-1 / 500 : ℚ) ≤ (chunkReal232 boxS232 boxT232_1 40).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal232, pairBox232,
    integralBox232, integrandBox232, expReBox232, expImBox232, logPair232_lo,
    logPair232_hi, logI231_lo, logI231_hi,
    k231_eq_81, k231_eq_82, k231_eq_83, k231_eq_84, k231_eq_85, k231_eq_86, k231_eq_87, k231_eq_88, k231_eq_89, k231_eq_90, k231_eq_91, k231_eq_92, k231_eq_93, k231_eq_94, k231_eq_95, k231_eq_96,
    boxS232, boxT232_1, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box 1, chunk 6 (pairs 48–55):**
real-part lower endpoint of this eight-pair chunk on `boxS232 × boxT232_1` is at
least `(-1 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk232_1_6 :
    (-1 / 1000 : ℚ) ≤ (chunkReal232 boxS232 boxT232_1 48).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal232, pairBox232,
    integralBox232, integrandBox232, expReBox232, expImBox232, logPair232_lo,
    logPair232_hi, logI231_lo, logI231_hi,
    k231_eq_97, k231_eq_98, k231_eq_99, k231_eq_100, k231_eq_101, k231_eq_102, k231_eq_103, k231_eq_104, k231_eq_105, k231_eq_106, k231_eq_107, k231_eq_108, k231_eq_109, k231_eq_110, k231_eq_111, k231_eq_112,
    boxS232, boxT232_1, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box 1, chunk 7 (pairs 56–63):**
real-part lower endpoint of this eight-pair chunk on `boxS232 × boxT232_1` is at
least `(-1 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk232_1_7 :
    (-1 / 1000 : ℚ) ≤ (chunkReal232 boxS232 boxT232_1 56).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal232, pairBox232,
    integralBox232, integrandBox232, expReBox232, expImBox232, logPair232_lo,
    logPair232_hi, logI231_lo, logI231_hi,
    k231_eq_113, k231_eq_114, k231_eq_115, k231_eq_116, k231_eq_117, k231_eq_118, k231_eq_119, k231_eq_120, k231_eq_121, k231_eq_122, k231_eq_123, k231_eq_124, k231_eq_125, k231_eq_126, k231_eq_127, k231_eq_128,
    boxS232, boxT232_1, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box 2, chunk 0 (pairs 0–7):**
real-part lower endpoint of this eight-pair chunk on `boxS232 × boxT232_2` is at
least `(61 / 500 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk232_2_0 :
    (61 / 500 : ℚ) ≤ (chunkReal232 boxS232 boxT232_2 0).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal232, pairBox232,
    integralBox232, integrandBox232, expReBox232, expImBox232, logPair232_lo,
    logPair232_hi, logI231_lo, logI231_hi,
    k231_eq_1, k231_eq_2, k231_eq_3, k231_eq_4, k231_eq_5, k231_eq_6, k231_eq_7, k231_eq_8, k231_eq_9, k231_eq_10, k231_eq_11, k231_eq_12, k231_eq_13, k231_eq_14, k231_eq_15, k231_eq_16,
    boxS232, boxT232_2, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box 2, chunk 1 (pairs 8–15):**
real-part lower endpoint of this eight-pair chunk on `boxS232 × boxT232_2` is at
least `(-1 / 40 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk232_2_1 :
    (-1 / 40 : ℚ) ≤ (chunkReal232 boxS232 boxT232_2 8).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal232, pairBox232,
    integralBox232, integrandBox232, expReBox232, expImBox232, logPair232_lo,
    logPair232_hi, logI231_lo, logI231_hi,
    k231_eq_17, k231_eq_18, k231_eq_19, k231_eq_20, k231_eq_21, k231_eq_22, k231_eq_23, k231_eq_24, k231_eq_25, k231_eq_26, k231_eq_27, k231_eq_28, k231_eq_29, k231_eq_30, k231_eq_31, k231_eq_32,
    boxS232, boxT232_2, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box 2, chunk 2 (pairs 16–23):**
real-part lower endpoint of this eight-pair chunk on `boxS232 × boxT232_2` is at
least `(-1 / 100 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk232_2_2 :
    (-1 / 100 : ℚ) ≤ (chunkReal232 boxS232 boxT232_2 16).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal232, pairBox232,
    integralBox232, integrandBox232, expReBox232, expImBox232, logPair232_lo,
    logPair232_hi, logI231_lo, logI231_hi,
    k231_eq_33, k231_eq_34, k231_eq_35, k231_eq_36, k231_eq_37, k231_eq_38, k231_eq_39, k231_eq_40, k231_eq_41, k231_eq_42, k231_eq_43, k231_eq_44, k231_eq_45, k231_eq_46, k231_eq_47, k231_eq_48,
    boxS232, boxT232_2, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box 2, chunk 3 (pairs 24–31):**
real-part lower endpoint of this eight-pair chunk on `boxS232 × boxT232_2` is at
least `(-1 / 250 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk232_2_3 :
    (-1 / 250 : ℚ) ≤ (chunkReal232 boxS232 boxT232_2 24).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal232, pairBox232,
    integralBox232, integrandBox232, expReBox232, expImBox232, logPair232_lo,
    logPair232_hi, logI231_lo, logI231_hi,
    k231_eq_49, k231_eq_50, k231_eq_51, k231_eq_52, k231_eq_53, k231_eq_54, k231_eq_55, k231_eq_56, k231_eq_57, k231_eq_58, k231_eq_59, k231_eq_60, k231_eq_61, k231_eq_62, k231_eq_63, k231_eq_64,
    boxS232, boxT232_2, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box 2, chunk 4 (pairs 32–39):**
real-part lower endpoint of this eight-pair chunk on `boxS232 × boxT232_2` is at
least `(-1 / 500 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk232_2_4 :
    (-1 / 500 : ℚ) ≤ (chunkReal232 boxS232 boxT232_2 32).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal232, pairBox232,
    integralBox232, integrandBox232, expReBox232, expImBox232, logPair232_lo,
    logPair232_hi, logI231_lo, logI231_hi,
    k231_eq_65, k231_eq_66, k231_eq_67, k231_eq_68, k231_eq_69, k231_eq_70, k231_eq_71, k231_eq_72, k231_eq_73, k231_eq_74, k231_eq_75, k231_eq_76, k231_eq_77, k231_eq_78, k231_eq_79, k231_eq_80,
    boxS232, boxT232_2, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box 2, chunk 5 (pairs 40–47):**
real-part lower endpoint of this eight-pair chunk on `boxS232 × boxT232_2` is at
least `(-1 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk232_2_5 :
    (-1 / 1000 : ℚ) ≤ (chunkReal232 boxS232 boxT232_2 40).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal232, pairBox232,
    integralBox232, integrandBox232, expReBox232, expImBox232, logPair232_lo,
    logPair232_hi, logI231_lo, logI231_hi,
    k231_eq_81, k231_eq_82, k231_eq_83, k231_eq_84, k231_eq_85, k231_eq_86, k231_eq_87, k231_eq_88, k231_eq_89, k231_eq_90, k231_eq_91, k231_eq_92, k231_eq_93, k231_eq_94, k231_eq_95, k231_eq_96,
    boxS232, boxT232_2, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box 2, chunk 6 (pairs 48–55):**
real-part lower endpoint of this eight-pair chunk on `boxS232 × boxT232_2` is at
least `(-1 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk232_2_6 :
    (-1 / 1000 : ℚ) ≤ (chunkReal232 boxS232 boxT232_2 48).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal232, pairBox232,
    integralBox232, integrandBox232, expReBox232, expImBox232, logPair232_lo,
    logPair232_hi, logI231_lo, logI231_hi,
    k231_eq_97, k231_eq_98, k231_eq_99, k231_eq_100, k231_eq_101, k231_eq_102, k231_eq_103, k231_eq_104, k231_eq_105, k231_eq_106, k231_eq_107, k231_eq_108, k231_eq_109, k231_eq_110, k231_eq_111, k231_eq_112,
    boxS232, boxT232_2, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box 2, chunk 7 (pairs 56–63):**
real-part lower endpoint of this eight-pair chunk on `boxS232 × boxT232_2` is at
least `(-1 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk232_2_7 :
    (-1 / 1000 : ℚ) ≤ (chunkReal232 boxS232 boxT232_2 56).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal232, pairBox232,
    integralBox232, integrandBox232, expReBox232, expImBox232, logPair232_lo,
    logPair232_hi, logI231_lo, logI231_hi,
    k231_eq_113, k231_eq_114, k231_eq_115, k231_eq_116, k231_eq_117, k231_eq_118, k231_eq_119, k231_eq_120, k231_eq_121, k231_eq_122, k231_eq_123, k231_eq_124, k231_eq_125, k231_eq_126, k231_eq_127, k231_eq_128,
    boxS232, boxT232_2, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box 3, chunk 0 (pairs 0–7):**
real-part lower endpoint of this eight-pair chunk on `boxS232 × boxT232_3` is at
least `(57 / 500 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk232_3_0 :
    (57 / 500 : ℚ) ≤ (chunkReal232 boxS232 boxT232_3 0).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal232, pairBox232,
    integralBox232, integrandBox232, expReBox232, expImBox232, logPair232_lo,
    logPair232_hi, logI231_lo, logI231_hi,
    k231_eq_1, k231_eq_2, k231_eq_3, k231_eq_4, k231_eq_5, k231_eq_6, k231_eq_7, k231_eq_8, k231_eq_9, k231_eq_10, k231_eq_11, k231_eq_12, k231_eq_13, k231_eq_14, k231_eq_15, k231_eq_16,
    boxS232, boxT232_3, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box 3, chunk 1 (pairs 8–15):**
real-part lower endpoint of this eight-pair chunk on `boxS232 × boxT232_3` is at
least `(-13 / 500 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk232_3_1 :
    (-13 / 500 : ℚ) ≤ (chunkReal232 boxS232 boxT232_3 8).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal232, pairBox232,
    integralBox232, integrandBox232, expReBox232, expImBox232, logPair232_lo,
    logPair232_hi, logI231_lo, logI231_hi,
    k231_eq_17, k231_eq_18, k231_eq_19, k231_eq_20, k231_eq_21, k231_eq_22, k231_eq_23, k231_eq_24, k231_eq_25, k231_eq_26, k231_eq_27, k231_eq_28, k231_eq_29, k231_eq_30, k231_eq_31, k231_eq_32,
    boxS232, boxT232_3, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box 3, chunk 2 (pairs 16–23):**
real-part lower endpoint of this eight-pair chunk on `boxS232 × boxT232_3` is at
least `(-1 / 100 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk232_3_2 :
    (-1 / 100 : ℚ) ≤ (chunkReal232 boxS232 boxT232_3 16).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal232, pairBox232,
    integralBox232, integrandBox232, expReBox232, expImBox232, logPair232_lo,
    logPair232_hi, logI231_lo, logI231_hi,
    k231_eq_33, k231_eq_34, k231_eq_35, k231_eq_36, k231_eq_37, k231_eq_38, k231_eq_39, k231_eq_40, k231_eq_41, k231_eq_42, k231_eq_43, k231_eq_44, k231_eq_45, k231_eq_46, k231_eq_47, k231_eq_48,
    boxS232, boxT232_3, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box 3, chunk 3 (pairs 24–31):**
real-part lower endpoint of this eight-pair chunk on `boxS232 × boxT232_3` is at
least `(-1 / 250 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk232_3_3 :
    (-1 / 250 : ℚ) ≤ (chunkReal232 boxS232 boxT232_3 24).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal232, pairBox232,
    integralBox232, integrandBox232, expReBox232, expImBox232, logPair232_lo,
    logPair232_hi, logI231_lo, logI231_hi,
    k231_eq_49, k231_eq_50, k231_eq_51, k231_eq_52, k231_eq_53, k231_eq_54, k231_eq_55, k231_eq_56, k231_eq_57, k231_eq_58, k231_eq_59, k231_eq_60, k231_eq_61, k231_eq_62, k231_eq_63, k231_eq_64,
    boxS232, boxT232_3, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box 3, chunk 4 (pairs 32–39):**
real-part lower endpoint of this eight-pair chunk on `boxS232 × boxT232_3` is at
least `(-1 / 500 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk232_3_4 :
    (-1 / 500 : ℚ) ≤ (chunkReal232 boxS232 boxT232_3 32).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal232, pairBox232,
    integralBox232, integrandBox232, expReBox232, expImBox232, logPair232_lo,
    logPair232_hi, logI231_lo, logI231_hi,
    k231_eq_65, k231_eq_66, k231_eq_67, k231_eq_68, k231_eq_69, k231_eq_70, k231_eq_71, k231_eq_72, k231_eq_73, k231_eq_74, k231_eq_75, k231_eq_76, k231_eq_77, k231_eq_78, k231_eq_79, k231_eq_80,
    boxS232, boxT232_3, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box 3, chunk 5 (pairs 40–47):**
real-part lower endpoint of this eight-pair chunk on `boxS232 × boxT232_3` is at
least `(-1 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk232_3_5 :
    (-1 / 1000 : ℚ) ≤ (chunkReal232 boxS232 boxT232_3 40).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal232, pairBox232,
    integralBox232, integrandBox232, expReBox232, expImBox232, logPair232_lo,
    logPair232_hi, logI231_lo, logI231_hi,
    k231_eq_81, k231_eq_82, k231_eq_83, k231_eq_84, k231_eq_85, k231_eq_86, k231_eq_87, k231_eq_88, k231_eq_89, k231_eq_90, k231_eq_91, k231_eq_92, k231_eq_93, k231_eq_94, k231_eq_95, k231_eq_96,
    boxS232, boxT232_3, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box 3, chunk 6 (pairs 48–55):**
real-part lower endpoint of this eight-pair chunk on `boxS232 × boxT232_3` is at
least `(-1 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk232_3_6 :
    (-1 / 1000 : ℚ) ≤ (chunkReal232 boxS232 boxT232_3 48).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal232, pairBox232,
    integralBox232, integrandBox232, expReBox232, expImBox232, logPair232_lo,
    logPair232_hi, logI231_lo, logI231_hi,
    k231_eq_97, k231_eq_98, k231_eq_99, k231_eq_100, k231_eq_101, k231_eq_102, k231_eq_103, k231_eq_104, k231_eq_105, k231_eq_106, k231_eq_107, k231_eq_108, k231_eq_109, k231_eq_110, k231_eq_111, k231_eq_112,
    boxS232, boxT232_3, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box 3, chunk 7 (pairs 56–63):**
real-part lower endpoint of this eight-pair chunk on `boxS232 × boxT232_3` is at
least `(-1 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk232_3_7 :
    (-1 / 1000 : ℚ) ≤ (chunkReal232 boxS232 boxT232_3 56).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal232, pairBox232,
    integralBox232, integrandBox232, expReBox232, expImBox232, logPair232_lo,
    logPair232_hi, logI231_lo, logI231_hi,
    k231_eq_113, k231_eq_114, k231_eq_115, k231_eq_116, k231_eq_117, k231_eq_118, k231_eq_119, k231_eq_120, k231_eq_121, k231_eq_122, k231_eq_123, k231_eq_124, k231_eq_125, k231_eq_126, k231_eq_127, k231_eq_128,
    boxS232, boxT232_3, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

/-! ## 6. Combined `K = 64` partial lower endpoints -/

/-- **Combined partial endpoint, box 1:** at least `(21 / 250 : ℚ)`
(the sum of the eight `/1000`-floored chunk bounds; exact screened
endpoint `≈ 0.089037`). -/
theorem partialReal232_1_lo :
    (21 / 250 : ℚ) ≤ (partialReal232 boxS232 boxT232_1 64).lo := by
  rw [partialReal232_lo_eq_chunks232]
  linarith [chunk232_1_0, chunk232_1_1, chunk232_1_2, chunk232_1_3, chunk232_1_4, chunk232_1_5, chunk232_1_6, chunk232_1_7]

/-- **Combined partial endpoint, box 2:** at least `(39 / 500 : ℚ)`
(the sum of the eight `/1000`-floored chunk bounds; exact screened
endpoint `≈ 0.081320`). -/
theorem partialReal232_2_lo :
    (39 / 500 : ℚ) ≤ (partialReal232 boxS232 boxT232_2 64).lo := by
  rw [partialReal232_lo_eq_chunks232]
  linarith [chunk232_2_0, chunk232_2_1, chunk232_2_2, chunk232_2_3, chunk232_2_4, chunk232_2_5, chunk232_2_6, chunk232_2_7]

/-- **Combined partial endpoint, box 3:** at least `(69 / 1000 : ℚ)`
(the sum of the eight `/1000`-floored chunk bounds; exact screened
endpoint `≈ 0.073568`). -/
theorem partialReal232_3_lo :
    (69 / 1000 : ℚ) ≤ (partialReal232 boxS232 boxT232_3 64).lo := by
  rw [partialReal232_lo_eq_chunks232]
  linarith [chunk232_3_0, chunk232_3_1, chunk232_3_2, chunk232_3_3, chunk232_3_4, chunk232_3_5, chunk232_3_6, chunk232_3_7]

/-! ## 7. Box lower bounds for `‖η(s)‖` -/

/-- **Box 1 certificate (positive, Tier A):** `‖η(s)‖ ≥ 1/50` on
`[63/64, 1] × [9/8, 73/64]`.  Combined chunk endpoint `21/250`
minus the per-box tail for `Re s ≥ 3/4` (`(49/32)·(1/24) = 49/768`,
with `‖s‖ ≤ 49/32`) is `≥ 1/50`.  At the `1/16` table this box
(Phase 217 `tj_72`) screened negative. -/
theorem eta_box232_1 :
    ∀ s : ℂ, (63 / 64 : ℝ) ≤ s.re → s.re ≤ 1 → (9 / 8 : ℝ) ≤ s.im →
      s.im ≤ 73 / 64 → (1 / 50 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht1 ht2
  have hσ : boxS232.Mem s.re := by
    constructor
    · rw [boxS232_lo]; exact hσ1
    · rw [boxS232_hi]; exact hσ2
  have ht : boxT232_1.Mem s.im := by
    constructor
    · rw [boxT232_1_lo]; exact ht1
    · rw [boxT232_1_hi]; exact ht2
  have hR : (((21 / 250 : ℚ)) : ℝ) ≤ ((partialReal232 boxS232 boxT232_1 64).lo : ℝ) := by
    exact_mod_cast partialReal232_1_lo
  norm_num at hR
  have hnorm : ‖s‖ ≤ 49 / 32 :=
    norm_le215_box (by linarith) hσ2 (by linarith) ht2 (by norm_num) (by norm_num)
  have htail : ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ (49 / 768 : ℝ) := by
    calc ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖
        ≤ (49 / 32 : ℝ) * (1 / 24 : ℝ) := tail_le215_threeq (by linarith) hnorm (by norm_num)
      _ = 49 / 768 := by norm_num
  refine eta_norm_ge232_of_partial boxS232 boxT232_1 (by norm_num [boxS232]) s hσ ht
    (c := (1 / 50 : ℝ)) (t := (49 / 768 : ℝ)) ?_ htail
  linarith [hR]

/-- **Box 2 certificate (positive, Tier A):** `‖η(s)‖ ≥ 1/100` on
`[63/64, 1] × [73/64, 37/32]`.  Combined chunk endpoint `39/500`
minus the per-box tail `(49/32)·(1/24) = 49/768` is `≥ 1/100`.
At the `1/16` table this box (Phase 217 `tj_73`) screened negative. -/
theorem eta_box232_2 :
    ∀ s : ℂ, (63 / 64 : ℝ) ≤ s.re → s.re ≤ 1 → (73 / 64 : ℝ) ≤ s.im →
      s.im ≤ 37 / 32 → (1 / 100 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht1 ht2
  have hσ : boxS232.Mem s.re := by
    constructor
    · rw [boxS232_lo]; exact hσ1
    · rw [boxS232_hi]; exact hσ2
  have ht : boxT232_2.Mem s.im := by
    constructor
    · rw [boxT232_2_lo]; exact ht1
    · rw [boxT232_2_hi]; exact ht2
  have hR : (((39 / 500 : ℚ)) : ℝ) ≤ ((partialReal232 boxS232 boxT232_2 64).lo : ℝ) := by
    exact_mod_cast partialReal232_2_lo
  norm_num at hR
  have hnorm : ‖s‖ ≤ 49 / 32 :=
    norm_le215_box (by linarith) hσ2 (by linarith) ht2 (by norm_num) (by norm_num)
  have htail : ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ (49 / 768 : ℝ) := by
    calc ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖
        ≤ (49 / 32 : ℝ) * (1 / 24 : ℝ) := tail_le215_threeq (by linarith) hnorm (by norm_num)
      _ = 49 / 768 := by norm_num
  refine eta_norm_ge232_of_partial boxS232 boxT232_2 (by norm_num [boxS232]) s hσ ht
    (c := (1 / 100 : ℝ)) (t := (49 / 768 : ℝ)) ?_ htail
  linarith [hR]

/-- **Box 3 certificate (positive, Tier A):** `‖η(s)‖ ≥ 1/250` on
`[63/64, 1] × [37/32, 75/64]`.  Combined chunk endpoint `69/1000`
minus the per-box tail for `Re s ≥ 3/4` (`(99/64)·(1/24) = 33/512`,
with `‖s‖ ≤ 99/64`) is `≥ 1/250`.  At the `1/16` table this box
(Phase 217 `tj_74`) screened negative. -/
theorem eta_box232_3 :
    ∀ s : ℂ, (63 / 64 : ℝ) ≤ s.re → s.re ≤ 1 → (37 / 32 : ℝ) ≤ s.im →
      s.im ≤ 75 / 64 → (1 / 250 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht1 ht2
  have hσ : boxS232.Mem s.re := by
    constructor
    · rw [boxS232_lo]; exact hσ1
    · rw [boxS232_hi]; exact hσ2
  have ht : boxT232_3.Mem s.im := by
    constructor
    · rw [boxT232_3_lo]; exact ht1
    · rw [boxT232_3_hi]; exact ht2
  have hR : (((69 / 1000 : ℚ)) : ℝ) ≤ ((partialReal232 boxS232 boxT232_3 64).lo : ℝ) := by
    exact_mod_cast partialReal232_3_lo
  norm_num at hR
  have hnorm : ‖s‖ ≤ 99 / 64 :=
    norm_le215_box (by linarith) hσ2 (by linarith) ht2 (by norm_num) (by norm_num)
  have htail : ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ (33 / 512 : ℝ) := by
    calc ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖
        ≤ (99 / 64 : ℝ) * (1 / 24 : ℝ) := tail_le215_threeq (by linarith) hnorm (by norm_num)
      _ = 33 / 512 := by norm_num
  refine eta_norm_ge232_of_partial boxS232 boxT232_3 (by norm_num [boxS232]) s hσ ht
    (c := (1 / 250 : ℝ)) (t := (33 / 512 : ℝ)) ?_ htail
  linarith [hR]

/-! ## 8. Enclosure instances on the three boxes -/

/-- **The `K = 64` correlated eta enclosure with the `1/32` log table:**
the Phase 232 partial sum over `64` pairs plus the generic `9/22` tail
ball of Phase 215. -/
def enclosure232 (si ti : RatInterval) : RatInterval × RatInterval :=
  ((partialReal232 si ti 64).add tailBall215,
    (partialIm232 si ti 64).add tailBall215)

/-- **Membership for the `K = 64` enclosure:** for `S ⊆ [1/2, 1]`,
`T ⊆ [3/4, 2]` and `s ∈ S × T`, both components of `η(s)` lie in
`enclosure232 S T`. -/
theorem mem_enclosure232 (si ti : RatInterval) (h1 : (1 / 2 : ℚ) ≤ si.lo)
    (hσhi : si.hi ≤ 1) (htlo : (3 / 4 : ℚ) ≤ ti.lo) (hthi : ti.hi ≤ 2)
    (s : ℂ) (hσ : si.Mem s.re) (ht : ti.Mem s.im) :
    (enclosure232 si ti).1.Mem (dirichletEta s).re ∧
      (enclosure232 si ti).2.Mem (dirichletEta s).im := by
  have hσ1R : (1 / 2 : ℝ) ≤ s.re := by
    have h2 : ((1 / 2 : ℚ) : ℝ) ≤ ((si.lo : ℚ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith [hσ.1, h2]
  have hσ2R : s.re ≤ 1 := by
    have h2 : ((si.hi : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) := by exact_mod_cast hσhi
    push_cast at h2
    linarith [hσ.2, h2]
  have ht1R : (3 / 4 : ℝ) ≤ s.im := by
    have h2 : ((3 / 4 : ℚ) : ℝ) ≤ ((ti.lo : ℚ) : ℝ) := by exact_mod_cast htlo
    push_cast at h2
    linarith [ht.1, h2]
  have ht2R : s.im ≤ 2 := by
    have h2 : ((ti.hi : ℚ) : ℝ) ≤ ((2 : ℚ) : ℝ) := by exact_mod_cast hthi
    push_cast at h2
    linarith [ht.2, h2]
  have hpart := mem_partial232 si ti h1 s hσ ht 64 (by norm_num)
  have htail := tail_le215_generic hσ1R hσ2R ht1R ht2R
  have hballre : tailBall215.Mem
      (dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k).re :=
    mem_tailBall215 ((Complex.abs_re_le_norm _).trans htail)
  have hballim : tailBall215.Mem
      (dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k).im :=
    mem_tailBall215 ((Complex.abs_im_le_norm _).trans htail)
  constructor
  · have hre : (dirichletEta s).re
        = (∑ k ∈ Finset.range 64, etaPair203 s k).re
          + (dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k).re := by
      rw [← Complex.add_re]
      ring
    rw [hre, re_sum206]
    exact RatInterval.mem_add hpart.1 hballre
  · have him : (dirichletEta s).im
        = (∑ k ∈ Finset.range 64, etaPair203 s k).im
          + (dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k).im := by
      rw [← Complex.add_im]
      ring
    rw [him, im_sum206]
    exact RatInterval.mem_add hpart.2 hballim

/-- Box 1 enclosure instance (generic `9/22` tail ball). -/
theorem mem_enclosure232_1 (s : ℂ) (hσ1 : (63 / 64 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 1)
    (ht1 : (9 / 8 : ℝ) ≤ s.im) (ht2 : s.im ≤ 73 / 64) :
    (enclosure232 boxS232 boxT232_1).1.Mem (dirichletEta s).re ∧
      (enclosure232 boxS232 boxT232_1).2.Mem (dirichletEta s).im := by
  refine mem_enclosure232 boxS232 boxT232_1 (by norm_num [boxS232])
    (by norm_num [boxS232]) (by norm_num [boxT232_1]) (by norm_num [boxT232_1]) s ?_ ?_
  · constructor
    · rw [boxS232_lo]; exact hσ1
    · rw [boxS232_hi]; exact hσ2
  · constructor
    · rw [boxT232_1_lo]; exact ht1
    · rw [boxT232_1_hi]; exact ht2

/-- Box 2 enclosure instance (generic `9/22` tail ball). -/
theorem mem_enclosure232_2 (s : ℂ) (hσ1 : (63 / 64 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 1)
    (ht1 : (73 / 64 : ℝ) ≤ s.im) (ht2 : s.im ≤ 37 / 32) :
    (enclosure232 boxS232 boxT232_2).1.Mem (dirichletEta s).re ∧
      (enclosure232 boxS232 boxT232_2).2.Mem (dirichletEta s).im := by
  refine mem_enclosure232 boxS232 boxT232_2 (by norm_num [boxS232])
    (by norm_num [boxS232]) (by norm_num [boxT232_2]) (by norm_num [boxT232_2]) s ?_ ?_
  · constructor
    · rw [boxS232_lo]; exact hσ1
    · rw [boxS232_hi]; exact hσ2
  · constructor
    · rw [boxT232_2_lo]; exact ht1
    · rw [boxT232_2_hi]; exact ht2

/-- Box 3 enclosure instance (generic `9/22` tail ball). -/
theorem mem_enclosure232_3 (s : ℂ) (hσ1 : (63 / 64 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 1)
    (ht1 : (37 / 32 : ℝ) ≤ s.im) (ht2 : s.im ≤ 75 / 64) :
    (enclosure232 boxS232 boxT232_3).1.Mem (dirichletEta s).re ∧
      (enclosure232 boxS232 boxT232_3).2.Mem (dirichletEta s).im := by
  refine mem_enclosure232 boxS232 boxT232_3 (by norm_num [boxS232])
    (by norm_num [boxS232]) (by norm_num [boxT232_3]) (by norm_num [boxT232_3]) s ?_ ?_
  · constructor
    · rw [boxS232_lo]; exact hσ1
    · rw [boxS232_hi]; exact hσ2
  · constructor
    · rw [boxT232_3_lo]; exact ht1
    · rw [boxT232_3_hi]; exact ht2

/-! ## 9. Assembly: the union with the minimum constant -/

/-- **Assembly on the union of the three boxes (Tier A):** on
`[63/64, 1] × [9/8, 73/64] ∪ [63/64, 1] × [73/64, 37/32] ∪
[63/64, 1] × [37/32, 75/64]` — i.e. the single rectangle
`[63/64, 1] × [9/8, 75/64]` — `‖η(s)‖ ≥ 1/250`, since
`1/250 = min (1/50) (1/100) (1/250)`.  These three boxes are new:
at the Phase 214 `1/16` table every box at `t ∈ [9/8, 75/64]`
screened negative (Phase 217), and no box with `t ≥ 5/4` screens
positive even at the `1/32` table (header screening table). -/
theorem eta_lower_certified_region232 :
    ∀ s : ℂ,
      (((63 / 64 : ℝ) ≤ s.re ∧ s.re ≤ 1 ∧ (9 / 8 : ℝ) ≤ s.im ∧ s.im ≤ 73 / 64) ∨
        ((63 / 64 : ℝ) ≤ s.re ∧ s.re ≤ 1 ∧ (73 / 64 : ℝ) ≤ s.im ∧ s.im ≤ 37 / 32) ∨
        ((63 / 64 : ℝ) ≤ s.re ∧ s.re ≤ 1 ∧ (37 / 32 : ℝ) ≤ s.im ∧ s.im ≤ 75 / 64)) →
      (1 / 250 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s h
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · have h := eta_box232_1 s h1 h2 h3 h4
    linarith
  · have h := eta_box232_2 s h1 h2 h3 h4
    linarith
  · have h := eta_box232_3 s h1 h2 h3 h4
    linarith

end ProofGen.Erdos479
