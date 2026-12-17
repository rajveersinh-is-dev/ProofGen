module

public import ProofGen.Erdos479.Phase214LogTableFine
public import ProofGen.Erdos479.Phase210LargeKEnclosure

/-!
# Erdős 479: Phase 215 — kernel-certified complex-eta boxes at `K = 64`, fine log table

Region `[1/2, 1] × [3/4, 2]`.  This file re-runs the Phase 213 kernel box
certificates with the *fine* Phase 214 log table `logI214` (width `1/16`,
`n ≤ 128`) in place of Phase 212's quarter-width table:

* `logPair215 k`: hull of `logI214` at `2k+1` and `2k+2`.  `mem_logPair215`
  for `k < 64`.
* `pairBox215 si ti k`: the Phase 208/213 correlated pair box
  `s · ∫_{2k+1}^{2k+2} x^{-s-1} dx`, driven by `logPair215`.
  `mem_pairBox215` for `k < 64`, `1/2 ≤ si.lo`.
* `partialReal215/partialIm215 si ti 64`: `sumRange206` over the 64 pairs.
* `enclosure215 si ti`: partial sum plus the generic tail ball
  `[-9/22, 9/22]`.  The tail bound is `‖s‖·128^{-σ}/σ ≤ (9/4)·(1/11)·2 = 9/22`
  for `σ ∈ [1/2, 1]`, `t ∈ [3/4, 2]` (`‖s‖ ≤ 9/4` since
  `‖s‖² ≤ 1 + 4 = 5 ≤ (9/4)²`, `128^{-1/2} ≤ 1/11`, `1/σ ≤ 2`), exactly as in
  Phase 213.  `mem_enclosure215`: for `S ⊆ [1/2, 1]`, `T ⊆ [3/4, 2]`,
  `s ∈ S × T`, both components of `η(s)` lie in `enclosure215 S T`.
* Box certificates by exact-rational `norm_num` on the real-part lower
  endpoint of the `K = 64` partial enclosure, minus a per-box tail,
  for the three narrow Phase 213 boxes a/c/d (width `1/64`):
  a `1/20`, c `3/20`, d `1/25` — all positive.  So the fine table turns
  two of the Phase 213 negative narrow boxes (a and d; only c was
  positive there) positive, and the certified positive region is
  a ∪ c ∪ d with constant `min (1/20) (3/20) (1/25) = 1/25`.
  (Exact-rational simulation of the same interval operations indicates
  narrow b and all eight coarse tiles of `[1/2, 1] × [3/4, 2]` would be
  negative; those certificates are not in this file — a 12-certificate
  version crashed the checker with a stack overflow, so the delivered
  file keeps the three positive narrow boxes.  The coarse σ/t strip
  intervals are defined in §4 for future use.)

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Finset MeasureTheory
open scoped Topology Interval

/-! ## 1. The computable log hull over `[2k+1, 2k+2]` (fine table) -/

/-- `k214 n = 0` for `n > 128` (junk range of the Phase 214 table), by
unfolding the threshold chain. -/
theorem k214_eq_zero_of_gt128 {n : ℕ} (hn : 128 < n) : k214 n = 0 := by
  unfold k214 k214Raw
  rw [ite_eq_right (by omega : ¬ n ≤ 128)]
  norm_num

/-- **Log hull over the unit interval `[2k+1, 2k+2]`, from `logI214`:**
lower endpoint `(logI214 (2k+1)).lo`, upper endpoint
`(logI214 (2k+2)).hi`.  No `dite` in the data: for `2k+2 > 128` both
`logI214` values are the junk cell `[0, 1/16]`, so the hull is `[0, 1/16]`
and validity is immediate.  The endpoints are definitionally the
`logI214` endpoints, hence kernel-computable for numerals. -/
def logPair215 (k : ℕ) : RatInterval where
  lo := (logI214 (2 * k + 1)).lo
  hi := (logI214 (2 * k + 2)).hi
  valid := by
    by_cases h : 2 * k + 2 ≤ 128
    · have hm1 := mem_logI214 (2 * k + 1) (by omega) (by omega)
      have hm2 := mem_logI214 (2 * k + 2) (by omega) (by omega)
      have hle : ((logI214 (2 * k + 1)).lo : ℝ) ≤ ((logI214 (2 * k + 2)).hi : ℝ) :=
        hm1.1.trans ((Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * k + 1))
          (by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2))).trans hm2.2)
      exact_mod_cast hle
    · have e1 : (logI214 (2 * k + 1)).lo = 0 := by
        rw [logI214_lo, k214_eq_zero_of_gt128 (by omega)]
        norm_num
      have e2 : (logI214 (2 * k + 2)).hi = 1 / 16 := by
        rw [logI214_hi, k214_eq_zero_of_gt128 (by omega)]
        norm_num
      rw [e1, e2]
      norm_num

/-- Lower endpoint of `logPair215` is definitionally `(logI214 (2k+1)).lo`. -/
theorem logPair215_lo (k : ℕ) : (logPair215 k).lo = (logI214 (2 * k + 1)).lo := rfl

/-- Upper endpoint of `logPair215` is definitionally `(logI214 (2k+2)).hi`. -/
theorem logPair215_hi (k : ℕ) : (logPair215 k).hi = (logI214 (2 * k + 2)).hi := rfl

/-- **Membership:** `log x ∈ logPair215 k` for `x ∈ [2k+1, 2k+2]`, `k < 64`,
by monotonicity of `log` and `mem_logI214` at the endpoints. -/
theorem mem_logPair215 {k : ℕ} (hk : k < 64) {x : ℝ}
    (hx1 : (((2 * k + 1 : ℕ)) : ℝ) ≤ x) (hx2 : x ≤ (((2 * k + 2 : ℕ)) : ℝ)) :
    (logPair215 k).Mem (Real.log x) := by
  have hm1 := mem_logI214 (2 * k + 1) (by omega) (by omega)
  have hm2 := mem_logI214 (2 * k + 2) (by omega) (by omega)
  have hxpos : 0 < x :=
    lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < 2 * k + 1)) hx1
  constructor
  · exact hm1.1.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * k + 1)) hx1)
  · exact (Real.log_le_log hxpos hx2).trans hm2.2

/-- Lower endpoint of `logPair215 k` is nonnegative for `k < 64`:
`(logI214 n).lo = (k214 n)/16 ≥ 0`. -/
theorem logPair215_lo_nonneg {k : ℕ} (_hk : k < 64) : 0 ≤ (logPair215 k).lo := by
  rw [logPair215_lo, logI214_lo]
  positivity

/-- Upper endpoint of `logPair215 k` is at most `81/16` for `k < 64`:
`(logI214 n).hi = (k214 n + 1)/16 ≤ 81/16` since `k214 n ≤ 80`. -/
theorem logPair215_hi_le {k : ℕ} (_hk : k < 64) : (logPair215 k).hi ≤ 81 / 16 := by
  have h80 := k214_le80 (2 * k + 2)
  rw [logPair215_hi, logI214_hi]
  have h81 : (((k214 (2 * k + 2) + 1 : ℕ)) : ℚ) ≤ 81 := by
    exact_mod_cast (by omega : k214 (2 * k + 2) + 1 ≤ 81)
  linarith

/-! ## 1b. Concrete `k214` values (amortised table lookup for the certificates)

The box certificates of §6 need `(logI214 n).lo/.hi` for every `n ≤ 128`.
Unfolding `k214Raw` inside each certificate re-evaluates the rational
threshold chain (powers of the `exp (1/16)` enclosure) for every pair.
Instead the 128 values `k214 n = ⌊16·log n⌋` are proved once here by
`norm_num`, and the certificates rewrite with these lemmas. -/

theorem k214_eq_1 : k214 1 = 0 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_2 : k214 2 = 11 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_3 : k214 3 = 17 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_4 : k214 4 = 22 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_5 : k214 5 = 25 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_6 : k214 6 = 28 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_7 : k214 7 = 31 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_8 : k214 8 = 33 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_9 : k214 9 = 35 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_10 : k214 10 = 36 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_11 : k214 11 = 38 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_12 : k214 12 = 39 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_13 : k214 13 = 41 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_14 : k214 14 = 42 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_15 : k214 15 = 43 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_16 : k214 16 = 44 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_17 : k214 17 = 45 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_18 : k214 18 = 46 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_19 : k214 19 = 47 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_20 : k214 20 = 47 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_21 : k214 21 = 48 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_22 : k214 22 = 49 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_23 : k214 23 = 50 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_24 : k214 24 = 50 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_25 : k214 25 = 51 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_26 : k214 26 = 52 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_27 : k214 27 = 52 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_28 : k214 28 = 53 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_29 : k214 29 = 53 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_30 : k214 30 = 54 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_31 : k214 31 = 54 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_32 : k214 32 = 55 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_33 : k214 33 = 55 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_34 : k214 34 = 56 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_35 : k214 35 = 56 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_36 : k214 36 = 57 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_37 : k214 37 = 57 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_38 : k214 38 = 58 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_39 : k214 39 = 58 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_40 : k214 40 = 59 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_41 : k214 41 = 59 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_42 : k214 42 = 59 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_43 : k214 43 = 60 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_44 : k214 44 = 60 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_45 : k214 45 = 60 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_46 : k214 46 = 61 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_47 : k214 47 = 61 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_48 : k214 48 = 61 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_49 : k214 49 = 62 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_50 : k214 50 = 62 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_51 : k214 51 = 62 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_52 : k214 52 = 63 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_53 : k214 53 = 63 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_54 : k214 54 = 63 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_55 : k214 55 = 64 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_56 : k214 56 = 64 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_57 : k214 57 = 64 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_58 : k214 58 = 64 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_59 : k214 59 = 65 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_60 : k214 60 = 65 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_61 : k214 61 = 65 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_62 : k214 62 = 66 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_63 : k214 63 = 66 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_64 : k214 64 = 66 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_65 : k214 65 = 66 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_66 : k214 66 = 67 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_67 : k214 67 = 67 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_68 : k214 68 = 67 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_69 : k214 69 = 67 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_70 : k214 70 = 67 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_71 : k214 71 = 68 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_72 : k214 72 = 68 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_73 : k214 73 = 68 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_74 : k214 74 = 68 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_75 : k214 75 = 69 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_76 : k214 76 = 69 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_77 : k214 77 = 69 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_78 : k214 78 = 69 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_79 : k214 79 = 69 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_80 : k214 80 = 70 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_81 : k214 81 = 70 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_82 : k214 82 = 70 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_83 : k214 83 = 70 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_84 : k214 84 = 70 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_85 : k214 85 = 71 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_86 : k214 86 = 71 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_87 : k214 87 = 71 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_88 : k214 88 = 71 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_89 : k214 89 = 71 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_90 : k214 90 = 71 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_91 : k214 91 = 72 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_92 : k214 92 = 72 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_93 : k214 93 = 72 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_94 : k214 94 = 72 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_95 : k214 95 = 72 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_96 : k214 96 = 73 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_97 : k214 97 = 73 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_98 : k214 98 = 73 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_99 : k214 99 = 73 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_100 : k214 100 = 73 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_101 : k214 101 = 73 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_102 : k214 102 = 73 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_103 : k214 103 = 74 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_104 : k214 104 = 74 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_105 : k214 105 = 74 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_106 : k214 106 = 74 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_107 : k214 107 = 74 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_108 : k214 108 = 74 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_109 : k214 109 = 75 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_110 : k214 110 = 75 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_111 : k214 111 = 75 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_112 : k214 112 = 75 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_113 : k214 113 = 75 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_114 : k214 114 = 75 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_115 : k214 115 = 75 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_116 : k214 116 = 76 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_117 : k214 117 = 76 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_118 : k214 118 = 76 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_119 : k214 119 = 76 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_120 : k214 120 = 76 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_121 : k214 121 = 76 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_122 : k214 122 = 76 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_123 : k214 123 = 76 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_124 : k214 124 = 77 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_125 : k214 125 = 77 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_126 : k214 126 = 77 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_127 : k214 127 = 77 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]
theorem k214_eq_128 : k214 128 = 77 := by
  norm_num [k214, k214Raw, expGridSixteenth214, expStep214, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, Finset.sum_range_succ]

/-! ## 2. The correlated pair box with `logI214` -/

/-- Real-exponent box `-(σ+1)·L` of the integrand `x^{-s-1}`, `L ∈ logPair215 k`. -/
def expReBox215 (si : RatInterval) (k : ℕ) : RatInterval :=
  (si.add RatInterval.one).neg.mul (logPair215 k)

/-- Imaginary-exponent box `-t·L` of the integrand. -/
def expImBox215 (ti : RatInterval) (k : ℕ) : RatInterval :=
  ti.neg.mul (logPair215 k)

/-- Enclosure of `x^{-s-1}` (real and imaginary parts) for `x ∈ [2k+1, 2k+2]`
and `s` in `si × ti`, via `expAll208` and the `cos`/`sin` Lipschitz boxes. -/
def integrandBox215 (si ti : RatInterval) (k : ℕ) : RatInterval × RatInterval :=
  ((RatInterval.expAll208 (expReBox215 si k)).mul
      (RatInterval.cosRatLip (expImBox215 ti k) 10),
    (RatInterval.expAll208 (expReBox215 si k)).mul
      (RatInterval.sinRatLip (expImBox215 ti k) 10))

/-- The integral box over the unit interval `[2k+1, 2k+2]` (length `1`, so the
integral box is the integrand box itself). -/
def integralBox215 (si ti : RatInterval) (k : ℕ) : RatInterval × RatInterval :=
  integrandBox215 si ti k

/-- **Membership for the integrand box:** for `x > 0` with
`log x ∈ logPair215 k` and `s ∈ si × ti`, the box encloses `x^{-s-1}`. -/
theorem mem_integrandBox215 {si ti : RatInterval} {s : ℂ} {x : ℝ} {k : ℕ}
    (hx : 0 < x) (hσ : si.Mem s.re) (ht : ti.Mem s.im)
    (hlog : (logPair215 k).Mem (Real.log x)) :
    (integrandBox215 si ti k).1.Mem (((x : ℂ)) ^ (-s - 1)).re ∧
      (integrandBox215 si ti k).2.Mem (((x : ℂ)) ^ (-s - 1)).im := by
  have hU : (expReBox215 si k).Mem (-(s.re + 1) * Real.log x) :=
    RatInterval.mem_mul
      (RatInterval.mem_neg (RatInterval.mem_add hσ RatInterval.mem_one)) hlog
  have hV : (expImBox215 ti k).Mem (-s.im * Real.log x) :=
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

/-- **The correlated pair box (Phase 215 version):** `s · ∫_{2k+1}^{2k+2}
x^{-s-1} dx` enclosed by multiplying the `s`-box with the integral box:
`Re = σ·Jre - t·Jim`, `Im = σ·Jim + t·Jre`, with the computable fine
`logPair215` (hence `logI214`, width `1/16`) in place of Phase 213's
`logPair213`. -/
def pairBox215 (si ti : RatInterval) (k : ℕ) : RatInterval × RatInterval :=
  ((si.mul (integralBox215 si ti k).1).sub (ti.mul (integralBox215 si ti k).2),
    (si.mul (integralBox215 si ti k).2).add (ti.mul (integralBox215 si ti k).1))

/-- **Membership for the correlated pair box:** for `k < 64`, `1/2 ≤ si.lo`
(hence `0 < Re s`), and `s ∈ si × ti`, `pairBox215 si ti k` encloses the
paired eta term `(2k+1)^{-s} - (2k+2)^{-s}`.  Adapted from
`mem_pairBox213`. -/
theorem mem_pairBox215 (si ti : RatInterval) (h1 : (1 / 2 : ℚ) ≤ si.lo)
    (s : ℂ) (hσ : si.Mem s.re) (ht : ti.Mem s.im) {k : ℕ} (hk : k < 64) :
    (pairBox215 si ti k).1.Mem (etaPair203 s k).re ∧
      (pairBox215 si ti k).2.Mem (etaPair203 s k).im := by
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
      (integrandBox215 si ti k).1.Mem (((x : ℂ)) ^ (-s - 1)).re ∧
        (integrandBox215 si ti k).2.Mem (((x : ℂ)) ^ (-s - 1)).im := by
    intro x hx
    have hxpos : 0 < x := by
      have h1 : (0 : ℝ) < a := by
        rw [ha_def]; exact_mod_cast (by omega : 0 < 2 * k + 1)
      linarith [hx.1]
    have hlog : (logPair215 k).Mem (Real.log x) :=
      mem_logPair215 hk hx.1 hx.2
    exact mem_integrandBox215 hxpos hσ ht hlog
  have hJre : (integralBox215 si ti k).1.Mem ((∫ x in a..b, ((x : ℂ)) ^ (-s - 1)).re) := by
    have hre : (∫ x in a..b, ((x : ℂ)) ^ (-s - 1)).re =
        ∫ x in a..b, (((x : ℂ)) ^ (-s - 1)).re := by
      simpa using (intervalIntegral.intervalIntegral_re hInt).symm
    rw [hre]
    exact mem_intervalIntegral208 hab hIntRe (fun x hx => (hmemInt x hx).1) hlen
  have hJim : (integralBox215 si ti k).2.Mem ((∫ x in a..b, ((x : ℂ)) ^ (-s - 1)).im) := by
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
def partialReal215 (si ti : RatInterval) (K : ℕ) : RatInterval :=
  RatInterval.sumRange206 (fun k => (pairBox215 si ti k).1) K

/-- Imaginary part of the correlated partial-sum box over `K` pairs. -/
def partialIm215 (si ti : RatInterval) (K : ℕ) : RatInterval :=
  RatInterval.sumRange206 (fun k => (pairBox215 si ti k).2) K

/-- **Membership for the correlated partial sum** for `K ≤ 64`. -/
theorem mem_partial215 (si ti : RatInterval) (h1 : (1 / 2 : ℚ) ≤ si.lo)
    (s : ℂ) (hσ : si.Mem s.re) (ht : ti.Mem s.im) (K : ℕ) (hK : K ≤ 64) :
    (partialReal215 si ti K).Mem (∑ k ∈ Finset.range K, (etaPair203 s k).re) ∧
      (partialIm215 si ti K).Mem (∑ k ∈ Finset.range K, (etaPair203 s k).im) :=
  ⟨RatInterval.mem_sumRange206 _ _ K
      fun k hk => (mem_pairBox215 si ti h1 s hσ ht (by omega)).1,
    RatInterval.mem_sumRange206 _ _ K
      fun k hk => (mem_pairBox215 si ti h1 s hσ ht (by omega)).2⟩

/-! ## 3. The generic tail ball and the `K = 64` enclosure -/

/-- Generic norm bound on `[1/2, 1] × [3/4, 2]`: `‖s‖ ≤ 9/4`
(since `‖s‖² ≤ 1 + 4 = 5 ≤ (9/4)²`). -/
theorem norm_le215_generic {s : ℂ} (hσ1 : (1 / 2 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 1)
    (ht1 : (3 / 4 : ℝ) ≤ s.im) (ht2 : s.im ≤ 2) : ‖s‖ ≤ 9 / 4 := by
  have hre2 : s.re ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - s.re by linarith)
      (show (0 : ℝ) ≤ 1 + s.re by linarith)]
  have him2 : s.im ^ 2 ≤ 4 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 - s.im by linarith)
      (show (0 : ℝ) ≤ 2 + s.im by linarith)]
  have hsq : ‖s‖ ^ 2 ≤ (9 / 4 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [hre2, him2]
  nlinarith [norm_nonneg s]

/-- **Generic tail at `K = 64`:** for `1/2 ≤ Re s ≤ 1`, `3/4 ≤ Im s ≤ 2`,
the tail is `≤ 9/22`, since `‖s‖ ≤ 9/4`, `128^{-Re s} ≤ 128^{-1/2} ≤ 1/11`
and `1/Re s ≤ 2`. -/
theorem tail_le215_generic {s : ℂ} (hσ1 : (1 / 2 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 1)
    (ht1 : (3 / 4 : ℝ) ≤ s.im) (ht2 : s.im ≤ 2) :
    ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ (9 / 22 : ℝ) := by
  have hs0 : (0 : ℝ) < s.re := by linarith
  have htail := norm_dirichletEta_tail_le205 s hσ1 (K := 64) (by norm_num)
  rw [show (2 * (64 : ℕ) : ℝ) = 128 by norm_num] at htail
  refine htail.trans ?_
  have hpow : (128 : ℝ) ^ (-s.re) ≤ 1 / 11 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans
      rpow128_neg_half_le210
  have hinv : 1 / s.re ≤ 2 := by
    rw [div_le_iff₀ hs0]
    linarith
  have hnorm := norm_le215_generic hσ1 hσ2 ht1 ht2
  calc ‖s‖ * (128 : ℝ) ^ (-s.re) / s.re
      = ‖s‖ * ((128 : ℝ) ^ (-s.re) * (1 / s.re)) := by ring
    _ ≤ (9 / 4) * ((1 / 11) * 2) := by
        have h2 : (128 : ℝ) ^ (-s.re) * (1 / s.re) ≤ (1 / 11) * 2 :=
          mul_le_mul hpow hinv (by positivity) (by norm_num)
        exact mul_le_mul hnorm h2 (by positivity) (by norm_num)
    _ = 9 / 22 := by norm_num

/-- The generic tail ball `[-9/22, 9/22]` for the `K = 64` enclosure. -/
def tailBall215 : RatInterval := ⟨-9 / 22, 9 / 22, by norm_num⟩

/-- Membership in the generic tail ball from an absolute-value bound. -/
theorem mem_tailBall215 {x : ℝ} (h : |x| ≤ (9 / 22 : ℝ)) : tailBall215.Mem x := by
  have h2 := abs_le.mp h
  have hlo : ((tailBall215.lo : ℚ) : ℝ) = -(9 / 22) := by norm_num [tailBall215]
  have hhi : ((tailBall215.hi : ℚ) : ℝ) = (9 / 22) := by norm_num [tailBall215]
  constructor
  · rw [hlo]; exact h2.1
  · rw [hhi]; exact h2.2

/-- **The `K = 64` correlated eta enclosure with the fine log table:**
the Phase 215 partial sum over `64` pairs plus the generic `9/22` tail ball. -/
def enclosure215 (si ti : RatInterval) : RatInterval × RatInterval :=
  ((partialReal215 si ti 64).add tailBall215,
    (partialIm215 si ti 64).add tailBall215)

/-- **Membership for the `K = 64` enclosure:** for `S ⊆ [1/2, 1]`,
`T ⊆ [3/4, 2]` and `s ∈ S × T`, both components of `η(s)` lie in
`enclosure215 S T`. -/
theorem mem_enclosure215 (si ti : RatInterval) (h1 : (1 / 2 : ℚ) ≤ si.lo)
    (hσhi : si.hi ≤ 1) (htlo : (3 / 4 : ℚ) ≤ ti.lo) (hthi : ti.hi ≤ 2)
    (s : ℂ) (hσ : si.Mem s.re) (ht : ti.Mem s.im) :
    (enclosure215 si ti).1.Mem (dirichletEta s).re ∧
      (enclosure215 si ti).2.Mem (dirichletEta s).im := by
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
  have hpart := mem_partial215 si ti h1 s hσ ht 64 (by norm_num)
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

/-! ## 4. Boxes: the four narrow Phase 213 boxes and the eight coarse tiles -/

/-- σ-box of narrow boxes a and b: `[1/2, 33/64]` (Phase 213 `boxS213a`). -/
def boxS215a : RatInterval := ⟨1 / 2, 33 / 64, by norm_num⟩

/-- σ-box of narrow boxes c and d: `[3/4, 49/64]` (Phase 213 `boxS213c`). -/
def boxS215c : RatInterval := ⟨3 / 4, 49 / 64, by norm_num⟩

/-- t-box of narrow boxes a and c: `[3/4, 49/64]` (Phase 213 `boxT213a`). -/
def boxT215a : RatInterval := ⟨3 / 4, 49 / 64, by norm_num⟩

/-- t-box of narrow boxes b and d: `[1, 65/64]` (Phase 213 `boxT213b`). -/
def boxT215b : RatInterval := ⟨1, 65 / 64, by norm_num⟩

/-- Coarse σ-strip 1: `[1/2, 3/4]`. -/
def boxS215_1 : RatInterval := ⟨1 / 2, 3 / 4, by norm_num⟩

/-- Coarse σ-strip 2: `[3/4, 1]`. -/
def boxS215_2 : RatInterval := ⟨3 / 4, 1, by norm_num⟩

/-- Coarse t-strip 1: `[3/4, 1]`. -/
def boxT215_1 : RatInterval := ⟨3 / 4, 1, by norm_num⟩

/-- Coarse t-strip 2: `[1, 5/4]`. -/
def boxT215_2 : RatInterval := ⟨1, 5 / 4, by norm_num⟩

/-- Coarse t-strip 3: `[5/4, 3/2]`. -/
def boxT215_3 : RatInterval := ⟨5 / 4, 3 / 2, by norm_num⟩

/-- Coarse t-strip 4: `[3/2, 2]`. -/
def boxT215_4 : RatInterval := ⟨3 / 2, 2, by norm_num⟩

theorem boxS215a_lo : ((boxS215a.lo : ℚ) : ℝ) = (1 / 2 : ℝ) := by norm_num [boxS215a]
theorem boxS215a_hi : ((boxS215a.hi : ℚ) : ℝ) = (33 / 64 : ℝ) := by norm_num [boxS215a]
theorem boxS215c_lo : ((boxS215c.lo : ℚ) : ℝ) = (3 / 4 : ℝ) := by norm_num [boxS215c]
theorem boxS215c_hi : ((boxS215c.hi : ℚ) : ℝ) = (49 / 64 : ℝ) := by norm_num [boxS215c]
theorem boxT215a_lo : ((boxT215a.lo : ℚ) : ℝ) = (3 / 4 : ℝ) := by norm_num [boxT215a]
theorem boxT215a_hi : ((boxT215a.hi : ℚ) : ℝ) = (49 / 64 : ℝ) := by norm_num [boxT215a]
theorem boxT215b_lo : ((boxT215b.lo : ℚ) : ℝ) = (1 : ℝ) := by norm_num [boxT215b]
theorem boxT215b_hi : ((boxT215b.hi : ℚ) : ℝ) = (65 / 64 : ℝ) := by norm_num [boxT215b]
theorem boxS215_1_lo : ((boxS215_1.lo : ℚ) : ℝ) = (1 / 2 : ℝ) := by norm_num [boxS215_1]
theorem boxS215_1_hi : ((boxS215_1.hi : ℚ) : ℝ) = (3 / 4 : ℝ) := by norm_num [boxS215_1]
theorem boxS215_2_lo : ((boxS215_2.lo : ℚ) : ℝ) = (3 / 4 : ℝ) := by norm_num [boxS215_2]
theorem boxS215_2_hi : ((boxS215_2.hi : ℚ) : ℝ) = (1 : ℝ) := by norm_num [boxS215_2]
theorem boxT215_1_lo : ((boxT215_1.lo : ℚ) : ℝ) = (3 / 4 : ℝ) := by norm_num [boxT215_1]
theorem boxT215_1_hi : ((boxT215_1.hi : ℚ) : ℝ) = (1 : ℝ) := by norm_num [boxT215_1]
theorem boxT215_2_lo : ((boxT215_2.lo : ℚ) : ℝ) = (1 : ℝ) := by norm_num [boxT215_2]
theorem boxT215_2_hi : ((boxT215_2.hi : ℚ) : ℝ) = (5 / 4 : ℝ) := by norm_num [boxT215_2]
theorem boxT215_3_lo : ((boxT215_3.lo : ℚ) : ℝ) = (5 / 4 : ℝ) := by norm_num [boxT215_3]
theorem boxT215_3_hi : ((boxT215_3.hi : ℚ) : ℝ) = (3 / 2 : ℝ) := by norm_num [boxT215_3]
theorem boxT215_4_lo : ((boxT215_4.lo : ℚ) : ℝ) = (3 / 2 : ℝ) := by norm_num [boxT215_4]
theorem boxT215_4_hi : ((boxT215_4.hi : ℚ) : ℝ) = (2 : ℝ) := by norm_num [boxT215_4]

/-! ## 5. Per-box norm and tail bounds (generic forms) -/

/-- Norm bound from a bound on `re² + im²`. -/
theorem norm_le215_of_sq {s : ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : s.re ^ 2 + s.im ^ 2 ≤ c ^ 2) : ‖s‖ ≤ c := by
  have hsq : ‖s‖ ^ 2 ≤ c ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [h]
  nlinarith [norm_nonneg s]

/-- Norm bound on a rectangle in the positive quadrant:
`0 ≤ Re s ≤ u`, `0 ≤ Im s ≤ v`, `u² + v² ≤ B²` gives `‖s‖ ≤ B`. -/
theorem norm_le215_box {s : ℂ} {u v B : ℝ} (hσ0 : 0 ≤ s.re) (hσ2 : s.re ≤ u)
    (ht0 : 0 ≤ s.im) (ht2 : s.im ≤ v) (hB0 : 0 ≤ B) (hB : u ^ 2 + v ^ 2 ≤ B ^ 2) :
    ‖s‖ ≤ B := by
  apply norm_le215_of_sq hB0
  have hre2 : s.re ^ 2 ≤ u ^ 2 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ u - s.re by linarith)
      (show (0 : ℝ) ≤ u + s.re by linarith)]
  have him2 : s.im ^ 2 ≤ v ^ 2 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ v - s.im by linarith)
      (show (0 : ℝ) ≤ v + s.im by linarith)]
  nlinarith [hre2, him2, hB]

/-- Tail at `K = 64` for `Re s ≥ 1/2` and `‖s‖ ≤ B`:
`≤ B·(2/11) = B·128^{-1/2}·2`. -/
theorem tail_le215_half {s : ℂ} {B : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ s.re)
    (hnorm : ‖s‖ ≤ B) (hB : 0 ≤ B) :
    ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ B * (2 / 11 : ℝ) := by
  have hspos : (0 : ℝ) < s.re := by linarith
  have htail := norm_dirichletEta_tail_le205 s hσ1 (K := 64) (by norm_num)
  rw [show (2 * (64 : ℕ) : ℝ) = 128 by norm_num] at htail
  refine htail.trans ?_
  have hpow : (128 : ℝ) ^ (-s.re) ≤ 1 / 11 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans
      rpow128_neg_half_le210
  have hinv : 1 / s.re ≤ 2 := by
    rw [div_le_iff₀ hspos]
    linarith
  calc ‖s‖ * (128 : ℝ) ^ (-s.re) / s.re
      = ‖s‖ * ((128 : ℝ) ^ (-s.re) * (1 / s.re)) := by ring
    _ ≤ B * ((1 / 11) * 2) :=
        mul_le_mul hnorm
          (mul_le_mul hpow hinv (by positivity) (by norm_num))
          (by positivity) hB
    _ = B * (2 / 11 : ℝ) := by ring

/-- Tail at `K = 64` for `Re s ≥ 3/4` and `‖s‖ ≤ B`:
`≤ B·(1/24) = B·128^{-3/4}·(4/3)`. -/
theorem tail_le215_threeq {s : ℂ} {B : ℝ} (hσ1 : (3 / 4 : ℝ) ≤ s.re)
    (hnorm : ‖s‖ ≤ B) (hB : 0 ≤ B) :
    ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ B * (1 / 24 : ℝ) := by
  have hspos : (0 : ℝ) < s.re := by linarith
  have htail := norm_dirichletEta_tail_le205 s (by linarith) (K := 64) (by norm_num)
  rw [show (2 * (64 : ℕ) : ℝ) = 128 by norm_num] at htail
  refine htail.trans ?_
  have hpow : (128 : ℝ) ^ (-s.re) ≤ 1 / 32 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans
      rpow128_neg_three_fourths_le210
  have hinv : 1 / s.re ≤ 4 / 3 := by
    rw [div_le_iff₀ hspos]
    linarith
  calc ‖s‖ * (128 : ℝ) ^ (-s.re) / s.re
      = ‖s‖ * ((128 : ℝ) ^ (-s.re) * (1 / s.re)) := by ring
    _ ≤ B * ((1 / 32) * (4 / 3)) :=
        mul_le_mul hnorm
          (mul_le_mul hpow hinv (by positivity) (by norm_num))
          (by positivity) hB
    _ = B * (1 / 24 : ℝ) := by ring

/-- Helper: from a lower bound `c + t` on the partial-enclosure real lower
endpoint and a tail bound `t`, conclude `c ≤ ‖η(s)‖` on `si × ti`. -/
theorem eta_norm_ge215_of_partial (si ti : RatInterval) (h1 : (1 / 2 : ℚ) ≤ si.lo)
    (s : ℂ) (hσ : si.Mem s.re) (ht : ti.Mem s.im) {c t : ℝ}
    (hlo : c + t ≤ ((partialReal215 si ti 64).lo : ℝ))
    (htail : ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ t) :
    c ≤ ‖dirichletEta s‖ := by
  have hpart := (mem_partial215 si ti h1 s hσ ht 64 (by norm_num)).1
  have htailre : |(dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k).re| ≤ t :=
    (Complex.abs_re_le_norm _).trans htail
  have hre : (dirichletEta s).re
      = (∑ k ∈ Finset.range 64, (etaPair203 s k).re)
        + (dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k).re := by
    rw [← re_sum206, ← Complex.add_re]
    ring_nf
  calc c ≤ ((partialReal215 si ti 64).lo : ℝ) - t := by linarith [hlo]
    _ ≤ (∑ k ∈ Finset.range 64, (etaPair203 s k).re) - t := by linarith [hpart.1]
    _ ≤ (dirichletEta s).re := by
        have h2 := (abs_le.mp htailre).1
        linarith [hre, h2]
    _ ≤ |(dirichletEta s).re| := le_abs_self _
    _ ≤ ‖dirichletEta s‖ := Complex.abs_re_le_norm _

/-! ## 6. Kernel certificates: `norm_num` on the `K = 64` partial lower endpoints

Each certificate unfolds the full 64-pair sum (with `logI214` reached via
the concrete `k214_eq_*` values) and checks the resulting exact-rational
lower endpoint against the stated threshold; subtracting the per-box tail
gives the `c` in `eta_box215_*` below.  Exact-rational simulation of the
same interval operations gives partial real lower endpoints
`≈ 0.2416` (a), `≈ 0.0701` (b), `≈ 0.2219` (c), `≈ 0.1020` (d) for the narrow
boxes (Phase 213 with the quarter table: `0.148`, `-0.0716`, `0.1548`,
`-0.0009`), and negative endpoints for all eight coarse boxes. -/

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
/-- **Kernel certificate, narrow box a:** the real-part lower endpoint of the
`K = 64` partial enclosure on `[1/2, 33/64] × [3/4, 49/64]` is at least
`97/440` (so minus the tail `15/88` it is `≥ 1/20`), by exact rational
`norm_num` unfolding the whole 64-pair sum through `logI214` (via the
concrete `k214_eq_*` values of §1b). -/
theorem partialReal215_a_lo :
    (97 / 440 : ℚ) ≤ (partialReal215 boxS215a boxT215a 64).lo := by
  norm_num (config := { maxSteps := 10000000 }) [partialReal215, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_1, k214_eq_2, k214_eq_3, k214_eq_4, k214_eq_5, k214_eq_6, k214_eq_7,
    k214_eq_8, k214_eq_9, k214_eq_10, k214_eq_11, k214_eq_12, k214_eq_13,
    k214_eq_14, k214_eq_15, k214_eq_16, k214_eq_17, k214_eq_18, k214_eq_19,
    k214_eq_20, k214_eq_21, k214_eq_22, k214_eq_23, k214_eq_24, k214_eq_25,
    k214_eq_26, k214_eq_27, k214_eq_28, k214_eq_29, k214_eq_30, k214_eq_31,
    k214_eq_32, k214_eq_33, k214_eq_34, k214_eq_35, k214_eq_36, k214_eq_37,
    k214_eq_38, k214_eq_39, k214_eq_40, k214_eq_41, k214_eq_42, k214_eq_43,
    k214_eq_44, k214_eq_45, k214_eq_46, k214_eq_47, k214_eq_48, k214_eq_49,
    k214_eq_50, k214_eq_51, k214_eq_52, k214_eq_53, k214_eq_54, k214_eq_55,
    k214_eq_56, k214_eq_57, k214_eq_58, k214_eq_59, k214_eq_60, k214_eq_61,
    k214_eq_62, k214_eq_63, k214_eq_64, k214_eq_65, k214_eq_66, k214_eq_67,
    k214_eq_68, k214_eq_69, k214_eq_70, k214_eq_71, k214_eq_72, k214_eq_73,
    k214_eq_74, k214_eq_75, k214_eq_76, k214_eq_77, k214_eq_78, k214_eq_79,
    k214_eq_80, k214_eq_81, k214_eq_82, k214_eq_83, k214_eq_84, k214_eq_85,
    k214_eq_86, k214_eq_87, k214_eq_88, k214_eq_89, k214_eq_90, k214_eq_91,
    k214_eq_92, k214_eq_93, k214_eq_94, k214_eq_95, k214_eq_96, k214_eq_97,
    k214_eq_98, k214_eq_99, k214_eq_100, k214_eq_101, k214_eq_102, k214_eq_103,
    k214_eq_104, k214_eq_105, k214_eq_106, k214_eq_107, k214_eq_108,
    k214_eq_109, k214_eq_110, k214_eq_111, k214_eq_112, k214_eq_113,
    k214_eq_114, k214_eq_115, k214_eq_116, k214_eq_117, k214_eq_118,
    k214_eq_119, k214_eq_120, k214_eq_121, k214_eq_122, k214_eq_123,
    k214_eq_124, k214_eq_125, k214_eq_126, k214_eq_127, k214_eq_128,
    boxS215a, boxS215c, boxT215a, boxT215b, boxS215_1, boxS215_2,
    boxT215_1, boxT215_2, boxT215_3, boxT215_4, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]


set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
/-- **Kernel certificate, narrow box c:** real-part lower endpoint on
`[3/4, 49/64] × [3/4, 49/64]` is at least `63/320` (minus tail `3/64`:
`≥ 3/20`), by exact rational `norm_num`. -/
theorem partialReal215_c_lo :
    (63 / 320 : ℚ) ≤ (partialReal215 boxS215c boxT215a 64).lo := by
  norm_num (config := { maxSteps := 10000000 }) [partialReal215, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_1, k214_eq_2, k214_eq_3, k214_eq_4, k214_eq_5, k214_eq_6, k214_eq_7,
    k214_eq_8, k214_eq_9, k214_eq_10, k214_eq_11, k214_eq_12, k214_eq_13,
    k214_eq_14, k214_eq_15, k214_eq_16, k214_eq_17, k214_eq_18, k214_eq_19,
    k214_eq_20, k214_eq_21, k214_eq_22, k214_eq_23, k214_eq_24, k214_eq_25,
    k214_eq_26, k214_eq_27, k214_eq_28, k214_eq_29, k214_eq_30, k214_eq_31,
    k214_eq_32, k214_eq_33, k214_eq_34, k214_eq_35, k214_eq_36, k214_eq_37,
    k214_eq_38, k214_eq_39, k214_eq_40, k214_eq_41, k214_eq_42, k214_eq_43,
    k214_eq_44, k214_eq_45, k214_eq_46, k214_eq_47, k214_eq_48, k214_eq_49,
    k214_eq_50, k214_eq_51, k214_eq_52, k214_eq_53, k214_eq_54, k214_eq_55,
    k214_eq_56, k214_eq_57, k214_eq_58, k214_eq_59, k214_eq_60, k214_eq_61,
    k214_eq_62, k214_eq_63, k214_eq_64, k214_eq_65, k214_eq_66, k214_eq_67,
    k214_eq_68, k214_eq_69, k214_eq_70, k214_eq_71, k214_eq_72, k214_eq_73,
    k214_eq_74, k214_eq_75, k214_eq_76, k214_eq_77, k214_eq_78, k214_eq_79,
    k214_eq_80, k214_eq_81, k214_eq_82, k214_eq_83, k214_eq_84, k214_eq_85,
    k214_eq_86, k214_eq_87, k214_eq_88, k214_eq_89, k214_eq_90, k214_eq_91,
    k214_eq_92, k214_eq_93, k214_eq_94, k214_eq_95, k214_eq_96, k214_eq_97,
    k214_eq_98, k214_eq_99, k214_eq_100, k214_eq_101, k214_eq_102, k214_eq_103,
    k214_eq_104, k214_eq_105, k214_eq_106, k214_eq_107, k214_eq_108,
    k214_eq_109, k214_eq_110, k214_eq_111, k214_eq_112, k214_eq_113,
    k214_eq_114, k214_eq_115, k214_eq_116, k214_eq_117, k214_eq_118,
    k214_eq_119, k214_eq_120, k214_eq_121, k214_eq_122, k214_eq_123,
    k214_eq_124, k214_eq_125, k214_eq_126, k214_eq_127, k214_eq_128,
    boxS215a, boxS215c, boxT215a, boxT215b, boxS215_1, boxS215_2,
    boxT215_1, boxT215_2, boxT215_3, boxT215_4, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
/-- **Kernel certificate, narrow box d:** real-part lower endpoint on
`[3/4, 49/64] × [1, 65/64]` is at least `131/1400` (minus tail `3/56`:
`≥ 1/25`), by exact rational `norm_num`. -/
theorem partialReal215_d_lo :
    (131 / 1400 : ℚ) ≤ (partialReal215 boxS215c boxT215b 64).lo := by
  norm_num (config := { maxSteps := 10000000 }) [partialReal215, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_1, k214_eq_2, k214_eq_3, k214_eq_4, k214_eq_5, k214_eq_6, k214_eq_7,
    k214_eq_8, k214_eq_9, k214_eq_10, k214_eq_11, k214_eq_12, k214_eq_13,
    k214_eq_14, k214_eq_15, k214_eq_16, k214_eq_17, k214_eq_18, k214_eq_19,
    k214_eq_20, k214_eq_21, k214_eq_22, k214_eq_23, k214_eq_24, k214_eq_25,
    k214_eq_26, k214_eq_27, k214_eq_28, k214_eq_29, k214_eq_30, k214_eq_31,
    k214_eq_32, k214_eq_33, k214_eq_34, k214_eq_35, k214_eq_36, k214_eq_37,
    k214_eq_38, k214_eq_39, k214_eq_40, k214_eq_41, k214_eq_42, k214_eq_43,
    k214_eq_44, k214_eq_45, k214_eq_46, k214_eq_47, k214_eq_48, k214_eq_49,
    k214_eq_50, k214_eq_51, k214_eq_52, k214_eq_53, k214_eq_54, k214_eq_55,
    k214_eq_56, k214_eq_57, k214_eq_58, k214_eq_59, k214_eq_60, k214_eq_61,
    k214_eq_62, k214_eq_63, k214_eq_64, k214_eq_65, k214_eq_66, k214_eq_67,
    k214_eq_68, k214_eq_69, k214_eq_70, k214_eq_71, k214_eq_72, k214_eq_73,
    k214_eq_74, k214_eq_75, k214_eq_76, k214_eq_77, k214_eq_78, k214_eq_79,
    k214_eq_80, k214_eq_81, k214_eq_82, k214_eq_83, k214_eq_84, k214_eq_85,
    k214_eq_86, k214_eq_87, k214_eq_88, k214_eq_89, k214_eq_90, k214_eq_91,
    k214_eq_92, k214_eq_93, k214_eq_94, k214_eq_95, k214_eq_96, k214_eq_97,
    k214_eq_98, k214_eq_99, k214_eq_100, k214_eq_101, k214_eq_102, k214_eq_103,
    k214_eq_104, k214_eq_105, k214_eq_106, k214_eq_107, k214_eq_108,
    k214_eq_109, k214_eq_110, k214_eq_111, k214_eq_112, k214_eq_113,
    k214_eq_114, k214_eq_115, k214_eq_116, k214_eq_117, k214_eq_118,
    k214_eq_119, k214_eq_120, k214_eq_121, k214_eq_122, k214_eq_123,
    k214_eq_124, k214_eq_125, k214_eq_126, k214_eq_127, k214_eq_128,
    boxS215a, boxS215c, boxT215a, boxT215b, boxS215_1, boxS215_2,
    boxT215_1, boxT215_2, boxT215_3, boxT215_4, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]









/-! ## 7. Box lower bounds for `‖η(s)‖` -/

/-- **Narrow box a certificate (positive):** `‖η(s)‖ ≥ 1/20`.  Kernel
endpoint (`97/440`) minus tail (`15/88`) is `1/20`.  With the Phase 212
quarter table this box was negative (`-1/20` in Phase 213). -/
theorem eta_box215_a :
    ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 33 / 64 → (3 / 4 : ℝ) ≤ s.im →
      s.im ≤ 49 / 64 → (1 / 20 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht1 ht2
  have hσ : boxS215a.Mem s.re := by
    constructor
    · rw [boxS215a_lo]; exact hσ1
    · rw [boxS215a_hi]; exact hσ2
  have ht : boxT215a.Mem s.im := by
    constructor
    · rw [boxT215a_lo]; exact ht1
    · rw [boxT215a_hi]; exact ht2
  have hR : ((97 / 440 : ℚ) : ℝ) ≤ ((partialReal215 boxS215a boxT215a 64).lo : ℝ) := by
    exact_mod_cast partialReal215_a_lo
  norm_num at hR
  have hnorm : ‖s‖ ≤ 15 / 16 :=
    norm_le215_box (by linarith) hσ2 (by linarith) ht2 (by norm_num) (by norm_num)
  have htail : ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ (15 / 88 : ℝ) := by
    calc ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖
        ≤ (15 / 16 : ℝ) * (2 / 11 : ℝ) := tail_le215_half hσ1 hnorm (by norm_num)
      _ = 15 / 88 := by norm_num
  refine eta_norm_ge215_of_partial boxS215a boxT215a (by norm_num [boxS215a]) s hσ ht
    (c := (1 / 20 : ℝ)) (t := (15 / 88 : ℝ)) ?_ htail
  linarith [hR]


/-- **Narrow box c certificate (positive):** `‖η(s)‖ ≥ 3/20`.  Kernel
endpoint (`63/320`) minus tail (`3/64`) is `3/20`. -/
theorem eta_box215_c :
    ∀ s : ℂ, (3 / 4 : ℝ) ≤ s.re → s.re ≤ 49 / 64 → (3 / 4 : ℝ) ≤ s.im →
      s.im ≤ 49 / 64 → (3 / 20 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht1 ht2
  have hσ : boxS215c.Mem s.re := by
    constructor
    · rw [boxS215c_lo]; exact hσ1
    · rw [boxS215c_hi]; exact hσ2
  have ht : boxT215a.Mem s.im := by
    constructor
    · rw [boxT215a_lo]; exact ht1
    · rw [boxT215a_hi]; exact ht2
  have hR : ((63 / 320 : ℚ) : ℝ) ≤ ((partialReal215 boxS215c boxT215a 64).lo : ℝ) := by
    exact_mod_cast partialReal215_c_lo
  norm_num at hR
  have hnorm : ‖s‖ ≤ 9 / 8 :=
    norm_le215_box (by linarith) hσ2 (by linarith) ht2 (by norm_num) (by norm_num)
  have htail : ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ (3 / 64 : ℝ) := by
    calc ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖
        ≤ (9 / 8 : ℝ) * (1 / 24 : ℝ) := tail_le215_threeq hσ1 hnorm (by norm_num)
      _ = 3 / 64 := by norm_num
  refine eta_norm_ge215_of_partial boxS215c boxT215a (by norm_num [boxS215c]) s hσ ht
    (c := (3 / 20 : ℝ)) (t := (3 / 64 : ℝ)) ?_ htail
  linarith [hR]

/-- **Narrow box d certificate (positive):** `‖η(s)‖ ≥ 1/25`.  Kernel
endpoint (`131/1400`) minus tail (`3/56`) is `1/25`.  With the Phase 212
quarter table this box was negative (`-1/12` in Phase 213). -/
theorem eta_box215_d :
    ∀ s : ℂ, (3 / 4 : ℝ) ≤ s.re → s.re ≤ 49 / 64 → (1 : ℝ) ≤ s.im →
      s.im ≤ 65 / 64 → (1 / 25 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht1 ht2
  have hσ : boxS215c.Mem s.re := by
    constructor
    · rw [boxS215c_lo]; exact hσ1
    · rw [boxS215c_hi]; exact hσ2
  have ht : boxT215b.Mem s.im := by
    constructor
    · rw [boxT215b_lo]; exact ht1
    · rw [boxT215b_hi]; exact ht2
  have hR : ((131 / 1400 : ℚ) : ℝ) ≤ ((partialReal215 boxS215c boxT215b 64).lo : ℝ) := by
    exact_mod_cast partialReal215_d_lo
  norm_num at hR
  have hnorm : ‖s‖ ≤ 9 / 7 :=
    norm_le215_box (by linarith) hσ2 (by linarith) ht2 (by norm_num) (by norm_num)
  have htail : ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ (3 / 56 : ℝ) := by
    calc ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖
        ≤ (9 / 7 : ℝ) * (1 / 24 : ℝ) := tail_le215_threeq hσ1 hnorm (by norm_num)
      _ = 3 / 56 := by norm_num
  refine eta_norm_ge215_of_partial boxS215c boxT215b (by norm_num [boxS215c]) s hσ ht
    (c := (1 / 25 : ℝ)) (t := (3 / 56 : ℝ)) ?_ htail
  linarith [hR]









/-! ## 8. Assembly: the certified positive region -/

/-- **Certified positive region (Tier B):** on the union of the three
positive narrow boxes a, c, d,
`[1/2, 33/64] × [3/4, 49/64] ∪ [3/4, 49/64] × [3/4, 49/64] ∪
[3/4, 49/64] × [1, 65/64]`, `‖η(s)‖ ≥ 1/25`, since
`1/25 = min (1/20) (3/20) (1/25)` is the smallest of the three positive
box constants.  This is one more positive box than Phase 213 (where only
box c was positive, with `c = 1/10`); here a and d also turn positive
under the `1/16`-width log table. -/
theorem eta_lower_certified_region215 :
    ∀ s : ℂ,
      (((1 / 2 : ℝ) ≤ s.re ∧ s.re ≤ 33 / 64 ∧ (3 / 4 : ℝ) ≤ s.im ∧ s.im ≤ 49 / 64) ∨
        ((3 / 4 : ℝ) ≤ s.re ∧ s.re ≤ 49 / 64 ∧ (3 / 4 : ℝ) ≤ s.im ∧ s.im ≤ 49 / 64) ∨
        ((3 / 4 : ℝ) ≤ s.re ∧ s.re ≤ 49 / 64 ∧ (1 : ℝ) ≤ s.im ∧ s.im ≤ 65 / 64)) →
      (1 / 25 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s h
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · have h := eta_box215_a s h1 h2 h3 h4
    linarith
  · have h := eta_box215_c s h1 h2 h3 h4
    linarith
  · have h := eta_box215_d s h1 h2 h3 h4
    linarith

end ProofGen.Erdos479
