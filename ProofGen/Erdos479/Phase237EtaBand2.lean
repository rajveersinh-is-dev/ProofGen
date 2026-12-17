module

public import ProofGen.Erdos479.Phase237EtaBoxes
public import ProofGen.Erdos479.Phase218BoxesC
public import ProofGen.Erdos479.Phase218BoxesD
public import ProofGen.Erdos479.Phase232PartialReHalf

/-!
# Erdős 479: Phase 237b — extending the critical-line eta boxes into the band

Phase 237 (`Phase237EtaBoxes`) assembled the Phase 218C/218D boxes and recorded
that on the critical line the box method covers `13/16 ≤ |t| ≤ 53/64`, leaving
the band `3/4 < |t| < 2` uncovered at `(3/4, 13/16) ∪ (53/64, 2)`.  This file
extends the box-covered critical-line region with two new low-`σ` boxes,
certified by the stack-safe chunk method of Phases 216–217
(`chunkReal217`, `partialReal215_lo_eq_chunks217`, `tail_le215_half`,
`eta_norm_ge215_of_partial`).

## The two new boxes

Both sit in the lowest `σ`-strip `boxS218C_1 = [1/2, 33/64]` (the only Phase 217
grid strip containing the critical line `σ = 1/2`):

* box A: `t ∈ [3/4, 13/16]` (`boxT237b_0`, the strip just below the Phase 217
  grid, which starts at `13/16`) — the interval `(3/4, 13/16)`;
* box B: `t ∈ [53/64, 27/32]` (`boxT218C_2`, `ti_1` of the Phase 217 grid) —
  the interval `(53/64, 27/32]` inside `(53/64, 2)`.

Screening is by the exact-rational mirror quoted in the Phase 218C docstring:
the `si_0` strip at `ti_1` is positive (best lower `≈ 0.0123`) while `ti_2`,
`ti_3` have no positive low-`σ` box.  The exact `K = 64` partial real lower
endpoints of the two boxes, obtained by evaluating the same computable
interval operations (`#eval` of `partialReal215`), are `≈ 0.188337` (A) and
`≈ 0.194157` (B); each chunk is certified separately by an exact-rational
`norm_num` lemma on eight pairs with the bound floored to `/1000`:

* A: chunks `53/200, -13/1000, -2/125, -7/500, -3/250, -1/100, -9/1000,
  -1/125`, combined partial `183/1000`;
* B: chunks `279/1000, -15/1000, -19/1000, -2/125, -13/1000, -11/1000,
  -9/1000, -7/1000`, combined partial `189/1000`.

Tail: `‖s‖ ≤ 31/32` on A (`(33/64)² + (13/16)² = 3793/4096 ≤ (31/32)²`) gives
`tail ≤ (31/32)·(2/11) = 31/176`; `‖s‖ ≤ 1` on B (`4005/4096 ≤ 1`) gives
`tail ≤ 2/11`.  Hence both boxes give `‖η‖ ≥ 1/200`:
`183/1000 − 31/176 ≈ 0.00686` and `189/1000 − 2/11 ≈ 0.00718`.

## Result on the critical line (`|t|`)

Covered by boxes after this file: `[3/4, 27/32]` (old `[13/16, 53/64]`, new
`[3/4, 13/16]` and `[53/64, 27/32]`), with `‖η(1/2+it)‖ ≥ 1/200` on
`[3/4, 27/32]` (`eta_lower_certified_region237b`).  The remaining uncovered
part of the band `3/4 < |t| < 2` is `(27/32, 2)` (`band237b_covered`).

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Finset MeasureTheory
open scoped Topology Interval

/-! ## 1. The new t-box of box A -/

/-- t-box `[3/4, 13/16]` of box A (the strip below the Phase 217 grid). -/
def boxT237b_0 : RatInterval := ⟨3 / 4, 13 / 16, by norm_num⟩

theorem boxT237b_0_lo : ((boxT237b_0.lo : ℚ) : ℝ) = (3 / 4 : ℝ) := by norm_num [boxT237b_0]
theorem boxT237b_0_hi : ((boxT237b_0.hi : ℚ) : ℝ) = (13 / 16 : ℝ) := by norm_num [boxT237b_0]

/-! ## 2. Chunk certificates: eight pairs at a time

Each lemma is a separate exact-rational `norm_num` proof on eight pairs only
(on `boxS218C_1 × boxT237b_0` for box A, `boxS218C_1 × boxT218C_2` for box B),
with only the sixteen `k214_eq_*` values the chunk's log hulls need.  Bounds
are the exact chunk lower endpoints floored to `/1000`. -/

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box A, chunk 0 (pairs 0–7):** lower endpoint at least
`53/200` on `boxS218C_1 × boxT237b_0`. -/
theorem chunk237b_A_0 :
    (53 / 200 : ℚ) ≤ (chunkReal217 boxS218C_1 boxT237b_0 0).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_1, k214_eq_2, k214_eq_3, k214_eq_4, k214_eq_5, k214_eq_6, k214_eq_7, k214_eq_8,
    k214_eq_9, k214_eq_10, k214_eq_11, k214_eq_12, k214_eq_13, k214_eq_14, k214_eq_15, k214_eq_16,
    boxS218C_1, boxT237b_0, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box A, chunk 1 (pairs 8–15):** lower endpoint at least
`-13/1000`. -/
theorem chunk237b_A_1 :
    (-13 / 1000 : ℚ) ≤ (chunkReal217 boxS218C_1 boxT237b_0 8).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_17, k214_eq_18, k214_eq_19, k214_eq_20, k214_eq_21, k214_eq_22, k214_eq_23, k214_eq_24,
    k214_eq_25, k214_eq_26, k214_eq_27, k214_eq_28, k214_eq_29, k214_eq_30, k214_eq_31, k214_eq_32,
    boxS218C_1, boxT237b_0, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box A, chunk 2 (pairs 16–23):** lower endpoint at least
`-2/125`. -/
theorem chunk237b_A_2 :
    (-2 / 125 : ℚ) ≤ (chunkReal217 boxS218C_1 boxT237b_0 16).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_33, k214_eq_34, k214_eq_35, k214_eq_36, k214_eq_37, k214_eq_38, k214_eq_39, k214_eq_40,
    k214_eq_41, k214_eq_42, k214_eq_43, k214_eq_44, k214_eq_45, k214_eq_46, k214_eq_47, k214_eq_48,
    boxS218C_1, boxT237b_0, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box A, chunk 3 (pairs 24–31):** lower endpoint at least
`-7/500`. -/
theorem chunk237b_A_3 :
    (-7 / 500 : ℚ) ≤ (chunkReal217 boxS218C_1 boxT237b_0 24).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_49, k214_eq_50, k214_eq_51, k214_eq_52, k214_eq_53, k214_eq_54, k214_eq_55, k214_eq_56,
    k214_eq_57, k214_eq_58, k214_eq_59, k214_eq_60, k214_eq_61, k214_eq_62, k214_eq_63, k214_eq_64,
    boxS218C_1, boxT237b_0, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box A, chunk 4 (pairs 32–39):** lower endpoint at least
`-3/250`. -/
theorem chunk237b_A_4 :
    (-3 / 250 : ℚ) ≤ (chunkReal217 boxS218C_1 boxT237b_0 32).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_65, k214_eq_66, k214_eq_67, k214_eq_68, k214_eq_69, k214_eq_70, k214_eq_71, k214_eq_72,
    k214_eq_73, k214_eq_74, k214_eq_75, k214_eq_76, k214_eq_77, k214_eq_78, k214_eq_79, k214_eq_80,
    boxS218C_1, boxT237b_0, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box A, chunk 5 (pairs 40–47):** lower endpoint at least
`-1/100`. -/
theorem chunk237b_A_5 :
    (-1 / 100 : ℚ) ≤ (chunkReal217 boxS218C_1 boxT237b_0 40).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_81, k214_eq_82, k214_eq_83, k214_eq_84, k214_eq_85, k214_eq_86, k214_eq_87, k214_eq_88,
    k214_eq_89, k214_eq_90, k214_eq_91, k214_eq_92, k214_eq_93, k214_eq_94, k214_eq_95, k214_eq_96,
    boxS218C_1, boxT237b_0, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box A, chunk 6 (pairs 48–55):** lower endpoint at least
`-9/1000`. -/
theorem chunk237b_A_6 :
    (-9 / 1000 : ℚ) ≤ (chunkReal217 boxS218C_1 boxT237b_0 48).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_97, k214_eq_98, k214_eq_99, k214_eq_100, k214_eq_101, k214_eq_102, k214_eq_103, k214_eq_104,
    k214_eq_105, k214_eq_106, k214_eq_107, k214_eq_108, k214_eq_109, k214_eq_110, k214_eq_111, k214_eq_112,
    boxS218C_1, boxT237b_0, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box A, chunk 7 (pairs 56–63):** lower endpoint at least
`-1/125`. -/
theorem chunk237b_A_7 :
    (-1 / 125 : ℚ) ≤ (chunkReal217 boxS218C_1 boxT237b_0 56).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_113, k214_eq_114, k214_eq_115, k214_eq_116, k214_eq_117, k214_eq_118, k214_eq_119, k214_eq_120,
    k214_eq_121, k214_eq_122, k214_eq_123, k214_eq_124, k214_eq_125, k214_eq_126, k214_eq_127, k214_eq_128,
    boxS218C_1, boxT237b_0, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box B, chunk 0 (pairs 0–7):** lower endpoint at least
`279/1000` on `boxS218C_1 × boxT218C_2`. -/
theorem chunk237b_B_0 :
    (279 / 1000 : ℚ) ≤ (chunkReal217 boxS218C_1 boxT218C_2 0).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_1, k214_eq_2, k214_eq_3, k214_eq_4, k214_eq_5, k214_eq_6, k214_eq_7, k214_eq_8,
    k214_eq_9, k214_eq_10, k214_eq_11, k214_eq_12, k214_eq_13, k214_eq_14, k214_eq_15, k214_eq_16,
    boxS218C_1, boxT218C_2, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box B, chunk 1 (pairs 8–15):** lower endpoint at least
`-15/1000`. -/
theorem chunk237b_B_1 :
    (-15 / 1000 : ℚ) ≤ (chunkReal217 boxS218C_1 boxT218C_2 8).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_17, k214_eq_18, k214_eq_19, k214_eq_20, k214_eq_21, k214_eq_22, k214_eq_23, k214_eq_24,
    k214_eq_25, k214_eq_26, k214_eq_27, k214_eq_28, k214_eq_29, k214_eq_30, k214_eq_31, k214_eq_32,
    boxS218C_1, boxT218C_2, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box B, chunk 2 (pairs 16–23):** lower endpoint at least
`-19/1000`. -/
theorem chunk237b_B_2 :
    (-19 / 1000 : ℚ) ≤ (chunkReal217 boxS218C_1 boxT218C_2 16).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_33, k214_eq_34, k214_eq_35, k214_eq_36, k214_eq_37, k214_eq_38, k214_eq_39, k214_eq_40,
    k214_eq_41, k214_eq_42, k214_eq_43, k214_eq_44, k214_eq_45, k214_eq_46, k214_eq_47, k214_eq_48,
    boxS218C_1, boxT218C_2, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box B, chunk 3 (pairs 24–31):** lower endpoint at least
`-2/125`. -/
theorem chunk237b_B_3 :
    (-2 / 125 : ℚ) ≤ (chunkReal217 boxS218C_1 boxT218C_2 24).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_49, k214_eq_50, k214_eq_51, k214_eq_52, k214_eq_53, k214_eq_54, k214_eq_55, k214_eq_56,
    k214_eq_57, k214_eq_58, k214_eq_59, k214_eq_60, k214_eq_61, k214_eq_62, k214_eq_63, k214_eq_64,
    boxS218C_1, boxT218C_2, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box B, chunk 4 (pairs 32–39):** lower endpoint at least
`-13/1000`. -/
theorem chunk237b_B_4 :
    (-13 / 1000 : ℚ) ≤ (chunkReal217 boxS218C_1 boxT218C_2 32).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_65, k214_eq_66, k214_eq_67, k214_eq_68, k214_eq_69, k214_eq_70, k214_eq_71, k214_eq_72,
    k214_eq_73, k214_eq_74, k214_eq_75, k214_eq_76, k214_eq_77, k214_eq_78, k214_eq_79, k214_eq_80,
    boxS218C_1, boxT218C_2, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box B, chunk 5 (pairs 40–47):** lower endpoint at least
`-11/1000`. -/
theorem chunk237b_B_5 :
    (-11 / 1000 : ℚ) ≤ (chunkReal217 boxS218C_1 boxT218C_2 40).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_81, k214_eq_82, k214_eq_83, k214_eq_84, k214_eq_85, k214_eq_86, k214_eq_87, k214_eq_88,
    k214_eq_89, k214_eq_90, k214_eq_91, k214_eq_92, k214_eq_93, k214_eq_94, k214_eq_95, k214_eq_96,
    boxS218C_1, boxT218C_2, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box B, chunk 6 (pairs 48–55):** lower endpoint at least
`-9/1000`. -/
theorem chunk237b_B_6 :
    (-9 / 1000 : ℚ) ≤ (chunkReal217 boxS218C_1 boxT218C_2 48).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_97, k214_eq_98, k214_eq_99, k214_eq_100, k214_eq_101, k214_eq_102, k214_eq_103, k214_eq_104,
    k214_eq_105, k214_eq_106, k214_eq_107, k214_eq_108, k214_eq_109, k214_eq_110, k214_eq_111, k214_eq_112,
    boxS218C_1, boxT218C_2, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box B, chunk 7 (pairs 56–63):** lower endpoint at least
`-7/1000`. -/
theorem chunk237b_B_7 :
    (-7 / 1000 : ℚ) ≤ (chunkReal217 boxS218C_1 boxT218C_2 56).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_113, k214_eq_114, k214_eq_115, k214_eq_116, k214_eq_117, k214_eq_118, k214_eq_119, k214_eq_120,
    k214_eq_121, k214_eq_122, k214_eq_123, k214_eq_124, k214_eq_125, k214_eq_126, k214_eq_127, k214_eq_128,
    boxS218C_1, boxT218C_2, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

/-! ## 3. Combined `K = 64` partial lower endpoints -/

/-- **Combined partial endpoint, box A:** at least `183/1000` (the sum of the
eight `/1000`-floored chunk bounds; exact endpoint `≈ 0.188337`). -/
theorem partialReal237b_A_lo :
    (183 / 1000 : ℚ) ≤ (partialReal215 boxS218C_1 boxT237b_0 64).lo := by
  rw [partialReal215_lo_eq_chunks217]
  linarith [chunk237b_A_0, chunk237b_A_1, chunk237b_A_2, chunk237b_A_3,
    chunk237b_A_4, chunk237b_A_5, chunk237b_A_6, chunk237b_A_7]

/-- **Combined partial endpoint, box B:** at least `189/1000` (the sum of the
eight `/1000`-floored chunk bounds; exact endpoint `≈ 0.194157`). -/
theorem partialReal237b_B_lo :
    (189 / 1000 : ℚ) ≤ (partialReal215 boxS218C_1 boxT218C_2 64).lo := by
  rw [partialReal215_lo_eq_chunks217]
  linarith [chunk237b_B_0, chunk237b_B_1, chunk237b_B_2, chunk237b_B_3,
    chunk237b_B_4, chunk237b_B_5, chunk237b_B_6, chunk237b_B_7]

/-! ## 4. Box lower bounds for `‖η(s)‖` -/

/-- **Box A certificate (positive):** `‖η(s)‖ ≥ 1/200` on
`[1/2, 33/64] × [3/4, 13/16]`.  Combined chunk endpoint `183/1000` minus the
tail for `Re s ≥ 1/2` (`(31/32)·(2/11) = 31/176`, with `‖s‖ ≤ 31/32`) is
`≥ 1/200`. -/
theorem eta_box237b_A :
    ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 33 / 64 → (3 / 4 : ℝ) ≤ s.im →
      s.im ≤ 13 / 16 → (1 / 200 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht1 ht2
  have hσ : boxS218C_1.Mem s.re := by
    constructor
    · rw [boxS218C_1_lo]; exact hσ1
    · rw [boxS218C_1_hi]; exact hσ2
  have ht : boxT237b_0.Mem s.im := by
    constructor
    · rw [boxT237b_0_lo]; exact ht1
    · rw [boxT237b_0_hi]; exact ht2
  have hR : (((183 / 1000 : ℚ)) : ℝ) ≤
      ((partialReal215 boxS218C_1 boxT237b_0 64).lo : ℝ) := by
    exact_mod_cast partialReal237b_A_lo
  norm_num at hR
  have hnorm : ‖s‖ ≤ 31 / 32 :=
    norm_le215_box (by linarith) hσ2 (by linarith) ht2 (by norm_num) (by norm_num)
  have htail : ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ (31 / 176 : ℝ) := by
    calc ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖
        ≤ (31 / 32 : ℝ) * (2 / 11 : ℝ) := tail_le215_half hσ1 hnorm (by norm_num)
      _ = 31 / 176 := by norm_num
  refine eta_norm_ge215_of_partial boxS218C_1 boxT237b_0 (by norm_num [boxS218C_1]) s hσ ht
    (c := (1 / 200 : ℝ)) (t := (31 / 176 : ℝ)) ?_ htail
  linarith [hR]

/-- **Box B certificate (positive):** `‖η(s)‖ ≥ 1/200` on
`[1/2, 33/64] × [53/64, 27/32]`.  Combined chunk endpoint `189/1000` minus the
tail for `Re s ≥ 1/2` (`1·(2/11) = 2/11`, with `‖s‖ ≤ 1`) is `≥ 1/200`. -/
theorem eta_box237b_B :
    ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 33 / 64 → (53 / 64 : ℝ) ≤ s.im →
      s.im ≤ 27 / 32 → (1 / 200 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht1 ht2
  have hσ : boxS218C_1.Mem s.re := by
    constructor
    · rw [boxS218C_1_lo]; exact hσ1
    · rw [boxS218C_1_hi]; exact hσ2
  have ht : boxT218C_2.Mem s.im := by
    constructor
    · rw [boxT218C_2_lo]; exact ht1
    · rw [boxT218C_2_hi]; exact ht2
  have hR : (((189 / 1000 : ℚ)) : ℝ) ≤
      ((partialReal215 boxS218C_1 boxT218C_2 64).lo : ℝ) := by
    exact_mod_cast partialReal237b_B_lo
  norm_num at hR
  have hnorm : ‖s‖ ≤ 1 :=
    norm_le215_box (by linarith) hσ2 (by linarith) ht2 (by norm_num) (by norm_num)
  have htail : ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ (2 / 11 : ℝ) := by
    calc ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖
        ≤ (1 : ℝ) * (2 / 11 : ℝ) := tail_le215_half hσ1 hnorm (by norm_num)
      _ = 2 / 11 := by norm_num
  refine eta_norm_ge215_of_partial boxS218C_1 boxT218C_2 (by norm_num [boxS218C_1]) s hσ ht
    (c := (1 / 200 : ℝ)) (t := (2 / 11 : ℝ)) ?_ htail
  linarith [hR]

/-! ## 5. The new region predicate and the extended certified region -/

/-- The new region of Phase 237b: box A `[1/2, 33/64] × [3/4, 13/16]` or box B
`[1/2, 33/64] × [53/64, 27/32]` (intervals in the lower half-plane; the
conjugate side is covered by `‖η(conj s)‖ = ‖η s‖`). -/
def Region237b (s : ℂ) : Prop :=
  ((1 / 2 : ℝ) ≤ s.re ∧ s.re ≤ 33 / 64 ∧ (3 / 4 : ℝ) ≤ s.im ∧ s.im ≤ 13 / 16) ∨
    ((1 / 2 : ℝ) ≤ s.re ∧ s.re ≤ 33 / 64 ∧ (53 / 64 : ℝ) ≤ s.im ∧ s.im ≤ 27 / 32)

/-- **The new boxes give `‖η(s)‖ ≥ 1/200`** on `Region237b`
(`min (1/200) (1/200) = 1/200`). -/
theorem eta_lower_region237b {s : ℂ} (h : Region237b s) :
    (1 / 200 : ℝ) ≤ ‖dirichletEta s‖ := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact eta_box237b_A s h1 h2 h3 h4
  · exact eta_box237b_B s h1 h2 h3 h4

/-- The certified region extended by the Phase 237b boxes:
`CertifiedRegion237 ∪ Region237b`. -/
def CertifiedRegion237b (s : ℂ) : Prop :=
  CertifiedRegion237 s ∨ Region237b s

/-- **Bridge:** the Phase 237 certified region is contained in the extended
region `CertifiedRegion237b`. -/
theorem certifiedRegion237_subset237b {s : ℂ} (h : CertifiedRegion237 s) :
    CertifiedRegion237b s := Or.inl h

/-- **Extended certified region:** `‖η(s)‖ ≥ 1/200` on
`CertifiedRegion237 ∪ Region237b`
(`min (1/200) (1/200) = 1/200`). -/
theorem eta_lower_certifiedRegion237b {s : ℂ} (hs : CertifiedRegion237b s) :
    (1 / 200 : ℝ) ≤ ‖dirichletEta s‖ := by
  rcases hs with h | h
  · exact eta_lower_certified_region237 h
  · exact eta_lower_region237b h

/-! ## 6. The critical line -/

/-- **Critical-line lower bound on the new union `[3/4, 27/32]`:**
`‖η(1/2 + it)‖ ≥ 1/200`, from box A on `[3/4, 13/16]`, the Phase 218C box 1 on
`[13/16, 53/64]` (`≥ 1/50`) and box B on `[53/64, 27/32]`. -/
theorem eta_lower_criticalLine237b (t : ℝ) (h1 : (3 / 4 : ℝ) ≤ t)
    (h2 : t ≤ 27 / 32) :
    (1 / 200 : ℝ) ≤ ‖dirichletEta (halfLine231 t)‖ := by
  rcases le_or_gt t (13 / 16) with h | h
  · exact eta_box237b_A (halfLine231 t)
      (by rw [halfLine231_re])
      (by rw [halfLine231_re]; norm_num)
      (by rw [halfLine231_im]; exact h1)
      (by rw [halfLine231_im]; exact h)
  rcases le_or_gt t (53 / 64) with h' | h'
  · have hη := eta_half_lower218C t (by linarith) h'
    linarith
  · exact eta_box237b_B (halfLine231 t)
      (by rw [halfLine231_re])
      (by rw [halfLine231_re]; norm_num)
      (by rw [halfLine231_im]; exact h'.le)
      (by rw [halfLine231_im]; exact h2)

/-- **Target of Phase 237b:** there is `c > 0` with
`‖η(1/2 + it)‖ ≥ c` for all `t` in the new union `[3/4, 27/32]` (which extends the
box-covered critical line beyond `53/64` to `27/32` and into `(3/4, 13/16)`). -/
theorem eta_lower_certified_region237b :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, t ∈ Set.Icc (3 / 4 : ℝ) (27 / 32) →
      c ≤ ‖dirichletEta (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
  refine ⟨1 / 200, by norm_num, fun t ht => ?_⟩
  rw [← halfLine231_eq_form]
  exact eta_lower_criticalLine237b t ht.1 ht.2

/-- **Absolute-value form** of the new critical-line union:
`‖η(1/2+it)‖ ≥ 1/200` for `3/4 ≤ |t| ≤ 27/32` (the negative side by the
conjugation symmetry `‖η(conj s)‖ = ‖η s‖`). -/
theorem eta_lower_criticalLine237b_abs (t : ℝ) (h1 : (3 / 4 : ℝ) ≤ |t|)
    (h2 : |t| ≤ 27 / 32) :
    (1 / 200 : ℝ) ≤ ‖dirichletEta (halfLine231 t)‖ := by
  rcases abs_choice t with h | h
  · rw [h] at h1 h2
    exact eta_lower_criticalLine237b t h1 h2
  · rw [h] at h1 h2
    rw [← norm_halfLine_neg237 t]
    exact eta_lower_criticalLine237b (-t) (by linarith) (by linarith)

/-- Existential form of `eta_lower_criticalLine237b_abs`. -/
theorem eta_lower_certified_region237b_abs :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, (3 / 4 : ℝ) ≤ |t| → |t| ≤ 27 / 32 →
      c ≤ ‖dirichletEta (halfLine231 t)‖ :=
  ⟨1 / 200, by norm_num, fun t h1 h2 => eta_lower_criticalLine237b_abs t h1 h2⟩

/-! ## 7. Bridges into `CertifiedRegion237` -/

/-- **Bridge into `CertifiedRegion237`:** on the critical line over
`[13/16, 53/64]` the point `1/2 + it` lies in `CertifiedRegion237` (Phase 218C
box 1 is the first disjunct of `Region218C237`). -/
theorem certifiedRegion237_halfLine237b (t : ℝ) (h1 : (13 / 16 : ℝ) ≤ t)
    (h2 : t ≤ 53 / 64) : CertifiedRegion237 (halfLine231 t) := by
  refine Or.inr (Or.inl ?_)
  refine Or.inl ⟨?_, ?_, ?_, ?_⟩
  · rw [halfLine231_re]
  · rw [halfLine231_re]; norm_num
  · rw [halfLine231_im]; exact h1
  · rw [halfLine231_im]; exact h2

/-- **Bridge into `CertifiedRegion237b`:** every critical-line point with
`t ∈ [3/4, 27/32]` lies in `CertifiedRegion237 ∪ Region237b` (box A below the
Phase 218C region, `CertifiedRegion237` on the Phase 218C shadow, box B above). -/
theorem certifiedRegion237b_halfLine237b (t : ℝ) (h1 : (3 / 4 : ℝ) ≤ t)
    (h2 : t ≤ 27 / 32) : CertifiedRegion237b (halfLine231 t) := by
  rcases le_or_gt t (13 / 16) with h | h
  · refine Or.inr (Or.inl ⟨?_, ?_, ?_, ?_⟩)
    · rw [halfLine231_re]
    · rw [halfLine231_re]; norm_num
    · rw [halfLine231_im]; exact h1
    · rw [halfLine231_im]; exact h
  rcases le_or_gt t (53 / 64) with h' | h'
  · exact Or.inl (certifiedRegion237_halfLine237b t (by linarith) h')
  · refine Or.inr (Or.inr ⟨?_, ?_, ?_, ?_⟩)
    · rw [halfLine231_re]
    · rw [halfLine231_re]; norm_num
    · rw [halfLine231_im]; exact h'.le
    · rw [halfLine231_im]; exact h2

/-! ## 8. The new boxes are genuinely new -/

/-- Box B (`re ∈ [1/2, 33/64)`, `im ∈ (53/64, 27/32]`) is **not** in
`CertifiedRegion237`: `CertifiedRegion231` has `|im| ≤ 3/4` at `re < 1`,
`Region218C237` needs `im ≤ 53/64` or `re ≥ 33/64`, and `Region218D237` needs
`re ≥ 3/4`. -/
theorem not_certifiedRegion237_of_box237b_2 {s : ℂ}
    (_h1 : (1 / 2 : ℝ) ≤ s.re) (h2 : s.re < 33 / 64)
    (h3 : (53 / 64 : ℝ) < s.im) (_h4 : s.im ≤ 27 / 32) :
    ¬ CertifiedRegion237 s := by
  intro hc
  have him : (1 / 2 : ℝ) ≤ |s.im| := by
    rw [abs_of_pos (by linarith [h3])]
    linarith [h3]
  rcases hc with hc | hc | hc
  · rcases hc with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · rw [abs_of_pos (by linarith [h3])] at c
      linarith
    · rw [abs_of_pos (by linarith [h3])] at c
      linarith
    · rw [abs_of_pos (by linarith [h3])] at c
      linarith
    · linarith
    · linarith
  · rcases hc with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · linarith
    · linarith
    · linarith
  · rcases hc with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · linarith
    · linarith
    · linarith

/-- Box A (`re ∈ [1/2, 33/64)`, `im ∈ (3/4, 13/16)`) is **not** in
`CertifiedRegion237`: `CertifiedRegion231` needs `|im| ≤ 3/4` there,
`Region218C237` needs `im ≥ 13/16` or `re ≥ 33/64`, and `Region218D237` needs
`re ≥ 3/4`. -/
theorem not_certifiedRegion237_of_box237b_1 {s : ℂ}
    (_h1 : (1 / 2 : ℝ) ≤ s.re) (h2 : s.re < 33 / 64)
    (h3 : (3 / 4 : ℝ) < s.im) (h4 : s.im < 13 / 16) :
    ¬ CertifiedRegion237 s := by
  intro hc
  rcases hc with hc | hc | hc
  · rcases hc with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · rw [abs_of_pos (by linarith [h3])] at c
      linarith
    · rw [abs_of_pos (by linarith [h3])] at c
      linarith
    · rw [abs_of_pos (by linarith [h3])] at c
      linarith
    · linarith
    · linarith
  · rcases hc with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · linarith
    · linarith
    · linarith
  · rcases hc with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · linarith
    · linarith
    · linarith

/-! ## 9. Bookkeeping of the band `3/4 < |t| < 2` -/

/-- **Coverage on the critical line inside the band `3/4 < |t| < 2` after
Phase 237b:** `‖η(1/2+it)‖ ≥ 1/200` for `3/4 ≤ |t| ≤ 27/32`, and every other
point of the band has `27/32 < |t| < 2`.  So the box-covered part of the band is
`[3/4, 27/32]` and the uncovered part is `(27/32, 2)` in `|t|`. -/
theorem band237b_covered :
    (∀ t : ℝ, (3 / 4 : ℝ) ≤ |t| → |t| ≤ 27 / 32 →
      (1 / 200 : ℝ) ≤ ‖dirichletEta (halfLine231 t)‖) ∧
    (∀ t : ℝ, 3 / 4 < |t| → |t| < 2 →
      ¬ ((3 / 4 : ℝ) ≤ |t| ∧ |t| ≤ 27 / 32) → (27 / 32 : ℝ) < |t| ∧ |t| < 2) := by
  refine ⟨fun t h1 h2 => ?_, fun t h1 h2 h3 => ?_⟩
  · exact eta_lower_criticalLine237b_abs t h1 h2
  · refine ⟨?_, h2⟩
    rcases le_or_gt |t| (27 / 32) with h | h
    · exact absurd ⟨h1.le, h⟩ h3
    · exact h

end ProofGen.Erdos479
