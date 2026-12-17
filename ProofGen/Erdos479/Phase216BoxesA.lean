module

public import ProofGen.Erdos479.Phase215KernelBoxesFine

/-!
# Erdős 479: Phase 216A — kernel-certified eta boxes adjacent to Phase 215 a/c/d

Four boxes in `[1/2, 1] × [3/4, 5/4]` adjacent (in `σ` or `t`) to the three
positive narrow boxes of Phase 215, certified by the real-part lower endpoint
of the `K = 64` Phase 215 partial enclosure minus a per-box tail
(`tail_le215_half`, `norm_le215_box`, `eta_norm_ge215_of_partial` from
Phase 215).  Exact-rational simulation of the identical interval operations
(the same simulation reproduces Phase 215's endpoints `0.2416, 0.0701, 0.2219,
0.1020` for its boxes a–d) gives partial real lower endpoints
`≈ 0.2326, 0.2396, 0.2309, 0.2050` for boxes 1–4 below — all positive after
subtracting the tails.

* box 1: `[1/2, 33/64] × [49/64, 25/32]` (`t`-strip above 215a), `c = 1/20`
  (partial `≥ 23/100`, tail `15/88`);
* box 2: `[33/64, 17/32] × [3/4, 49/64]` (`σ`-strip right of 215a), `c = 1/20`
  (partial `≥ 47/200`, tail `15/88`);
* box 3: `[33/64, 17/32] × [49/64, 25/32]` (diagonal corner), `c = 1/20`
  (partial `≥ 57/250`, tail `31/176`);
* box 4: `[1/2, 33/64] × [25/32, 13/16]` (next `t`-strip above 215a), `c = 1/50`
  (partial `≥ 1/5`, tail `31/176`).

Stack safety: unlike Phase 215's single 64-pair `norm_num` certificates (a
12-certificate version there crashed the checker with a stack overflow), each
certificate here is split into eight chunks of 8 pairs.  Each chunk lemma
bounds `(sumRange206 f (8c+8)).lo - (sumRange206 f (8c)).lo` — via the generic
concatenation lemma `sumRange206_lo_split216` — by an explicit multiple of
`1/1000` (the exact chunk lower endpoint floored to `/1000`), proved by
`norm_num` over only those 8 pairs, reaching `logI214` through the concrete
`k214_eq_*` values of Phase 215 §1b for the 16 indices the chunk needs.  The
eight bounds telescope by `linarith` to the `K = 64` partial lower bound in
`partialReal216_*_lo`; no `norm_num` ever sees more than 8 pairs.

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Finset MeasureTheory
open scoped Topology Interval

/-! ## 1. Splitting `sumRange206` lower endpoints -/

/-- Successor lower endpoint of `sumRange206`, definitionally. -/
theorem sumRange206_succ_lo216 (f : ℕ → RatInterval) (n : ℕ) :
    (RatInterval.sumRange206 f (n + 1)).lo =
      (RatInterval.sumRange206 f n).lo + (f n).lo := rfl

/-- **Concatenation of `sumRange206` lower endpoints:** the lower endpoint of
the sum over `a + b` terms is the lower endpoint over the first `a` terms plus
the lower endpoint of the reindexed tail sum.  This is what makes the
8-pair chunk certificates telescope. -/
theorem sumRange206_lo_split216 (f : ℕ → RatInterval) (a b : ℕ) :
    (RatInterval.sumRange206 f (a + b)).lo =
      (RatInterval.sumRange206 f a).lo +
        (RatInterval.sumRange206 (fun j => f (a + j)) b).lo := by
  induction b generalizing a with
  | zero =>
      simp [RatInterval.sumRange206, RatInterval.point]
  | succ b ih =>
      have h1 : a + (b + 1) = (a + b) + 1 := by omega
      rw [h1, sumRange206_succ_lo216, ih, sumRange206_succ_lo216, add_assoc]

/-! ## 2. The new boxes -/

/-- σ-box adjacent right of Phase 215 box a: `[33/64, 17/32]`. -/
def boxS216b : RatInterval := ⟨33 / 64, 17 / 32, by norm_num⟩

/-- t-box adjacent above Phase 215 box a: `[49/64, 25/32]`. -/
def boxT216b : RatInterval := ⟨49 / 64, 25 / 32, by norm_num⟩

/-- t-box two strips above Phase 215 box a: `[25/32, 13/16]` (width `2/64`). -/
def boxT216c : RatInterval := ⟨25 / 32, 13 / 16, by norm_num⟩

theorem boxS216b_lo : ((boxS216b.lo : ℚ) : ℝ) = (33 / 64 : ℝ) := by norm_num [boxS216b]
theorem boxS216b_hi : ((boxS216b.hi : ℚ) : ℝ) = (17 / 32 : ℝ) := by norm_num [boxS216b]
theorem boxT216b_lo : ((boxT216b.lo : ℚ) : ℝ) = (49 / 64 : ℝ) := by norm_num [boxT216b]
theorem boxT216b_hi : ((boxT216b.hi : ℚ) : ℝ) = (25 / 32 : ℝ) := by norm_num [boxT216b]
theorem boxT216c_lo : ((boxT216c.lo : ℚ) : ℝ) = (25 / 32 : ℝ) := by norm_num [boxT216c]
theorem boxT216c_hi : ((boxT216c.hi : ℚ) : ℝ) = (13 / 16 : ℝ) := by norm_num [boxT216c]

/-! ## 3. Chunk certificates: 8-pair `norm_num` lemmas, telescoped -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Box 1, chunk 0 (pairs 0–7): telescoping lower bound `291 / 1000` for the
8-pair segment, by exact rational `norm_num` over those 8 pairs only. -/
theorem chunk216_1_0 :
    (291 / 1000 : ℚ) ≤
      ((RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216b k).1) 8).lo -
        (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216b k).1) 0).lo) := by
  have hsplit := sumRange206_lo_split216 (fun k => (pairBox215 boxS215a boxT216b k).1) 0 8
  show (291 / 1000 : ℚ) ≤
    ((RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216b k).1) (0 + 8)).lo -
      (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216b k).1) 0).lo)
  rw [hsplit]
  simp only [add_sub_cancel_left]
  norm_num (config := { maxSteps := 2000000 }) [pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_1, k214_eq_2, k214_eq_3, k214_eq_4, k214_eq_5, k214_eq_6,
    k214_eq_7, k214_eq_8, k214_eq_9, k214_eq_10, k214_eq_11, k214_eq_12,
    k214_eq_13, k214_eq_14, k214_eq_15, k214_eq_16,
    boxS215a, boxT216b, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Box 1, chunk 1 (pairs 8–15): telescoping lower bound `-1 / 250` for the
8-pair segment, by exact rational `norm_num` over those 8 pairs only. -/
theorem chunk216_1_1 :
    (-1 / 250 : ℚ) ≤
      ((RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216b k).1) 16).lo -
        (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216b k).1) 8).lo) := by
  have hsplit := sumRange206_lo_split216 (fun k => (pairBox215 boxS215a boxT216b k).1) 8 8
  show (-1 / 250 : ℚ) ≤
    ((RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216b k).1) (8 + 8)).lo -
      (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216b k).1) 8).lo)
  rw [hsplit]
  simp only [add_sub_cancel_left]
  norm_num (config := { maxSteps := 2000000 }) [pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_17, k214_eq_18, k214_eq_19, k214_eq_20, k214_eq_21, k214_eq_22,
    k214_eq_23, k214_eq_24, k214_eq_25, k214_eq_26, k214_eq_27, k214_eq_28,
    k214_eq_29, k214_eq_30, k214_eq_31, k214_eq_32,
    boxS215a, boxT216b, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Box 1, chunk 2 (pairs 16–23): telescoping lower bound `-13 / 1000` for the
8-pair segment, by exact rational `norm_num` over those 8 pairs only. -/
theorem chunk216_1_2 :
    (-13 / 1000 : ℚ) ≤
      ((RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216b k).1) 24).lo -
        (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216b k).1) 16).lo) := by
  have hsplit := sumRange206_lo_split216 (fun k => (pairBox215 boxS215a boxT216b k).1) 16 8
  show (-13 / 1000 : ℚ) ≤
    ((RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216b k).1) (16 + 8)).lo -
      (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216b k).1) 16).lo)
  rw [hsplit]
  simp only [add_sub_cancel_left]
  norm_num (config := { maxSteps := 2000000 }) [pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_33, k214_eq_34, k214_eq_35, k214_eq_36, k214_eq_37, k214_eq_38,
    k214_eq_39, k214_eq_40, k214_eq_41, k214_eq_42, k214_eq_43, k214_eq_44,
    k214_eq_45, k214_eq_46, k214_eq_47, k214_eq_48,
    boxS215a, boxT216b, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Box 1, chunk 3 (pairs 24–31): telescoping lower bound `-11 / 1000` for the
8-pair segment, by exact rational `norm_num` over those 8 pairs only. -/
theorem chunk216_1_3 :
    (-11 / 1000 : ℚ) ≤
      ((RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216b k).1) 32).lo -
        (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216b k).1) 24).lo) := by
  have hsplit := sumRange206_lo_split216 (fun k => (pairBox215 boxS215a boxT216b k).1) 24 8
  show (-11 / 1000 : ℚ) ≤
    ((RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216b k).1) (24 + 8)).lo -
      (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216b k).1) 24).lo)
  rw [hsplit]
  simp only [add_sub_cancel_left]
  norm_num (config := { maxSteps := 2000000 }) [pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_49, k214_eq_50, k214_eq_51, k214_eq_52, k214_eq_53, k214_eq_54,
    k214_eq_55, k214_eq_56, k214_eq_57, k214_eq_58, k214_eq_59, k214_eq_60,
    k214_eq_61, k214_eq_62, k214_eq_63, k214_eq_64,
    boxS215a, boxT216b, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Box 1, chunk 4 (pairs 32–39): telescoping lower bound `-1 / 100` for the
8-pair segment, by exact rational `norm_num` over those 8 pairs only. -/
theorem chunk216_1_4 :
    (-1 / 100 : ℚ) ≤
      ((RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216b k).1) 40).lo -
        (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216b k).1) 32).lo) := by
  have hsplit := sumRange206_lo_split216 (fun k => (pairBox215 boxS215a boxT216b k).1) 32 8
  show (-1 / 100 : ℚ) ≤
    ((RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216b k).1) (32 + 8)).lo -
      (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216b k).1) 32).lo)
  rw [hsplit]
  simp only [add_sub_cancel_left]
  norm_num (config := { maxSteps := 2000000 }) [pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_65, k214_eq_66, k214_eq_67, k214_eq_68, k214_eq_69, k214_eq_70,
    k214_eq_71, k214_eq_72, k214_eq_73, k214_eq_74, k214_eq_75, k214_eq_76,
    k214_eq_77, k214_eq_78, k214_eq_79, k214_eq_80,
    boxS215a, boxT216b, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Box 1, chunk 5 (pairs 40–47): telescoping lower bound `-9 / 1000` for the
8-pair segment, by exact rational `norm_num` over those 8 pairs only. -/
theorem chunk216_1_5 :
    (-9 / 1000 : ℚ) ≤
      ((RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216b k).1) 48).lo -
        (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216b k).1) 40).lo) := by
  have hsplit := sumRange206_lo_split216 (fun k => (pairBox215 boxS215a boxT216b k).1) 40 8
  show (-9 / 1000 : ℚ) ≤
    ((RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216b k).1) (40 + 8)).lo -
      (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216b k).1) 40).lo)
  rw [hsplit]
  simp only [add_sub_cancel_left]
  norm_num (config := { maxSteps := 2000000 }) [pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_81, k214_eq_82, k214_eq_83, k214_eq_84, k214_eq_85, k214_eq_86,
    k214_eq_87, k214_eq_88, k214_eq_89, k214_eq_90, k214_eq_91, k214_eq_92,
    k214_eq_93, k214_eq_94, k214_eq_95, k214_eq_96,
    boxS215a, boxT216b, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Box 1, chunk 6 (pairs 48–55): telescoping lower bound `-7 / 1000` for the
8-pair segment, by exact rational `norm_num` over those 8 pairs only. -/
theorem chunk216_1_6 :
    (-7 / 1000 : ℚ) ≤
      ((RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216b k).1) 56).lo -
        (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216b k).1) 48).lo) := by
  have hsplit := sumRange206_lo_split216 (fun k => (pairBox215 boxS215a boxT216b k).1) 48 8
  show (-7 / 1000 : ℚ) ≤
    ((RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216b k).1) (48 + 8)).lo -
      (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216b k).1) 48).lo)
  rw [hsplit]
  simp only [add_sub_cancel_left]
  norm_num (config := { maxSteps := 2000000 }) [pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_97, k214_eq_98, k214_eq_99, k214_eq_100, k214_eq_101, k214_eq_102,
    k214_eq_103, k214_eq_104, k214_eq_105, k214_eq_106, k214_eq_107, k214_eq_108,
    k214_eq_109, k214_eq_110, k214_eq_111, k214_eq_112,
    boxS215a, boxT216b, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Box 1, chunk 7 (pairs 56–63): telescoping lower bound `-7 / 1000` for the
8-pair segment, by exact rational `norm_num` over those 8 pairs only. -/
theorem chunk216_1_7 :
    (-7 / 1000 : ℚ) ≤
      ((RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216b k).1) 64).lo -
        (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216b k).1) 56).lo) := by
  have hsplit := sumRange206_lo_split216 (fun k => (pairBox215 boxS215a boxT216b k).1) 56 8
  show (-7 / 1000 : ℚ) ≤
    ((RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216b k).1) (56 + 8)).lo -
      (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216b k).1) 56).lo)
  rw [hsplit]
  simp only [add_sub_cancel_left]
  norm_num (config := { maxSteps := 2000000 }) [pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_113, k214_eq_114, k214_eq_115, k214_eq_116, k214_eq_117, k214_eq_118,
    k214_eq_119, k214_eq_120, k214_eq_121, k214_eq_122, k214_eq_123, k214_eq_124,
    k214_eq_125, k214_eq_126, k214_eq_127, k214_eq_128,
    boxS215a, boxT216b, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]
/-- **Box 1 partial lower bound (telescoped chunks):**
`(partialReal215 boxS215a boxT216b 64).lo ≥ 23 / 100`, the sum of the eight
`1/1000`-floored chunk bounds. -/ 
theorem partialReal216_1_lo :
    (23 / 100 : ℚ) ≤ (partialReal215 boxS215a boxT216b 64).lo := by
  show (23 / 100 : ℚ) ≤ (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216b k).1) 64).lo
  have hzero : (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216b k).1) 0).lo = 0 := rfl
  linarith [chunk216_1_0, chunk216_1_1, chunk216_1_2, chunk216_1_3, chunk216_1_4, chunk216_1_5, chunk216_1_6, chunk216_1_7, hzero]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Box 2, chunk 0 (pairs 0–7): telescoping lower bound `29 / 100` for the
8-pair segment, by exact rational `norm_num` over those 8 pairs only. -/
theorem chunk216_2_0 :
    (29 / 100 : ℚ) ≤
      ((RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT215a k).1) 8).lo -
        (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT215a k).1) 0).lo) := by
  have hsplit := sumRange206_lo_split216 (fun k => (pairBox215 boxS216b boxT215a k).1) 0 8
  show (29 / 100 : ℚ) ≤
    ((RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT215a k).1) (0 + 8)).lo -
      (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT215a k).1) 0).lo)
  rw [hsplit]
  simp only [add_sub_cancel_left]
  norm_num (config := { maxSteps := 2000000 }) [pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_1, k214_eq_2, k214_eq_3, k214_eq_4, k214_eq_5, k214_eq_6,
    k214_eq_7, k214_eq_8, k214_eq_9, k214_eq_10, k214_eq_11, k214_eq_12,
    k214_eq_13, k214_eq_14, k214_eq_15, k214_eq_16,
    boxS216b, boxT215a, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Box 2, chunk 1 (pairs 8–15): telescoping lower bound `-3 / 1000` for the
8-pair segment, by exact rational `norm_num` over those 8 pairs only. -/
theorem chunk216_2_1 :
    (-3 / 1000 : ℚ) ≤
      ((RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT215a k).1) 16).lo -
        (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT215a k).1) 8).lo) := by
  have hsplit := sumRange206_lo_split216 (fun k => (pairBox215 boxS216b boxT215a k).1) 8 8
  show (-3 / 1000 : ℚ) ≤
    ((RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT215a k).1) (8 + 8)).lo -
      (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT215a k).1) 8).lo)
  rw [hsplit]
  simp only [add_sub_cancel_left]
  norm_num (config := { maxSteps := 2000000 }) [pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_17, k214_eq_18, k214_eq_19, k214_eq_20, k214_eq_21, k214_eq_22,
    k214_eq_23, k214_eq_24, k214_eq_25, k214_eq_26, k214_eq_27, k214_eq_28,
    k214_eq_29, k214_eq_30, k214_eq_31, k214_eq_32,
    boxS216b, boxT215a, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Box 2, chunk 2 (pairs 16–23): telescoping lower bound `-3 / 250` for the
8-pair segment, by exact rational `norm_num` over those 8 pairs only. -/
theorem chunk216_2_2 :
    (-3 / 250 : ℚ) ≤
      ((RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT215a k).1) 24).lo -
        (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT215a k).1) 16).lo) := by
  have hsplit := sumRange206_lo_split216 (fun k => (pairBox215 boxS216b boxT215a k).1) 16 8
  show (-3 / 250 : ℚ) ≤
    ((RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT215a k).1) (16 + 8)).lo -
      (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT215a k).1) 16).lo)
  rw [hsplit]
  simp only [add_sub_cancel_left]
  norm_num (config := { maxSteps := 2000000 }) [pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_33, k214_eq_34, k214_eq_35, k214_eq_36, k214_eq_37, k214_eq_38,
    k214_eq_39, k214_eq_40, k214_eq_41, k214_eq_42, k214_eq_43, k214_eq_44,
    k214_eq_45, k214_eq_46, k214_eq_47, k214_eq_48,
    boxS216b, boxT215a, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Box 2, chunk 3 (pairs 24–31): telescoping lower bound `-1 / 100` for the
8-pair segment, by exact rational `norm_num` over those 8 pairs only. -/
theorem chunk216_2_3 :
    (-1 / 100 : ℚ) ≤
      ((RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT215a k).1) 32).lo -
        (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT215a k).1) 24).lo) := by
  have hsplit := sumRange206_lo_split216 (fun k => (pairBox215 boxS216b boxT215a k).1) 24 8
  show (-1 / 100 : ℚ) ≤
    ((RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT215a k).1) (24 + 8)).lo -
      (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT215a k).1) 24).lo)
  rw [hsplit]
  simp only [add_sub_cancel_left]
  norm_num (config := { maxSteps := 2000000 }) [pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_49, k214_eq_50, k214_eq_51, k214_eq_52, k214_eq_53, k214_eq_54,
    k214_eq_55, k214_eq_56, k214_eq_57, k214_eq_58, k214_eq_59, k214_eq_60,
    k214_eq_61, k214_eq_62, k214_eq_63, k214_eq_64,
    boxS216b, boxT215a, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Box 2, chunk 4 (pairs 32–39): telescoping lower bound `-9 / 1000` for the
8-pair segment, by exact rational `norm_num` over those 8 pairs only. -/
theorem chunk216_2_4 :
    (-9 / 1000 : ℚ) ≤
      ((RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT215a k).1) 40).lo -
        (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT215a k).1) 32).lo) := by
  have hsplit := sumRange206_lo_split216 (fun k => (pairBox215 boxS216b boxT215a k).1) 32 8
  show (-9 / 1000 : ℚ) ≤
    ((RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT215a k).1) (32 + 8)).lo -
      (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT215a k).1) 32).lo)
  rw [hsplit]
  simp only [add_sub_cancel_left]
  norm_num (config := { maxSteps := 2000000 }) [pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_65, k214_eq_66, k214_eq_67, k214_eq_68, k214_eq_69, k214_eq_70,
    k214_eq_71, k214_eq_72, k214_eq_73, k214_eq_74, k214_eq_75, k214_eq_76,
    k214_eq_77, k214_eq_78, k214_eq_79, k214_eq_80,
    boxS216b, boxT215a, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Box 2, chunk 5 (pairs 40–47): telescoping lower bound `-1 / 125` for the
8-pair segment, by exact rational `norm_num` over those 8 pairs only. -/
theorem chunk216_2_5 :
    (-1 / 125 : ℚ) ≤
      ((RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT215a k).1) 48).lo -
        (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT215a k).1) 40).lo) := by
  have hsplit := sumRange206_lo_split216 (fun k => (pairBox215 boxS216b boxT215a k).1) 40 8
  show (-1 / 125 : ℚ) ≤
    ((RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT215a k).1) (40 + 8)).lo -
      (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT215a k).1) 40).lo)
  rw [hsplit]
  simp only [add_sub_cancel_left]
  norm_num (config := { maxSteps := 2000000 }) [pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_81, k214_eq_82, k214_eq_83, k214_eq_84, k214_eq_85, k214_eq_86,
    k214_eq_87, k214_eq_88, k214_eq_89, k214_eq_90, k214_eq_91, k214_eq_92,
    k214_eq_93, k214_eq_94, k214_eq_95, k214_eq_96,
    boxS216b, boxT215a, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Box 2, chunk 6 (pairs 48–55): telescoping lower bound `-7 / 1000` for the
8-pair segment, by exact rational `norm_num` over those 8 pairs only. -/
theorem chunk216_2_6 :
    (-7 / 1000 : ℚ) ≤
      ((RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT215a k).1) 56).lo -
        (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT215a k).1) 48).lo) := by
  have hsplit := sumRange206_lo_split216 (fun k => (pairBox215 boxS216b boxT215a k).1) 48 8
  show (-7 / 1000 : ℚ) ≤
    ((RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT215a k).1) (48 + 8)).lo -
      (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT215a k).1) 48).lo)
  rw [hsplit]
  simp only [add_sub_cancel_left]
  norm_num (config := { maxSteps := 2000000 }) [pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_97, k214_eq_98, k214_eq_99, k214_eq_100, k214_eq_101, k214_eq_102,
    k214_eq_103, k214_eq_104, k214_eq_105, k214_eq_106, k214_eq_107, k214_eq_108,
    k214_eq_109, k214_eq_110, k214_eq_111, k214_eq_112,
    boxS216b, boxT215a, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Box 2, chunk 7 (pairs 56–63): telescoping lower bound `-3 / 500` for the
8-pair segment, by exact rational `norm_num` over those 8 pairs only. -/
theorem chunk216_2_7 :
    (-3 / 500 : ℚ) ≤
      ((RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT215a k).1) 64).lo -
        (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT215a k).1) 56).lo) := by
  have hsplit := sumRange206_lo_split216 (fun k => (pairBox215 boxS216b boxT215a k).1) 56 8
  show (-3 / 500 : ℚ) ≤
    ((RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT215a k).1) (56 + 8)).lo -
      (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT215a k).1) 56).lo)
  rw [hsplit]
  simp only [add_sub_cancel_left]
  norm_num (config := { maxSteps := 2000000 }) [pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_113, k214_eq_114, k214_eq_115, k214_eq_116, k214_eq_117, k214_eq_118,
    k214_eq_119, k214_eq_120, k214_eq_121, k214_eq_122, k214_eq_123, k214_eq_124,
    k214_eq_125, k214_eq_126, k214_eq_127, k214_eq_128,
    boxS216b, boxT215a, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]
/-- **Box 2 partial lower bound (telescoped chunks):**
`(partialReal215 boxS216b boxT215a 64).lo ≥ 47 / 200`, the sum of the eight
`1/1000`-floored chunk bounds. -/ 
theorem partialReal216_2_lo :
    (47 / 200 : ℚ) ≤ (partialReal215 boxS216b boxT215a 64).lo := by
  show (47 / 200 : ℚ) ≤ (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT215a k).1) 64).lo
  have hzero : (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT215a k).1) 0).lo = 0 := rfl
  linarith [chunk216_2_0, chunk216_2_1, chunk216_2_2, chunk216_2_3, chunk216_2_4, chunk216_2_5, chunk216_2_6, chunk216_2_7, hzero]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Box 3, chunk 0 (pairs 0–7): telescoping lower bound `36 / 125` for the
8-pair segment, by exact rational `norm_num` over those 8 pairs only. -/
theorem chunk216_3_0 :
    (36 / 125 : ℚ) ≤
      ((RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT216b k).1) 8).lo -
        (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT216b k).1) 0).lo) := by
  have hsplit := sumRange206_lo_split216 (fun k => (pairBox215 boxS216b boxT216b k).1) 0 8
  show (36 / 125 : ℚ) ≤
    ((RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT216b k).1) (0 + 8)).lo -
      (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT216b k).1) 0).lo)
  rw [hsplit]
  simp only [add_sub_cancel_left]
  norm_num (config := { maxSteps := 2000000 }) [pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_1, k214_eq_2, k214_eq_3, k214_eq_4, k214_eq_5, k214_eq_6,
    k214_eq_7, k214_eq_8, k214_eq_9, k214_eq_10, k214_eq_11, k214_eq_12,
    k214_eq_13, k214_eq_14, k214_eq_15, k214_eq_16,
    boxS216b, boxT216b, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Box 3, chunk 1 (pairs 8–15): telescoping lower bound `-1 / 200` for the
8-pair segment, by exact rational `norm_num` over those 8 pairs only. -/
theorem chunk216_3_1 :
    (-1 / 200 : ℚ) ≤
      ((RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT216b k).1) 16).lo -
        (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT216b k).1) 8).lo) := by
  have hsplit := sumRange206_lo_split216 (fun k => (pairBox215 boxS216b boxT216b k).1) 8 8
  show (-1 / 200 : ℚ) ≤
    ((RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT216b k).1) (8 + 8)).lo -
      (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT216b k).1) 8).lo)
  rw [hsplit]
  simp only [add_sub_cancel_left]
  norm_num (config := { maxSteps := 2000000 }) [pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_17, k214_eq_18, k214_eq_19, k214_eq_20, k214_eq_21, k214_eq_22,
    k214_eq_23, k214_eq_24, k214_eq_25, k214_eq_26, k214_eq_27, k214_eq_28,
    k214_eq_29, k214_eq_30, k214_eq_31, k214_eq_32,
    boxS216b, boxT216b, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Box 3, chunk 2 (pairs 16–23): telescoping lower bound `-13 / 1000` for the
8-pair segment, by exact rational `norm_num` over those 8 pairs only. -/
theorem chunk216_3_2 :
    (-13 / 1000 : ℚ) ≤
      ((RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT216b k).1) 24).lo -
        (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT216b k).1) 16).lo) := by
  have hsplit := sumRange206_lo_split216 (fun k => (pairBox215 boxS216b boxT216b k).1) 16 8
  show (-13 / 1000 : ℚ) ≤
    ((RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT216b k).1) (16 + 8)).lo -
      (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT216b k).1) 16).lo)
  rw [hsplit]
  simp only [add_sub_cancel_left]
  norm_num (config := { maxSteps := 2000000 }) [pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_33, k214_eq_34, k214_eq_35, k214_eq_36, k214_eq_37, k214_eq_38,
    k214_eq_39, k214_eq_40, k214_eq_41, k214_eq_42, k214_eq_43, k214_eq_44,
    k214_eq_45, k214_eq_46, k214_eq_47, k214_eq_48,
    boxS216b, boxT216b, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Box 3, chunk 3 (pairs 24–31): telescoping lower bound `-11 / 1000` for the
8-pair segment, by exact rational `norm_num` over those 8 pairs only. -/
theorem chunk216_3_3 :
    (-11 / 1000 : ℚ) ≤
      ((RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT216b k).1) 32).lo -
        (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT216b k).1) 24).lo) := by
  have hsplit := sumRange206_lo_split216 (fun k => (pairBox215 boxS216b boxT216b k).1) 24 8
  show (-11 / 1000 : ℚ) ≤
    ((RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT216b k).1) (24 + 8)).lo -
      (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT216b k).1) 24).lo)
  rw [hsplit]
  simp only [add_sub_cancel_left]
  norm_num (config := { maxSteps := 2000000 }) [pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_49, k214_eq_50, k214_eq_51, k214_eq_52, k214_eq_53, k214_eq_54,
    k214_eq_55, k214_eq_56, k214_eq_57, k214_eq_58, k214_eq_59, k214_eq_60,
    k214_eq_61, k214_eq_62, k214_eq_63, k214_eq_64,
    boxS216b, boxT216b, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Box 3, chunk 4 (pairs 32–39): telescoping lower bound `-1 / 100` for the
8-pair segment, by exact rational `norm_num` over those 8 pairs only. -/
theorem chunk216_3_4 :
    (-1 / 100 : ℚ) ≤
      ((RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT216b k).1) 40).lo -
        (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT216b k).1) 32).lo) := by
  have hsplit := sumRange206_lo_split216 (fun k => (pairBox215 boxS216b boxT216b k).1) 32 8
  show (-1 / 100 : ℚ) ≤
    ((RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT216b k).1) (32 + 8)).lo -
      (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT216b k).1) 32).lo)
  rw [hsplit]
  simp only [add_sub_cancel_left]
  norm_num (config := { maxSteps := 2000000 }) [pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_65, k214_eq_66, k214_eq_67, k214_eq_68, k214_eq_69, k214_eq_70,
    k214_eq_71, k214_eq_72, k214_eq_73, k214_eq_74, k214_eq_75, k214_eq_76,
    k214_eq_77, k214_eq_78, k214_eq_79, k214_eq_80,
    boxS216b, boxT216b, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Box 3, chunk 5 (pairs 40–47): telescoping lower bound `-1 / 125` for the
8-pair segment, by exact rational `norm_num` over those 8 pairs only. -/
theorem chunk216_3_5 :
    (-1 / 125 : ℚ) ≤
      ((RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT216b k).1) 48).lo -
        (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT216b k).1) 40).lo) := by
  have hsplit := sumRange206_lo_split216 (fun k => (pairBox215 boxS216b boxT216b k).1) 40 8
  show (-1 / 125 : ℚ) ≤
    ((RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT216b k).1) (40 + 8)).lo -
      (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT216b k).1) 40).lo)
  rw [hsplit]
  simp only [add_sub_cancel_left]
  norm_num (config := { maxSteps := 2000000 }) [pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_81, k214_eq_82, k214_eq_83, k214_eq_84, k214_eq_85, k214_eq_86,
    k214_eq_87, k214_eq_88, k214_eq_89, k214_eq_90, k214_eq_91, k214_eq_92,
    k214_eq_93, k214_eq_94, k214_eq_95, k214_eq_96,
    boxS216b, boxT216b, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Box 3, chunk 6 (pairs 48–55): telescoping lower bound `-7 / 1000` for the
8-pair segment, by exact rational `norm_num` over those 8 pairs only. -/
theorem chunk216_3_6 :
    (-7 / 1000 : ℚ) ≤
      ((RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT216b k).1) 56).lo -
        (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT216b k).1) 48).lo) := by
  have hsplit := sumRange206_lo_split216 (fun k => (pairBox215 boxS216b boxT216b k).1) 48 8
  show (-7 / 1000 : ℚ) ≤
    ((RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT216b k).1) (48 + 8)).lo -
      (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT216b k).1) 48).lo)
  rw [hsplit]
  simp only [add_sub_cancel_left]
  norm_num (config := { maxSteps := 2000000 }) [pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_97, k214_eq_98, k214_eq_99, k214_eq_100, k214_eq_101, k214_eq_102,
    k214_eq_103, k214_eq_104, k214_eq_105, k214_eq_106, k214_eq_107, k214_eq_108,
    k214_eq_109, k214_eq_110, k214_eq_111, k214_eq_112,
    boxS216b, boxT216b, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Box 3, chunk 7 (pairs 56–63): telescoping lower bound `-3 / 500` for the
8-pair segment, by exact rational `norm_num` over those 8 pairs only. -/
theorem chunk216_3_7 :
    (-3 / 500 : ℚ) ≤
      ((RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT216b k).1) 64).lo -
        (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT216b k).1) 56).lo) := by
  have hsplit := sumRange206_lo_split216 (fun k => (pairBox215 boxS216b boxT216b k).1) 56 8
  show (-3 / 500 : ℚ) ≤
    ((RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT216b k).1) (56 + 8)).lo -
      (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT216b k).1) 56).lo)
  rw [hsplit]
  simp only [add_sub_cancel_left]
  norm_num (config := { maxSteps := 2000000 }) [pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_113, k214_eq_114, k214_eq_115, k214_eq_116, k214_eq_117, k214_eq_118,
    k214_eq_119, k214_eq_120, k214_eq_121, k214_eq_122, k214_eq_123, k214_eq_124,
    k214_eq_125, k214_eq_126, k214_eq_127, k214_eq_128,
    boxS216b, boxT216b, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]
/-- **Box 3 partial lower bound (telescoped chunks):**
`(partialReal215 boxS216b boxT216b 64).lo ≥ 57 / 250`, the sum of the eight
`1/1000`-floored chunk bounds. -/ 
theorem partialReal216_3_lo :
    (57 / 250 : ℚ) ≤ (partialReal215 boxS216b boxT216b 64).lo := by
  show (57 / 250 : ℚ) ≤ (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT216b k).1) 64).lo
  have hzero : (RatInterval.sumRange206 (fun k => (pairBox215 boxS216b boxT216b k).1) 0).lo = 0 := rfl
  linarith [chunk216_3_0, chunk216_3_1, chunk216_3_2, chunk216_3_3, chunk216_3_4, chunk216_3_5, chunk216_3_6, chunk216_3_7, hzero]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Box 4, chunk 0 (pairs 0–7): telescoping lower bound `139 / 500` for the
8-pair segment, by exact rational `norm_num` over those 8 pairs only. -/
theorem chunk216_4_0 :
    (139 / 500 : ℚ) ≤
      ((RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216c k).1) 8).lo -
        (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216c k).1) 0).lo) := by
  have hsplit := sumRange206_lo_split216 (fun k => (pairBox215 boxS215a boxT216c k).1) 0 8
  show (139 / 500 : ℚ) ≤
    ((RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216c k).1) (0 + 8)).lo -
      (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216c k).1) 0).lo)
  rw [hsplit]
  simp only [add_sub_cancel_left]
  norm_num (config := { maxSteps := 2000000 }) [pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_1, k214_eq_2, k214_eq_3, k214_eq_4, k214_eq_5, k214_eq_6,
    k214_eq_7, k214_eq_8, k214_eq_9, k214_eq_10, k214_eq_11, k214_eq_12,
    k214_eq_13, k214_eq_14, k214_eq_15, k214_eq_16,
    boxS215a, boxT216c, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Box 4, chunk 1 (pairs 8–15): telescoping lower bound `-11 / 1000` for the
8-pair segment, by exact rational `norm_num` over those 8 pairs only. -/
theorem chunk216_4_1 :
    (-11 / 1000 : ℚ) ≤
      ((RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216c k).1) 16).lo -
        (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216c k).1) 8).lo) := by
  have hsplit := sumRange206_lo_split216 (fun k => (pairBox215 boxS215a boxT216c k).1) 8 8
  show (-11 / 1000 : ℚ) ≤
    ((RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216c k).1) (8 + 8)).lo -
      (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216c k).1) 8).lo)
  rw [hsplit]
  simp only [add_sub_cancel_left]
  norm_num (config := { maxSteps := 2000000 }) [pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_17, k214_eq_18, k214_eq_19, k214_eq_20, k214_eq_21, k214_eq_22,
    k214_eq_23, k214_eq_24, k214_eq_25, k214_eq_26, k214_eq_27, k214_eq_28,
    k214_eq_29, k214_eq_30, k214_eq_31, k214_eq_32,
    boxS215a, boxT216c, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Box 4, chunk 2 (pairs 16–23): telescoping lower bound `-2 / 125` for the
8-pair segment, by exact rational `norm_num` over those 8 pairs only. -/
theorem chunk216_4_2 :
    (-2 / 125 : ℚ) ≤
      ((RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216c k).1) 24).lo -
        (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216c k).1) 16).lo) := by
  have hsplit := sumRange206_lo_split216 (fun k => (pairBox215 boxS215a boxT216c k).1) 16 8
  show (-2 / 125 : ℚ) ≤
    ((RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216c k).1) (16 + 8)).lo -
      (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216c k).1) 16).lo)
  rw [hsplit]
  simp only [add_sub_cancel_left]
  norm_num (config := { maxSteps := 2000000 }) [pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_33, k214_eq_34, k214_eq_35, k214_eq_36, k214_eq_37, k214_eq_38,
    k214_eq_39, k214_eq_40, k214_eq_41, k214_eq_42, k214_eq_43, k214_eq_44,
    k214_eq_45, k214_eq_46, k214_eq_47, k214_eq_48,
    boxS215a, boxT216c, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Box 4, chunk 3 (pairs 24–31): telescoping lower bound `-7 / 500` for the
8-pair segment, by exact rational `norm_num` over those 8 pairs only. -/
theorem chunk216_4_3 :
    (-7 / 500 : ℚ) ≤
      ((RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216c k).1) 32).lo -
        (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216c k).1) 24).lo) := by
  have hsplit := sumRange206_lo_split216 (fun k => (pairBox215 boxS215a boxT216c k).1) 24 8
  show (-7 / 500 : ℚ) ≤
    ((RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216c k).1) (24 + 8)).lo -
      (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216c k).1) 24).lo)
  rw [hsplit]
  simp only [add_sub_cancel_left]
  norm_num (config := { maxSteps := 2000000 }) [pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_49, k214_eq_50, k214_eq_51, k214_eq_52, k214_eq_53, k214_eq_54,
    k214_eq_55, k214_eq_56, k214_eq_57, k214_eq_58, k214_eq_59, k214_eq_60,
    k214_eq_61, k214_eq_62, k214_eq_63, k214_eq_64,
    boxS215a, boxT216c, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Box 4, chunk 4 (pairs 32–39): telescoping lower bound `-3 / 250` for the
8-pair segment, by exact rational `norm_num` over those 8 pairs only. -/
theorem chunk216_4_4 :
    (-3 / 250 : ℚ) ≤
      ((RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216c k).1) 40).lo -
        (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216c k).1) 32).lo) := by
  have hsplit := sumRange206_lo_split216 (fun k => (pairBox215 boxS215a boxT216c k).1) 32 8
  show (-3 / 250 : ℚ) ≤
    ((RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216c k).1) (32 + 8)).lo -
      (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216c k).1) 32).lo)
  rw [hsplit]
  simp only [add_sub_cancel_left]
  norm_num (config := { maxSteps := 2000000 }) [pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_65, k214_eq_66, k214_eq_67, k214_eq_68, k214_eq_69, k214_eq_70,
    k214_eq_71, k214_eq_72, k214_eq_73, k214_eq_74, k214_eq_75, k214_eq_76,
    k214_eq_77, k214_eq_78, k214_eq_79, k214_eq_80,
    boxS215a, boxT216c, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Box 4, chunk 5 (pairs 40–47): telescoping lower bound `-1 / 100` for the
8-pair segment, by exact rational `norm_num` over those 8 pairs only. -/
theorem chunk216_4_5 :
    (-1 / 100 : ℚ) ≤
      ((RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216c k).1) 48).lo -
        (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216c k).1) 40).lo) := by
  have hsplit := sumRange206_lo_split216 (fun k => (pairBox215 boxS215a boxT216c k).1) 40 8
  show (-1 / 100 : ℚ) ≤
    ((RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216c k).1) (40 + 8)).lo -
      (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216c k).1) 40).lo)
  rw [hsplit]
  simp only [add_sub_cancel_left]
  norm_num (config := { maxSteps := 2000000 }) [pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_81, k214_eq_82, k214_eq_83, k214_eq_84, k214_eq_85, k214_eq_86,
    k214_eq_87, k214_eq_88, k214_eq_89, k214_eq_90, k214_eq_91, k214_eq_92,
    k214_eq_93, k214_eq_94, k214_eq_95, k214_eq_96,
    boxS215a, boxT216c, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Box 4, chunk 6 (pairs 48–55): telescoping lower bound `-1 / 125` for the
8-pair segment, by exact rational `norm_num` over those 8 pairs only. -/
theorem chunk216_4_6 :
    (-1 / 125 : ℚ) ≤
      ((RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216c k).1) 56).lo -
        (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216c k).1) 48).lo) := by
  have hsplit := sumRange206_lo_split216 (fun k => (pairBox215 boxS215a boxT216c k).1) 48 8
  show (-1 / 125 : ℚ) ≤
    ((RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216c k).1) (48 + 8)).lo -
      (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216c k).1) 48).lo)
  rw [hsplit]
  simp only [add_sub_cancel_left]
  norm_num (config := { maxSteps := 2000000 }) [pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_97, k214_eq_98, k214_eq_99, k214_eq_100, k214_eq_101, k214_eq_102,
    k214_eq_103, k214_eq_104, k214_eq_105, k214_eq_106, k214_eq_107, k214_eq_108,
    k214_eq_109, k214_eq_110, k214_eq_111, k214_eq_112,
    boxS215a, boxT216c, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Box 4, chunk 7 (pairs 56–63): telescoping lower bound `-7 / 1000` for the
8-pair segment, by exact rational `norm_num` over those 8 pairs only. -/
theorem chunk216_4_7 :
    (-7 / 1000 : ℚ) ≤
      ((RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216c k).1) 64).lo -
        (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216c k).1) 56).lo) := by
  have hsplit := sumRange206_lo_split216 (fun k => (pairBox215 boxS215a boxT216c k).1) 56 8
  show (-7 / 1000 : ℚ) ≤
    ((RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216c k).1) (56 + 8)).lo -
      (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216c k).1) 56).lo)
  rw [hsplit]
  simp only [add_sub_cancel_left]
  norm_num (config := { maxSteps := 2000000 }) [pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_113, k214_eq_114, k214_eq_115, k214_eq_116, k214_eq_117, k214_eq_118,
    k214_eq_119, k214_eq_120, k214_eq_121, k214_eq_122, k214_eq_123, k214_eq_124,
    k214_eq_125, k214_eq_126, k214_eq_127, k214_eq_128,
    boxS215a, boxT216c, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]
/-- **Box 4 partial lower bound (telescoped chunks):**
`(partialReal215 boxS215a boxT216c 64).lo ≥ 1 / 5`, the sum of the eight
`1/1000`-floored chunk bounds. -/ 
theorem partialReal216_4_lo :
    (1 / 5 : ℚ) ≤ (partialReal215 boxS215a boxT216c 64).lo := by
  show (1 / 5 : ℚ) ≤ (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216c k).1) 64).lo
  have hzero : (RatInterval.sumRange206 (fun k => (pairBox215 boxS215a boxT216c k).1) 0).lo = 0 := rfl
  linarith [chunk216_4_0, chunk216_4_1, chunk216_4_2, chunk216_4_3, chunk216_4_4, chunk216_4_5, chunk216_4_6, chunk216_4_7, hzero]


/-! ## 4. Box lower bounds for `‖η(s)‖` -/

/-- **Box 1 certificate (positive):** on `[1/2, 33/64] × [49/64, 25/32]`,
`‖η(s)‖ ≥ 1/20`.  Telescoped partial endpoint `23/100` minus tail `15/88`
(`‖s‖ ≤ 15/16`, `tail_le215_half`) is `≥ 1/20`. -/
theorem eta_box216A_1 :
    ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 33 / 64 → (49 / 64 : ℝ) ≤ s.im →
      s.im ≤ 25 / 32 → (1 / 20 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht1 ht2
  have hσ : boxS215a.Mem s.re := by
    constructor
    · rw [boxS215a_lo]; exact hσ1
    · rw [boxS215a_hi]; exact hσ2
  have ht : boxT216b.Mem s.im := by
    constructor
    · rw [boxT216b_lo]; exact ht1
    · rw [boxT216b_hi]; exact ht2
  have hR : ((23 / 100 : ℚ) : ℝ) ≤ ((partialReal215 boxS215a boxT216b 64).lo : ℝ) := by
    exact_mod_cast partialReal216_1_lo
  norm_num at hR
  have hnorm : ‖s‖ ≤ 15 / 16 :=
    norm_le215_box (by linarith) hσ2 (by linarith) ht2 (by norm_num) (by norm_num)
  have htail : ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ (15 / 88 : ℝ) := by
    calc ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖
        ≤ (15 / 16 : ℝ) * (2 / 11 : ℝ) := tail_le215_half hσ1 hnorm (by norm_num)
      _ = 15 / 88 := by norm_num
  refine eta_norm_ge215_of_partial boxS215a boxT216b (by norm_num [boxS215a]) s hσ ht
    (c := (1 / 20 : ℝ)) (t := (15 / 88 : ℝ)) ?_ htail
  linarith [hR]

/-- **Box 2 certificate (positive):** on `[33/64, 17/32] × [3/4, 49/64]`,
`‖η(s)‖ ≥ 1/20`.  Telescoped partial endpoint `47/200` minus tail `15/88`
(`‖s‖ ≤ 15/16`, `tail_le215_half` at `Re s ≥ 33/64 ≥ 1/2`) is `≥ 1/20`. -/
theorem eta_box216A_2 :
    ∀ s : ℂ, (33 / 64 : ℝ) ≤ s.re → s.re ≤ 17 / 32 → (3 / 4 : ℝ) ≤ s.im →
      s.im ≤ 49 / 64 → (1 / 20 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht1 ht2
  have hσ : boxS216b.Mem s.re := by
    constructor
    · rw [boxS216b_lo]; exact hσ1
    · rw [boxS216b_hi]; exact hσ2
  have ht : boxT215a.Mem s.im := by
    constructor
    · rw [boxT215a_lo]; exact ht1
    · rw [boxT215a_hi]; exact ht2
  have hR : ((47 / 200 : ℚ) : ℝ) ≤ ((partialReal215 boxS216b boxT215a 64).lo : ℝ) := by
    exact_mod_cast partialReal216_2_lo
  norm_num at hR
  have hnorm : ‖s‖ ≤ 15 / 16 :=
    norm_le215_box (by linarith) hσ2 (by linarith) ht2 (by norm_num) (by norm_num)
  have htail : ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ (15 / 88 : ℝ) := by
    calc ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖
        ≤ (15 / 16 : ℝ) * (2 / 11 : ℝ) :=
          tail_le215_half (by linarith) hnorm (by norm_num)
      _ = 15 / 88 := by norm_num
  refine eta_norm_ge215_of_partial boxS216b boxT215a (by norm_num [boxS216b]) s hσ ht
    (c := (1 / 20 : ℝ)) (t := (15 / 88 : ℝ)) ?_ htail
  linarith [hR]

/-- **Box 3 certificate (positive):** on `[33/64, 17/32] × [49/64, 25/32]`,
`‖η(s)‖ ≥ 1/20`.  Telescoped partial endpoint `57/250` minus tail `31/176`
(`‖s‖ ≤ 31/32`, `tail_le215_half`) leaves `1141/22000 = 1/20 + 41/22000 ≥ 1/20`. -/
theorem eta_box216A_3 :
    ∀ s : ℂ, (33 / 64 : ℝ) ≤ s.re → s.re ≤ 17 / 32 → (49 / 64 : ℝ) ≤ s.im →
      s.im ≤ 25 / 32 → (1 / 20 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht1 ht2
  have hσ : boxS216b.Mem s.re := by
    constructor
    · rw [boxS216b_lo]; exact hσ1
    · rw [boxS216b_hi]; exact hσ2
  have ht : boxT216b.Mem s.im := by
    constructor
    · rw [boxT216b_lo]; exact ht1
    · rw [boxT216b_hi]; exact ht2
  have hR : ((57 / 250 : ℚ) : ℝ) ≤ ((partialReal215 boxS216b boxT216b 64).lo : ℝ) := by
    exact_mod_cast partialReal216_3_lo
  norm_num at hR
  have hnorm : ‖s‖ ≤ 31 / 32 :=
    norm_le215_box (by linarith) hσ2 (by linarith) ht2 (by norm_num) (by norm_num)
  have htail : ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ (31 / 176 : ℝ) := by
    calc ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖
        ≤ (31 / 32 : ℝ) * (2 / 11 : ℝ) :=
          tail_le215_half (by linarith) hnorm (by norm_num)
      _ = 31 / 176 := by norm_num
  refine eta_norm_ge215_of_partial boxS216b boxT216b (by norm_num [boxS216b]) s hσ ht
    (c := (1 / 20 : ℝ)) (t := (31 / 176 : ℝ)) ?_ htail
  linarith [hR]

/-- **Box 4 certificate (positive):** on `[1/2, 33/64] × [25/32, 13/16]`,
`‖η(s)‖ ≥ 1/50`.  Telescoped partial endpoint `1/5` minus tail `31/176`
(`‖s‖ ≤ 31/32`, `tail_le215_half`) leaves `21/880 ≥ 1/50`.  This box has
`t`-width `2/64`, twice the others, and its exact partial endpoint
(`≈ 0.2050`) is the smallest of the four. -/
theorem eta_box216A_4 :
    ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 33 / 64 → (25 / 32 : ℝ) ≤ s.im →
      s.im ≤ 13 / 16 → (1 / 50 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht1 ht2
  have hσ : boxS215a.Mem s.re := by
    constructor
    · rw [boxS215a_lo]; exact hσ1
    · rw [boxS215a_hi]; exact hσ2
  have ht : boxT216c.Mem s.im := by
    constructor
    · rw [boxT216c_lo]; exact ht1
    · rw [boxT216c_hi]; exact ht2
  have hR : ((1 / 5 : ℚ) : ℝ) ≤ ((partialReal215 boxS215a boxT216c 64).lo : ℝ) := by
    exact_mod_cast partialReal216_4_lo
  norm_num at hR
  have hnorm : ‖s‖ ≤ 31 / 32 :=
    norm_le215_box (by linarith) hσ2 (by linarith) ht2 (by norm_num) (by norm_num)
  have htail : ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ (31 / 176 : ℝ) := by
    calc ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖
        ≤ (31 / 32 : ℝ) * (2 / 11 : ℝ) := tail_le215_half hσ1 hnorm (by norm_num)
      _ = 31 / 176 := by norm_num
  refine eta_norm_ge215_of_partial boxS215a boxT216c (by norm_num [boxS215a]) s hσ ht
    (c := (1 / 50 : ℝ)) (t := (31 / 176 : ℝ)) ?_ htail
  linarith [hR]

/-! ## 5. Assembly: the certified region of Phase 216A -/

/-- **Certified region (Phase 216A, Tier A — all four boxes positive):** on
the union of boxes 1–4,
`[1/2, 33/64] × [49/64, 25/32] ∪ [33/64, 17/32] × [3/4, 49/64] ∪
[33/64, 17/32] × [49/64, 25/32] ∪ [1/2, 33/64] × [25/32, 13/16]`,
`‖η(s)‖ ≥ 1/50`, since `1/50 = min (1/20) (1/20) (1/20) (1/50)`.  Together
with Phase 215's boxes a, c, d this extends the certified region in the
`t`-direction above box a and in the `σ`-direction right of box a. -/
theorem eta_lower_certified_region216A :
    ∀ s : ℂ,
      (((1 / 2 : ℝ) ≤ s.re ∧ s.re ≤ 33 / 64 ∧ (49 / 64 : ℝ) ≤ s.im ∧ s.im ≤ 25 / 32) ∨
        ((33 / 64 : ℝ) ≤ s.re ∧ s.re ≤ 17 / 32 ∧ (3 / 4 : ℝ) ≤ s.im ∧ s.im ≤ 49 / 64) ∨
        ((33 / 64 : ℝ) ≤ s.re ∧ s.re ≤ 17 / 32 ∧ (49 / 64 : ℝ) ≤ s.im ∧ s.im ≤ 25 / 32) ∨
        ((1 / 2 : ℝ) ≤ s.re ∧ s.re ≤ 33 / 64 ∧ (25 / 32 : ℝ) ≤ s.im ∧ s.im ≤ 13 / 16)) →
      (1 / 50 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s h
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
    ⟨h1, h2, h3, h4⟩
  · have h := eta_box216A_1 s h1 h2 h3 h4
    linarith
  · have h := eta_box216A_2 s h1 h2 h3 h4
    linarith
  · have h := eta_box216A_3 s h1 h2 h3 h4
    linarith
  · have h := eta_box216A_4 s h1 h2 h3 h4
    linarith

end ProofGen.Erdos479
