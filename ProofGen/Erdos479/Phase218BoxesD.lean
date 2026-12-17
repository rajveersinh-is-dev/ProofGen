module

public import ProofGen.Erdos479.Phase217BoxesHighT

/-!
# Erdős 479: Phase 218D — finer (1/64) kernel-certified eta boxes, high-`σ` strips `ti_2`–`ti_4`

Three more screened-positive boxes in the HIGH `σ` region
`σ ∈ [3/4, 1]`, `t ∈ [13/16, 5/4]` of Phase 217, at its `si_16`
`σ`-strip `[3/4, 49/64]` (`boxS217_1`) and the `t`-strips
`ti_2 = [27/32, 55/64]`, `ti_3 = [55/64, 7/8]`, `ti_4 = [7/8, 57/64]`,
certified by the stack-safe chunk method of Phases 216–217 (eight
chunks of eight pairs each, combined by
`sumRange206_lo_chunk8_218D`, subtracted a per-box tail via
`eta_norm_ge215_of_partial`).

## Screening (exact `Fraction` mirror, evidence only)

An exact-rational `Fraction` mirror of the Phase 215 interval
operations (`add/neg/sub/mul/pow` with min/max endpoint products,
`expTaylor/expRem/expRat` at order 10 after `expScale` range
reduction, i.e. `expAll208`; `cosTaylorRat/sinTaylorRat` with
`cosRem/sinRem` at order 10 in the midpoint-Lipschitz
`cosRatLip/sinRatLip`; `logPair215` from the concrete `k214` table
of Phase 215 §1b; `pairBox215`; `partialReal215 … 64`) reproduces
the quoted Phase 215 partial real lower endpoints
`0.2416 (a), 0.0701 (b), 0.2219 (c), 0.1020 (d)` as
`0.241564, 0.070082, 0.221882, 0.101969`, and the Phase 217
endpoints for its boxes 1–2 as `0.195146, 0.082430` — so the
screening below uses the identical operations as the kernel
certificates.  The tail subtracted is `B·(1/24)` for
`σ_lo ≥ 3/4`, where `B = ⌈64√(σ_hi² + t_hi²)⌉/64`.

At `si_16 = [3/4, 49/64]` the screened partials and lowers
(`partial_lo − tail`) are:

* `ti_2` `t ∈ [27/32, 55/64]`: partial `≈ 0.181214`,
  tail `(37/32)·(1/24) = 37/768 ≈ 0.048177`, lower `≈ 0.133037`;
* `ti_3` `t ∈ [55/64, 7/8]`: partial `≈ 0.173805`,
  tail `(75/64)·(1/24) = 75/1536 ≈ 0.048828`, lower `≈ 0.124977`;
* `ti_4` `t ∈ [7/8, 57/64]`: partial `≈ 0.166033`,
  tail `(19/16)·(1/24) = 19/384 ≈ 0.049479`, lower `≈ 0.116554`.

All three are comfortably positive and are kernel-certified here
(Tier A: all 3 positive), each with `c = 1/10` from the
`/1000`-floored chunk partial bounds `177/1000`, `169/1000`,
`162/1000` respectively minus the per-box tail.  None of the
three boxes is contained in a previously certified box: they lie
in the `t`-strips above Phase 217 box 1 (`ti_0`) and Phase 215
boxes c/d, which they extend contiguously in `t`.  The assembly
`eta_lower_certified_region218D` uses
`min (1/10) (1/10) (1/10) = 1/10` on the union of the three boxes.

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Finset MeasureTheory
open scoped Topology Interval

/-! ## 1. The `t`-boxes (`σ`-box is Phase 217's `boxS217_1 = [3/4, 49/64]`) -/

/-- t-box of box 1: `[27 / 32, 55 / 64]` (`ti_2` of the Phase 217 grid). -/
def boxT218D_1 : RatInterval := ⟨27 / 32, 55 / 64, by norm_num⟩

/-- t-box of box 2: `[55 / 64, 7 / 8]` (`ti_3` of the Phase 217 grid). -/
def boxT218D_2 : RatInterval := ⟨55 / 64, 7 / 8, by norm_num⟩

/-- t-box of box 3: `[7 / 8, 57 / 64]` (`ti_4` of the Phase 217 grid). -/
def boxT218D_3 : RatInterval := ⟨7 / 8, 57 / 64, by norm_num⟩

theorem boxT218D_1_lo : ((boxT218D_1.lo : ℚ) : ℝ) = (27 / 32 : ℝ) := by norm_num [boxT218D_1]
theorem boxT218D_1_hi : ((boxT218D_1.hi : ℚ) : ℝ) = (55 / 64 : ℝ) := by norm_num [boxT218D_1]
theorem boxT218D_2_lo : ((boxT218D_2.lo : ℚ) : ℝ) = (55 / 64 : ℝ) := by norm_num [boxT218D_2]
theorem boxT218D_2_hi : ((boxT218D_2.hi : ℚ) : ℝ) = (7 / 8 : ℝ) := by norm_num [boxT218D_2]
theorem boxT218D_3_lo : ((boxT218D_3.lo : ℚ) : ℝ) = (7 / 8 : ℝ) := by norm_num [boxT218D_3]
theorem boxT218D_3_hi : ((boxT218D_3.hi : ℚ) : ℝ) = (57 / 64 : ℝ) := by norm_num [boxT218D_3]

/-! ## 2. Chunk infrastructure: splitting `sumRange206` lower endpoints -/

/-- Successor step for the lower endpoint of `sumRange206`. -/
theorem sumRange206_s218_succ_lo (f : ℕ → RatInterval) (N : ℕ) :
    (RatInterval.sumRange206 f (N + 1)).lo =
      (RatInterval.sumRange206 f N).lo + (f N).lo := rfl

/-- Empty-sum lower endpoint: `(sumRange206 f 0).lo = 0`. -/
theorem sumRange206_s218_zero_lo (f : ℕ → RatInterval) :
    (RatInterval.sumRange206 f 0).lo = 0 := rfl

/-- **Splitting lemma (concatenation):** the lower endpoint of
`sumRange206 f (m + n)` is the lower endpoint of the length-`m`
prefix plus the lower endpoint of the length-`n` shifted chunk. -/
theorem sumRange206_lo_add218 (f : ℕ → RatInterval) (m n : ℕ) :
    (RatInterval.sumRange206 f (m + n)).lo =
      (RatInterval.sumRange206 f m).lo +
        (RatInterval.sumRange206 (fun i => f (m + i)) n).lo := by
  induction n with
  | zero =>
      simp [sumRange206_s218_zero_lo]
  | succ n ih =>
      have e1 : m + (n + 1) = (m + n) + 1 := by omega
      rw [e1, sumRange206_s218_succ_lo, sumRange206_s218_succ_lo
        (fun i => f (m + i)) n, ih]
      ring

/-- **Eight-chunk iteration:** the lower endpoint of `sumRange206 f (8*c)`
is the sum of the `c` chunk lower endpoints of length `8`. -/
theorem sumRange206_lo_chunk8_218D (f : ℕ → RatInterval) :
    ∀ c : ℕ, (RatInterval.sumRange206 f (8 * c)).lo =
      ∑ i ∈ Finset.range c,
        (RatInterval.sumRange206 (fun j => f (8 * i + j)) 8).lo := by
  intro c
  induction c with
  | zero => simp [sumRange206_s218_zero_lo]
  | succ c ih =>
      rw [Finset.sum_range_succ, ← ih]
      have e : 8 * (c + 1) = 8 * c + 8 := by ring
      rw [e, sumRange206_lo_add218]

/-- One chunk of eight consecutive correlated pair boxes (real part),
starting at pair `start`. -/
def chunkReal218D (si ti : RatInterval) (start : ℕ) : RatInterval :=
  RatInterval.sumRange206 (fun i => (pairBox215 si ti (start + i)).1) 8

/-- The `K = 64` partial real lower endpoint is the sum of the eight
chunk lower endpoints (telescoping/concatenation of §2). -/
theorem partialReal215_lo_eq_chunks218D (si ti : RatInterval) :
    (partialReal215 si ti 64).lo =
      (chunkReal218D si ti 0).lo + (chunkReal218D si ti 8).lo +
        (chunkReal218D si ti 16).lo + (chunkReal218D si ti 24).lo +
        (chunkReal218D si ti 32).lo + (chunkReal218D si ti 40).lo +
        (chunkReal218D si ti 48).lo + (chunkReal218D si ti 56).lo := by
  have h := sumRange206_lo_chunk8_218D (fun k => (pairBox215 si ti k).1) 8
  simp only [Finset.sum_range_succ, chunkReal218D, partialReal215] at h ⊢
  norm_num at h ⊢
  linarith [h]


/-! ## 3. Chunk certificates: eight pairs at a time -/

/- Each lemma below is a separate exact-rational `norm_num` proof on
   eight pairs only, with only the sixteen `k214_eq_*` values for the
   indices the chunk's log hulls need.  Bounds are the exact chunk
   lower endpoints floored to `/1000` (from the screening mirror). -/

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box 1, chunk 0 (pairs 0–7):**
real-part lower endpoint of this eight-pair chunk on `boxS217_1 × boxT218D_1` is at
least `(232 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218D_1_0 :
    (232 / 1000 : ℚ) ≤ (chunkReal218D boxS217_1 boxT218D_1 0).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal218D, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_1, k214_eq_2, k214_eq_3, k214_eq_4, k214_eq_5, k214_eq_6, k214_eq_7, k214_eq_8,
    k214_eq_9, k214_eq_10, k214_eq_11, k214_eq_12, k214_eq_13, k214_eq_14, k214_eq_15, k214_eq_16,
    boxS217_1, boxT218D_1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_1 × boxT218D_1` is at
least `(-17 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218D_1_1 :
    (-17 / 1000 : ℚ) ≤ (chunkReal218D boxS217_1 boxT218D_1 8).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal218D, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_17, k214_eq_18, k214_eq_19, k214_eq_20, k214_eq_21, k214_eq_22, k214_eq_23, k214_eq_24,
    k214_eq_25, k214_eq_26, k214_eq_27, k214_eq_28, k214_eq_29, k214_eq_30, k214_eq_31, k214_eq_32,
    boxS217_1, boxT218D_1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_1 × boxT218D_1` is at
least `(-12 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218D_1_2 :
    (-12 / 1000 : ℚ) ≤ (chunkReal218D boxS217_1 boxT218D_1 16).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal218D, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_33, k214_eq_34, k214_eq_35, k214_eq_36, k214_eq_37, k214_eq_38, k214_eq_39, k214_eq_40,
    k214_eq_41, k214_eq_42, k214_eq_43, k214_eq_44, k214_eq_45, k214_eq_46, k214_eq_47, k214_eq_48,
    boxS217_1, boxT218D_1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_1 × boxT218D_1` is at
least `(-8 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218D_1_3 :
    (-8 / 1000 : ℚ) ≤ (chunkReal218D boxS217_1 boxT218D_1 24).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal218D, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_49, k214_eq_50, k214_eq_51, k214_eq_52, k214_eq_53, k214_eq_54, k214_eq_55, k214_eq_56,
    k214_eq_57, k214_eq_58, k214_eq_59, k214_eq_60, k214_eq_61, k214_eq_62, k214_eq_63, k214_eq_64,
    boxS217_1, boxT218D_1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_1 × boxT218D_1` is at
least `(-6 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218D_1_4 :
    (-6 / 1000 : ℚ) ≤ (chunkReal218D boxS217_1 boxT218D_1 32).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal218D, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_65, k214_eq_66, k214_eq_67, k214_eq_68, k214_eq_69, k214_eq_70, k214_eq_71, k214_eq_72,
    k214_eq_73, k214_eq_74, k214_eq_75, k214_eq_76, k214_eq_77, k214_eq_78, k214_eq_79, k214_eq_80,
    boxS217_1, boxT218D_1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_1 × boxT218D_1` is at
least `(-5 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218D_1_5 :
    (-5 / 1000 : ℚ) ≤ (chunkReal218D boxS217_1 boxT218D_1 40).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal218D, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_81, k214_eq_82, k214_eq_83, k214_eq_84, k214_eq_85, k214_eq_86, k214_eq_87, k214_eq_88,
    k214_eq_89, k214_eq_90, k214_eq_91, k214_eq_92, k214_eq_93, k214_eq_94, k214_eq_95, k214_eq_96,
    boxS217_1, boxT218D_1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_1 × boxT218D_1` is at
least `(-4 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218D_1_6 :
    (-4 / 1000 : ℚ) ≤ (chunkReal218D boxS217_1 boxT218D_1 48).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal218D, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_97, k214_eq_98, k214_eq_99, k214_eq_100, k214_eq_101, k214_eq_102, k214_eq_103, k214_eq_104,
    k214_eq_105, k214_eq_106, k214_eq_107, k214_eq_108, k214_eq_109, k214_eq_110, k214_eq_111, k214_eq_112,
    boxS217_1, boxT218D_1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_1 × boxT218D_1` is at
least `(-3 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218D_1_7 :
    (-3 / 1000 : ℚ) ≤ (chunkReal218D boxS217_1 boxT218D_1 56).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal218D, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_113, k214_eq_114, k214_eq_115, k214_eq_116, k214_eq_117, k214_eq_118, k214_eq_119, k214_eq_120,
    k214_eq_121, k214_eq_122, k214_eq_123, k214_eq_124, k214_eq_125, k214_eq_126, k214_eq_127, k214_eq_128,
    boxS217_1, boxT218D_1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_1 × boxT218D_2` is at
least `(227 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218D_2_0 :
    (227 / 1000 : ℚ) ≤ (chunkReal218D boxS217_1 boxT218D_2 0).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal218D, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_1, k214_eq_2, k214_eq_3, k214_eq_4, k214_eq_5, k214_eq_6, k214_eq_7, k214_eq_8,
    k214_eq_9, k214_eq_10, k214_eq_11, k214_eq_12, k214_eq_13, k214_eq_14, k214_eq_15, k214_eq_16,
    boxS217_1, boxT218D_2, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_1 × boxT218D_2` is at
least `(-18 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218D_2_1 :
    (-18 / 1000 : ℚ) ≤ (chunkReal218D boxS217_1 boxT218D_2 8).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal218D, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_17, k214_eq_18, k214_eq_19, k214_eq_20, k214_eq_21, k214_eq_22, k214_eq_23, k214_eq_24,
    k214_eq_25, k214_eq_26, k214_eq_27, k214_eq_28, k214_eq_29, k214_eq_30, k214_eq_31, k214_eq_32,
    boxS217_1, boxT218D_2, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_1 × boxT218D_2` is at
least `(-13 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218D_2_2 :
    (-13 / 1000 : ℚ) ≤ (chunkReal218D boxS217_1 boxT218D_2 16).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal218D, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_33, k214_eq_34, k214_eq_35, k214_eq_36, k214_eq_37, k214_eq_38, k214_eq_39, k214_eq_40,
    k214_eq_41, k214_eq_42, k214_eq_43, k214_eq_44, k214_eq_45, k214_eq_46, k214_eq_47, k214_eq_48,
    boxS217_1, boxT218D_2, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_1 × boxT218D_2` is at
least `(-9 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218D_2_3 :
    (-9 / 1000 : ℚ) ≤ (chunkReal218D boxS217_1 boxT218D_2 24).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal218D, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_49, k214_eq_50, k214_eq_51, k214_eq_52, k214_eq_53, k214_eq_54, k214_eq_55, k214_eq_56,
    k214_eq_57, k214_eq_58, k214_eq_59, k214_eq_60, k214_eq_61, k214_eq_62, k214_eq_63, k214_eq_64,
    boxS217_1, boxT218D_2, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_1 × boxT218D_2` is at
least `(-6 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218D_2_4 :
    (-6 / 1000 : ℚ) ≤ (chunkReal218D boxS217_1 boxT218D_2 32).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal218D, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_65, k214_eq_66, k214_eq_67, k214_eq_68, k214_eq_69, k214_eq_70, k214_eq_71, k214_eq_72,
    k214_eq_73, k214_eq_74, k214_eq_75, k214_eq_76, k214_eq_77, k214_eq_78, k214_eq_79, k214_eq_80,
    boxS217_1, boxT218D_2, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_1 × boxT218D_2` is at
least `(-5 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218D_2_5 :
    (-5 / 1000 : ℚ) ≤ (chunkReal218D boxS217_1 boxT218D_2 40).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal218D, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_81, k214_eq_82, k214_eq_83, k214_eq_84, k214_eq_85, k214_eq_86, k214_eq_87, k214_eq_88,
    k214_eq_89, k214_eq_90, k214_eq_91, k214_eq_92, k214_eq_93, k214_eq_94, k214_eq_95, k214_eq_96,
    boxS217_1, boxT218D_2, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_1 × boxT218D_2` is at
least `(-4 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218D_2_6 :
    (-4 / 1000 : ℚ) ≤ (chunkReal218D boxS217_1 boxT218D_2 48).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal218D, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_97, k214_eq_98, k214_eq_99, k214_eq_100, k214_eq_101, k214_eq_102, k214_eq_103, k214_eq_104,
    k214_eq_105, k214_eq_106, k214_eq_107, k214_eq_108, k214_eq_109, k214_eq_110, k214_eq_111, k214_eq_112,
    boxS217_1, boxT218D_2, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_1 × boxT218D_2` is at
least `(-3 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218D_2_7 :
    (-3 / 1000 : ℚ) ≤ (chunkReal218D boxS217_1 boxT218D_2 56).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal218D, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_113, k214_eq_114, k214_eq_115, k214_eq_116, k214_eq_117, k214_eq_118, k214_eq_119, k214_eq_120,
    k214_eq_121, k214_eq_122, k214_eq_123, k214_eq_124, k214_eq_125, k214_eq_126, k214_eq_127, k214_eq_128,
    boxS217_1, boxT218D_2, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_1 × boxT218D_3` is at
least `(222 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218D_3_0 :
    (222 / 1000 : ℚ) ≤ (chunkReal218D boxS217_1 boxT218D_3 0).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal218D, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_1, k214_eq_2, k214_eq_3, k214_eq_4, k214_eq_5, k214_eq_6, k214_eq_7, k214_eq_8,
    k214_eq_9, k214_eq_10, k214_eq_11, k214_eq_12, k214_eq_13, k214_eq_14, k214_eq_15, k214_eq_16,
    boxS217_1, boxT218D_3, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_1 × boxT218D_3` is at
least `(-19 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218D_3_1 :
    (-19 / 1000 : ℚ) ≤ (chunkReal218D boxS217_1 boxT218D_3 8).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal218D, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_17, k214_eq_18, k214_eq_19, k214_eq_20, k214_eq_21, k214_eq_22, k214_eq_23, k214_eq_24,
    k214_eq_25, k214_eq_26, k214_eq_27, k214_eq_28, k214_eq_29, k214_eq_30, k214_eq_31, k214_eq_32,
    boxS217_1, boxT218D_3, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_1 × boxT218D_3` is at
least `(-13 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218D_3_2 :
    (-13 / 1000 : ℚ) ≤ (chunkReal218D boxS217_1 boxT218D_3 16).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal218D, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_33, k214_eq_34, k214_eq_35, k214_eq_36, k214_eq_37, k214_eq_38, k214_eq_39, k214_eq_40,
    k214_eq_41, k214_eq_42, k214_eq_43, k214_eq_44, k214_eq_45, k214_eq_46, k214_eq_47, k214_eq_48,
    boxS217_1, boxT218D_3, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_1 × boxT218D_3` is at
least `(-9 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218D_3_3 :
    (-9 / 1000 : ℚ) ≤ (chunkReal218D boxS217_1 boxT218D_3 24).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal218D, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_49, k214_eq_50, k214_eq_51, k214_eq_52, k214_eq_53, k214_eq_54, k214_eq_55, k214_eq_56,
    k214_eq_57, k214_eq_58, k214_eq_59, k214_eq_60, k214_eq_61, k214_eq_62, k214_eq_63, k214_eq_64,
    boxS217_1, boxT218D_3, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_1 × boxT218D_3` is at
least `(-7 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218D_3_4 :
    (-7 / 1000 : ℚ) ≤ (chunkReal218D boxS217_1 boxT218D_3 32).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal218D, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_65, k214_eq_66, k214_eq_67, k214_eq_68, k214_eq_69, k214_eq_70, k214_eq_71, k214_eq_72,
    k214_eq_73, k214_eq_74, k214_eq_75, k214_eq_76, k214_eq_77, k214_eq_78, k214_eq_79, k214_eq_80,
    boxS217_1, boxT218D_3, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_1 × boxT218D_3` is at
least `(-5 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218D_3_5 :
    (-5 / 1000 : ℚ) ≤ (chunkReal218D boxS217_1 boxT218D_3 40).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal218D, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_81, k214_eq_82, k214_eq_83, k214_eq_84, k214_eq_85, k214_eq_86, k214_eq_87, k214_eq_88,
    k214_eq_89, k214_eq_90, k214_eq_91, k214_eq_92, k214_eq_93, k214_eq_94, k214_eq_95, k214_eq_96,
    boxS217_1, boxT218D_3, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_1 × boxT218D_3` is at
least `(-4 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218D_3_6 :
    (-4 / 1000 : ℚ) ≤ (chunkReal218D boxS217_1 boxT218D_3 48).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal218D, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_97, k214_eq_98, k214_eq_99, k214_eq_100, k214_eq_101, k214_eq_102, k214_eq_103, k214_eq_104,
    k214_eq_105, k214_eq_106, k214_eq_107, k214_eq_108, k214_eq_109, k214_eq_110, k214_eq_111, k214_eq_112,
    boxS217_1, boxT218D_3, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_1 × boxT218D_3` is at
least `(-3 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218D_3_7 :
    (-3 / 1000 : ℚ) ≤ (chunkReal218D boxS217_1 boxT218D_3 56).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal218D, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_113, k214_eq_114, k214_eq_115, k214_eq_116, k214_eq_117, k214_eq_118, k214_eq_119, k214_eq_120,
    k214_eq_121, k214_eq_122, k214_eq_123, k214_eq_124, k214_eq_125, k214_eq_126, k214_eq_127, k214_eq_128,
    boxS217_1, boxT218D_3, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]


/-! ## 4. Combined `K = 64` partial lower endpoints -/

/-- **Combined partial endpoint, box 1:** at least `(177 / 1000 : ℚ)`
(the sum of the eight `/1000`-floored chunk bounds; exact screened
endpoint `≈ 0.181214`). -/
theorem partialReal218D_1_lo :
    (177 / 1000 : ℚ) ≤ (partialReal215 boxS217_1 boxT218D_1 64).lo := by
  rw [partialReal215_lo_eq_chunks218D]
  linarith [chunk218D_1_0, chunk218D_1_1, chunk218D_1_2, chunk218D_1_3, chunk218D_1_4, chunk218D_1_5, chunk218D_1_6, chunk218D_1_7]

/-- **Combined partial endpoint, box 2:** at least `(169 / 1000 : ℚ)`
(the sum of the eight `/1000`-floored chunk bounds; exact screened
endpoint `≈ 0.173805`). -/
theorem partialReal218D_2_lo :
    (169 / 1000 : ℚ) ≤ (partialReal215 boxS217_1 boxT218D_2 64).lo := by
  rw [partialReal215_lo_eq_chunks218D]
  linarith [chunk218D_2_0, chunk218D_2_1, chunk218D_2_2, chunk218D_2_3, chunk218D_2_4, chunk218D_2_5, chunk218D_2_6, chunk218D_2_7]

/-- **Combined partial endpoint, box 3:** at least `(162 / 1000 : ℚ)`
(the sum of the eight `/1000`-floored chunk bounds; exact screened
endpoint `≈ 0.166033`). -/
theorem partialReal218D_3_lo :
    (162 / 1000 : ℚ) ≤ (partialReal215 boxS217_1 boxT218D_3 64).lo := by
  rw [partialReal215_lo_eq_chunks218D]
  linarith [chunk218D_3_0, chunk218D_3_1, chunk218D_3_2, chunk218D_3_3, chunk218D_3_4, chunk218D_3_5, chunk218D_3_6, chunk218D_3_7]


/-! ## 5. Box lower bounds for `‖η(s)‖` -/

/-- **Box 1 certificate (positive):** `‖η(s)‖ ≥ 1/10` on
`[3/4, 49/64] × [27/32, 55/64]`.  Combined chunk endpoint `177/1000`
minus the per-box tail for `Re s ≥ 3/4` (`(37/32)·(1/24) = 37/768`,
with `‖s‖ ≤ 37 / 32`) is `≥ 1/10`. -/
theorem eta_box218D_1 :
    ∀ s : ℂ, (3 / 4 : ℝ) ≤ s.re → s.re ≤ 49 / 64 → (27 / 32 : ℝ) ≤ s.im →
      s.im ≤ 55 / 64 → (1 / 10 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht1 ht2
  have hσ : boxS217_1.Mem s.re := by
    constructor
    · rw [boxS217_1_lo]; exact hσ1
    · rw [boxS217_1_hi]; exact hσ2
  have ht : boxT218D_1.Mem s.im := by
    constructor
    · rw [boxT218D_1_lo]; exact ht1
    · rw [boxT218D_1_hi]; exact ht2
  have hR : (((177 / 1000 : ℚ)) : ℝ) ≤ ((partialReal215 boxS217_1 boxT218D_1 64).lo : ℝ) := by
    exact_mod_cast partialReal218D_1_lo
  norm_num at hR
  have hnorm : ‖s‖ ≤ 37 / 32 :=
    norm_le215_box (by linarith) hσ2 (by linarith) ht2 (by norm_num) (by norm_num)
  have htail : ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ (37 / 768 : ℝ) := by
    calc ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖
        ≤ (37 / 32 : ℝ) * (1 / 24 : ℝ) := tail_le215_threeq hσ1 hnorm (by norm_num)
      _ = 37 / 768 := by norm_num
  refine eta_norm_ge215_of_partial boxS217_1 boxT218D_1 (by norm_num [boxS217_1]) s hσ ht
    (c := (1 / 10 : ℝ)) (t := (37 / 768 : ℝ)) ?_ htail
  linarith [hR]

/-- **Box 2 certificate (positive):** `‖η(s)‖ ≥ 1/10` on
`[3/4, 49/64] × [55/64, 7/8]`.  Combined chunk endpoint `169/1000`
minus the per-box tail for `Re s ≥ 3/4` (`(75/64)·(1/24) = 75/1536`,
with `‖s‖ ≤ 75 / 64`) is `≥ 1/10`. -/
theorem eta_box218D_2 :
    ∀ s : ℂ, (3 / 4 : ℝ) ≤ s.re → s.re ≤ 49 / 64 → (55 / 64 : ℝ) ≤ s.im →
      s.im ≤ 7 / 8 → (1 / 10 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht1 ht2
  have hσ : boxS217_1.Mem s.re := by
    constructor
    · rw [boxS217_1_lo]; exact hσ1
    · rw [boxS217_1_hi]; exact hσ2
  have ht : boxT218D_2.Mem s.im := by
    constructor
    · rw [boxT218D_2_lo]; exact ht1
    · rw [boxT218D_2_hi]; exact ht2
  have hR : (((169 / 1000 : ℚ)) : ℝ) ≤ ((partialReal215 boxS217_1 boxT218D_2 64).lo : ℝ) := by
    exact_mod_cast partialReal218D_2_lo
  norm_num at hR
  have hnorm : ‖s‖ ≤ 75 / 64 :=
    norm_le215_box (by linarith) hσ2 (by linarith) ht2 (by norm_num) (by norm_num)
  have htail : ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ (75 / 1536 : ℝ) := by
    calc ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖
        ≤ (75 / 64 : ℝ) * (1 / 24 : ℝ) := tail_le215_threeq hσ1 hnorm (by norm_num)
      _ = 75 / 1536 := by norm_num
  refine eta_norm_ge215_of_partial boxS217_1 boxT218D_2 (by norm_num [boxS217_1]) s hσ ht
    (c := (1 / 10 : ℝ)) (t := (75 / 1536 : ℝ)) ?_ htail
  linarith [hR]

/-- **Box 3 certificate (positive):** `‖η(s)‖ ≥ 1/10` on
`[3/4, 49/64] × [7/8, 57/64]`.  Combined chunk endpoint `162/1000`
minus the per-box tail for `Re s ≥ 3/4` (`(19/16)·(1/24) = 19/384`,
with `‖s‖ ≤ 19 / 16`) is `≥ 1/10`. -/
theorem eta_box218D_3 :
    ∀ s : ℂ, (3 / 4 : ℝ) ≤ s.re → s.re ≤ 49 / 64 → (7 / 8 : ℝ) ≤ s.im →
      s.im ≤ 57 / 64 → (1 / 10 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht1 ht2
  have hσ : boxS217_1.Mem s.re := by
    constructor
    · rw [boxS217_1_lo]; exact hσ1
    · rw [boxS217_1_hi]; exact hσ2
  have ht : boxT218D_3.Mem s.im := by
    constructor
    · rw [boxT218D_3_lo]; exact ht1
    · rw [boxT218D_3_hi]; exact ht2
  have hR : (((162 / 1000 : ℚ)) : ℝ) ≤ ((partialReal215 boxS217_1 boxT218D_3 64).lo : ℝ) := by
    exact_mod_cast partialReal218D_3_lo
  norm_num at hR
  have hnorm : ‖s‖ ≤ 19 / 16 :=
    norm_le215_box (by linarith) hσ2 (by linarith) ht2 (by norm_num) (by norm_num)
  have htail : ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ (19 / 384 : ℝ) := by
    calc ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖
        ≤ (19 / 16 : ℝ) * (1 / 24 : ℝ) := tail_le215_threeq hσ1 hnorm (by norm_num)
      _ = 19 / 384 := by norm_num
  refine eta_norm_ge215_of_partial boxS217_1 boxT218D_3 (by norm_num [boxS217_1]) s hσ ht
    (c := (1 / 10 : ℝ)) (t := (19 / 384 : ℝ)) ?_ htail
  linarith [hR]


/-! ## 6. Enclosure instances on the three boxes -/

/-- Box 1 enclosure instance (generic `9/22` tail ball). -/
theorem mem_enclosure218D_1 (s : ℂ) (hσ1 : (3 / 4 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 49 / 64)
    (ht1 : (27 / 32 : ℝ) ≤ s.im) (ht2 : s.im ≤ 55 / 64) :
    (enclosure215 boxS217_1 boxT218D_1).1.Mem (dirichletEta s).re ∧
      (enclosure215 boxS217_1 boxT218D_1).2.Mem (dirichletEta s).im := by
  refine mem_enclosure215 boxS217_1 boxT218D_1 (by norm_num [boxS217_1])
    (by norm_num [boxS217_1]) (by norm_num [boxT218D_1]) (by norm_num [boxT218D_1]) s ?_ ?_
  · constructor
    · rw [boxS217_1_lo]; exact hσ1
    · rw [boxS217_1_hi]; exact hσ2
  · constructor
    · rw [boxT218D_1_lo]; exact ht1
    · rw [boxT218D_1_hi]; exact ht2

/-- Box 2 enclosure instance (generic `9/22` tail ball). -/
theorem mem_enclosure218D_2 (s : ℂ) (hσ1 : (3 / 4 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 49 / 64)
    (ht1 : (55 / 64 : ℝ) ≤ s.im) (ht2 : s.im ≤ 7 / 8) :
    (enclosure215 boxS217_1 boxT218D_2).1.Mem (dirichletEta s).re ∧
      (enclosure215 boxS217_1 boxT218D_2).2.Mem (dirichletEta s).im := by
  refine mem_enclosure215 boxS217_1 boxT218D_2 (by norm_num [boxS217_1])
    (by norm_num [boxS217_1]) (by norm_num [boxT218D_2]) (by norm_num [boxT218D_2]) s ?_ ?_
  · constructor
    · rw [boxS217_1_lo]; exact hσ1
    · rw [boxS217_1_hi]; exact hσ2
  · constructor
    · rw [boxT218D_2_lo]; exact ht1
    · rw [boxT218D_2_hi]; exact ht2

/-- Box 3 enclosure instance (generic `9/22` tail ball). -/
theorem mem_enclosure218D_3 (s : ℂ) (hσ1 : (3 / 4 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 49 / 64)
    (ht1 : (7 / 8 : ℝ) ≤ s.im) (ht2 : s.im ≤ 57 / 64) :
    (enclosure215 boxS217_1 boxT218D_3).1.Mem (dirichletEta s).re ∧
      (enclosure215 boxS217_1 boxT218D_3).2.Mem (dirichletEta s).im := by
  refine mem_enclosure215 boxS217_1 boxT218D_3 (by norm_num [boxS217_1])
    (by norm_num [boxS217_1]) (by norm_num [boxT218D_3]) (by norm_num [boxT218D_3]) s ?_ ?_
  · constructor
    · rw [boxS217_1_lo]; exact hσ1
    · rw [boxS217_1_hi]; exact hσ2
  · constructor
    · rw [boxT218D_3_lo]; exact ht1
    · rw [boxT218D_3_hi]; exact ht2


/-! ## 7. Assembly: the union with the minimum constant -/

/-- **Assembly on the union of the three boxes (Tier A):** on
`[3/4, 49/64] × [27/32, 55/64] ∪ [3/4, 49/64] × [55/64, 7/8] ∪
[3/4, 49/64] × [7/8, 57/64]`,
`‖η(s)‖ ≥ 1/10`, since `1/10 = min (1/10) (1/10) (1/10)`. -/
theorem eta_lower_certified_region218D :
    ∀ s : ℂ,
      (((3 / 4 : ℝ) ≤ s.re ∧ s.re ≤ 49 / 64 ∧ (27 / 32 : ℝ) ≤ s.im ∧ s.im ≤ 55 / 64) ∨
        ((3 / 4 : ℝ) ≤ s.re ∧ s.re ≤ 49 / 64 ∧ (55 / 64 : ℝ) ≤ s.im ∧ s.im ≤ 7 / 8) ∨
        ((3 / 4 : ℝ) ≤ s.re ∧ s.re ≤ 49 / 64 ∧ (7 / 8 : ℝ) ≤ s.im ∧ s.im ≤ 57 / 64)) →
      (1 / 10 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s h
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · have h := eta_box218D_1 s h1 h2 h3 h4
    linarith
  · have h := eta_box218D_2 s h1 h2 h3 h4
    linarith
  · have h := eta_box218D_3 s h1 h2 h3 h4
    linarith

end ProofGen.Erdos479
