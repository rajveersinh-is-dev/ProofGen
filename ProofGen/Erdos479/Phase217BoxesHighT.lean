module

public import ProofGen.Erdos479.Phase215KernelBoxesFine

/-!
# Erdős 479: Phase 217 — finer (1/64) kernel-certified eta boxes for `t ≥ 13/16`

Region `[1/2, 1] × [13/16, 5/4]`, screened with an exact-rational
`Fraction` mirror of the Phase 215 interval operations (evidence only;
the certificates below are the kernel `norm_num` chunk lemmas), then the
screen-positive boxes are certified by the stack-safe chunk method of
Phase 216 (eight chunks of eight pairs each, combined by
`sumRange206_lo_chunk8_217`, subtracted a per-box tail via
`eta_norm_ge215_of_partial`).

## Screening (exact `Fraction` mirror, evidence only)

Mirror (Python `fractions.Fraction`, identical operations): interval
`add/neg/sub/mul/pow` (min/max of four endpoint products),
`expTaylor/expRem/expRat` (order 10 after `expScale` range reduction in
`expRatAll`, i.e. `expAll208`), `cosTaylorRat/sinTaylorRat` with
`cosRem/sinRem` at order 10 in the midpoint-Lipschitz `cosRatLip`/
`sinRatLip`, `logPair215` from the concrete `k214` table of Phase 215
`§1b`, `pairBox215`, and `partialReal215 … 64` lower endpoint (= sum of
the 64 pair real lower endpoints).  The tail subtracted is
`B·(2/11)` for `σ_lo < 3/4` and `B·(1/24)` for `σ_lo ≥ 3/4`, where
`B = ⌈64√(σ_hi² + t_hi²)⌉/64` (the rational norm bound used in §4).

Validation: the mirror reproduces the quoted Phase 215 partial real
lower endpoints `0.2416 (a), 0.0701 (b), 0.2219 (c), 0.1020 (d)` as
`0.241564, 0.070082, 0.221882, 0.101969`, and the Phase 216A endpoints
`≈ 0.2326, 0.2396, 0.2309, 0.2050` and Phase 216B endpoints
`≈ -0.1901, -0.1817, -0.2328, -0.0928` to within `4·10⁻⁵` (quotation
rounding).

Screen grid: `σ`-boxes `si_i = [(32+i)/64, (33+i)/64]`, `i = 0,…,31`;
`t`-boxes `ti_j = [(52+j)/64, (53+j)/64]`, `j = 0,…,27` (i.e.
`[13/16, 5/4]`).  Of the `896` boxes, `323` have positive screened lower
endpoint `partial_lo − tail`.  By `t`-strip (positive `si` indices):

* `ti_0` `t ∈ [13/16, 53/64]`: `si 0–11` and `si 16–31` (28 boxes;
  best `si16`, lower `≈ 0.1476`);
* `ti_1` `t ∈ [53/64, 27/32]`: `si 0–6` and `si 16–31` (23 boxes);
* `ti_2`–`ti_17` `t ∈ [27/32, 35/32]`: `si 16–31` in each strip
  (16 strips × 16 boxes; best lower endpoint falls from `≈ 0.1330`
  at `ti_2` to `≈ 0.0206` at `ti_17`);
* `ti_18` `t ∈ [35/32, 71/64]`: `si 20–31` (12 boxes);
* `ti_19` `t ∈ [71/64, 9/8]`: `si 28–31` (4 boxes);
* `ti_20`–`ti_27` `t ∈ [9/8, 5/4]`: none (best lower endpoint at
  `ti_20` is `≈ -0.0061`, falling to `≈ -0.0677` at `ti_27`).

In particular every finer box with `σ ∈ [3/4, 1]` and
`t ∈ [13/16, 35/32]` screens positive, but only two boxes are
kernel-certified here (Tier A: ≥ 2 new positive boxes, both
`c ≥ 1/100`):

* box 1: `si16 × ti0 = [3/4, 49/64] × [13/16, 53/64]`, screened partial
  `≈ 0.195146`, tail `73/1536 ≈ 0.047526`, lower `≈ 0.147620`;
  certified `c = 1/10` from the `/1000`-floored chunk partial bound
  `19/100`;
* box 2: `si31 × ti17 = [63/64, 1] × [69/64, 35/32]`, screened partial
  `≈ 0.082430`, tail `95/1536 ≈ 0.061849`, lower `≈ 0.020581`;
  certified `c = 1/100` from the `/1000`-floored chunk partial bound
  `39/500`.

Neither box is contained in a previously certified box: box 1 lies in
the `t`-gap above Phase 215 box c (`t ≤ 49/64`) and below box d
(`t ≥ 1`), at the `σ` strip of c/d; box 2 is at `σ` near `1` and
`t > 1`, outside Phase 215 box d's narrow `σ` strip.  The assembly
`eta_lower_certified_region217` uses `min (1/10) (1/100) = 1/100` on
the union of the two boxes.

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Finset MeasureTheory
open scoped Topology Interval

/-! ## 1. The two boxes -/

/-- σ-box of box 1: `[3/4, 49/64]` (the Phase 215 c/d strip). -/
def boxS217_1 : RatInterval := ⟨3 / 4, 49 / 64, by norm_num⟩

/-- σ-box of box 2: `[63/64, 1]`. -/
def boxS217_2 : RatInterval := ⟨63 / 64, 1, by norm_num⟩

/-- t-box of box 1: `[13/16, 53/64]`. -/
def boxT217_1 : RatInterval := ⟨13 / 16, 53 / 64, by norm_num⟩

/-- t-box of box 2: `[69/64, 35/32]`. -/
def boxT217_2 : RatInterval := ⟨69 / 64, 35 / 32, by norm_num⟩

theorem boxS217_1_lo : ((boxS217_1.lo : ℚ) : ℝ) = (3 / 4 : ℝ) := by norm_num [boxS217_1]
theorem boxS217_1_hi : ((boxS217_1.hi : ℚ) : ℝ) = (49 / 64 : ℝ) := by norm_num [boxS217_1]
theorem boxS217_2_lo : ((boxS217_2.lo : ℚ) : ℝ) = (63 / 64 : ℝ) := by norm_num [boxS217_2]
theorem boxS217_2_hi : ((boxS217_2.hi : ℚ) : ℝ) = (1 : ℝ) := by norm_num [boxS217_2]
theorem boxT217_1_lo : ((boxT217_1.lo : ℚ) : ℝ) = (13 / 16 : ℝ) := by norm_num [boxT217_1]
theorem boxT217_1_hi : ((boxT217_1.hi : ℚ) : ℝ) = (53 / 64 : ℝ) := by norm_num [boxT217_1]
theorem boxT217_2_lo : ((boxT217_2.lo : ℚ) : ℝ) = (69 / 64 : ℝ) := by norm_num [boxT217_2]
theorem boxT217_2_hi : ((boxT217_2.hi : ℚ) : ℝ) = (35 / 32 : ℝ) := by norm_num [boxT217_2]

/-! ## 2. Chunk infrastructure: splitting `sumRange206` lower endpoints -/

/-- Successor step for the lower endpoint of `sumRange206`. -/
theorem sumRange206_s217_succ_lo (f : ℕ → RatInterval) (N : ℕ) :
    (RatInterval.sumRange206 f (N + 1)).lo =
      (RatInterval.sumRange206 f N).lo + (f N).lo := rfl

/-- Empty-sum lower endpoint: `(sumRange206 f 0).lo = 0`. -/
theorem sumRange206_s217_zero_lo (f : ℕ → RatInterval) :
    (RatInterval.sumRange206 f 0).lo = 0 := rfl

/-- **Splitting lemma:** the lower endpoint of `sumRange206 f (m + n)`
is the lower endpoint of the length-`m` prefix plus the lower endpoint
of the length-`n` shifted chunk. -/
theorem sumRange206_lo_add217 (f : ℕ → RatInterval) (m n : ℕ) :
    (RatInterval.sumRange206 f (m + n)).lo =
      (RatInterval.sumRange206 f m).lo +
        (RatInterval.sumRange206 (fun i => f (m + i)) n).lo := by
  induction n with
  | zero =>
      simp [sumRange206_s217_zero_lo]
  | succ n ih =>
      have e1 : m + (n + 1) = (m + n) + 1 := by omega
      rw [e1, sumRange206_s217_succ_lo, sumRange206_s217_succ_lo
        (fun i => f (m + i)) n, ih]
      ring

/-- **Eight-chunk iteration:** the lower endpoint of `sumRange206 f (8*c)`
is the sum of the `c` chunk lower endpoints of length `8`. -/
theorem sumRange206_lo_chunk8_217 (f : ℕ → RatInterval) :
    ∀ c : ℕ, (RatInterval.sumRange206 f (8 * c)).lo =
      ∑ i ∈ Finset.range c,
        (RatInterval.sumRange206 (fun j => f (8 * i + j)) 8).lo := by
  intro c
  induction c with
  | zero => simp [sumRange206_s217_zero_lo]
  | succ c ih =>
      rw [Finset.sum_range_succ, ← ih]
      have e : 8 * (c + 1) = 8 * c + 8 := by ring
      rw [e, sumRange206_lo_add217]

/-- One chunk of eight consecutive correlated pair boxes (real part),
starting at pair `start`. -/
def chunkReal217 (si ti : RatInterval) (start : ℕ) : RatInterval :=
  RatInterval.sumRange206 (fun i => (pairBox215 si ti (start + i)).1) 8

/-- The `K = 64` partial real lower endpoint is the sum of the eight
chunk lower endpoints. -/
theorem partialReal215_lo_eq_chunks217 (si ti : RatInterval) :
    (partialReal215 si ti 64).lo =
      (chunkReal217 si ti 0).lo + (chunkReal217 si ti 8).lo +
        (chunkReal217 si ti 16).lo + (chunkReal217 si ti 24).lo +
        (chunkReal217 si ti 32).lo + (chunkReal217 si ti 40).lo +
        (chunkReal217 si ti 48).lo + (chunkReal217 si ti 56).lo := by
  have h := sumRange206_lo_chunk8_217 (fun k => (pairBox215 si ti k).1) 8
  simp only [Finset.sum_range_succ, chunkReal217, partialReal215] at h ⊢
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
real-part lower endpoint of this eight-pair chunk on `boxS217_1 × boxT217_1` is at
least `(6/25 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk217_1_0 :
    (6 / 25 : ℚ) ≤ (chunkReal217 boxS217_1 boxT217_1 0).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_1, k214_eq_2, k214_eq_3, k214_eq_4, k214_eq_5, k214_eq_6, k214_eq_7, k214_eq_8,
    k214_eq_9, k214_eq_10, k214_eq_11, k214_eq_12, k214_eq_13, k214_eq_14, k214_eq_15, k214_eq_16,
    boxS217_1, boxT217_1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_1 × boxT217_1` is at
least `(-7/500 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk217_1_1 :
    (-7 / 500 : ℚ) ≤ (chunkReal217 boxS217_1 boxT217_1 8).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_17, k214_eq_18, k214_eq_19, k214_eq_20, k214_eq_21, k214_eq_22, k214_eq_23, k214_eq_24,
    k214_eq_25, k214_eq_26, k214_eq_27, k214_eq_28, k214_eq_29, k214_eq_30, k214_eq_31, k214_eq_32,
    boxS217_1, boxT217_1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_1 × boxT217_1` is at
least `(-11/1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk217_1_2 :
    (-11 / 1000 : ℚ) ≤ (chunkReal217 boxS217_1 boxT217_1 16).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_33, k214_eq_34, k214_eq_35, k214_eq_36, k214_eq_37, k214_eq_38, k214_eq_39, k214_eq_40,
    k214_eq_41, k214_eq_42, k214_eq_43, k214_eq_44, k214_eq_45, k214_eq_46, k214_eq_47, k214_eq_48,
    boxS217_1, boxT217_1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_1 × boxT217_1` is at
least `(-1/125 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk217_1_3 :
    (-1 / 125 : ℚ) ≤ (chunkReal217 boxS217_1 boxT217_1 24).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_49, k214_eq_50, k214_eq_51, k214_eq_52, k214_eq_53, k214_eq_54, k214_eq_55, k214_eq_56,
    k214_eq_57, k214_eq_58, k214_eq_59, k214_eq_60, k214_eq_61, k214_eq_62, k214_eq_63, k214_eq_64,
    boxS217_1, boxT217_1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_1 × boxT217_1` is at
least `(-3/500 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk217_1_4 :
    (-3 / 500 : ℚ) ≤ (chunkReal217 boxS217_1 boxT217_1 32).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_65, k214_eq_66, k214_eq_67, k214_eq_68, k214_eq_69, k214_eq_70, k214_eq_71, k214_eq_72,
    k214_eq_73, k214_eq_74, k214_eq_75, k214_eq_76, k214_eq_77, k214_eq_78, k214_eq_79, k214_eq_80,
    boxS217_1, boxT217_1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_1 × boxT217_1` is at
least `(-1/250 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk217_1_5 :
    (-1 / 250 : ℚ) ≤ (chunkReal217 boxS217_1 boxT217_1 40).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_81, k214_eq_82, k214_eq_83, k214_eq_84, k214_eq_85, k214_eq_86, k214_eq_87, k214_eq_88,
    k214_eq_89, k214_eq_90, k214_eq_91, k214_eq_92, k214_eq_93, k214_eq_94, k214_eq_95, k214_eq_96,
    boxS217_1, boxT217_1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_1 × boxT217_1` is at
least `(-1/250 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk217_1_6 :
    (-1 / 250 : ℚ) ≤ (chunkReal217 boxS217_1 boxT217_1 48).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_97, k214_eq_98, k214_eq_99, k214_eq_100, k214_eq_101, k214_eq_102, k214_eq_103, k214_eq_104,
    k214_eq_105, k214_eq_106, k214_eq_107, k214_eq_108, k214_eq_109, k214_eq_110, k214_eq_111, k214_eq_112,
    boxS217_1, boxT217_1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_1 × boxT217_1` is at
least `(-3/1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk217_1_7 :
    (-3 / 1000 : ℚ) ≤ (chunkReal217 boxS217_1 boxT217_1 56).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_113, k214_eq_114, k214_eq_115, k214_eq_116, k214_eq_117, k214_eq_118, k214_eq_119, k214_eq_120,
    k214_eq_121, k214_eq_122, k214_eq_123, k214_eq_124, k214_eq_125, k214_eq_126, k214_eq_127, k214_eq_128,
    boxS217_1, boxT217_1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_2 × boxT217_2` is at
least `(31/250 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk217_2_0 :
    (31 / 250 : ℚ) ≤ (chunkReal217 boxS217_2 boxT217_2 0).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_1, k214_eq_2, k214_eq_3, k214_eq_4, k214_eq_5, k214_eq_6, k214_eq_7, k214_eq_8,
    k214_eq_9, k214_eq_10, k214_eq_11, k214_eq_12, k214_eq_13, k214_eq_14, k214_eq_15, k214_eq_16,
    boxS217_2, boxT217_2, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_2 × boxT217_2` is at
least `(-3/125 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk217_2_1 :
    (-3 / 125 : ℚ) ≤ (chunkReal217 boxS217_2 boxT217_2 8).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_17, k214_eq_18, k214_eq_19, k214_eq_20, k214_eq_21, k214_eq_22, k214_eq_23, k214_eq_24,
    k214_eq_25, k214_eq_26, k214_eq_27, k214_eq_28, k214_eq_29, k214_eq_30, k214_eq_31, k214_eq_32,
    boxS217_2, boxT217_2, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_2 × boxT217_2` is at
least `(-1/100 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk217_2_2 :
    (-1 / 100 : ℚ) ≤ (chunkReal217 boxS217_2 boxT217_2 16).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_33, k214_eq_34, k214_eq_35, k214_eq_36, k214_eq_37, k214_eq_38, k214_eq_39, k214_eq_40,
    k214_eq_41, k214_eq_42, k214_eq_43, k214_eq_44, k214_eq_45, k214_eq_46, k214_eq_47, k214_eq_48,
    boxS217_2, boxT217_2, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_2 × boxT217_2` is at
least `(-1/200 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk217_2_3 :
    (-1 / 200 : ℚ) ≤ (chunkReal217 boxS217_2 boxT217_2 24).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_49, k214_eq_50, k214_eq_51, k214_eq_52, k214_eq_53, k214_eq_54, k214_eq_55, k214_eq_56,
    k214_eq_57, k214_eq_58, k214_eq_59, k214_eq_60, k214_eq_61, k214_eq_62, k214_eq_63, k214_eq_64,
    boxS217_2, boxT217_2, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_2 × boxT217_2` is at
least `(-3/1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk217_2_4 :
    (-3 / 1000 : ℚ) ≤ (chunkReal217 boxS217_2 boxT217_2 32).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_65, k214_eq_66, k214_eq_67, k214_eq_68, k214_eq_69, k214_eq_70, k214_eq_71, k214_eq_72,
    k214_eq_73, k214_eq_74, k214_eq_75, k214_eq_76, k214_eq_77, k214_eq_78, k214_eq_79, k214_eq_80,
    boxS217_2, boxT217_2, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_2 × boxT217_2` is at
least `(-1/500 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk217_2_5 :
    (-1 / 500 : ℚ) ≤ (chunkReal217 boxS217_2 boxT217_2 40).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_81, k214_eq_82, k214_eq_83, k214_eq_84, k214_eq_85, k214_eq_86, k214_eq_87, k214_eq_88,
    k214_eq_89, k214_eq_90, k214_eq_91, k214_eq_92, k214_eq_93, k214_eq_94, k214_eq_95, k214_eq_96,
    boxS217_2, boxT217_2, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_2 × boxT217_2` is at
least `(-1/1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk217_2_6 :
    (-1 / 1000 : ℚ) ≤ (chunkReal217 boxS217_2 boxT217_2 48).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_97, k214_eq_98, k214_eq_99, k214_eq_100, k214_eq_101, k214_eq_102, k214_eq_103, k214_eq_104,
    k214_eq_105, k214_eq_106, k214_eq_107, k214_eq_108, k214_eq_109, k214_eq_110, k214_eq_111, k214_eq_112,
    boxS217_2, boxT217_2, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS217_2 × boxT217_2` is at
least `(-1/1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk217_2_7 :
    (-1 / 1000 : ℚ) ≤ (chunkReal217 boxS217_2 boxT217_2 56).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_113, k214_eq_114, k214_eq_115, k214_eq_116, k214_eq_117, k214_eq_118, k214_eq_119, k214_eq_120,
    k214_eq_121, k214_eq_122, k214_eq_123, k214_eq_124, k214_eq_125, k214_eq_126, k214_eq_127, k214_eq_128,
    boxS217_2, boxT217_2, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]


/-! ## 4. Combined `K = 64` partial lower endpoints -/

/-- **Combined partial endpoint, box 1:** at least `(19 / 100 : ℚ)`
(the sum of the eight `/1000`-floored chunk bounds; exact screened
endpoint `≈ 0.195146`). -/
theorem partialReal217_1_lo :
    (19 / 100 : ℚ) ≤ (partialReal215 boxS217_1 boxT217_1 64).lo := by
  rw [partialReal215_lo_eq_chunks217]
  linarith [chunk217_1_0, chunk217_1_1, chunk217_1_2, chunk217_1_3, chunk217_1_4, chunk217_1_5, chunk217_1_6, chunk217_1_7]

/-- **Combined partial endpoint, box 2:** at least `(39 / 500 : ℚ)`
(the sum of the eight `/1000`-floored chunk bounds; exact screened
endpoint `≈ 0.082430`). -/
theorem partialReal217_2_lo :
    (39 / 500 : ℚ) ≤ (partialReal215 boxS217_2 boxT217_2 64).lo := by
  rw [partialReal215_lo_eq_chunks217]
  linarith [chunk217_2_0, chunk217_2_1, chunk217_2_2, chunk217_2_3, chunk217_2_4, chunk217_2_5, chunk217_2_6, chunk217_2_7]


/-! ## 5. Box lower bounds for `‖η(s)‖` -/

/-- **Box 1 certificate (positive):** `‖η(s)‖ ≥ 1/10` on
`[3/4, 49/64] × [13/16, 53/64]`.  Combined chunk endpoint `19/100`
minus the per-box tail for `Re s ≥ 3/4` (`(73/64)·(1/24) = 73/1536`,
with `‖s‖ ≤ 73/64`) is `≥ 1/10`. -/
theorem eta_box217_1 :
    ∀ s : ℂ, (3 / 4 : ℝ) ≤ s.re → s.re ≤ 49 / 64 → (13 / 16 : ℝ) ≤ s.im →
      s.im ≤ 53 / 64 → (1 / 10 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht1 ht2
  have hσ : boxS217_1.Mem s.re := by
    constructor
    · rw [boxS217_1_lo]; exact hσ1
    · rw [boxS217_1_hi]; exact hσ2
  have ht : boxT217_1.Mem s.im := by
    constructor
    · rw [boxT217_1_lo]; exact ht1
    · rw [boxT217_1_hi]; exact ht2
  have hR : (((19 / 100 : ℚ)) : ℝ) ≤ ((partialReal215 boxS217_1 boxT217_1 64).lo : ℝ) := by
    exact_mod_cast partialReal217_1_lo
  norm_num at hR
  have hnorm : ‖s‖ ≤ 73 / 64 :=
    norm_le215_box (by linarith) hσ2 (by linarith) ht2 (by norm_num) (by norm_num)
  have htail : ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ (73 / 1536 : ℝ) := by
    calc ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖
        ≤ (73 / 64 : ℝ) * (1 / 24 : ℝ) := tail_le215_threeq hσ1 hnorm (by norm_num)
      _ = 73 / 1536 := by norm_num
  refine eta_norm_ge215_of_partial boxS217_1 boxT217_1 (by norm_num [boxS217_1]) s hσ ht
    (c := (1 / 10 : ℝ)) (t := (73 / 1536 : ℝ)) ?_ htail
  linarith [hR]

/-- **Box 2 certificate (positive):** `‖η(s)‖ ≥ 1/100` on
`[63/64, 1] × [69/64, 35/32]`.  Combined chunk endpoint `39/500`
minus the per-box tail for `Re s ≥ 3/4` (`(95/64)·(1/24) = 95/1536`,
with `‖s‖ ≤ 95/64`) is `≥ 1/100`. -/
theorem eta_box217_2 :
    ∀ s : ℂ, (63 / 64 : ℝ) ≤ s.re → s.re ≤ 1 → (69 / 64 : ℝ) ≤ s.im →
      s.im ≤ 35 / 32 → (1 / 100 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht1 ht2
  have hσ : boxS217_2.Mem s.re := by
    constructor
    · rw [boxS217_2_lo]; exact hσ1
    · rw [boxS217_2_hi]; exact hσ2
  have ht : boxT217_2.Mem s.im := by
    constructor
    · rw [boxT217_2_lo]; exact ht1
    · rw [boxT217_2_hi]; exact ht2
  have hR : (((39 / 500 : ℚ)) : ℝ) ≤ ((partialReal215 boxS217_2 boxT217_2 64).lo : ℝ) := by
    exact_mod_cast partialReal217_2_lo
  norm_num at hR
  have hnorm : ‖s‖ ≤ 95 / 64 :=
    norm_le215_box (by linarith) hσ2 (by linarith) ht2 (by norm_num) (by norm_num)
  have htail : ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ (95 / 1536 : ℝ) := by
    calc ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖
        ≤ (95 / 64 : ℝ) * (1 / 24 : ℝ) := tail_le215_threeq (by linarith) hnorm (by norm_num)
      _ = 95 / 1536 := by norm_num
  refine eta_norm_ge215_of_partial boxS217_2 boxT217_2 (by norm_num [boxS217_2]) s hσ ht
    (c := (1 / 100 : ℝ)) (t := (95 / 1536 : ℝ)) ?_ htail
  linarith [hR]


/-! ## 6. Enclosure instances on the two boxes -/

/-- Box 1 enclosure instance (generic `9/22` tail ball). -/
theorem mem_enclosure217_1 (s : ℂ) (hσ1 : (3 / 4 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 49 / 64)
    (ht1 : (13 / 16 : ℝ) ≤ s.im) (ht2 : s.im ≤ 53 / 64) :
    (enclosure215 boxS217_1 boxT217_1).1.Mem (dirichletEta s).re ∧
      (enclosure215 boxS217_1 boxT217_1).2.Mem (dirichletEta s).im := by
  refine mem_enclosure215 boxS217_1 boxT217_1 (by norm_num [boxS217_1])
    (by norm_num [boxS217_1]) (by norm_num [boxT217_1]) (by norm_num [boxT217_1]) s ?_ ?_
  · constructor
    · rw [boxS217_1_lo]; exact hσ1
    · rw [boxS217_1_hi]; exact hσ2
  · constructor
    · rw [boxT217_1_lo]; exact ht1
    · rw [boxT217_1_hi]; exact ht2

/-- Box 2 enclosure instance (generic `9/22` tail ball). -/
theorem mem_enclosure217_2 (s : ℂ) (hσ1 : (63 / 64 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 1)
    (ht1 : (69 / 64 : ℝ) ≤ s.im) (ht2 : s.im ≤ 35 / 32) :
    (enclosure215 boxS217_2 boxT217_2).1.Mem (dirichletEta s).re ∧
      (enclosure215 boxS217_2 boxT217_2).2.Mem (dirichletEta s).im := by
  refine mem_enclosure215 boxS217_2 boxT217_2 (by norm_num [boxS217_2])
    (by norm_num [boxS217_2]) (by norm_num [boxT217_2]) (by norm_num [boxT217_2]) s ?_ ?_
  · constructor
    · rw [boxS217_2_lo]; exact hσ1
    · rw [boxS217_2_hi]; exact hσ2
  · constructor
    · rw [boxT217_2_lo]; exact ht1
    · rw [boxT217_2_hi]; exact ht2


/-! ## 7. Assembly: the union with the minimum constant -/

/-- **Assembly on the union of the two boxes (Tier A):** on
`[3/4, 49/64] × [13/16, 53/64] ∪ [63/64, 1] × [69/64, 35/32]`,
`‖η(s)‖ ≥ 1/100`, since `1/100 = min (1/10) (1/100)`. -/
theorem eta_lower_certified_region217 :
    ∀ s : ℂ,
      (((3 / 4 : ℝ) ≤ s.re ∧ s.re ≤ 49 / 64 ∧ (13 / 16 : ℝ) ≤ s.im ∧ s.im ≤ 53 / 64) ∨
        ((63 / 64 : ℝ) ≤ s.re ∧ s.re ≤ 1 ∧ (69 / 64 : ℝ) ≤ s.im ∧ s.im ≤ 35 / 32)) →
      (1 / 100 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s h
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · have h := eta_box217_1 s h1 h2 h3 h4
    linarith
  · have h := eta_box217_2 s h1 h2 h3 h4
    linarith

end ProofGen.Erdos479

