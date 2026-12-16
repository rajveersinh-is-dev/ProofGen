module

public import ProofGen.Erdos479.Phase217BoxesHighT

/-!
# Erdős 479: Phase 218C — finer (1/64) kernel-certified eta boxes, low `σ`

Region `σ ∈ [1/2, 3/4]`, `t ∈ [13/16, 5/4]`, screened with the exact-rational
`Fraction` mirror of Phase 217 (identical interval operations; evidence only —
the certificates below are the kernel `norm_num` chunk lemmas).  The mirror
validates against the quoted endpoints: Phase 215 boxes a/b/c partials
`0.241564, 0.070082, 0.221882`, Phase 216A box 1 chunk floors
`291/1000, -1/250, -13/1000, -11/1000, -1/100, -9/1000, -7/1000, -7/1000`,
and Phase 217 boxes 1/2 chunk floors and screened lowers
`0.147620, 0.020581` (all reproduced exactly).  The tail subtracted in the
screen is `B·(2/11)` throughout this low-`σ` region (`σ_lo < 3/4`), with
`B = ⌈64√(σ_hi² + t_hi²)⌉/64` (the rational norm bound used in §4 below).

Screening of the low-`σ` strips (partial lower endpoint minus tail):

* `ti_0` `t ∈ [13/16, 53/64]`: `si 0–11` positive (best `si0`, lower
  `≈ 0.0251`; `si11 ≈ 0.0009` is marginal and is not used);
* `ti_1` `t ∈ [53/64, 27/32]`: `si 0–6` positive (best `si0 ≈ 0.0123`,
  `si1 ≈ 0.0116`; `si6 ≈ 0.0005` is marginal and is not used);
* `ti_2` `t ∈ [27/32, 55/64]`: **no** low-`σ` box is positive (`si0` is
  already `≈ -0.0007`, falling to `≈ -0.0261` at `si15`);
* `ti_3` `t ∈ [55/64, 7/8]`: **no** low-`σ` box is positive (`si0 ≈ -0.0114`,
  `si15 ≈ -0.0365`).

So the `si 0–3` at `ti 2–3` candidates suggested at briefing do not screen
positive and are not certified here; the three boxes below are the
comfortably positive screened boxes in the `ti_0`/`ti_1` strips:

* box 1: `si0 × ti0 = [1/2, 33/64] × [13/16, 53/64]`, screened partial
  `≈ 0.204108`, tail `63/352 ≈ 0.178977`, lower `≈ 0.025131`;
  certified `c = 1/50` from the `/1000`-floored chunk partial bound `201/1000`;
* box 2: `si1 × ti0 = [33/64, 17/32] × [13/16, 53/64]`, screened partial
  `≈ 0.203123`, tail `63/352 ≈ 0.178977`, lower `≈ 0.024145`;
  certified `c = 1/100` from the floored chunk partial bound `99/500`;
* box 3: `si1 × ti1 = [33/64, 17/32] × [53/64, 27/32]`, screened partial
  `≈ 0.193447`, tail `2/11 ≈ 0.181818`, lower `≈ 0.011629`;
  certified `c = 1/200` from the floored chunk partial bound `19/100`.

Certification is by the stack-safe chunk method of Phases 216–217: each box
splits into eight chunks of eight pairs (`chunkReal217` and
`partialReal215_lo_eq_chunks217` are imported from Phase 217), each chunk
certified by a separate exact-rational `norm_num` lemma on eight pairs only
with the bound floored to `/1000`, then telescoped by `linarith` and
subtracted a per-box tail (`tail_le215_half`) via `eta_norm_ge215_of_partial`.
The assembly `eta_lower_certified_region218C` uses
`min (1/50) (1/100) (1/200) = 1/200` on the union of the three boxes.
Boxes 1–3 extend the Phase 216A boxes upward in `t` past `13/16`
(box 1 is the next `t`-strip above Phase 216A box 4 at the same `σ` strip;
box 3 is one further strip up at the adjacent `σ` strip).

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Finset MeasureTheory
open scoped Topology Interval

/-! ## 1. The three boxes -/

/-- σ-box of box 1 (`si0`): `[1/2, 33/64]`. -/
def boxS218C_1 : RatInterval := ⟨1 / 2, 33 / 64, by norm_num⟩

/-- σ-box of boxes 2 and 3 (`si1`): `[33/64, 17/32]`. -/
def boxS218C_2 : RatInterval := ⟨33 / 64, 17 / 32, by norm_num⟩

/-- t-box of boxes 1 and 2 (`ti0`): `[13/16, 53/64]`. -/
def boxT218C_1 : RatInterval := ⟨13 / 16, 53 / 64, by norm_num⟩

/-- t-box of box 3 (`ti1`): `[53/64, 27/32]`. -/
def boxT218C_2 : RatInterval := ⟨53 / 64, 27 / 32, by norm_num⟩

theorem boxS218C_1_lo : ((boxS218C_1.lo : ℚ) : ℝ) = (1 / 2 : ℝ) := by norm_num [boxS218C_1]
theorem boxS218C_1_hi : ((boxS218C_1.hi : ℚ) : ℝ) = (33 / 64 : ℝ) := by norm_num [boxS218C_1]
theorem boxS218C_2_lo : ((boxS218C_2.lo : ℚ) : ℝ) = (33 / 64 : ℝ) := by norm_num [boxS218C_2]
theorem boxS218C_2_hi : ((boxS218C_2.hi : ℚ) : ℝ) = (17 / 32 : ℝ) := by norm_num [boxS218C_2]
theorem boxT218C_1_lo : ((boxT218C_1.lo : ℚ) : ℝ) = (13 / 16 : ℝ) := by norm_num [boxT218C_1]
theorem boxT218C_1_hi : ((boxT218C_1.hi : ℚ) : ℝ) = (53 / 64 : ℝ) := by norm_num [boxT218C_1]
theorem boxT218C_2_lo : ((boxT218C_2.lo : ℚ) : ℝ) = (53 / 64 : ℝ) := by norm_num [boxT218C_2]
theorem boxT218C_2_hi : ((boxT218C_2.hi : ℚ) : ℝ) = (27 / 32 : ℝ) := by norm_num [boxT218C_2]

/-! ## 2. Chunk certificates: eight pairs at a time -/

/- Each lemma below is a separate exact-rational `norm_num` proof on
   eight pairs only, with only the sixteen `k214_eq_*` values for the
   indices the chunk's log hulls need (in the Phase 217 pattern, reusing
   `chunkReal217`).  Bounds are the exact chunk lower endpoints floored
   to `/1000` (from the screening mirror). -/

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box 1, chunk 0 (pairs 0–7):**
real-part lower endpoint of this eight-pair chunk on `boxS218C_1 × boxT218C_1` is at
least `(141 / 500 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218C_1_0 :
    (141 / 500 : ℚ) ≤ (chunkReal217 boxS218C_1 boxT218C_1 0).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_1, k214_eq_2, k214_eq_3, k214_eq_4, k214_eq_5, k214_eq_6, k214_eq_7, k214_eq_8,
    k214_eq_9, k214_eq_10, k214_eq_11, k214_eq_12, k214_eq_13, k214_eq_14, k214_eq_15, k214_eq_16,
    boxS218C_1, boxT218C_1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS218C_1 × boxT218C_1` is at
least `(-3 / 250 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218C_1_1 :
    (-3 / 250 : ℚ) ≤ (chunkReal217 boxS218C_1 boxT218C_1 8).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_17, k214_eq_18, k214_eq_19, k214_eq_20, k214_eq_21, k214_eq_22, k214_eq_23, k214_eq_24,
    k214_eq_25, k214_eq_26, k214_eq_27, k214_eq_28, k214_eq_29, k214_eq_30, k214_eq_31, k214_eq_32,
    boxS218C_1, boxT218C_1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS218C_1 × boxT218C_1` is at
least `(-17 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218C_1_2 :
    (-17 / 1000 : ℚ) ≤ (chunkReal217 boxS218C_1 boxT218C_1 16).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_33, k214_eq_34, k214_eq_35, k214_eq_36, k214_eq_37, k214_eq_38, k214_eq_39, k214_eq_40,
    k214_eq_41, k214_eq_42, k214_eq_43, k214_eq_44, k214_eq_45, k214_eq_46, k214_eq_47, k214_eq_48,
    boxS218C_1, boxT218C_1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS218C_1 × boxT218C_1` is at
least `(-3 / 200 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218C_1_3 :
    (-3 / 200 : ℚ) ≤ (chunkReal217 boxS218C_1 boxT218C_1 24).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_49, k214_eq_50, k214_eq_51, k214_eq_52, k214_eq_53, k214_eq_54, k214_eq_55, k214_eq_56,
    k214_eq_57, k214_eq_58, k214_eq_59, k214_eq_60, k214_eq_61, k214_eq_62, k214_eq_63, k214_eq_64,
    boxS218C_1, boxT218C_1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS218C_1 × boxT218C_1` is at
least `(-3 / 250 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218C_1_4 :
    (-3 / 250 : ℚ) ≤ (chunkReal217 boxS218C_1 boxT218C_1 32).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_65, k214_eq_66, k214_eq_67, k214_eq_68, k214_eq_69, k214_eq_70, k214_eq_71, k214_eq_72,
    k214_eq_73, k214_eq_74, k214_eq_75, k214_eq_76, k214_eq_77, k214_eq_78, k214_eq_79, k214_eq_80,
    boxS218C_1, boxT218C_1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS218C_1 × boxT218C_1` is at
least `(-1 / 100 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218C_1_5 :
    (-1 / 100 : ℚ) ≤ (chunkReal217 boxS218C_1 boxT218C_1 40).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_81, k214_eq_82, k214_eq_83, k214_eq_84, k214_eq_85, k214_eq_86, k214_eq_87, k214_eq_88,
    k214_eq_89, k214_eq_90, k214_eq_91, k214_eq_92, k214_eq_93, k214_eq_94, k214_eq_95, k214_eq_96,
    boxS218C_1, boxT218C_1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS218C_1 × boxT218C_1` is at
least `(-1 / 125 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218C_1_6 :
    (-1 / 125 : ℚ) ≤ (chunkReal217 boxS218C_1 boxT218C_1 48).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_97, k214_eq_98, k214_eq_99, k214_eq_100, k214_eq_101, k214_eq_102, k214_eq_103, k214_eq_104,
    k214_eq_105, k214_eq_106, k214_eq_107, k214_eq_108, k214_eq_109, k214_eq_110, k214_eq_111, k214_eq_112,
    boxS218C_1, boxT218C_1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS218C_1 × boxT218C_1` is at
least `(-7 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218C_1_7 :
    (-7 / 1000 : ℚ) ≤ (chunkReal217 boxS218C_1 boxT218C_1 56).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_113, k214_eq_114, k214_eq_115, k214_eq_116, k214_eq_117, k214_eq_118, k214_eq_119, k214_eq_120,
    k214_eq_121, k214_eq_122, k214_eq_123, k214_eq_124, k214_eq_125, k214_eq_126, k214_eq_127, k214_eq_128,
    boxS218C_1, boxT218C_1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS218C_2 × boxT218C_1` is at
least `(279 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218C_2_0 :
    (279 / 1000 : ℚ) ≤ (chunkReal217 boxS218C_2 boxT218C_1 0).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_1, k214_eq_2, k214_eq_3, k214_eq_4, k214_eq_5, k214_eq_6, k214_eq_7, k214_eq_8,
    k214_eq_9, k214_eq_10, k214_eq_11, k214_eq_12, k214_eq_13, k214_eq_14, k214_eq_15, k214_eq_16,
    boxS218C_2, boxT218C_1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS218C_2 × boxT218C_1` is at
least `(-13 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218C_2_1 :
    (-13 / 1000 : ℚ) ≤ (chunkReal217 boxS218C_2 boxT218C_1 8).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_17, k214_eq_18, k214_eq_19, k214_eq_20, k214_eq_21, k214_eq_22, k214_eq_23, k214_eq_24,
    k214_eq_25, k214_eq_26, k214_eq_27, k214_eq_28, k214_eq_29, k214_eq_30, k214_eq_31, k214_eq_32,
    boxS218C_2, boxT218C_1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS218C_2 × boxT218C_1` is at
least `(-17 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218C_2_2 :
    (-17 / 1000 : ℚ) ≤ (chunkReal217 boxS218C_2 boxT218C_1 16).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_33, k214_eq_34, k214_eq_35, k214_eq_36, k214_eq_37, k214_eq_38, k214_eq_39, k214_eq_40,
    k214_eq_41, k214_eq_42, k214_eq_43, k214_eq_44, k214_eq_45, k214_eq_46, k214_eq_47, k214_eq_48,
    boxS218C_2, boxT218C_1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS218C_2 × boxT218C_1` is at
least `(-7 / 500 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218C_2_3 :
    (-7 / 500 : ℚ) ≤ (chunkReal217 boxS218C_2 boxT218C_1 24).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_49, k214_eq_50, k214_eq_51, k214_eq_52, k214_eq_53, k214_eq_54, k214_eq_55, k214_eq_56,
    k214_eq_57, k214_eq_58, k214_eq_59, k214_eq_60, k214_eq_61, k214_eq_62, k214_eq_63, k214_eq_64,
    boxS218C_2, boxT218C_1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS218C_2 × boxT218C_1` is at
least `(-3 / 250 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218C_2_4 :
    (-3 / 250 : ℚ) ≤ (chunkReal217 boxS218C_2 boxT218C_1 32).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_65, k214_eq_66, k214_eq_67, k214_eq_68, k214_eq_69, k214_eq_70, k214_eq_71, k214_eq_72,
    k214_eq_73, k214_eq_74, k214_eq_75, k214_eq_76, k214_eq_77, k214_eq_78, k214_eq_79, k214_eq_80,
    boxS218C_2, boxT218C_1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS218C_2 × boxT218C_1` is at
least `(-1 / 100 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218C_2_5 :
    (-1 / 100 : ℚ) ≤ (chunkReal217 boxS218C_2 boxT218C_1 40).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_81, k214_eq_82, k214_eq_83, k214_eq_84, k214_eq_85, k214_eq_86, k214_eq_87, k214_eq_88,
    k214_eq_89, k214_eq_90, k214_eq_91, k214_eq_92, k214_eq_93, k214_eq_94, k214_eq_95, k214_eq_96,
    boxS218C_2, boxT218C_1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS218C_2 × boxT218C_1` is at
least `(-1 / 125 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218C_2_6 :
    (-1 / 125 : ℚ) ≤ (chunkReal217 boxS218C_2 boxT218C_1 48).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_97, k214_eq_98, k214_eq_99, k214_eq_100, k214_eq_101, k214_eq_102, k214_eq_103, k214_eq_104,
    k214_eq_105, k214_eq_106, k214_eq_107, k214_eq_108, k214_eq_109, k214_eq_110, k214_eq_111, k214_eq_112,
    boxS218C_2, boxT218C_1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS218C_2 × boxT218C_1` is at
least `(-7 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218C_2_7 :
    (-7 / 1000 : ℚ) ≤ (chunkReal217 boxS218C_2 boxT218C_1 56).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_113, k214_eq_114, k214_eq_115, k214_eq_116, k214_eq_117, k214_eq_118, k214_eq_119, k214_eq_120,
    k214_eq_121, k214_eq_122, k214_eq_123, k214_eq_124, k214_eq_125, k214_eq_126, k214_eq_127, k214_eq_128,
    boxS218C_2, boxT218C_1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS218C_2 × boxT218C_2` is at
least `(11 / 40 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218C_3_0 :
    (11 / 40 : ℚ) ≤ (chunkReal217 boxS218C_2 boxT218C_2 0).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_1, k214_eq_2, k214_eq_3, k214_eq_4, k214_eq_5, k214_eq_6, k214_eq_7, k214_eq_8,
    k214_eq_9, k214_eq_10, k214_eq_11, k214_eq_12, k214_eq_13, k214_eq_14, k214_eq_15, k214_eq_16,
    boxS218C_2, boxT218C_2, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS218C_2 × boxT218C_2` is at
least `(-3 / 200 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218C_3_1 :
    (-3 / 200 : ℚ) ≤ (chunkReal217 boxS218C_2 boxT218C_2 8).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_17, k214_eq_18, k214_eq_19, k214_eq_20, k214_eq_21, k214_eq_22, k214_eq_23, k214_eq_24,
    k214_eq_25, k214_eq_26, k214_eq_27, k214_eq_28, k214_eq_29, k214_eq_30, k214_eq_31, k214_eq_32,
    boxS218C_2, boxT218C_2, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS218C_2 × boxT218C_2` is at
least `(-9 / 500 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218C_3_2 :
    (-9 / 500 : ℚ) ≤ (chunkReal217 boxS218C_2 boxT218C_2 16).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_33, k214_eq_34, k214_eq_35, k214_eq_36, k214_eq_37, k214_eq_38, k214_eq_39, k214_eq_40,
    k214_eq_41, k214_eq_42, k214_eq_43, k214_eq_44, k214_eq_45, k214_eq_46, k214_eq_47, k214_eq_48,
    boxS218C_2, boxT218C_2, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS218C_2 × boxT218C_2` is at
least `(-3 / 200 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218C_3_3 :
    (-3 / 200 : ℚ) ≤ (chunkReal217 boxS218C_2 boxT218C_2 24).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_49, k214_eq_50, k214_eq_51, k214_eq_52, k214_eq_53, k214_eq_54, k214_eq_55, k214_eq_56,
    k214_eq_57, k214_eq_58, k214_eq_59, k214_eq_60, k214_eq_61, k214_eq_62, k214_eq_63, k214_eq_64,
    boxS218C_2, boxT218C_2, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS218C_2 × boxT218C_2` is at
least `(-3 / 250 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218C_3_4 :
    (-3 / 250 : ℚ) ≤ (chunkReal217 boxS218C_2 boxT218C_2 32).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_65, k214_eq_66, k214_eq_67, k214_eq_68, k214_eq_69, k214_eq_70, k214_eq_71, k214_eq_72,
    k214_eq_73, k214_eq_74, k214_eq_75, k214_eq_76, k214_eq_77, k214_eq_78, k214_eq_79, k214_eq_80,
    boxS218C_2, boxT218C_2, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS218C_2 × boxT218C_2` is at
least `(-1 / 100 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218C_3_5 :
    (-1 / 100 : ℚ) ≤ (chunkReal217 boxS218C_2 boxT218C_2 40).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_81, k214_eq_82, k214_eq_83, k214_eq_84, k214_eq_85, k214_eq_86, k214_eq_87, k214_eq_88,
    k214_eq_89, k214_eq_90, k214_eq_91, k214_eq_92, k214_eq_93, k214_eq_94, k214_eq_95, k214_eq_96,
    boxS218C_2, boxT218C_2, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS218C_2 × boxT218C_2` is at
least `(-1 / 125 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218C_3_6 :
    (-1 / 125 : ℚ) ≤ (chunkReal217 boxS218C_2 boxT218C_2 48).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_97, k214_eq_98, k214_eq_99, k214_eq_100, k214_eq_101, k214_eq_102, k214_eq_103, k214_eq_104,
    k214_eq_105, k214_eq_106, k214_eq_107, k214_eq_108, k214_eq_109, k214_eq_110, k214_eq_111, k214_eq_112,
    boxS218C_2, boxT218C_2, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS218C_2 × boxT218C_2` is at
least `(-7 / 1000 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk218C_3_7 :
    (-7 / 1000 : ℚ) ≤ (chunkReal217 boxS218C_2 boxT218C_2 56).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal217, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_113, k214_eq_114, k214_eq_115, k214_eq_116, k214_eq_117, k214_eq_118, k214_eq_119, k214_eq_120,
    k214_eq_121, k214_eq_122, k214_eq_123, k214_eq_124, k214_eq_125, k214_eq_126, k214_eq_127, k214_eq_128,
    boxS218C_2, boxT218C_2, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

/-! ## 3. Combined `K = 64` partial lower endpoints -/

/-- **Combined partial endpoint, box 1:** at least `(201 / 1000 : ℚ)`
(the sum of the eight `/1000`-floored chunk bounds; exact screened endpoint `≈ 0.204108`). -/
theorem partialReal218C_1_lo :
    (201 / 1000 : ℚ) ≤ (partialReal215 boxS218C_1 boxT218C_1 64).lo := by
  rw [partialReal215_lo_eq_chunks217]
  linarith [chunk218C_1_0, chunk218C_1_1, chunk218C_1_2, chunk218C_1_3, chunk218C_1_4, chunk218C_1_5, chunk218C_1_6, chunk218C_1_7]

/-- **Combined partial endpoint, box 2:** at least `(99 / 500 : ℚ)`
(the sum of the eight `/1000`-floored chunk bounds; exact screened endpoint `≈ 0.203123`). -/
theorem partialReal218C_2_lo :
    (99 / 500 : ℚ) ≤ (partialReal215 boxS218C_2 boxT218C_1 64).lo := by
  rw [partialReal215_lo_eq_chunks217]
  linarith [chunk218C_2_0, chunk218C_2_1, chunk218C_2_2, chunk218C_2_3, chunk218C_2_4, chunk218C_2_5, chunk218C_2_6, chunk218C_2_7]

/-- **Combined partial endpoint, box 3:** at least `(19 / 100 : ℚ)`
(the sum of the eight `/1000`-floored chunk bounds; exact screened endpoint `≈ 0.193447`). -/
theorem partialReal218C_3_lo :
    (19 / 100 : ℚ) ≤ (partialReal215 boxS218C_2 boxT218C_2 64).lo := by
  rw [partialReal215_lo_eq_chunks217]
  linarith [chunk218C_3_0, chunk218C_3_1, chunk218C_3_2, chunk218C_3_3, chunk218C_3_4, chunk218C_3_5, chunk218C_3_6, chunk218C_3_7]

/-! ## 4. Box lower bounds for `‖η(s)‖` -/

/-- **Box 1 certificate (positive):** `‖η(s)‖ ≥ 1/50` on
`[1/2, 33/64] × [13/16, 53/64]`.  Combined chunk endpoint `201/1000`
minus the per-box tail for `Re s ≥ 1/2` (`(63/64)·(2/11) = 63/352`,
with `‖s‖ ≤ 63/64`) is `≥ 1/50`. -/
theorem eta_box218C_1 :
    ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 33 / 64 → (13 / 16 : ℝ) ≤ s.im →
      s.im ≤ 53 / 64 → (1 / 50 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht1 ht2
  have hσ : boxS218C_1.Mem s.re := by
    constructor
    · rw [boxS218C_1_lo]; exact hσ1
    · rw [boxS218C_1_hi]; exact hσ2
  have ht : boxT218C_1.Mem s.im := by
    constructor
    · rw [boxT218C_1_lo]; exact ht1
    · rw [boxT218C_1_hi]; exact ht2
  have hR : (((201 / 1000 : ℚ)) : ℝ) ≤ ((partialReal215 boxS218C_1 boxT218C_1 64).lo : ℝ) := by
    exact_mod_cast partialReal218C_1_lo
  norm_num at hR
  have hnorm : ‖s‖ ≤ 63 / 64 :=
    norm_le215_box (by linarith) hσ2 (by linarith) ht2 (by norm_num) (by norm_num)
  have htail : ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ (63 / 352 : ℝ) := by
    calc ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖
        ≤ (63 / 64 : ℝ) * (2 / 11 : ℝ) := tail_le215_half hσ1 hnorm (by norm_num)
      _ = 63 / 352 := by norm_num
  refine eta_norm_ge215_of_partial boxS218C_1 boxT218C_1 (by norm_num [boxS218C_1]) s hσ ht
    (c := (1 / 50 : ℝ)) (t := (63 / 352 : ℝ)) ?_ htail
  linarith [hR]

/-- **Box 2 certificate (positive):** `‖η(s)‖ ≥ 1/100` on
`[33/64, 17/32] × [13/16, 53/64]`.  Combined chunk endpoint `99/500`
minus the per-box tail for `Re s ≥ 1/2` (`(63/64)·(2/11) = 63/352`,
with `‖s‖ ≤ 63/64`) is `≥ 1/100`. -/
theorem eta_box218C_2 :
    ∀ s : ℂ, (33 / 64 : ℝ) ≤ s.re → s.re ≤ 17 / 32 → (13 / 16 : ℝ) ≤ s.im →
      s.im ≤ 53 / 64 → (1 / 100 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht1 ht2
  have hσ : boxS218C_2.Mem s.re := by
    constructor
    · rw [boxS218C_2_lo]; exact hσ1
    · rw [boxS218C_2_hi]; exact hσ2
  have ht : boxT218C_1.Mem s.im := by
    constructor
    · rw [boxT218C_1_lo]; exact ht1
    · rw [boxT218C_1_hi]; exact ht2
  have hR : (((99 / 500 : ℚ)) : ℝ) ≤ ((partialReal215 boxS218C_2 boxT218C_1 64).lo : ℝ) := by
    exact_mod_cast partialReal218C_2_lo
  norm_num at hR
  have hnorm : ‖s‖ ≤ 63 / 64 :=
    norm_le215_box (by linarith) hσ2 (by linarith) ht2 (by norm_num) (by norm_num)
  have htail : ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ (63 / 352 : ℝ) := by
    calc ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖
        ≤ (63 / 64 : ℝ) * (2 / 11 : ℝ) :=
          tail_le215_half (by linarith) hnorm (by norm_num)
      _ = 63 / 352 := by norm_num
  refine eta_norm_ge215_of_partial boxS218C_2 boxT218C_1 (by norm_num [boxS218C_2]) s hσ ht
    (c := (1 / 100 : ℝ)) (t := (63 / 352 : ℝ)) ?_ htail
  linarith [hR]

/-- **Box 3 certificate (positive):** `‖η(s)‖ ≥ 1/200` on
`[33/64, 17/32] × [53/64, 27/32]`.  Combined chunk endpoint `19/100`
minus the per-box tail for `Re s ≥ 1/2` (`1·(2/11) = 2/11`,
with `‖s‖ ≤ 1`) is `≥ 1/200`. -/
theorem eta_box218C_3 :
    ∀ s : ℂ, (33 / 64 : ℝ) ≤ s.re → s.re ≤ 17 / 32 → (53 / 64 : ℝ) ≤ s.im →
      s.im ≤ 27 / 32 → (1 / 200 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht1 ht2
  have hσ : boxS218C_2.Mem s.re := by
    constructor
    · rw [boxS218C_2_lo]; exact hσ1
    · rw [boxS218C_2_hi]; exact hσ2
  have ht : boxT218C_2.Mem s.im := by
    constructor
    · rw [boxT218C_2_lo]; exact ht1
    · rw [boxT218C_2_hi]; exact ht2
  have hR : (((19 / 100 : ℚ)) : ℝ) ≤ ((partialReal215 boxS218C_2 boxT218C_2 64).lo : ℝ) := by
    exact_mod_cast partialReal218C_3_lo
  norm_num at hR
  have hnorm : ‖s‖ ≤ 1 :=
    norm_le215_box (by linarith) hσ2 (by linarith) ht2 (by norm_num) (by norm_num)
  have htail : ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ (2 / 11 : ℝ) := by
    calc ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖
        ≤ (1 : ℝ) * (2 / 11 : ℝ) :=
          tail_le215_half (by linarith) hnorm (by norm_num)
      _ = 2 / 11 := by norm_num
  refine eta_norm_ge215_of_partial boxS218C_2 boxT218C_2 (by norm_num [boxS218C_2]) s hσ ht
    (c := (1 / 200 : ℝ)) (t := (2 / 11 : ℝ)) ?_ htail
  linarith [hR]


/-! ## 5. Enclosure instances on the three boxes -/

/-- Box 1 enclosure instance (generic `9/22` tail ball). -/
theorem mem_enclosure218C_1 (s : ℂ) (hσ1 : (1 / 2 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 33 / 64)
    (ht1 : (13 / 16 : ℝ) ≤ s.im) (ht2 : s.im ≤ 53 / 64) :
    (enclosure215 boxS218C_1 boxT218C_1).1.Mem (dirichletEta s).re ∧
      (enclosure215 boxS218C_1 boxT218C_1).2.Mem (dirichletEta s).im := by
  refine mem_enclosure215 boxS218C_1 boxT218C_1 (by norm_num [boxS218C_1])
    (by norm_num [boxS218C_1]) (by norm_num [boxT218C_1]) (by norm_num [boxT218C_1]) s ?_ ?_
  · constructor
    · rw [boxS218C_1_lo]; exact hσ1
    · rw [boxS218C_1_hi]; exact hσ2
  · constructor
    · rw [boxT218C_1_lo]; exact ht1
    · rw [boxT218C_1_hi]; exact ht2

/-- Box 2 enclosure instance (generic `9/22` tail ball). -/
theorem mem_enclosure218C_2 (s : ℂ) (hσ1 : (33 / 64 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 17 / 32)
    (ht1 : (13 / 16 : ℝ) ≤ s.im) (ht2 : s.im ≤ 53 / 64) :
    (enclosure215 boxS218C_2 boxT218C_1).1.Mem (dirichletEta s).re ∧
      (enclosure215 boxS218C_2 boxT218C_1).2.Mem (dirichletEta s).im := by
  refine mem_enclosure215 boxS218C_2 boxT218C_1 (by norm_num [boxS218C_2])
    (by norm_num [boxS218C_2]) (by norm_num [boxT218C_1]) (by norm_num [boxT218C_1]) s ?_ ?_
  · constructor
    · rw [boxS218C_2_lo]; exact hσ1
    · rw [boxS218C_2_hi]; exact hσ2
  · constructor
    · rw [boxT218C_1_lo]; exact ht1
    · rw [boxT218C_1_hi]; exact ht2

/-- Box 3 enclosure instance (generic `9/22` tail ball). -/
theorem mem_enclosure218C_3 (s : ℂ) (hσ1 : (33 / 64 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 17 / 32)
    (ht1 : (53 / 64 : ℝ) ≤ s.im) (ht2 : s.im ≤ 27 / 32) :
    (enclosure215 boxS218C_2 boxT218C_2).1.Mem (dirichletEta s).re ∧
      (enclosure215 boxS218C_2 boxT218C_2).2.Mem (dirichletEta s).im := by
  refine mem_enclosure215 boxS218C_2 boxT218C_2 (by norm_num [boxS218C_2])
    (by norm_num [boxS218C_2]) (by norm_num [boxT218C_2]) (by norm_num [boxT218C_2]) s ?_ ?_
  · constructor
    · rw [boxS218C_2_lo]; exact hσ1
    · rw [boxS218C_2_hi]; exact hσ2
  · constructor
    · rw [boxT218C_2_lo]; exact ht1
    · rw [boxT218C_2_hi]; exact ht2


/-! ## 6. Assembly: the union with the minimum constant -/

/-- **Assembly on the union of the three boxes (Tier A):** on
`[1/2, 33/64] × [13/16, 53/64] ∪ [33/64, 17/32] × [13/16, 53/64] ∪
[33/64, 17/32] × [53/64, 27/32]`,
`‖η(s)‖ ≥ 1/200`, since `1/200 = min (1/50) (1/100) (1/200)`. -/
theorem eta_lower_certified_region218C :
    ∀ s : ℂ,
      (((1 / 2 : ℝ) ≤ s.re ∧ s.re ≤ 33 / 64 ∧ (13 / 16 : ℝ) ≤ s.im ∧ s.im ≤ 53 / 64) ∨
        ((33 / 64 : ℝ) ≤ s.re ∧ s.re ≤ 17 / 32 ∧ (13 / 16 : ℝ) ≤ s.im ∧ s.im ≤ 53 / 64) ∨
        ((33 / 64 : ℝ) ≤ s.re ∧ s.re ≤ 17 / 32 ∧ (53 / 64 : ℝ) ≤ s.im ∧ s.im ≤ 27 / 32)) →
      (1 / 200 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s h
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · have h := eta_box218C_1 s h1 h2 h3 h4
    linarith
  · have h := eta_box218C_2 s h1 h2 h3 h4
    linarith
  · have h := eta_box218C_3 s h1 h2 h3 h4
    linarith

end ProofGen.Erdos479
