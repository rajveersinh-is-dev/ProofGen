module

public import ProofGen.Erdos479.Phase215KernelBoxesFine

/-!
# Erdős 479: Phase 216B — kernel-certified complex-eta boxes at higher `t`

Region `[1/2, 1] × [5/4, 2]`, four boxes:

* `1`: `[1/2, 33/64] × [5/4, 21/16]`
* `2`: `[33/64, 17/32] × [5/4, 21/16]`
* `3`: `[1/2, 33/64] × [21/16, 11/8]`
* `4`: `[3/4, 49/64] × [5/4, 21/16]`

This file reuses the Phase 215 fine-table correlated enclosure
(`pairBox215`, `partialReal215`, `enclosure215`, `mem_enclosure215`, the
`k214_eq_*` table values and the per-box tail helpers
`tail_le215_half` / `tail_le215_threeq`).

**Stack-safe certificates.**  To avoid the stack overflow seen with giant
whole-sum `norm_num` certificates, each box certificate is split into
eight chunk lemmas of eight pairs each
(`chunkReal216B si ti (8*c)`, i.e. `sumRange206` of the shifted pair-box
function at length `8`).  Each chunk lemma is a separate small exact
rational `norm_num` proof.  A generic splitting lemma for
`sumRange206` lower endpoints (`sumRange206_lo_add` and its eight-chunk
iteration `sumRange206_lo_chunk8`) then combines the chunk bounds into
the `K = 64` partial-sum lower endpoint, and
`eta_norm_ge215_of_partial` turns that endpoint minus the per-box tail
into `eta_box216B_j`.

**Honest outcome (Tier C).**  Exact-rational simulation of the Phase 215
interval operations (which reproduces Phase 215's quoted endpoints
`≈ 0.2416 / 0.2219 / 0.1020` for boxes a/c/d) gives `K = 64` partial
real lower endpoints `≈ -0.1901` (box 1), `≈ -0.1817` (box 2),
`≈ -0.2328` (box 3), `≈ -0.0928` (box 4); the imaginary enclosures also
contain `0`.  Hence no positive constant is certified on these four
higher-`t` boxes by this enclosure: the certified constants
`c_j` in `eta_box216B_j` are honestly negative
(box 1 `-1031/2200`, box 2 `-1031/2200`, box 3 `-23/44`,
box 4 `-431/2400`), following the Phase 213 convention for
non-positive boxes.  The positive content of this file is the
kernel-checked chunk bounds themselves and the specialised enclosure
instances `mem_enclosure216B_j` on each box.  The assembly theorem
`eta_lower_certified_region216B` uses the minimum constant `-23/44`
on the union of the four boxes.

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Finset MeasureTheory
open scoped Topology Interval

/-! ## 1. The four boxes -/

/-- σ-box of boxes 1 and 3: `[1/2, 33/64]`. -/
def boxS216B1 : RatInterval := ⟨1 / 2, 33 / 64, by norm_num⟩

/-- σ-box of box 2: `[33/64, 17/32]`. -/
def boxS216B2 : RatInterval := ⟨33 / 64, 17 / 32, by norm_num⟩

/-- σ-box of box 4: `[3/4, 49/64]`. -/
def boxS216B4 : RatInterval := ⟨3 / 4, 49 / 64, by norm_num⟩

/-- t-box of boxes 1, 2 and 4: `[5/4, 21/16]`. -/
def boxT216B1 : RatInterval := ⟨5 / 4, 21 / 16, by norm_num⟩

/-- t-box of box 3: `[21/16, 11/8]`. -/
def boxT216B3 : RatInterval := ⟨21 / 16, 11 / 8, by norm_num⟩

theorem boxS216B1_lo : ((boxS216B1.lo : ℚ) : ℝ) = (1 / 2 : ℝ) := by norm_num [boxS216B1]
theorem boxS216B1_hi : ((boxS216B1.hi : ℚ) : ℝ) = (33 / 64 : ℝ) := by norm_num [boxS216B1]
theorem boxS216B2_lo : ((boxS216B2.lo : ℚ) : ℝ) = (33 / 64 : ℝ) := by norm_num [boxS216B2]
theorem boxS216B2_hi : ((boxS216B2.hi : ℚ) : ℝ) = (17 / 32 : ℝ) := by norm_num [boxS216B2]
theorem boxS216B4_lo : ((boxS216B4.lo : ℚ) : ℝ) = (3 / 4 : ℝ) := by norm_num [boxS216B4]
theorem boxS216B4_hi : ((boxS216B4.hi : ℚ) : ℝ) = (49 / 64 : ℝ) := by norm_num [boxS216B4]
theorem boxT216B1_lo : ((boxT216B1.lo : ℚ) : ℝ) = (5 / 4 : ℝ) := by norm_num [boxT216B1]
theorem boxT216B1_hi : ((boxT216B1.hi : ℚ) : ℝ) = (21 / 16 : ℝ) := by norm_num [boxT216B1]
theorem boxT216B3_lo : ((boxT216B3.lo : ℚ) : ℝ) = (21 / 16 : ℝ) := by norm_num [boxT216B3]
theorem boxT216B3_hi : ((boxT216B3.hi : ℚ) : ℝ) = (11 / 8 : ℝ) := by norm_num [boxT216B3]

/-! ## 2. Chunk infrastructure: splitting `sumRange206` lower endpoints -/

/-- Successor step for the lower endpoint of `sumRange206`:
`(sumRange206 f (N+1)).lo = (sumRange206 f N).lo + (f N).lo`, by
definition of interval addition. -/
theorem sumRange206_s216B_succ_lo (f : ℕ → RatInterval) (N : ℕ) :
    (RatInterval.sumRange206 f (N + 1)).lo =
      (RatInterval.sumRange206 f N).lo + (f N).lo := rfl

/-- Empty-sum lower endpoint: `(sumRange206 f 0).lo = 0`. -/
theorem sumRange206_s216B_zero_lo (f : ℕ → RatInterval) :
    (RatInterval.sumRange206 f 0).lo = 0 := rfl

/-- **Splitting lemma:** the lower endpoint of `sumRange206 f (m + n)`
is the lower endpoint of the length-`m` prefix plus the lower endpoint
of the length-`n` shifted chunk `fun i => f (m + i)`.  Proved by
induction on `n`; this is the interval-addition combination step for
the chunk certificates. -/
theorem sumRange206_lo_add216B (f : ℕ → RatInterval) (m n : ℕ) :
    (RatInterval.sumRange206 f (m + n)).lo =
      (RatInterval.sumRange206 f m).lo +
        (RatInterval.sumRange206 (fun i => f (m + i)) n).lo := by
  induction n with
  | zero =>
      simp [sumRange206_s216B_zero_lo]
  | succ n ih =>
      have e1 : m + (n + 1) = (m + n) + 1 := by omega
      rw [e1, sumRange206_s216B_succ_lo, sumRange206_s216B_succ_lo
        (fun i => f (m + i)) n, ih]
      ring

/-- **Eight-chunk iteration:** the lower endpoint of `sumRange206 f (8*c)`
is the sum of the `c` chunk lower endpoints of length `8`. -/
theorem sumRange206_lo_chunk8_216B (f : ℕ → RatInterval) :
    ∀ c : ℕ, (RatInterval.sumRange206 f (8 * c)).lo =
      ∑ i ∈ Finset.range c,
        (RatInterval.sumRange206 (fun j => f (8 * i + j)) 8).lo := by
  intro c
  induction c with
  | zero => simp [sumRange206_s216B_zero_lo]
  | succ c ih =>
      rw [Finset.sum_range_succ, ← ih]
      have e : 8 * (c + 1) = 8 * c + 8 := by ring
      rw [e, sumRange206_lo_add216B]

/-- One chunk of eight consecutive correlated pair boxes (real part),
starting at pair `start`: `sumRange206` of the shifted pair-box
function at length `8`. -/
def chunkReal216B (si ti : RatInterval) (start : ℕ) : RatInterval :=
  RatInterval.sumRange206 (fun i => (pairBox215 si ti (start + i)).1) 8

/-- The `K = 64` partial real lower endpoint is the sum of the eight
chunk lower endpoints.  This is `sumRange206_lo_chunk8_216B` at
`c = 8`, unfolded to the eight explicit chunks. -/
theorem partialReal215_lo_eq_chunks216B (si ti : RatInterval) :
    (partialReal215 si ti 64).lo =
      (chunkReal216B si ti 0).lo + (chunkReal216B si ti 8).lo +
        (chunkReal216B si ti 16).lo + (chunkReal216B si ti 24).lo +
        (chunkReal216B si ti 32).lo + (chunkReal216B si ti 40).lo +
        (chunkReal216B si ti 48).lo + (chunkReal216B si ti 56).lo := by
  have h := sumRange206_lo_chunk8_216B (fun k => (pairBox215 si ti k).1) 8
  simp only [Finset.sum_range_succ, chunkReal216B, partialReal215] at h ⊢
  norm_num at h ⊢
  linarith [h]

/-! ## 3. Chunk certificates: eight pairs at a time -/

/- Each lemma below is a separate exact-rational `norm_num` proof on
eight pairs only (the Phase 215 unfolding list, with only the sixteen
`k214_eq_*` values for `n ∈ [16c+1, 16c+16]` that the chunk's log hulls
need).  No lemma unfolds more than eight pairs. -/


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box 1, chunk 0 (pairs 0–7):**
real-part lower endpoint of this eight-pair chunk on `boxS216B1 × boxT216B1` is at
least `(1 / 40 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk216B_1_0 :
    (1 / 40 : ℚ) ≤ (chunkReal216B boxS216B1 boxT216B1 0).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal216B, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_1, k214_eq_2, k214_eq_3, k214_eq_4, k214_eq_5, k214_eq_6, k214_eq_7, k214_eq_8,
    k214_eq_9, k214_eq_10, k214_eq_11, k214_eq_12, k214_eq_13, k214_eq_14, k214_eq_15, k214_eq_16,
    boxS216B1, boxT216B1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS216B1 × boxT216B1` is at
least `(-3 / 25 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk216B_1_1 :
    (-3 / 25 : ℚ) ≤ (chunkReal216B boxS216B1 boxT216B1 8).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal216B, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_17, k214_eq_18, k214_eq_19, k214_eq_20, k214_eq_21, k214_eq_22, k214_eq_23, k214_eq_24,
    k214_eq_25, k214_eq_26, k214_eq_27, k214_eq_28, k214_eq_29, k214_eq_30, k214_eq_31, k214_eq_32,
    boxS216B1, boxT216B1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS216B1 × boxT216B1` is at
least `(-1 / 20 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk216B_1_2 :
    (-1 / 20 : ℚ) ≤ (chunkReal216B boxS216B1 boxT216B1 16).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal216B, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_33, k214_eq_34, k214_eq_35, k214_eq_36, k214_eq_37, k214_eq_38, k214_eq_39, k214_eq_40,
    k214_eq_41, k214_eq_42, k214_eq_43, k214_eq_44, k214_eq_45, k214_eq_46, k214_eq_47, k214_eq_48,
    boxS216B1, boxT216B1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS216B1 × boxT216B1` is at
least `(-1 / 40 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk216B_1_3 :
    (-1 / 40 : ℚ) ≤ (chunkReal216B boxS216B1 boxT216B1 24).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal216B, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_49, k214_eq_50, k214_eq_51, k214_eq_52, k214_eq_53, k214_eq_54, k214_eq_55, k214_eq_56,
    k214_eq_57, k214_eq_58, k214_eq_59, k214_eq_60, k214_eq_61, k214_eq_62, k214_eq_63, k214_eq_64,
    boxS216B1, boxT216B1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS216B1 × boxT216B1` is at
least `(-3 / 200 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk216B_1_4 :
    (-3 / 200 : ℚ) ≤ (chunkReal216B boxS216B1 boxT216B1 32).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal216B, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_65, k214_eq_66, k214_eq_67, k214_eq_68, k214_eq_69, k214_eq_70, k214_eq_71, k214_eq_72,
    k214_eq_73, k214_eq_74, k214_eq_75, k214_eq_76, k214_eq_77, k214_eq_78, k214_eq_79, k214_eq_80,
    boxS216B1, boxT216B1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS216B1 × boxT216B1` is at
least `(-1 / 100 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk216B_1_5 :
    (-1 / 100 : ℚ) ≤ (chunkReal216B boxS216B1 boxT216B1 40).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal216B, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_81, k214_eq_82, k214_eq_83, k214_eq_84, k214_eq_85, k214_eq_86, k214_eq_87, k214_eq_88,
    k214_eq_89, k214_eq_90, k214_eq_91, k214_eq_92, k214_eq_93, k214_eq_94, k214_eq_95, k214_eq_96,
    boxS216B1, boxT216B1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS216B1 × boxT216B1` is at
least `(-1 / 200 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk216B_1_6 :
    (-1 / 200 : ℚ) ≤ (chunkReal216B boxS216B1 boxT216B1 48).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal216B, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_97, k214_eq_98, k214_eq_99, k214_eq_100, k214_eq_101, k214_eq_102, k214_eq_103, k214_eq_104,
    k214_eq_105, k214_eq_106, k214_eq_107, k214_eq_108, k214_eq_109, k214_eq_110, k214_eq_111, k214_eq_112,
    boxS216B1, boxT216B1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS216B1 × boxT216B1` is at
least `(-1 / 200 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk216B_1_7 :
    (-1 / 200 : ℚ) ≤ (chunkReal216B boxS216B1 boxT216B1 56).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal216B, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_113, k214_eq_114, k214_eq_115, k214_eq_116, k214_eq_117, k214_eq_118, k214_eq_119, k214_eq_120,
    k214_eq_121, k214_eq_122, k214_eq_123, k214_eq_124, k214_eq_125, k214_eq_126, k214_eq_127, k214_eq_128,
    boxS216B1, boxT216B1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS216B2 × boxT216B1` is at
least `(1 / 50 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk216B_2_0 :
    (1 / 50 : ℚ) ≤ (chunkReal216B boxS216B2 boxT216B1 0).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal216B, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_1, k214_eq_2, k214_eq_3, k214_eq_4, k214_eq_5, k214_eq_6, k214_eq_7, k214_eq_8,
    k214_eq_9, k214_eq_10, k214_eq_11, k214_eq_12, k214_eq_13, k214_eq_14, k214_eq_15, k214_eq_16,
    boxS216B2, boxT216B1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS216B2 × boxT216B1` is at
least `(-23 / 200 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk216B_2_1 :
    (-23 / 200 : ℚ) ≤ (chunkReal216B boxS216B2 boxT216B1 8).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal216B, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_17, k214_eq_18, k214_eq_19, k214_eq_20, k214_eq_21, k214_eq_22, k214_eq_23, k214_eq_24,
    k214_eq_25, k214_eq_26, k214_eq_27, k214_eq_28, k214_eq_29, k214_eq_30, k214_eq_31, k214_eq_32,
    boxS216B2, boxT216B1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS216B2 × boxT216B1` is at
least `(-1 / 20 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk216B_2_2 :
    (-1 / 20 : ℚ) ≤ (chunkReal216B boxS216B2 boxT216B1 16).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal216B, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_33, k214_eq_34, k214_eq_35, k214_eq_36, k214_eq_37, k214_eq_38, k214_eq_39, k214_eq_40,
    k214_eq_41, k214_eq_42, k214_eq_43, k214_eq_44, k214_eq_45, k214_eq_46, k214_eq_47, k214_eq_48,
    boxS216B2, boxT216B1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS216B2 × boxT216B1` is at
least `(-1 / 40 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk216B_2_3 :
    (-1 / 40 : ℚ) ≤ (chunkReal216B boxS216B2 boxT216B1 24).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal216B, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_49, k214_eq_50, k214_eq_51, k214_eq_52, k214_eq_53, k214_eq_54, k214_eq_55, k214_eq_56,
    k214_eq_57, k214_eq_58, k214_eq_59, k214_eq_60, k214_eq_61, k214_eq_62, k214_eq_63, k214_eq_64,
    boxS216B2, boxT216B1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS216B2 × boxT216B1` is at
least `(-3 / 200 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk216B_2_4 :
    (-3 / 200 : ℚ) ≤ (chunkReal216B boxS216B2 boxT216B1 32).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal216B, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_65, k214_eq_66, k214_eq_67, k214_eq_68, k214_eq_69, k214_eq_70, k214_eq_71, k214_eq_72,
    k214_eq_73, k214_eq_74, k214_eq_75, k214_eq_76, k214_eq_77, k214_eq_78, k214_eq_79, k214_eq_80,
    boxS216B2, boxT216B1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS216B2 × boxT216B1` is at
least `(-1 / 100 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk216B_2_5 :
    (-1 / 100 : ℚ) ≤ (chunkReal216B boxS216B2 boxT216B1 40).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal216B, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_81, k214_eq_82, k214_eq_83, k214_eq_84, k214_eq_85, k214_eq_86, k214_eq_87, k214_eq_88,
    k214_eq_89, k214_eq_90, k214_eq_91, k214_eq_92, k214_eq_93, k214_eq_94, k214_eq_95, k214_eq_96,
    boxS216B2, boxT216B1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS216B2 × boxT216B1` is at
least `(-1 / 200 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk216B_2_6 :
    (-1 / 200 : ℚ) ≤ (chunkReal216B boxS216B2 boxT216B1 48).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal216B, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_97, k214_eq_98, k214_eq_99, k214_eq_100, k214_eq_101, k214_eq_102, k214_eq_103, k214_eq_104,
    k214_eq_105, k214_eq_106, k214_eq_107, k214_eq_108, k214_eq_109, k214_eq_110, k214_eq_111, k214_eq_112,
    boxS216B2, boxT216B1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS216B2 × boxT216B1` is at
least `(-1 / 200 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk216B_2_7 :
    (-1 / 200 : ℚ) ≤ (chunkReal216B boxS216B2 boxT216B1 56).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal216B, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_113, k214_eq_114, k214_eq_115, k214_eq_116, k214_eq_117, k214_eq_118, k214_eq_119, k214_eq_120,
    k214_eq_121, k214_eq_122, k214_eq_123, k214_eq_124, k214_eq_125, k214_eq_126, k214_eq_127, k214_eq_128,
    boxS216B2, boxT216B1, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS216B1 × boxT216B3` is at
least `(-3 / 100 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk216B_3_0 :
    (-3 / 100 : ℚ) ≤ (chunkReal216B boxS216B1 boxT216B3 0).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal216B, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_1, k214_eq_2, k214_eq_3, k214_eq_4, k214_eq_5, k214_eq_6, k214_eq_7, k214_eq_8,
    k214_eq_9, k214_eq_10, k214_eq_11, k214_eq_12, k214_eq_13, k214_eq_14, k214_eq_15, k214_eq_16,
    boxS216B1, boxT216B3, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS216B1 × boxT216B3` is at
least `(-13 / 100 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk216B_3_1 :
    (-13 / 100 : ℚ) ≤ (chunkReal216B boxS216B1 boxT216B3 8).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal216B, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_17, k214_eq_18, k214_eq_19, k214_eq_20, k214_eq_21, k214_eq_22, k214_eq_23, k214_eq_24,
    k214_eq_25, k214_eq_26, k214_eq_27, k214_eq_28, k214_eq_29, k214_eq_30, k214_eq_31, k214_eq_32,
    boxS216B1, boxT216B3, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS216B1 × boxT216B3` is at
least `(-1 / 20 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk216B_3_2 :
    (-1 / 20 : ℚ) ≤ (chunkReal216B boxS216B1 boxT216B3 16).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal216B, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_33, k214_eq_34, k214_eq_35, k214_eq_36, k214_eq_37, k214_eq_38, k214_eq_39, k214_eq_40,
    k214_eq_41, k214_eq_42, k214_eq_43, k214_eq_44, k214_eq_45, k214_eq_46, k214_eq_47, k214_eq_48,
    boxS216B1, boxT216B3, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS216B1 × boxT216B3` is at
least `(-1 / 40 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk216B_3_3 :
    (-1 / 40 : ℚ) ≤ (chunkReal216B boxS216B1 boxT216B3 24).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal216B, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_49, k214_eq_50, k214_eq_51, k214_eq_52, k214_eq_53, k214_eq_54, k214_eq_55, k214_eq_56,
    k214_eq_57, k214_eq_58, k214_eq_59, k214_eq_60, k214_eq_61, k214_eq_62, k214_eq_63, k214_eq_64,
    boxS216B1, boxT216B3, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS216B1 × boxT216B3` is at
least `(-1 / 100 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk216B_3_4 :
    (-1 / 100 : ℚ) ≤ (chunkReal216B boxS216B1 boxT216B3 32).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal216B, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_65, k214_eq_66, k214_eq_67, k214_eq_68, k214_eq_69, k214_eq_70, k214_eq_71, k214_eq_72,
    k214_eq_73, k214_eq_74, k214_eq_75, k214_eq_76, k214_eq_77, k214_eq_78, k214_eq_79, k214_eq_80,
    boxS216B1, boxT216B3, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS216B1 × boxT216B3` is at
least `(-1 / 200 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk216B_3_5 :
    (-1 / 200 : ℚ) ≤ (chunkReal216B boxS216B1 boxT216B3 40).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal216B, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_81, k214_eq_82, k214_eq_83, k214_eq_84, k214_eq_85, k214_eq_86, k214_eq_87, k214_eq_88,
    k214_eq_89, k214_eq_90, k214_eq_91, k214_eq_92, k214_eq_93, k214_eq_94, k214_eq_95, k214_eq_96,
    boxS216B1, boxT216B3, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS216B1 × boxT216B3` is at
least `(0 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk216B_3_6 :
    (0 : ℚ) ≤ (chunkReal216B boxS216B1 boxT216B3 48).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal216B, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_97, k214_eq_98, k214_eq_99, k214_eq_100, k214_eq_101, k214_eq_102, k214_eq_103, k214_eq_104,
    k214_eq_105, k214_eq_106, k214_eq_107, k214_eq_108, k214_eq_109, k214_eq_110, k214_eq_111, k214_eq_112,
    boxS216B1, boxT216B3, RatInterval.sumRange206,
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
real-part lower endpoint of this eight-pair chunk on `boxS216B1 × boxT216B3` is at
least `(0 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk216B_3_7 :
    (0 : ℚ) ≤ (chunkReal216B boxS216B1 boxT216B3 56).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal216B, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_113, k214_eq_114, k214_eq_115, k214_eq_116, k214_eq_117, k214_eq_118, k214_eq_119, k214_eq_120,
    k214_eq_121, k214_eq_122, k214_eq_123, k214_eq_124, k214_eq_125, k214_eq_126, k214_eq_127, k214_eq_128,
    boxS216B1, boxT216B3, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box 4, chunk 0 (pairs 0–7):**
real-part lower endpoint of this eight-pair chunk on `boxS216B4 × boxT216B1` is at
least `(0 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk216B_4_0 :
    (0 : ℚ) ≤ (chunkReal216B boxS216B4 boxT216B1 0).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal216B, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_1, k214_eq_2, k214_eq_3, k214_eq_4, k214_eq_5, k214_eq_6, k214_eq_7, k214_eq_8,
    k214_eq_9, k214_eq_10, k214_eq_11, k214_eq_12, k214_eq_13, k214_eq_14, k214_eq_15, k214_eq_16,
    boxS216B4, boxT216B1, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box 4, chunk 1 (pairs 8–15):**
real-part lower endpoint of this eight-pair chunk on `boxS216B4 × boxT216B1` is at
least `(-13 / 200 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk216B_4_1 :
    (-13 / 200 : ℚ) ≤ (chunkReal216B boxS216B4 boxT216B1 8).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal216B, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_17, k214_eq_18, k214_eq_19, k214_eq_20, k214_eq_21, k214_eq_22, k214_eq_23, k214_eq_24,
    k214_eq_25, k214_eq_26, k214_eq_27, k214_eq_28, k214_eq_29, k214_eq_30, k214_eq_31, k214_eq_32,
    boxS216B4, boxT216B1, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box 4, chunk 2 (pairs 16–23):**
real-part lower endpoint of this eight-pair chunk on `boxS216B4 × boxT216B1` is at
least `(-1 / 40 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk216B_4_2 :
    (-1 / 40 : ℚ) ≤ (chunkReal216B boxS216B4 boxT216B1 16).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal216B, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_33, k214_eq_34, k214_eq_35, k214_eq_36, k214_eq_37, k214_eq_38, k214_eq_39, k214_eq_40,
    k214_eq_41, k214_eq_42, k214_eq_43, k214_eq_44, k214_eq_45, k214_eq_46, k214_eq_47, k214_eq_48,
    boxS216B4, boxT216B1, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box 4, chunk 3 (pairs 24–31):**
real-part lower endpoint of this eight-pair chunk on `boxS216B4 × boxT216B1` is at
least `(-1 / 100 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk216B_4_3 :
    (-1 / 100 : ℚ) ≤ (chunkReal216B boxS216B4 boxT216B1 24).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal216B, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_49, k214_eq_50, k214_eq_51, k214_eq_52, k214_eq_53, k214_eq_54, k214_eq_55, k214_eq_56,
    k214_eq_57, k214_eq_58, k214_eq_59, k214_eq_60, k214_eq_61, k214_eq_62, k214_eq_63, k214_eq_64,
    boxS216B4, boxT216B1, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box 4, chunk 4 (pairs 32–39):**
real-part lower endpoint of this eight-pair chunk on `boxS216B4 × boxT216B1` is at
least `(-1 / 200 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk216B_4_4 :
    (-1 / 200 : ℚ) ≤ (chunkReal216B boxS216B4 boxT216B1 32).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal216B, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_65, k214_eq_66, k214_eq_67, k214_eq_68, k214_eq_69, k214_eq_70, k214_eq_71, k214_eq_72,
    k214_eq_73, k214_eq_74, k214_eq_75, k214_eq_76, k214_eq_77, k214_eq_78, k214_eq_79, k214_eq_80,
    boxS216B4, boxT216B1, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box 4, chunk 5 (pairs 40–47):**
real-part lower endpoint of this eight-pair chunk on `boxS216B4 × boxT216B1` is at
least `(-1 / 200 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk216B_4_5 :
    (-1 / 200 : ℚ) ≤ (chunkReal216B boxS216B4 boxT216B1 40).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal216B, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_81, k214_eq_82, k214_eq_83, k214_eq_84, k214_eq_85, k214_eq_86, k214_eq_87, k214_eq_88,
    k214_eq_89, k214_eq_90, k214_eq_91, k214_eq_92, k214_eq_93, k214_eq_94, k214_eq_95, k214_eq_96,
    boxS216B4, boxT216B1, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box 4, chunk 6 (pairs 48–55):**
real-part lower endpoint of this eight-pair chunk on `boxS216B4 × boxT216B1` is at
least `(-1 / 200 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk216B_4_6 :
    (-1 / 200 : ℚ) ≤ (chunkReal216B boxS216B4 boxT216B1 48).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal216B, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_97, k214_eq_98, k214_eq_99, k214_eq_100, k214_eq_101, k214_eq_102, k214_eq_103, k214_eq_104,
    k214_eq_105, k214_eq_106, k214_eq_107, k214_eq_108, k214_eq_109, k214_eq_110, k214_eq_111, k214_eq_112,
    boxS216B4, boxT216B1, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- **Chunk certificate, box 4, chunk 7 (pairs 56–63):**
real-part lower endpoint of this eight-pair chunk on `boxS216B4 × boxT216B1` is at
least `(0 : ℚ)`, by exact rational `norm_num` on eight pairs only. -/
theorem chunk216B_4_7 :
    (0 : ℚ) ≤ (chunkReal216B boxS216B4 boxT216B1 56).lo := by
  norm_num (config := { maxSteps := 10000000 }) [chunkReal216B, pairBox215,
    integralBox215, integrandBox215, expReBox215, expImBox215, logPair215_lo,
    logPair215_hi, logI214_lo, logI214_hi,
    k214_eq_113, k214_eq_114, k214_eq_115, k214_eq_116, k214_eq_117, k214_eq_118, k214_eq_119, k214_eq_120,
    k214_eq_121, k214_eq_122, k214_eq_123, k214_eq_124, k214_eq_125, k214_eq_126, k214_eq_127, k214_eq_128,
    boxS216B4, boxT216B1, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]


/-! ## 4. Combined `K = 64` partial lower endpoints -/


/-- **Combined partial endpoint, box 1:** the real-part lower endpoint
of the `K = 64` partial enclosure is at least `(-41 / 200 : ℚ)`, by
combining the eight chunk certificates of §3 through
`partialReal215_lo_eq_chunks216B` (interval addition of chunk lower
endpoints; no giant `norm_num`). -/
theorem partialReal216B_1_lo :
    (-41 / 200 : ℚ) ≤ (partialReal215 boxS216B1 boxT216B1 64).lo := by
  rw [partialReal215_lo_eq_chunks216B]
  linarith [chunk216B_1_0, chunk216B_1_1, chunk216B_1_2, chunk216B_1_3, chunk216B_1_4, chunk216B_1_5, chunk216B_1_6, chunk216B_1_7]


/-- **Combined partial endpoint, box 2:** the real-part lower endpoint
of the `K = 64` partial enclosure is at least `(-41 / 200 : ℚ)`, by
combining the eight chunk certificates of §3 through
`partialReal215_lo_eq_chunks216B` (interval addition of chunk lower
endpoints; no giant `norm_num`). -/
theorem partialReal216B_2_lo :
    (-41 / 200 : ℚ) ≤ (partialReal215 boxS216B2 boxT216B1 64).lo := by
  rw [partialReal215_lo_eq_chunks216B]
  linarith [chunk216B_2_0, chunk216B_2_1, chunk216B_2_2, chunk216B_2_3, chunk216B_2_4, chunk216B_2_5, chunk216B_2_6, chunk216B_2_7]


/-- **Combined partial endpoint, box 3:** the real-part lower endpoint
of the `K = 64` partial enclosure is at least `(-1 / 4 : ℚ)`, by
combining the eight chunk certificates of §3 through
`partialReal215_lo_eq_chunks216B` (interval addition of chunk lower
endpoints; no giant `norm_num`). -/
theorem partialReal216B_3_lo :
    (-1 / 4 : ℚ) ≤ (partialReal215 boxS216B1 boxT216B3 64).lo := by
  rw [partialReal215_lo_eq_chunks216B]
  linarith [chunk216B_3_0, chunk216B_3_1, chunk216B_3_2, chunk216B_3_3, chunk216B_3_4, chunk216B_3_5, chunk216B_3_6, chunk216B_3_7]


/-- **Combined partial endpoint, box 4:** the real-part lower endpoint
of the `K = 64` partial enclosure is at least `(-23 / 200 : ℚ)`, by
combining the eight chunk certificates of §3 through
`partialReal215_lo_eq_chunks216B` (interval addition of chunk lower
endpoints; no giant `norm_num`). -/
theorem partialReal216B_4_lo :
    (-23 / 200 : ℚ) ≤ (partialReal215 boxS216B4 boxT216B1 64).lo := by
  rw [partialReal215_lo_eq_chunks216B]
  linarith [chunk216B_4_0, chunk216B_4_1, chunk216B_4_2, chunk216B_4_3, chunk216B_4_4, chunk216B_4_5, chunk216B_4_6, chunk216B_4_7]


/-! ## 5. Box lower bounds for `‖η(s)‖` (honest constants) -/


/-- **Box 1 certificate (honest negative constant):**
`‖η(s)‖ ≥ -1031/2200` on `[1/2, 33/64] × [5/4, 21/16]`.
Combined chunk endpoint (`-41/200`) minus the per-box tail
(`(29/20)·(2/11) = 29/110`, with `‖s‖ ≤ 29/20`) is `-1031/2200`.
The constant is negative: the partial endpoint `≈ -0.1901` does not
beat the tail, so this box is Tier C (enclosure only, §6), in the
Phase 213 convention for non-positive boxes. -/
theorem eta_box216B_1 :
    ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 33 / 64 → (5 / 4 : ℝ) ≤ s.im →
      s.im ≤ 21 / 16 → (-1031 / 2200 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht1 ht2
  have hσ : boxS216B1.Mem s.re := by
    constructor
    · rw [boxS216B1_lo]; exact hσ1
    · rw [boxS216B1_hi]; exact hσ2
  have ht : boxT216B1.Mem s.im := by
    constructor
    · rw [boxT216B1_lo]; exact ht1
    · rw [boxT216B1_hi]; exact ht2
  have hR : (((-41 / 200 : ℚ)) : ℝ) ≤ ((partialReal215 boxS216B1 boxT216B1 64).lo : ℝ) := by
    exact_mod_cast partialReal216B_1_lo
  norm_num at hR
  have hnorm : ‖s‖ ≤ 29 / 20 :=
    norm_le215_box (by linarith) hσ2 (by linarith) ht2 (by norm_num) (by norm_num)
  have htail : ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ (29 / 110 : ℝ) := by
    calc ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖
        ≤ (29 / 20 : ℝ) * (2 / 11 : ℝ) := tail_le215_half hσ1 hnorm (by norm_num)
      _ = 29 / 110 := by norm_num
  refine eta_norm_ge215_of_partial boxS216B1 boxT216B1 (by norm_num [boxS216B1]) s hσ ht
    (c := (-1031 / 2200 : ℝ)) (t := (29 / 110 : ℝ)) ?_ htail
  linarith [hR]


/-- **Box 2 certificate (honest negative constant):**
`‖η(s)‖ ≥ -1031/2200` on `[33/64, 17/32] × [5/4, 21/16]`.
Combined chunk endpoint (`-41/200`) minus the per-box tail
(`(29/20)·(2/11) = 29/110`, with `‖s‖ ≤ 29/20`) is `-1031/2200`.
The partial endpoint is `≈ -0.1817`; Tier C, see `eta_box216B_1`. -/
theorem eta_box216B_2 :
    ∀ s : ℂ, (33 / 64 : ℝ) ≤ s.re → s.re ≤ 17 / 32 → (5 / 4 : ℝ) ≤ s.im →
      s.im ≤ 21 / 16 → (-1031 / 2200 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht1 ht2
  have hσ : boxS216B2.Mem s.re := by
    constructor
    · rw [boxS216B2_lo]; exact hσ1
    · rw [boxS216B2_hi]; exact hσ2
  have ht : boxT216B1.Mem s.im := by
    constructor
    · rw [boxT216B1_lo]; exact ht1
    · rw [boxT216B1_hi]; exact ht2
  have hR : (((-41 / 200 : ℚ)) : ℝ) ≤ ((partialReal215 boxS216B2 boxT216B1 64).lo : ℝ) := by
    exact_mod_cast partialReal216B_2_lo
  norm_num at hR
  have hσhalf : (1 / 2 : ℝ) ≤ s.re := by linarith
  have hnorm : ‖s‖ ≤ 29 / 20 :=
    norm_le215_box (by linarith) hσ2 (by linarith) ht2 (by norm_num) (by norm_num)
  have htail : ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ (29 / 110 : ℝ) := by
    calc ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖
        ≤ (29 / 20 : ℝ) * (2 / 11 : ℝ) := tail_le215_half hσhalf hnorm (by norm_num)
      _ = 29 / 110 := by norm_num
  refine eta_norm_ge215_of_partial boxS216B2 boxT216B1 (by norm_num [boxS216B2]) s hσ ht
    (c := (-1031 / 2200 : ℝ)) (t := (29 / 110 : ℝ)) ?_ htail
  linarith [hR]


/-- **Box 3 certificate (honest negative constant):**
`‖η(s)‖ ≥ -23/44` on `[1/2, 33/64] × [21/16, 11/8]`.
Combined chunk endpoint (`-1/4`) minus the per-box tail
(`(3/2)·(2/11) = 3/11`, with `‖s‖ ≤ 3/2`) is `-23/44`.
The partial endpoint is `≈ -0.2328`; Tier C, see `eta_box216B_1`. -/
theorem eta_box216B_3 :
    ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 33 / 64 → (21 / 16 : ℝ) ≤ s.im →
      s.im ≤ 11 / 8 → (-23 / 44 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht1 ht2
  have hσ : boxS216B1.Mem s.re := by
    constructor
    · rw [boxS216B1_lo]; exact hσ1
    · rw [boxS216B1_hi]; exact hσ2
  have ht : boxT216B3.Mem s.im := by
    constructor
    · rw [boxT216B3_lo]; exact ht1
    · rw [boxT216B3_hi]; exact ht2
  have hR : (((-1 / 4 : ℚ)) : ℝ) ≤ ((partialReal215 boxS216B1 boxT216B3 64).lo : ℝ) := by
    exact_mod_cast partialReal216B_3_lo
  norm_num at hR
  have hnorm : ‖s‖ ≤ 3 / 2 :=
    norm_le215_box (by linarith) hσ2 (by linarith) ht2 (by norm_num) (by norm_num)
  have htail : ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ (3 / 11 : ℝ) := by
    calc ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖
        ≤ (3 / 2 : ℝ) * (2 / 11 : ℝ) := tail_le215_half hσ1 hnorm (by norm_num)
      _ = 3 / 11 := by norm_num
  refine eta_norm_ge215_of_partial boxS216B1 boxT216B3 (by norm_num [boxS216B1]) s hσ ht
    (c := (-23 / 44 : ℝ)) (t := (3 / 11 : ℝ)) ?_ htail
  linarith [hR]


/-- **Box 4 certificate (honest negative constant):**
`‖η(s)‖ ≥ -431/2400` on `[3/4, 49/64] × [5/4, 21/16]`.
Combined chunk endpoint (`-23/200`) minus the per-box tail for
`Re s ≥ 3/4` (`(31/20)·(1/24) = 31/480`, with `‖s‖ ≤ 31/20`) is
`-431/2400`.  The partial endpoint is `≈ -0.0928`; Tier C, see
`eta_box216B_1`. -/
theorem eta_box216B_4 :
    ∀ s : ℂ, (3 / 4 : ℝ) ≤ s.re → s.re ≤ 49 / 64 → (5 / 4 : ℝ) ≤ s.im →
      s.im ≤ 21 / 16 → (-431 / 2400 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht1 ht2
  have hσ : boxS216B4.Mem s.re := by
    constructor
    · rw [boxS216B4_lo]; exact hσ1
    · rw [boxS216B4_hi]; exact hσ2
  have ht : boxT216B1.Mem s.im := by
    constructor
    · rw [boxT216B1_lo]; exact ht1
    · rw [boxT216B1_hi]; exact ht2
  have hR : (((-23 / 200 : ℚ)) : ℝ) ≤ ((partialReal215 boxS216B4 boxT216B1 64).lo : ℝ) := by
    exact_mod_cast partialReal216B_4_lo
  norm_num at hR
  have hnorm : ‖s‖ ≤ 31 / 20 :=
    norm_le215_box (by linarith) hσ2 (by linarith) ht2 (by norm_num) (by norm_num)
  have htail : ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ (31 / 480 : ℝ) := by
    calc ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖
        ≤ (31 / 20 : ℝ) * (1 / 24 : ℝ) := tail_le215_threeq hσ1 hnorm (by norm_num)
      _ = 31 / 480 := by norm_num
  refine eta_norm_ge215_of_partial boxS216B4 boxT216B1 (by norm_num [boxS216B4]) s hσ ht
    (c := (-431 / 2400 : ℝ)) (t := (31 / 480 : ℝ)) ?_ htail
  linarith [hR]


/-! ## 6. Enclosure instances on the four boxes (Tier C content) -/


/-- Box 1 enclosure instance (generic `9/22` tail ball): both
components of `η(s)` lie in `enclosure215 boxS216B1 boxT216B1` on box 1. -/
theorem mem_enclosure216B_1 (s : ℂ) (hσ1 : (1 / 2 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 33 / 64)
    (ht1 : (5 / 4 : ℝ) ≤ s.im) (ht2 : s.im ≤ 21 / 16) :
    (enclosure215 boxS216B1 boxT216B1).1.Mem (dirichletEta s).re ∧
      (enclosure215 boxS216B1 boxT216B1).2.Mem (dirichletEta s).im := by
  refine mem_enclosure215 boxS216B1 boxT216B1 (by norm_num [boxS216B1])
    (by norm_num [boxS216B1]) (by norm_num [boxT216B1]) (by norm_num [boxT216B1]) s ?_ ?_
  · constructor
    · rw [boxS216B1_lo]; exact hσ1
    · rw [boxS216B1_hi]; exact hσ2
  · constructor
    · rw [boxT216B1_lo]; exact ht1
    · rw [boxT216B1_hi]; exact ht2


/-- Box 2 enclosure instance (generic `9/22` tail ball): both
components of `η(s)` lie in `enclosure215 boxS216B2 boxT216B1` on box 2. -/
theorem mem_enclosure216B_2 (s : ℂ) (hσ1 : (33 / 64 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 17 / 32)
    (ht1 : (5 / 4 : ℝ) ≤ s.im) (ht2 : s.im ≤ 21 / 16) :
    (enclosure215 boxS216B2 boxT216B1).1.Mem (dirichletEta s).re ∧
      (enclosure215 boxS216B2 boxT216B1).2.Mem (dirichletEta s).im := by
  refine mem_enclosure215 boxS216B2 boxT216B1 (by norm_num [boxS216B2])
    (by norm_num [boxS216B2]) (by norm_num [boxT216B1]) (by norm_num [boxT216B1]) s ?_ ?_
  · constructor
    · rw [boxS216B2_lo]; exact hσ1
    · rw [boxS216B2_hi]; exact hσ2
  · constructor
    · rw [boxT216B1_lo]; exact ht1
    · rw [boxT216B1_hi]; exact ht2


/-- Box 3 enclosure instance (generic `9/22` tail ball): both
components of `η(s)` lie in `enclosure215 boxS216B1 boxT216B3` on box 3. -/
theorem mem_enclosure216B_3 (s : ℂ) (hσ1 : (1 / 2 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 33 / 64)
    (ht1 : (21 / 16 : ℝ) ≤ s.im) (ht2 : s.im ≤ 11 / 8) :
    (enclosure215 boxS216B1 boxT216B3).1.Mem (dirichletEta s).re ∧
      (enclosure215 boxS216B1 boxT216B3).2.Mem (dirichletEta s).im := by
  refine mem_enclosure215 boxS216B1 boxT216B3 (by norm_num [boxS216B1])
    (by norm_num [boxS216B1]) (by norm_num [boxT216B3]) (by norm_num [boxT216B3]) s ?_ ?_
  · constructor
    · rw [boxS216B1_lo]; exact hσ1
    · rw [boxS216B1_hi]; exact hσ2
  · constructor
    · rw [boxT216B3_lo]; exact ht1
    · rw [boxT216B3_hi]; exact ht2


/-- Box 4 enclosure instance (generic `9/22` tail ball): both
components of `η(s)` lie in `enclosure215 boxS216B4 boxT216B1` on box 4. -/
theorem mem_enclosure216B_4 (s : ℂ) (hσ1 : (3 / 4 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 49 / 64)
    (ht1 : (5 / 4 : ℝ) ≤ s.im) (ht2 : s.im ≤ 21 / 16) :
    (enclosure215 boxS216B4 boxT216B1).1.Mem (dirichletEta s).re ∧
      (enclosure215 boxS216B4 boxT216B1).2.Mem (dirichletEta s).im := by
  refine mem_enclosure215 boxS216B4 boxT216B1 (by norm_num [boxS216B4])
    (by norm_num [boxS216B4]) (by norm_num [boxT216B1]) (by norm_num [boxT216B1]) s ?_ ?_
  · constructor
    · rw [boxS216B4_lo]; exact hσ1
    · rw [boxS216B4_hi]; exact hσ2
  · constructor
    · rw [boxT216B1_lo]; exact ht1
    · rw [boxT216B1_hi]; exact ht2


/-! ## 7. Assembly: the union with the minimum constant -/

/-- **Assembly on the union of the four boxes (Tier C):** on
`[1/2, 33/64] × [5/4, 21/16] ∪ [33/64, 17/32] × [5/4, 21/16] ∪
[1/2, 33/64] × [21/16, 11/8] ∪ [3/4, 49/64] × [5/4, 21/16]`,
`‖η(s)‖ ≥ -23/44`, since `-23/44 = min (-1031/2200) (-1031/2200)
(-23/44) (-431/2400)` is the smallest of the four honest box
constants.  The constant is negative, so this assembly certifies
no positivity on these higher-`t` boxes; the enclosure instances
of §6 are the substantive content at this `t` range. -/
theorem eta_lower_certified_region216B :
    ∀ s : ℂ,
      (((1 / 2 : ℝ) ≤ s.re ∧ s.re ≤ 33 / 64 ∧ (5 / 4 : ℝ) ≤ s.im ∧ s.im ≤ 21 / 16) ∨
        ((33 / 64 : ℝ) ≤ s.re ∧ s.re ≤ 17 / 32 ∧ (5 / 4 : ℝ) ≤ s.im ∧ s.im ≤ 21 / 16) ∨
        ((1 / 2 : ℝ) ≤ s.re ∧ s.re ≤ 33 / 64 ∧ (21 / 16 : ℝ) ≤ s.im ∧ s.im ≤ 11 / 8) ∨
        ((3 / 4 : ℝ) ≤ s.re ∧ s.re ≤ 49 / 64 ∧ (5 / 4 : ℝ) ≤ s.im ∧ s.im ≤ 21 / 16)) →
      (-23 / 44 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s h
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · have h := eta_box216B_1 s h1 h2 h3 h4
    linarith
  · have h := eta_box216B_2 s h1 h2 h3 h4
    linarith
  · have h := eta_box216B_3 s h1 h2 h3 h4
    linarith
  · have h := eta_box216B_4 s h1 h2 h3 h4
    linarith

end ProofGen.Erdos479
