module

public import ProofGen.Erdos479.Phase206EtaBox

/-!
# Erdős Problem 479: Phase 207 — tiling the η lower bound in the imaginary direction

Phase 206 (`Phase206EtaBox`) proved `‖η(s)‖ ≥ 1/10` on the single box
`[3/2, 2] × [-1/2, 1/2]`, with the remark that at larger `|Im s|` the phase
uncertainty would widen the enclosure until it contains `0`. This file
re-runs **the same enclosure construction** (same `logI206` table, same
`expAll206`, same 10-term `cosRatLip`/`sinRatLip`, same tail ball `[-1/8, 1/8]`,
same partial sum `K = 4`) with the `t`-box replaced by each of the eight
width-`1/2` strips `T_j = [j/2, (j+1)/2]`, `j = -4, …, 3`, defined by
`stripT207`, and assembles the eight certificates into the bound on the full
rectangle `[3/2, 2] × [-2, 2]`.

## Honest numerical note (worst strip)

Recomputing the enclosure lower endpoint `(etaEnclosure207 T_j 4).1.lo` for
each strip (exact rational arithmetic, mirrored in Python with `Fraction`s
against the definitions of Phase 204/205/206) gives approximately

* `j = -4` (`[-2, -3/2]`): `0.128113`
* `j = -3` (`[-3/2, -1]`): `0.111578`  ← **worst strip**
* `j = -2` (`[-1, -1/2]`): `0.153360`
* `j = -1` (`[-1/2, 0]`): `0.200567`
* `j = 0` (`[0, 1/2]`): `0.200567`
* `j = 1` (`[1/2, 1]`): `0.153360`
* `j = 2` (`[1, 3/2]`): `0.111578`  ← **worst strip (mirror)**
* `j = 3` (`[3/2, 2]`): `0.128113`

Every strip clears `1/10`, so the constant `1/10` of Phase 206 is retained
for the whole rectangle; the margin on the worst strips is only
`≈ 0.0116` above `1/10`. No strip failed, so no weakening to `1/100` (etc.)
was needed. (For reference the Phase 206 box `[-1/2, 1/2]` has lower endpoint
`≈ 0.161608`.)

## Contents

* `cpowExpBox207`/`cpowPair207`/`cpowBox207`/`mem_cpowBox207`: the Phase 206
  `n^{-s}` enclosure with `boxT206` replaced by a general `t`-box `T`.
* `etaPairBox207`/`etaPartialReal207`/`etaPartialIm207`/`mem_etaPartial207`
  and `etaEnclosure207`/`mem_etaEnclosure207`: the same generalisation for
  the paired terms, partial sums and the full eta enclosure (the tail bound
  `tail_le206` already allows `|Im s| ≤ 2`).
* `stripT207 j`: the strip `[j/2, (j+1)/2]`.
* `etaEnclosure207_lo_j*`: the eight `norm_num` certificates
  `1/10 ≤ (etaEnclosure207 (stripT207 j) 4).1.lo`.
* `eta_lower_strip207`: the lower bound on one strip from its certificate.
* `eta_lower_right_rect207`: **tier A** — `‖η(s)‖ ≥ 1/10` for
  `3/2 ≤ Re s ≤ 2`, `|Im s| ≤ 2`.

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Finset

noncomputable section

/-! ## The enclosure with a general `t`-box -/

/-- The exponent box of `n^{-s}` for `s = σ + it` with `σ ∈ boxS206` and
`t ∈ T`: the pair `(-σ log n, -t log n)` enclosed by `cpowBox205`. This is
`cpowExpBox206` with `boxT206` replaced by the arbitrary `t`-box `T`. -/
def cpowExpBox207 (T : RatInterval) (n : ℕ) : RatInterval × RatInterval :=
  cpowBox205 boxS206 T (logI206 n)

/-- The real-part exponent of `n^{-s}` lies in `[-9/2, 0]` on the `σ`-box,
in particular in `[-6, 6]`, so `exp` can be range-reduced at scale `6`.
Independent of `T` (the first component does not involve `T`). -/
theorem cpowExpBox207_fst_bounds (T : RatInterval) (n : ℕ) (h1 : 1 ≤ n) (h8 : n ≤ 8) :
    |(((cpowExpBox207 T n).1.lo : ℚ) : ℝ)| ≤ 6 ∧
      |(((cpowExpBox207 T n).1.hi : ℚ) : ℝ)| ≤ 6 := by
  interval_cases n <;>
    norm_num [cpowExpBox207, cpowBox205, boxS206, logI206, logGridI206,
      RatInterval.mul, RatInterval.neg, RatInterval.point]

/-- The box enclosure of `n^{-s}` (real part, imaginary part) for `n ≤ 8`
and `t ∈ T`, built exactly as `cpowPair206`. -/
def cpowPair207 (T : RatInterval) (n : ℕ) (h1 : 1 ≤ n) (h8 : n ≤ 8) :
    RatInterval × RatInterval :=
  let hb := cpowExpBox207_fst_bounds T n h1 h8
  let ex := RatInterval.expAll206 (cpowExpBox207 T n).1 hb.1 hb.2
  (ex.mul (RatInterval.cosRatLip (cpowExpBox207 T n).2 10),
    ex.mul (RatInterval.sinRatLip (cpowExpBox207 T n).2 10))

/-- The box enclosure of `n^{-s}` for all `n`, with the junk value `[0,0]`
outside `1 ≤ n ≤ 8`. -/
def cpowBox207 (T : RatInterval) (n : ℕ) : RatInterval × RatInterval :=
  if h : 1 ≤ n ∧ n ≤ 8 then cpowPair207 T n h.1 h.2
  else (RatInterval.point 0, RatInterval.point 0)

/-- **Membership for `n^{-s}`:** for `n ≤ 8`, `Re s ∈ boxS206` and
`Im s ∈ T`, `cpowBox207 T n` encloses both parts of `n^{-s}`. -/
theorem mem_cpowBox207 (T : RatInterval) (s : ℂ) (hσ : boxS206.Mem s.re)
    (ht : T.Mem s.im) {n : ℕ} (h1 : 1 ≤ n) (h8 : n ≤ 8) :
    (cpowBox207 T n).1.Mem ((n : ℂ) ^ (-s)).re ∧
      (cpowBox207 T n).2.Mem ((n : ℂ) ^ (-s)).im := by
  rw [cpowBox207, dite_eq_left ⟨h1, h8⟩]
  have hlog := mem_logI206 n h1 h8
  have hbox := mem_cpowBox205 hσ ht hlog
  have hce := RatInterval.cexp_mem_cexpAll206 (Ix := (cpowExpBox207 T n).1)
    (Iy := (cpowExpBox207 T n).2) hbox.1 hbox.2
    (cpowExpBox207_fst_bounds T n h1 h8).1 (cpowExpBox207_fst_bounds T n h1 h8).2
  rw [cpow_nat_eq_exp206 h1]
  exact hce

/-! ## Enclosure of the paired eta term and partial sums -/

/-- Enclosure of the `k`-th paired eta term `(2k+1)^{-s} - (2k+2)^{-s}` for
`t ∈ T`; `[0,0]` outside `k < 4` (via `cpowBox207`). -/
def etaPairBox207 (T : RatInterval) (k : ℕ) : RatInterval × RatInterval :=
  ((cpowBox207 T (2 * k + 1)).1.sub (cpowBox207 T (2 * k + 2)).1,
    (cpowBox207 T (2 * k + 1)).2.sub (cpowBox207 T (2 * k + 2)).2)

/-- **Membership for the paired term:** for `k < 4`, `Re s ∈ boxS206` and
`Im s ∈ T`, `etaPairBox207 T k` encloses both parts. -/
theorem mem_etaPairBox207 (T : RatInterval) (s : ℂ) (hσ : boxS206.Mem s.re)
    (ht : T.Mem s.im) {k : ℕ} (hk : k < 4) :
    (etaPairBox207 T k).1.Mem (etaPair203 s k).re ∧
      (etaPairBox207 T k).2.Mem (etaPair203 s k).im := by
  have h1 := mem_cpowBox207 T s hσ ht (n := 2 * k + 1) (by omega) (by omega)
  have h2 := mem_cpowBox207 T s hσ ht (n := 2 * k + 2) (by omega) (by omega)
  constructor
  · simpa only [etaPairBox207, etaPair203, Complex.sub_re] using RatInterval.mem_sub h1.1 h2.1
  · simpa only [etaPairBox207, etaPair203, Complex.sub_im] using RatInterval.mem_sub h1.2 h2.2

/-- Real part of the interval partial sum for `t ∈ T`. -/
def etaPartialReal207 (T : RatInterval) (K : ℕ) : RatInterval :=
  RatInterval.sumRange206 (fun k => (etaPairBox207 T k).1) K

/-- Imaginary part of the interval partial sum for `t ∈ T`. -/
def etaPartialIm207 (T : RatInterval) (K : ℕ) : RatInterval :=
  RatInterval.sumRange206 (fun k => (etaPairBox207 T k).2) K

/-- **Membership for the partial sum:** for `K ≤ 4`, `Re s ∈ boxS206` and
`Im s ∈ T`, both parts of `∑_{k<K} [(2k+1)^{-s} - (2k+2)^{-s}]` are enclosed. -/
theorem mem_etaPartial207 (T : RatInterval) (s : ℂ) (hσ : boxS206.Mem s.re)
    (ht : T.Mem s.im) (K : ℕ) (hK : K ≤ 4) :
    (etaPartialReal207 T K).Mem (∑ k ∈ Finset.range K, (etaPair203 s k).re) ∧
      (etaPartialIm207 T K).Mem (∑ k ∈ Finset.range K, (etaPair203 s k).im) :=
  ⟨RatInterval.mem_sumRange206 _ _ K
      fun k hk => (mem_etaPairBox207 T s hσ ht (by omega)).1,
    RatInterval.mem_sumRange206 _ _ K
      fun k hk => (mem_etaPairBox207 T s hσ ht (by omega)).2⟩

/-- Complex eta enclosure for `t ∈ T`: partial sum plus the tail ball
`tailBall206 = [-1/8, 1/8]`. -/
def etaEnclosure207 (T : RatInterval) (K : ℕ) : RatInterval × RatInterval :=
  ((etaPartialReal207 T K).add tailBall206, (etaPartialIm207 T K).add tailBall206)

/-- **Membership for the eta enclosure:** for `Re s ∈ boxS206` with
`3/2 ≤ Re s ≤ 2`, `Im s ∈ T` and `|Im s| ≤ 2` (the tail bound `tail_le206`
hypothesis), `etaEnclosure207 T 4` encloses both parts of `η(s)`. -/
theorem mem_etaEnclosure207 (T : RatInterval) (s : ℂ) (hσ : boxS206.Mem s.re)
    (hσ32 : (3 / 2 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 2) (ht : T.Mem s.im)
    (ht2 : |s.im| ≤ 2) :
    (etaEnclosure207 T 4).1.Mem (dirichletEta s).re ∧
      (etaEnclosure207 T 4).2.Mem (dirichletEta s).im := by
  have hpart := mem_etaPartial207 T s hσ ht 4 (by norm_num)
  have htail := tail_le206 s hσ32 hσ2 ht2
  have hballre : tailBall206.Mem
      (dirichletEta s - ∑ k ∈ Finset.range 4, etaPair203 s k).re :=
    mem_tailBall206 ((Complex.abs_re_le_norm _).trans htail)
  have hballim : tailBall206.Mem
      (dirichletEta s - ∑ k ∈ Finset.range 4, etaPair203 s k).im :=
    mem_tailBall206 ((Complex.abs_im_le_norm _).trans htail)
  constructor
  · have hre : (dirichletEta s).re
        = (∑ k ∈ Finset.range 4, etaPair203 s k).re
          + (dirichletEta s - ∑ k ∈ Finset.range 4, etaPair203 s k).re := by
      rw [← Complex.add_re]
      ring_nf
    rw [hre, re_sum206]
    exact RatInterval.mem_add hpart.1 hballre
  · have him : (dirichletEta s).im
        = (∑ k ∈ Finset.range 4, etaPair203 s k).im
          + (dirichletEta s - ∑ k ∈ Finset.range 4, etaPair203 s k).im := by
      rw [← Complex.add_im]
      ring_nf
    rw [him, im_sum206]
    exact RatInterval.mem_add hpart.2 hballim

/-! ## The strips and the per-strip lower bound -/

/-- The `t`-strip `[j/2, (j+1)/2]` for `j : ℤ`. -/
def stripT207 (j : ℤ) : RatInterval where
  lo := (j : ℚ) / 2
  hi := ((j : ℚ) + 1) / 2
  valid := by
    have h : (j : ℚ) ≤ (j : ℚ) + 1 := by linarith
    linarith

/-- Membership in a strip from real bounds on `t`. -/
theorem stripT207_mem {j : ℤ} {t : ℝ} (h1 : (j : ℝ) / 2 ≤ t)
    (h2 : t ≤ ((j : ℝ) + 1) / 2) : (stripT207 j).Mem t := by
  constructor
  · have hc : (((stripT207 j).lo : ℚ) : ℝ) = (j : ℝ) / 2 := by
      simp only [stripT207]
      push_cast
      ring_nf
    rw [hc]
    exact h1
  · have hc : (((stripT207 j).hi : ℚ) : ℝ) = ((j : ℝ) + 1) / 2 := by
      simp only [stripT207]
      push_cast
      ring_nf
    rw [hc]
    exact h2

/-- **Lower bound on one strip:** if the real-part enclosure lower endpoint
for the `t`-box `T` is at least `1/10`, then `‖η(s)‖ ≥ 1/10` for
`3/2 ≤ Re s ≤ 2`, `Im s ∈ T` and `|Im s| ≤ 2`. -/
theorem eta_lower_strip207 (T : RatInterval)
    (hcert : (1 / 10 : ℚ) ≤ (etaEnclosure207 T 4).1.lo) (s : ℂ)
    (hσ1 : (3 / 2 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 2) (ht : T.Mem s.im)
    (ht2 : |s.im| ≤ 2) : (1 / 10 : ℝ) ≤ ‖dirichletEta s‖ := by
  have hσ : boxS206.Mem s.re := by
    constructor
    · rw [boxS206_lo]; exact hσ1
    · rw [boxS206_hi]; exact hσ2
  have hmem := (mem_etaEnclosure207 T s hσ hσ1 hσ2 ht ht2).1
  have hpos : (1 / 10 : ℝ) ≤ ((etaEnclosure207 T 4).1.lo : ℝ) := by
    have h1 : ((1 / 10 : ℚ) : ℝ) ≤ ((etaEnclosure207 T 4).1.lo : ℝ) := by
      exact_mod_cast hcert
    norm_num at h1 ⊢
    exact h1
  calc (1 / 10 : ℝ) ≤ ((etaEnclosure207 T 4).1.lo : ℝ) := hpos
    _ ≤ (dirichletEta s).re := hmem.1
    _ ≤ |(dirichletEta s).re| := le_abs_self _
    _ ≤ ‖dirichletEta s‖ := Complex.abs_re_le_norm _

set_option maxHeartbeats 8000000 in
-- The certificate unfolds the whole 8-term interval enclosure and does exact
-- rational arithmetic on the Taylor endpoints; the default budget is not enough.
/-- **Certificate for the worst strip `j = 2`, `T = [1, 3/2]`:** the real-part
enclosure lower endpoint is at least `1/10` (numerically `≈ 0.111578`, the
smallest over all eight strips). Exact rational arithmetic by `norm_num`. -/
theorem etaEnclosure207_lo_j2 : (1 / 10 : ℚ) ≤ (etaEnclosure207 (stripT207 2) 4).1.lo := by
  norm_num (config := { maxSteps := 1000000 }) [etaEnclosure207, etaPartialReal207,
    etaPairBox207, cpowBox207, cpowPair207,
    cpowExpBox207, cpowBox205, boxS206, stripT207, logI206, logGridI206, tailBall206,
    RatInterval.sumRange206, RatInterval.expAll206, expGrid205,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem, RatInterval.pow,
    RatInterval.cosRatLip, RatInterval.cosTaylorRat, RatInterval.cosRem,
    RatInterval.mid, RatInterval.radius, RatInterval.add, RatInterval.sub,
    RatInterval.neg, RatInterval.mul, RatInterval.point, RatInterval.one]

set_option maxHeartbeats 8000000 in
-- The certificate unfolds the whole 8-term interval enclosure and does exact
-- rational arithmetic on the Taylor endpoints; the default budget is not enough.
/-- **Certificate for strip `j = -4`, `T = [-2, -3/2]`:** lower endpoint
`≥ 1/10` (numerically `≈ 0.128113`). -/
theorem etaEnclosure207_lo_jm4 : (1 / 10 : ℚ) ≤ (etaEnclosure207 (stripT207 (-4)) 4).1.lo := by
  norm_num (config := { maxSteps := 1000000 }) [etaEnclosure207, etaPartialReal207,
    etaPairBox207, cpowBox207, cpowPair207,
    cpowExpBox207, cpowBox205, boxS206, stripT207, logI206, logGridI206, tailBall206,
    RatInterval.sumRange206, RatInterval.expAll206, expGrid205,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem, RatInterval.pow,
    RatInterval.cosRatLip, RatInterval.cosTaylorRat, RatInterval.cosRem,
    RatInterval.mid, RatInterval.radius, RatInterval.add, RatInterval.sub,
    RatInterval.neg, RatInterval.mul, RatInterval.point, RatInterval.one]

set_option maxHeartbeats 8000000 in
-- The certificate unfolds the whole 8-term interval enclosure and does exact
-- rational arithmetic on the Taylor endpoints; the default budget is not enough.
/-- **Certificate for strip `j = -3`, `T = [-3/2, -1]`:** lower endpoint
`≥ 1/10` (numerically `≈ 0.111578`, tied worst strip). -/
theorem etaEnclosure207_lo_jm3 : (1 / 10 : ℚ) ≤ (etaEnclosure207 (stripT207 (-3)) 4).1.lo := by
  norm_num (config := { maxSteps := 1000000 }) [etaEnclosure207, etaPartialReal207,
    etaPairBox207, cpowBox207, cpowPair207,
    cpowExpBox207, cpowBox205, boxS206, stripT207, logI206, logGridI206, tailBall206,
    RatInterval.sumRange206, RatInterval.expAll206, expGrid205,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem, RatInterval.pow,
    RatInterval.cosRatLip, RatInterval.cosTaylorRat, RatInterval.cosRem,
    RatInterval.mid, RatInterval.radius, RatInterval.add, RatInterval.sub,
    RatInterval.neg, RatInterval.mul, RatInterval.point, RatInterval.one]

set_option maxHeartbeats 8000000 in
-- The certificate unfolds the whole 8-term interval enclosure and does exact
-- rational arithmetic on the Taylor endpoints; the default budget is not enough.
/-- **Certificate for strip `j = -2`, `T = [-1, -1/2]`:** lower endpoint
`≥ 1/10` (numerically `≈ 0.153360`). -/
theorem etaEnclosure207_lo_jm2 : (1 / 10 : ℚ) ≤ (etaEnclosure207 (stripT207 (-2)) 4).1.lo := by
  norm_num (config := { maxSteps := 1000000 }) [etaEnclosure207, etaPartialReal207,
    etaPairBox207, cpowBox207, cpowPair207,
    cpowExpBox207, cpowBox205, boxS206, stripT207, logI206, logGridI206, tailBall206,
    RatInterval.sumRange206, RatInterval.expAll206, expGrid205,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem, RatInterval.pow,
    RatInterval.cosRatLip, RatInterval.cosTaylorRat, RatInterval.cosRem,
    RatInterval.mid, RatInterval.radius, RatInterval.add, RatInterval.sub,
    RatInterval.neg, RatInterval.mul, RatInterval.point, RatInterval.one]

set_option maxHeartbeats 8000000 in
-- The certificate unfolds the whole 8-term interval enclosure and does exact
-- rational arithmetic on the Taylor endpoints; the default budget is not enough.
/-- **Certificate for strip `j = -1`, `T = [-1/2, 0]`:** lower endpoint
`≥ 1/10` (numerically `≈ 0.200567`). -/
theorem etaEnclosure207_lo_jm1 : (1 / 10 : ℚ) ≤ (etaEnclosure207 (stripT207 (-1)) 4).1.lo := by
  norm_num (config := { maxSteps := 1000000 }) [etaEnclosure207, etaPartialReal207,
    etaPairBox207, cpowBox207, cpowPair207,
    cpowExpBox207, cpowBox205, boxS206, stripT207, logI206, logGridI206, tailBall206,
    RatInterval.sumRange206, RatInterval.expAll206, expGrid205,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem, RatInterval.pow,
    RatInterval.cosRatLip, RatInterval.cosTaylorRat, RatInterval.cosRem,
    RatInterval.mid, RatInterval.radius, RatInterval.add, RatInterval.sub,
    RatInterval.neg, RatInterval.mul, RatInterval.point, RatInterval.one]

set_option maxHeartbeats 8000000 in
-- The certificate unfolds the whole 8-term interval enclosure and does exact
-- rational arithmetic on the Taylor endpoints; the default budget is not enough.
/-- **Certificate for strip `j = 0`, `T = [0, 1/2]`:** lower endpoint
`≥ 1/10` (numerically `≈ 0.200567`). -/
theorem etaEnclosure207_lo_j0 : (1 / 10 : ℚ) ≤ (etaEnclosure207 (stripT207 0) 4).1.lo := by
  norm_num (config := { maxSteps := 1000000 }) [etaEnclosure207, etaPartialReal207,
    etaPairBox207, cpowBox207, cpowPair207,
    cpowExpBox207, cpowBox205, boxS206, stripT207, logI206, logGridI206, tailBall206,
    RatInterval.sumRange206, RatInterval.expAll206, expGrid205,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem, RatInterval.pow,
    RatInterval.cosRatLip, RatInterval.cosTaylorRat, RatInterval.cosRem,
    RatInterval.mid, RatInterval.radius, RatInterval.add, RatInterval.sub,
    RatInterval.neg, RatInterval.mul, RatInterval.point, RatInterval.one]

set_option maxHeartbeats 8000000 in
-- The certificate unfolds the whole 8-term interval enclosure and does exact
-- rational arithmetic on the Taylor endpoints; the default budget is not enough.
/-- **Certificate for strip `j = 1`, `T = [1/2, 1]`:** lower endpoint
`≥ 1/10` (numerically `≈ 0.153360`). -/
theorem etaEnclosure207_lo_j1 : (1 / 10 : ℚ) ≤ (etaEnclosure207 (stripT207 1) 4).1.lo := by
  norm_num (config := { maxSteps := 1000000 }) [etaEnclosure207, etaPartialReal207,
    etaPairBox207, cpowBox207, cpowPair207,
    cpowExpBox207, cpowBox205, boxS206, stripT207, logI206, logGridI206, tailBall206,
    RatInterval.sumRange206, RatInterval.expAll206, expGrid205,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem, RatInterval.pow,
    RatInterval.cosRatLip, RatInterval.cosTaylorRat, RatInterval.cosRem,
    RatInterval.mid, RatInterval.radius, RatInterval.add, RatInterval.sub,
    RatInterval.neg, RatInterval.mul, RatInterval.point, RatInterval.one]

set_option maxHeartbeats 8000000 in
-- The certificate unfolds the whole 8-term interval enclosure and does exact
-- rational arithmetic on the Taylor endpoints; the default budget is not enough.
/-- **Certificate for strip `j = 3`, `T = [3/2, 2]`:** lower endpoint
`≥ 1/10` (numerically `≈ 0.128113`). -/
theorem etaEnclosure207_lo_j3 : (1 / 10 : ℚ) ≤ (etaEnclosure207 (stripT207 3) 4).1.lo := by
  norm_num (config := { maxSteps := 1000000 }) [etaEnclosure207, etaPartialReal207,
    etaPairBox207, cpowBox207, cpowPair207,
    cpowExpBox207, cpowBox205, boxS206, stripT207, logI206, logGridI206, tailBall206,
    RatInterval.sumRange206, RatInterval.expAll206, expGrid205,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem, RatInterval.pow,
    RatInterval.cosRatLip, RatInterval.cosTaylorRat, RatInterval.cosRem,
    RatInterval.mid, RatInterval.radius, RatInterval.add, RatInterval.sub,
    RatInterval.neg, RatInterval.mul, RatInterval.point, RatInterval.one]

/-- **Tier A: lower bound on the full rectangle.** For every complex `s` with
`3/2 ≤ Re s ≤ 2` and `|Im s| ≤ 2`, `‖η(s)‖ ≥ 1/10`. The imaginary axis is
tiled by the eight strips `stripT207 j`, `j = -4, …, 3`, each certified by
its `etaEnclosure207_lo_j*` theorem and closed by `eta_lower_strip207`. -/
theorem eta_lower_right_rect207 :
    ∀ s : ℂ, (3 / 2 : ℝ) ≤ s.re → s.re ≤ 2 → |s.im| ≤ 2 →
      (1 / 10 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 him
  obtain ⟨himlo, himhi⟩ := abs_le.mp him
  rcases le_or_gt s.im (-(3 / 2) : ℝ) with hA | hA
  · exact eta_lower_strip207 (stripT207 (-4)) etaEnclosure207_lo_jm4 s hσ1 hσ2
      (stripT207_mem (by push_cast; linarith) (by push_cast; linarith)) him
  · rcases le_or_gt s.im (-1 : ℝ) with hB | hB
    · exact eta_lower_strip207 (stripT207 (-3)) etaEnclosure207_lo_jm3 s hσ1 hσ2
        (stripT207_mem (by push_cast; linarith) (by push_cast; linarith)) him
    · rcases le_or_gt s.im (-(1 / 2) : ℝ) with hC | hC
      · exact eta_lower_strip207 (stripT207 (-2)) etaEnclosure207_lo_jm2 s hσ1 hσ2
          (stripT207_mem (by push_cast; linarith) (by push_cast; linarith)) him
      · rcases le_or_gt s.im (0 : ℝ) with hD | hD
        · exact eta_lower_strip207 (stripT207 (-1)) etaEnclosure207_lo_jm1 s hσ1 hσ2
            (stripT207_mem (by push_cast; linarith) (by push_cast; linarith)) him
        · rcases le_or_gt s.im (1 / 2 : ℝ) with hE | hE
          · exact eta_lower_strip207 (stripT207 0) etaEnclosure207_lo_j0 s hσ1 hσ2
              (stripT207_mem (by push_cast; linarith) (by push_cast; linarith)) him
          · rcases le_or_gt s.im (1 : ℝ) with hF | hF
            · exact eta_lower_strip207 (stripT207 1) etaEnclosure207_lo_j1 s hσ1 hσ2
                (stripT207_mem (by push_cast; linarith) (by push_cast; linarith)) him
            · rcases le_or_gt s.im (3 / 2 : ℝ) with hG | hG
              · exact eta_lower_strip207 (stripT207 2) etaEnclosure207_lo_j2 s hσ1 hσ2
                  (stripT207_mem (by push_cast; linarith) (by push_cast; linarith)) him
              · exact eta_lower_strip207 (stripT207 3) etaEnclosure207_lo_j3 s hσ1 hσ2
                  (stripT207_mem (by push_cast; linarith) (by push_cast; linarith)) him

end

end ProofGen.Erdos479
