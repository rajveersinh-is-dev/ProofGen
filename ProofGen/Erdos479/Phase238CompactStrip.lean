module

public import ProofGen.Erdos479.Phase237EtaBoxes
public import ProofGen.Erdos479.Phase237EtaBand2
public import ProofGen.Erdos479.Phase232PartialReHalf
public import ProofGen.Erdos479.Phase200PsiRateWired
public import ProofGen.Erdos479.Phase218BoxesC
public import ProofGen.Erdos479.Phase218BoxesD
public import ProofGen.Erdos479.Phase203EtaLower
public import ProofGen.Erdos479.Phase237SmallLogDeriv

/-!
# Erdős Problem 479: Phase 238 — the compact strip at `Re ≥ 1/2`

## Target

`SmallStripZeroFree200 (1/2)` (`Phase200PsiRateWired.lean:77`): `ζ s ≠ 0` for
`|Im s| ≤ 2`, `Re s ≥ 1/2`, `s ≠ 1`.  By `Phase237SmallLogDeriv` this is
equivalent to `∃ Cpp Bs, SmallLogDerivHyp178 Cpp Bs`, and it is the statement
needed to derive `SmallLogDerivHyp178` from the compact-strip eta input
`EtaLowerBound203`.

## What this file proves

* **The factor `1 - 2^{1-s}` is non-zero on the strip off `s = 1`**
  (`one_sub_two_cpow_ne_zero238`): `2^{1-s} = 1` forces `Re s = 1` and
  `Im s ∈ (2π/log 2)·ℤ`, whose non-zero multiples already exceed `2`.
  Consequently `η s ≠ 0 → ζ s ≠ 0` on the strip (`riemannZeta_ne_zero_of_eta238`)
  in both directions (`dirichletEta_ne_zero_of_riemannZeta238`).
* **`EtaLowerBound203` gives `SmallStripZeroFree200 (1/2)`**
  (`smallStripZeroFree200_half_of_etaLower238`), hence the `c0 ≥ 1/2` form
  (`exists_smallStripZeroFree200_ge_half_of_etaLower238`) and the Phase 178
  log-derivative input (`exists_smallLogDerivHyp178_of_etaLower238`).
* **A certified zero-free region from eta boxes**: the Phase 218C/218D/237b
  boxes plus nine new `K = 64` boxes (`eta_box238_*`) cover
  `[1/2, 1] × [-3/4, 3/4]` (`certifiedRegion238_of_mem`), giving
  `ζ s ≠ 0` there (`riemannZeta_ne_zero_box238`).
* **The remaining gap**: beyond `|Im| = 57/64` nothing is covered
  (`not_certifiedRegion238_of_im`: no point with `1/2 ≤ Re s < 1` and
  `57/64 < |Im s| ≤ 2` lies in `CertifiedRegion238`), and inside `|Im| ≤ 57/64`
  the certified set is the box union of §4, not a full rectangle:
  `[1/2, 1] × [-3/4, 3/4]` is certified (`riemannZeta_ne_zero_box238`), while
  at `|Im| ∈ [3/4, 57/64]` the boxes leave low-`σ` bands open.
  `SmallStripZeroFree200 (1/2)` follows once `η` is non-zero on the whole
  remaining band `3/4 < |Im| ≤ 2` (`smallStrip200_half_of_etaRemaining238`);
  the hypothesis `EtaRemaining238` is *equivalent* to the target
  (`etaRemaining238_iff238`), so the reduction loses nothing.

## Why the strip is not closed here

The eta boxes enclose `η` by the `K = 64` paired alternating sum plus the
tail `‖s‖·128^{-Re s}/Re s`; at `Re s = 1/2` the tail is `≍ 0.4` and the
interval enclosure of the partial sum has width `≍ |s|·|Im s|/16` (the
`1/16` precision of the certified `log` table times `|Im s|`), which already
straddles the origin for `|Im s| ≥ 1`.  Refining the boxes cannot repair
this: the width is bounded below by `|Im s|/16 · Σ (2k+1)^{-Re s}`
independent of the box size, and the alternating tail is genuinely of order
`K^{-Re s}` (it is not improvable by summation by parts, the alternating
tail of a decreasing modulus).  Covering `|Im| ∈ [1, 2]` would need a finer
log table (or a different representation of `η`, e.g. Euler acceleration),
which this file does not provide.

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Finset MeasureTheory
open scoped Topology Interval

/-! ## 1. The factor `1 - 2^{1-s}` on the compact strip -/

/-- **`2^{1-s} ≠ 1` on `|Im s| ≤ 2` off `s = 1`.**  `2^{1-s} = exp ((log 2)(1-s))`,
so `2^{1-s} = 1` forces `(log 2)(1-s) = 2πin`: the real part gives `Re s = 1`
and the imaginary part `Im s = -2πn/log 2`, which for `n ≠ 0` has modulus
`≥ 2π/log 2 > 2` (as `π > 3 > log 2`).  Hence `n = 0`, `Im s = 0`, `s = 1`. -/
theorem two_cpow_one_sub_ne_one238 {s : ℂ} (him : |s.im| ≤ 2) (hs1 : s ≠ 1) :
    (2 : ℂ) ^ (1 - s) ≠ 1 := by
  intro h
  have hlogpos : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- on the line `Re w = 1`, `‖1 - w‖ = |Im w|`
  have hdist : ∀ {w : ℂ}, w.re = 1 → ‖(1 : ℂ) - w‖ = |w.im| := by
    intro w hw
    have h1 : (1 : ℂ) - w = -((w.im : ℂ) * Complex.I) := by
      apply RCLike.ext_iff.mpr
      constructor <;> simp [hw]
    rw [h1, norm_neg, norm_mul]
    simp
  have hre : s.re = 1 := by
    have h1 : ‖(2 : ℂ) ^ (1 - s)‖ = 1 := by rw [h, norm_one]
    rw [norm_two_cpow_one_sub] at h1
    have h2 : (1 - s.re) * Real.log 2 = 0 := by
      have h3 := congrArg Real.log h1
      rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_one] at h3
    rcases mul_eq_zero.mp h2 with h4 | h4
    · linarith
    · exact absurd h4 hlogpos.ne'
  have hlog2 : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
    have h' := Complex.ofReal_log (x := (2 : ℝ)) (by norm_num : (0 : ℝ) ≤ 2)
    rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num] at h'
    exact h'.symm
  have hw : (2 : ℂ) ^ (1 - s) = Complex.exp ((Real.log 2 : ℂ) * (1 - s)) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num), hlog2]
  rw [hw] at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have hnorm : Real.log 2 * ‖(1 : ℂ) - s‖ = |(n : ℝ)| * (2 * Real.pi) := by
    have h1 : ‖(Real.log 2 : ℂ) * (1 - s)‖
        = ‖(n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)‖ := by rw [hn]
    rw [norm_mul, norm_mul] at h1
    have h2 : ‖(Real.log 2 : ℂ)‖ = Real.log 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogpos]
    have h3 : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
      rw [norm_mul, norm_mul]
      simp [abs_of_pos Real.pi_pos]
    have h4 : ‖(n : ℂ)‖ = |(n : ℝ)| := by simp
    rwa [h2, h3, h4] at h1
  rw [hdist hre] at hnorm
  have hn0 : n = 0 := by
    by_contra hn0
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      have h2 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
      have h3 : ((1 : ℤ) : ℝ) ≤ ((|n| : ℤ) : ℝ) := by exact_mod_cast h2
      rwa [Int.cast_abs, Int.cast_one] at h3
    have h4 : 2 * Real.pi ≤ Real.log 2 * |s.im| := by
      have h4' : 2 * Real.pi ≤ |(n : ℝ)| * (2 * Real.pi) :=
        calc 2 * Real.pi = 1 * (2 * Real.pi) := (one_mul _).symm
          _ ≤ |(n : ℝ)| * (2 * Real.pi) := mul_le_mul_of_nonneg_right h1 (by positivity)
      rwa [← hnorm] at h4'
    have h5 : Real.log 2 * |s.im| ≤ Real.log 2 * 2 :=
      mul_le_mul_of_nonneg_left him hlogpos.le
    have h6 : 2 * Real.log 2 < 2 * Real.pi := by
      have h7 : Real.log 2 < 1 := by
        have h8 := Real.log_two_lt_d9
        linarith
      nlinarith [Real.pi_gt_three]
    linarith
  have him0 : s.im = 0 := by
    rw [hn0] at hnorm
    simp only [Int.cast_zero, abs_zero, zero_mul] at hnorm
    rcases mul_eq_zero.mp hnorm with h0 | h0
    · exact absurd h0 hlogpos.ne'
    · exact abs_eq_zero.mp h0
  exact hs1 (RCLike.ext_iff.mpr ⟨hre, him0⟩)

/-- **`1 - 2^{1-s} ≠ 0` on `|Im s| ≤ 2` off `s = 1`.** -/
theorem one_sub_two_cpow_ne_zero238 {s : ℂ} (him : |s.im| ≤ 2) (hs1 : s ≠ 1) :
    1 - (2 : ℂ) ^ (1 - s) ≠ 0 := by
  intro h
  exact two_cpow_one_sub_ne_one238 him hs1 (sub_eq_zero.mp h).symm

/-- **`η s ≠ 0 → ζ s ≠ 0`** (for `Re s > 0`, `s ≠ 1`), from `η = (1 - 2^{1-s})ζ`. -/
theorem riemannZeta_ne_zero_of_eta238 {s : ℂ} (hσ : 0 < s.re)
    (hs1 : s ≠ 1) (hη : dirichletEta s ≠ 0) : riemannZeta s ≠ 0 := by
  intro hζ
  apply hη
  rw [dirichletEta_eq hσ hs1, hζ, mul_zero]

/-- **`ζ s ≠ 0 → η s ≠ 0` on the strip** (the converse direction). -/
theorem dirichletEta_ne_zero_of_riemannZeta238 {s : ℂ} (hσ : 0 < s.re)
    (him : |s.im| ≤ 2) (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) : dirichletEta s ≠ 0 := by
  rw [dirichletEta_eq hσ hs1]
  exact mul_ne_zero (one_sub_two_cpow_ne_zero238 him hs1) hζ

/-! ## 2. From the compact-strip eta input to `SmallStripZeroFree200 (1/2)` -/

/-- **`EtaLowerBound203` implies `SmallStripZeroFree200 (1/2)`**: on the strip
`η` and `ζ` vanish together away from `s = 1` (§1), and for `Re s > 2` the
half-plane `Re s ≥ 1` (Mathlib) applies. -/
theorem smallStripZeroFree200_half_of_etaLower238 (h : EtaLowerBound203) :
    SmallStripZeroFree200 (1 / 2) := by
  obtain ⟨c, hc0, hc⟩ := h
  intro s him hre hs1
  by_cases h2 : s.re ≤ 2
  · refine riemannZeta_ne_zero_of_eta238 (by linarith) hs1 ?_
    intro hη
    have h1 := hc s him (by linarith : (1 / 2 : ℝ) ≤ s.re) hs1
    rw [hη, norm_zero] at h1
    linarith
  · push Not at h2
    exact riemannZeta_ne_zero_of_one_le_re (by linarith)

/-- **The `c0 ≥ 1/2` form**: `∃ c0 ≥ 1/2` with `SmallStripZeroFree200 c0` is
exactly `SmallStripZeroFree200 (1/2)` (the strip is monotone in the width). -/
theorem exists_smallStripZeroFree200_ge_half_iff238 :
    (∃ c0 : ℝ, 1 / 2 ≤ c0 ∧ 0 < c0 ∧ SmallStripZeroFree200 c0) ↔
      SmallStripZeroFree200 (1 / 2) := by
  constructor
  · rintro ⟨c0, hc0, _, h⟩
    exact smallStrip200_mono237 (by linarith : (1 / 2 : ℝ) ≤ c0) h
  · intro h
    exact ⟨1 / 2, le_rfl, by norm_num, h⟩

/-- **`EtaLowerBound203` gives the target in its `c0 ≥ 1/2` form.** -/
theorem exists_smallStripZeroFree200_ge_half_of_etaLower238 (h : EtaLowerBound203) :
    ∃ c0 : ℝ, 1 / 2 ≤ c0 ∧ 0 < c0 ∧ SmallStripZeroFree200 c0 :=
  exists_smallStripZeroFree200_ge_half_iff238.mpr (smallStripZeroFree200_half_of_etaLower238 h)

/-- **`EtaLowerBound203` gives the Phase 178 log-derivative input**
`SmallLogDerivHyp178` (through `SmallStripZeroFree200 (1/2)` and
`exists_smallLogDerivHyp178_of_smallStrip237`). -/
theorem exists_smallLogDerivHyp178_of_etaLower238 (h : EtaLowerBound203) :
    ∃ Cpp Bs : ℝ, SmallLogDerivHyp178 Cpp Bs :=
  exists_smallLogDerivHyp178_of_smallStrip237 le_rfl (smallStripZeroFree200_half_of_etaLower238 h)

/-- The eta input `EtaLowerBound203` in the form used for the remaining-gap
reduction: `η ≠ 0` on the part of the strip not covered by the boxes
`[1/2, 1] × [3/4, 2]`. -/
def EtaRemaining238 : Prop :=
  ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 1 → |s.im| ≤ 2 → 3 / 4 < |s.im| → s ≠ 1 →
    dirichletEta s ≠ 0

/-- **`EtaLowerBound203` implies `EtaRemaining238`** (the lower bound gives
non-vanishing on every subset). -/
theorem etaRemaining238_of_etaLower203 (h : EtaLowerBound203) : EtaRemaining238 := by
  obtain ⟨c, hc0, hc⟩ := h
  intro s h1 h2 him ht hs1 hη
  have h3 := hc s him (by linarith) hs1
  rw [hη, norm_zero] at h3
  linarith

/-! ## 3. Nine new boxes covering `[9/16, 1] × [1/8, 1/2]`

The boxes are cells of the grid `[9/16, 1] × [1/8, 1/2]` (the first
`σ`-cell is `3/16` wide, the others `1/8`; every `t`-cell is `1/8`).  Each
cell is certified by one exact-rational `norm_num` computation of the `K = 64`
correlated partial-sum lower endpoint (`partialReal215`), as in Phases 215–218.
The partial lower endpoint is then combined with the eta tail
`‖s‖ · 2/11` (`tail_le215_half`) to get `‖η(s)‖ ≥ 1/50` on every cell
(`eta_box238_*`). -/

/-- σ-box `[9/16, 3/4]` (row 1). -/
def boxS238_1 : RatInterval := ⟨9 / 16, 3 / 4, by norm_num⟩

/-- σ-box `[3/4, 7/8]` (row 2). -/
def boxS238_2 : RatInterval := ⟨3 / 4, 7 / 8, by norm_num⟩

/-- σ-box `[7/8, 1]` (row 3). -/
def boxS238_3 : RatInterval := ⟨7 / 8, 1, by norm_num⟩

/-- t-box `[1/8, 1/4]` (column 1). -/
def boxT238_1 : RatInterval := ⟨1 / 8, 1 / 4, by norm_num⟩

/-- t-box `[1/4, 3/8]` (column 2). -/
def boxT238_2 : RatInterval := ⟨1 / 4, 3 / 8, by norm_num⟩

/-- t-box `[3/8, 1/2]` (column 3). -/
def boxT238_3 : RatInterval := ⟨3 / 8, 1 / 2, by norm_num⟩

theorem boxS238_1_lo : ((boxS238_1.lo : ℚ) : ℝ) = (9 / 16 : ℝ) := by norm_num [boxS238_1]
theorem boxS238_1_hi : ((boxS238_1.hi : ℚ) : ℝ) = (3 / 4 : ℝ) := by norm_num [boxS238_1]
theorem boxS238_2_lo : ((boxS238_2.lo : ℚ) : ℝ) = (3 / 4 : ℝ) := by norm_num [boxS238_2]
theorem boxS238_2_hi : ((boxS238_2.hi : ℚ) : ℝ) = (7 / 8 : ℝ) := by norm_num [boxS238_2]
theorem boxS238_3_lo : ((boxS238_3.lo : ℚ) : ℝ) = (7 / 8 : ℝ) := by norm_num [boxS238_3]
theorem boxS238_3_hi : ((boxS238_3.hi : ℚ) : ℝ) = (1 : ℝ) := by norm_num [boxS238_3]
theorem boxT238_1_lo : ((boxT238_1.lo : ℚ) : ℝ) = (1 / 8 : ℝ) := by norm_num [boxT238_1]
theorem boxT238_1_hi : ((boxT238_1.hi : ℚ) : ℝ) = (1 / 4 : ℝ) := by norm_num [boxT238_1]
theorem boxT238_2_lo : ((boxT238_2.lo : ℚ) : ℝ) = (1 / 4 : ℝ) := by norm_num [boxT238_2]
theorem boxT238_2_hi : ((boxT238_2.hi : ℚ) : ℝ) = (3 / 8 : ℝ) := by norm_num [boxT238_2]
theorem boxT238_3_lo : ((boxT238_3.lo : ℚ) : ℝ) = (3 / 8 : ℝ) := by norm_num [boxT238_3]
theorem boxT238_3_hi : ((boxT238_3.hi : ℚ) : ℝ) = (1 / 2 : ℝ) := by norm_num [boxT238_3]

/-! ### Kernel certificates

Each theorem is an exact-rational `norm_num` computation of the `K = 64`
correlated partial-sum real lower endpoint on one cell.  The exact endpoints
are `≈ 0.249924, 0.235388, 0.203393, 0.279957, 0.261149, 0.232812, 0.278647,
0.259575, 0.233140` (screening `#eval`), each floored to `/1000`. -/

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
/-- **Kernel certificate `boxS238_1 × boxT238_1`:** the `K = 64` partial real
lower endpoint is at least `249/1000`. -/
theorem partialReal238_1_1 :
    (249 / 1000 : ℚ) ≤ (partialReal215 boxS238_1 boxT238_1 64).lo := by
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
    boxS238_1, boxT238_1, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
/-- **Kernel certificate `boxS238_1 × boxT238_2`:** the `K = 64` partial real
lower endpoint is at least `235/1000`. -/
theorem partialReal238_1_2 :
    (235 / 1000 : ℚ) ≤ (partialReal215 boxS238_1 boxT238_2 64).lo := by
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
    boxS238_1, boxT238_2, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
/-- **Kernel certificate `boxS238_1 × boxT238_3`:** the `K = 64` partial real
lower endpoint is at least `203/1000`. -/
theorem partialReal238_1_3 :
    (203 / 1000 : ℚ) ≤ (partialReal215 boxS238_1 boxT238_3 64).lo := by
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
    boxS238_1, boxT238_3, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
/-- **Kernel certificate `boxS238_2 × boxT238_1`:** the `K = 64` partial real
lower endpoint is at least `279/1000`. -/
theorem partialReal238_2_1 :
    (279 / 1000 : ℚ) ≤ (partialReal215 boxS238_2 boxT238_1 64).lo := by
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
    boxS238_2, boxT238_1, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
/-- **Kernel certificate `boxS238_2 × boxT238_2`:** the `K = 64` partial real
lower endpoint is at least `261/1000`. -/
theorem partialReal238_2_2 :
    (261 / 1000 : ℚ) ≤ (partialReal215 boxS238_2 boxT238_2 64).lo := by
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
    boxS238_2, boxT238_2, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
/-- **Kernel certificate `boxS238_2 × boxT238_3`:** the `K = 64` partial real
lower endpoint is at least `232/1000`. -/
theorem partialReal238_2_3 :
    (232 / 1000 : ℚ) ≤ (partialReal215 boxS238_2 boxT238_3 64).lo := by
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
    boxS238_2, boxT238_3, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
/-- **Kernel certificate `boxS238_3 × boxT238_1`:** the `K = 64` partial real
lower endpoint is at least `278/1000`. -/
theorem partialReal238_3_1 :
    (278 / 1000 : ℚ) ≤ (partialReal215 boxS238_3 boxT238_1 64).lo := by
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
    boxS238_3, boxT238_1, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
/-- **Kernel certificate `boxS238_3 × boxT238_2`:** the `K = 64` partial real
lower endpoint is at least `259/1000`. -/
theorem partialReal238_3_2 :
    (259 / 1000 : ℚ) ≤ (partialReal215 boxS238_3 boxT238_2 64).lo := by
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
    boxS238_3, boxT238_2, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
/-- **Kernel certificate `boxS238_3 × boxT238_3`:** the `K = 64` partial real
lower endpoint is at least `233/1000`. -/
theorem partialReal238_3_3 :
    (233 / 1000 : ℚ) ≤ (partialReal215 boxS238_3 boxT238_3 64).lo := by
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
    boxS238_3, boxT238_3, RatInterval.sumRange206,
    RatInterval.expAll208, RatInterval.expRatAll, RatInterval.expScale,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.sinRatLip,
    RatInterval.cosTaylorRat, RatInterval.sinTaylorRat, RatInterval.cosRem,
    RatInterval.sinRem, RatInterval.mid, RatInterval.radius, RatInterval.add,
    RatInterval.sub, RatInterval.neg, RatInterval.mul, RatInterval.point,
    RatInterval.one, Finset.sum_range_succ]

/-! ### From a certificate to the box bound -/

/-- **Generic box bound:** if the `K = 64` partial real lower endpoint on
`si × ti` exceeds `1/50 + B·2/11`, and `‖s‖ ≤ B`, then `‖η(s)‖ ≥ 1/50`. -/
theorem eta_box238_of_mem (si ti : RatInterval) (h1 : (1 / 2 : ℚ) ≤ si.lo)
    {B : ℝ} (hB : 0 ≤ B)
    (hcert : (1 / 50 : ℝ) + B * (2 / 11) ≤ ((partialReal215 si ti 64).lo : ℝ))
    {s : ℂ} (hσ : si.Mem s.re) (ht : ti.Mem s.im) (hσ1 : (1 / 2 : ℝ) ≤ s.re)
    (hnorm : ‖s‖ ≤ B) : (1 / 50 : ℝ) ≤ ‖dirichletEta s‖ :=
  eta_norm_ge215_of_partial si ti h1 s hσ ht hcert (tail_le215_half hσ1 hnorm hB)

/-- Box `[9/16, 3/4] × [1/8, 1/4]`: `‖η(s)‖ ≥ 1/50`. -/
theorem eta_box238_1_1 (s : ℂ) (hσ1 : (9 / 16 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 3 / 4)
    (ht1 : (1 / 8 : ℝ) ≤ s.im) (ht2 : s.im ≤ 1 / 4) :
    (1 / 50 : ℝ) ≤ ‖dirichletEta s‖ := by
  have hR : ((249 / 1000 : ℚ) : ℝ) ≤ ((partialReal215 boxS238_1 boxT238_1 64).lo : ℝ) := by
    exact_mod_cast partialReal238_1_1
  norm_num at hR
  refine eta_box238_of_mem boxS238_1 boxT238_1 (by norm_num [boxS238_1]) (B := 4 / 5)
    (by norm_num) ?_
    ⟨by rw [boxS238_1_lo]; exact hσ1, by rw [boxS238_1_hi]; exact hσ2⟩
    ⟨by rw [boxT238_1_lo]; exact ht1, by rw [boxT238_1_hi]; exact ht2⟩
    (by linarith) (norm_le215_box (by linarith) hσ2 (by linarith) ht2 (by norm_num) (by norm_num))
  linarith

/-- Box `[9/16, 3/4] × [1/4, 3/8]`: `‖η(s)‖ ≥ 1/50`. -/
theorem eta_box238_1_2 (s : ℂ) (hσ1 : (9 / 16 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 3 / 4)
    (ht1 : (1 / 4 : ℝ) ≤ s.im) (ht2 : s.im ≤ 3 / 8) :
    (1 / 50 : ℝ) ≤ ‖dirichletEta s‖ := by
  have hR : ((235 / 1000 : ℚ) : ℝ) ≤ ((partialReal215 boxS238_1 boxT238_2 64).lo : ℝ) := by
    exact_mod_cast partialReal238_1_2
  norm_num at hR
  refine eta_box238_of_mem boxS238_1 boxT238_2 (by norm_num [boxS238_1]) (B := 21 / 25)
    (by norm_num) ?_
    ⟨by rw [boxS238_1_lo]; exact hσ1, by rw [boxS238_1_hi]; exact hσ2⟩
    ⟨by rw [boxT238_2_lo]; exact ht1, by rw [boxT238_2_hi]; exact ht2⟩
    (by linarith) (norm_le215_box (by linarith) hσ2 (by linarith) ht2 (by norm_num) (by norm_num))
  linarith

/-- Box `[9/16, 3/4] × [3/8, 1/2]`: `‖η(s)‖ ≥ 1/50`. -/
theorem eta_box238_1_3 (s : ℂ) (hσ1 : (9 / 16 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 3 / 4)
    (ht1 : (3 / 8 : ℝ) ≤ s.im) (ht2 : s.im ≤ 1 / 2) :
    (1 / 50 : ℝ) ≤ ‖dirichletEta s‖ := by
  have hR : ((203 / 1000 : ℚ) : ℝ) ≤ ((partialReal215 boxS238_1 boxT238_3 64).lo : ℝ) := by
    exact_mod_cast partialReal238_1_3
  norm_num at hR
  refine eta_box238_of_mem boxS238_1 boxT238_3 (by norm_num [boxS238_1]) (B := 91 / 100)
    (by norm_num) ?_
    ⟨by rw [boxS238_1_lo]; exact hσ1, by rw [boxS238_1_hi]; exact hσ2⟩
    ⟨by rw [boxT238_3_lo]; exact ht1, by rw [boxT238_3_hi]; exact ht2⟩
    (by linarith) (norm_le215_box (by linarith) hσ2 (by linarith) ht2 (by norm_num) (by norm_num))
  linarith

/-- Box `[3/4, 7/8] × [1/8, 1/4]`: `‖η(s)‖ ≥ 1/50`. -/
theorem eta_box238_2_1 (s : ℂ) (hσ1 : (3 / 4 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 7 / 8)
    (ht1 : (1 / 8 : ℝ) ≤ s.im) (ht2 : s.im ≤ 1 / 4) :
    (1 / 50 : ℝ) ≤ ‖dirichletEta s‖ := by
  have hR : ((279 / 1000 : ℚ) : ℝ) ≤ ((partialReal215 boxS238_2 boxT238_1 64).lo : ℝ) := by
    exact_mod_cast partialReal238_2_1
  norm_num at hR
  refine eta_box238_of_mem boxS238_2 boxT238_1 (by norm_num [boxS238_2]) (B := 23 / 25)
    (by norm_num) ?_
    ⟨by rw [boxS238_2_lo]; exact hσ1, by rw [boxS238_2_hi]; exact hσ2⟩
    ⟨by rw [boxT238_1_lo]; exact ht1, by rw [boxT238_1_hi]; exact ht2⟩
    (by linarith) (norm_le215_box (by linarith) hσ2 (by linarith) ht2 (by norm_num) (by norm_num))
  linarith

/-- Box `[3/4, 7/8] × [1/4, 3/8]`: `‖η(s)‖ ≥ 1/50`. -/
theorem eta_box238_2_2 (s : ℂ) (hσ1 : (3 / 4 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 7 / 8)
    (ht1 : (1 / 4 : ℝ) ≤ s.im) (ht2 : s.im ≤ 3 / 8) :
    (1 / 50 : ℝ) ≤ ‖dirichletEta s‖ := by
  have hR : ((261 / 1000 : ℚ) : ℝ) ≤ ((partialReal215 boxS238_2 boxT238_2 64).lo : ℝ) := by
    exact_mod_cast partialReal238_2_2
  norm_num at hR
  refine eta_box238_of_mem boxS238_2 boxT238_2 (by norm_num [boxS238_2]) (B := 24 / 25)
    (by norm_num) ?_
    ⟨by rw [boxS238_2_lo]; exact hσ1, by rw [boxS238_2_hi]; exact hσ2⟩
    ⟨by rw [boxT238_2_lo]; exact ht1, by rw [boxT238_2_hi]; exact ht2⟩
    (by linarith) (norm_le215_box (by linarith) hσ2 (by linarith) ht2 (by norm_num) (by norm_num))
  linarith

/-- Box `[3/4, 7/8] × [3/8, 1/2]`: `‖η(s)‖ ≥ 1/50`. -/
theorem eta_box238_2_3 (s : ℂ) (hσ1 : (3 / 4 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 7 / 8)
    (ht1 : (3 / 8 : ℝ) ≤ s.im) (ht2 : s.im ≤ 1 / 2) :
    (1 / 50 : ℝ) ≤ ‖dirichletEta s‖ := by
  have hR : ((232 / 1000 : ℚ) : ℝ) ≤ ((partialReal215 boxS238_2 boxT238_3 64).lo : ℝ) := by
    exact_mod_cast partialReal238_2_3
  norm_num at hR
  refine eta_box238_of_mem boxS238_2 boxT238_3 (by norm_num [boxS238_2]) (B := 101 / 100)
    (by norm_num) ?_
    ⟨by rw [boxS238_2_lo]; exact hσ1, by rw [boxS238_2_hi]; exact hσ2⟩
    ⟨by rw [boxT238_3_lo]; exact ht1, by rw [boxT238_3_hi]; exact ht2⟩
    (by linarith) (norm_le215_box (by linarith) hσ2 (by linarith) ht2 (by norm_num) (by norm_num))
  linarith

/-- Box `[7/8, 1] × [1/8, 1/4]`: `‖η(s)‖ ≥ 1/50`. -/
theorem eta_box238_3_1 (s : ℂ) (hσ1 : (7 / 8 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 1)
    (ht1 : (1 / 8 : ℝ) ≤ s.im) (ht2 : s.im ≤ 1 / 4) :
    (1 / 50 : ℝ) ≤ ‖dirichletEta s‖ := by
  have hR : ((278 / 1000 : ℚ) : ℝ) ≤ ((partialReal215 boxS238_3 boxT238_1 64).lo : ℝ) := by
    exact_mod_cast partialReal238_3_1
  norm_num at hR
  refine eta_box238_of_mem boxS238_3 boxT238_1 (by norm_num [boxS238_3]) (B := 26 / 25)
    (by norm_num) ?_
    ⟨by rw [boxS238_3_lo]; exact hσ1, by rw [boxS238_3_hi]; exact hσ2⟩
    ⟨by rw [boxT238_1_lo]; exact ht1, by rw [boxT238_1_hi]; exact ht2⟩
    (by linarith) (norm_le215_box (by linarith) hσ2 (by linarith) ht2 (by norm_num) (by norm_num))
  linarith

/-- Box `[7/8, 1] × [1/4, 3/8]`: `‖η(s)‖ ≥ 1/50`. -/
theorem eta_box238_3_2 (s : ℂ) (hσ1 : (7 / 8 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 1)
    (ht1 : (1 / 4 : ℝ) ≤ s.im) (ht2 : s.im ≤ 3 / 8) :
    (1 / 50 : ℝ) ≤ ‖dirichletEta s‖ := by
  have hR : ((259 / 1000 : ℚ) : ℝ) ≤ ((partialReal215 boxS238_3 boxT238_2 64).lo : ℝ) := by
    exact_mod_cast partialReal238_3_2
  norm_num at hR
  refine eta_box238_of_mem boxS238_3 boxT238_2 (by norm_num [boxS238_3]) (B := 107 / 100)
    (by norm_num) ?_
    ⟨by rw [boxS238_3_lo]; exact hσ1, by rw [boxS238_3_hi]; exact hσ2⟩
    ⟨by rw [boxT238_2_lo]; exact ht1, by rw [boxT238_2_hi]; exact ht2⟩
    (by linarith) (norm_le215_box (by linarith) hσ2 (by linarith) ht2 (by norm_num) (by norm_num))
  linarith

/-- Box `[7/8, 1] × [3/8, 1/2]`: `‖η(s)‖ ≥ 1/50`. -/
theorem eta_box238_3_3 (s : ℂ) (hσ1 : (7 / 8 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 1)
    (ht1 : (3 / 8 : ℝ) ≤ s.im) (ht2 : s.im ≤ 1 / 2) :
    (1 / 50 : ℝ) ≤ ‖dirichletEta s‖ := by
  have hR : ((233 / 1000 : ℚ) : ℝ) ≤ ((partialReal215 boxS238_3 boxT238_3 64).lo : ℝ) := by
    exact_mod_cast partialReal238_3_3
  norm_num at hR
  refine eta_box238_of_mem boxS238_3 boxT238_3 (by norm_num [boxS238_3]) (B := 28 / 25)
    (by norm_num) ?_
    ⟨by rw [boxS238_3_lo]; exact hσ1, by rw [boxS238_3_hi]; exact hσ2⟩
    ⟨by rw [boxT238_3_lo]; exact ht1, by rw [boxT238_3_hi]; exact ht2⟩
    (by linarith) (norm_le215_box (by linarith) hσ2 (by linarith) ht2 (by norm_num) (by norm_num))
  linarith

/-! ## 4. The new region and the extended certified region -/

/-- The new region of Phase 238: `[9/16, 1] × [1/8, 1/2]`. -/
def Region238 (s : ℂ) : Prop :=
  (9 / 16 : ℝ) ≤ s.re ∧ s.re ≤ 1 ∧ (1 / 8 : ℝ) ≤ s.im ∧ s.im ≤ 1 / 2

/-- **`‖η(s)‖ ≥ 1/50` on `Region238`** (the nine boxes tile `[9/16,1]×[1/8,1/2]`). -/
theorem eta_lower_region238 {s : ℂ} (h : Region238 s) :
    (1 / 50 : ℝ) ≤ ‖dirichletEta s‖ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rcases le_or_gt s.re (3 / 4) with hr | hr
  · rcases le_or_gt s.im (1 / 4) with ht | ht
    · exact eta_box238_1_1 s h1 hr h3 ht
    · rcases le_or_gt s.im (3 / 8) with ht2 | ht2
      · exact eta_box238_1_2 s h1 hr (le_of_lt ht) ht2
      · exact eta_box238_1_3 s h1 hr (le_of_lt ht2) h4
  · rcases le_or_gt s.re (7 / 8) with hr2 | hr2
    · rcases le_or_gt s.im (1 / 4) with ht | ht
      · exact eta_box238_2_1 s (le_of_lt hr) hr2 h3 ht
      · rcases le_or_gt s.im (3 / 8) with ht2 | ht2
        · exact eta_box238_2_2 s (le_of_lt hr) hr2 (le_of_lt ht) ht2
        · exact eta_box238_2_3 s (le_of_lt hr) hr2 (le_of_lt ht2) h4
    · rcases le_or_gt s.im (1 / 4) with ht | ht
      · exact eta_box238_3_1 s (le_of_lt hr2) h2 h3 ht
      · rcases le_or_gt s.im (3 / 8) with ht2 | ht2
        · exact eta_box238_3_2 s (le_of_lt hr2) h2 (le_of_lt ht) ht2
        · exact eta_box238_3_3 s (le_of_lt hr2) h2 (le_of_lt ht2) h4

/-- `Region238` on the conjugate side gives the same lower bound
(`‖η(conj s)‖ = ‖η s‖`). -/
theorem eta_lower_region238_conj {s : ℂ} (h : Region238 (star s)) :
    (1 / 50 : ℝ) ≤ ‖dirichletEta s‖ := by
  have hs : 0 < s.re := by
    have h1 := h.1
    simp only [Complex.star_def, Complex.conj_re] at h1
    linarith
  rw [← norm_dirichletEta_conj237 (s := s) hs]
  exact eta_lower_region238 h

/-- The certified region of Phase 238: Phase 237b's region together with the
new boxes and their conjugates. -/
def CertifiedRegion238 (s : ℂ) : Prop :=
  CertifiedRegion237b s ∨ Region238 s ∨ Region238 (star s)

/-- **`‖η(s)‖ ≥ 1/200` on `CertifiedRegion238`** (`min (1/200) (1/50) = 1/200`). -/
theorem eta_lower_certifiedRegion238 {s : ℂ} (h : CertifiedRegion238 s) :
    (1 / 200 : ℝ) ≤ ‖dirichletEta s‖ := by
  rcases h with h | h | h
  · exact eta_lower_certifiedRegion237b h
  · exact (by norm_num : (1 / 200 : ℝ) ≤ 1 / 50).trans (eta_lower_region238 h)
  · exact (by norm_num : (1 / 200 : ℝ) ≤ 1 / 50).trans (eta_lower_region238_conj h)

/-- **`[1/2, 1] × [-3/4, 3/4]` is certified**: the Phase 231/218C/218D/237b boxes
cover the two outer t-bands and the nine new boxes the middle one. -/
theorem certifiedRegion238_of_mem {s : ℂ} (h1 : (1 / 2 : ℝ) ≤ s.re) (h2 : s.re ≤ 1)
    (h3 : |s.im| ≤ 3 / 4) : CertifiedRegion238 s := by
  have hsr : (star s).re = s.re := by simp
  rcases le_or_gt |s.im| (1 / 8) with ht | ht
  · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨h1, h2, ht⟩)))
  rcases le_or_gt |s.im| (1 / 2) with ht2 | ht2
  · rcases le_or_gt s.re (9 / 16) with hr | hr
    · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl ⟨h1, hr, ht2⟩))))
    · rcases abs_choice s.im with hs | hs
      · refine Or.inr (Or.inl ⟨?_, h2, ?_, ?_⟩)
        · linarith
        · rw [hs] at ht
          exact le_of_lt ht
        · rw [hs] at ht2
          exact ht2
      · refine Or.inr (Or.inr ⟨?_, h2, ?_, ?_⟩)
        · rw [hsr]
          linarith
        · rw [hs] at ht
          have h4 : (star s).im = -s.im := by simp
          rw [h4]
          linarith
        · rw [hs] at ht2
          have h4 : (star s).im = -s.im := by simp
          rw [h4]
          linarith
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl ⟨h1, h2, le_of_lt ht2, h3⟩)))))

/-- **`ζ s ≠ 0` on `CertifiedRegion238`** (away from the pole `s = 1`), from
`η ≠ 0` and the factor bridge. -/
theorem riemannZeta_ne_zero_certifiedRegion238 {s : ℂ} (h : CertifiedRegion238 s)
    (hre : (1 / 2 : ℝ) ≤ s.re) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 :=
  riemannZeta_ne_zero_of_eta238 (by linarith) hs1 (by
    intro hη
    have h1 := eta_lower_certifiedRegion238 h
    rw [hη, norm_zero] at h1
    linarith)

/-- **`ζ s ≠ 0` on `[1/2, 1] × [-3/4, 3/4]`** (away from `s = 1`). -/
theorem riemannZeta_ne_zero_box238 {s : ℂ} (h1 : (1 / 2 : ℝ) ≤ s.re)
    (h2 : s.re ≤ 1) (h3 : |s.im| ≤ 3 / 4) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 :=
  riemannZeta_ne_zero_certifiedRegion238 (certifiedRegion238_of_mem h1 h2 h3) h1 hs1

/-! ## 5. The remaining gap and the exact reduction -/

/-- **The remaining gap is exactly `3/4 < |Im| ≤ 2`**: given `η ≠ 0` there
(`EtaRemaining238`), the eta input holds on the whole strip, hence
`SmallStripZeroFree200 (1/2)`.  On `|Im| ≤ 3/4` this is §4; for `Re s > 1` it
is Mathlib's half-plane. -/
theorem smallStrip200_half_of_etaRemaining238 (h : EtaRemaining238) :
    SmallStripZeroFree200 (1 / 2) := by
  intro s him hre hs1
  by_cases h2 : s.re ≤ 1
  · rcases le_or_gt |s.im| (3 / 4) with ht | ht
    · exact riemannZeta_ne_zero_box238 (by linarith) h2 ht hs1
    · exact riemannZeta_ne_zero_of_eta238 (by linarith) hs1 (h s (by linarith) h2 him ht hs1)
  · push Not at h2
    exact riemannZeta_ne_zero_of_one_le_re (by linarith)

/-- **The remaining-gap hypothesis is exact**: `EtaRemaining238` holds iff
`SmallStripZeroFree200 (1/2)` does.  The forward direction is
`smallStrip200_half_of_etaRemaining238`; the converse uses
`η = (1 - 2^{1-s})ζ` with both factors non-zero on the strip off `s = 1`. -/
theorem etaRemaining238_iff238 :
    EtaRemaining238 ↔ SmallStripZeroFree200 (1 / 2) := by
  constructor
  · exact smallStrip200_half_of_etaRemaining238
  · intro h s h1 h2 him ht hs1
    exact dirichletEta_ne_zero_of_riemannZeta238 (by linarith) him hs1
      (h s him (by linarith) hs1)

/-- **The `c0 ≥ 1/2` target from the remaining eta gap.** -/
theorem exists_smallStripZeroFree200_ge_half_of_etaRemaining238 (h : EtaRemaining238) :
    ∃ c0 : ℝ, 1 / 2 ≤ c0 ∧ 0 < c0 ∧ SmallStripZeroFree200 c0 :=
  exists_smallStripZeroFree200_ge_half_iff238.mpr (smallStrip200_half_of_etaRemaining238 h)

/-- **The Phase 178 log-derivative input from the remaining eta gap.** -/
theorem exists_smallLogDerivHyp178_of_etaRemaining238 (h : EtaRemaining238) :
    ∃ Cpp Bs : ℝ, SmallLogDerivHyp178 Cpp Bs :=
  exists_smallLogDerivHyp178_of_smallStrip237 le_rfl (smallStrip200_half_of_etaRemaining238 h)

/-- **The uncovered region is real**: no point with `1/2 ≤ Re s < 1` and
`57/64 < |Im s| ≤ 2` lies in `CertifiedRegion238` (the boxes stop at `|Im| = 57/64`). -/
theorem not_certifiedRegion238_of_im {s : ℂ} (h1 : (1 / 2 : ℝ) ≤ s.re)
    (h2 : s.re < 1) (h3 : (57 / 64 : ℝ) < |s.im|) (_h4 : |s.im| ≤ 2) :
    ¬ CertifiedRegion238 s := by
  rintro (hc | hc | hc)
  · rcases hc with hc | hc
    · rcases hc with hc | hc | hc
      · rcases hc with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
        · rcases abs_choice s.im with hs | hs <;> rw [hs] at h3 <;> linarith
        · rcases abs_choice s.im with hs | hs <;> rw [hs] at h3 <;> linarith
        · rcases abs_choice s.im with hs | hs <;> rw [hs] at h3 <;> linarith
        · linarith
        · linarith
      · rcases hc with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
        · rcases abs_choice s.im with hs | hs <;> rw [hs] at h3 <;> linarith
        · rcases abs_choice s.im with hs | hs <;> rw [hs] at h3 <;> linarith
        · rcases abs_choice s.im with hs | hs <;> rw [hs] at h3 <;> linarith
      · rcases hc with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
        · rcases abs_choice s.im with hs | hs <;> rw [hs] at h3 <;> linarith
        · rcases abs_choice s.im with hs | hs <;> rw [hs] at h3 <;> linarith
        · rcases abs_choice s.im with hs | hs <;> rw [hs] at h3 <;> linarith
    · rcases hc with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
      · rcases abs_choice s.im with hs | hs <;> rw [hs] at h3 <;> linarith
      · rcases abs_choice s.im with hs | hs <;> rw [hs] at h3 <;> linarith
  · obtain ⟨a, b, c, d⟩ := hc
    rcases abs_choice s.im with hs | hs <;> rw [hs] at h3 <;> linarith
  · obtain ⟨a, b, c, d⟩ := hc
    have hc' : (1 / 8 : ℝ) ≤ -s.im := by simpa using c
    have hd' : -s.im ≤ 1 / 2 := by simpa using d
    rcases abs_choice s.im with hs | hs <;> rw [hs] at h3 <;> linarith

end ProofGen.Erdos479

