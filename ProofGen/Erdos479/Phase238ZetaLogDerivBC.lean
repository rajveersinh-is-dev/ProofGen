module

public import ProofGen.Erdos479.Phase236LogDerivDist
public import ProofGen.Erdos479.Phase219LogPrincipal

/-!
# Phase 238: `LogDerivBound177` unconditionally at a small width constant

## Goal

`LogDerivBound177 c A B` (`Phase177SharpWidth.lean:392`) is the norm bound
`‖ζ'/ζ s‖ ≤ B·(log(|Im s|+2))^A` on the strip
`1 - c/log(|Im s|+2) ≤ Re s ≤ 2`, `|Im s| ≥ 2`, off the zeros of `ζ`.
Phase 236 proved it for `|Im s| ≥ 3` (`exists_logDerivBound177_largeIm`).
Here the remaining compact range `2 ≤ |Im s| ≤ 3` is closed, so

  `exists_logDerivBound177_smallC238 : ∃ c A B, 0 < c ∧ 0 < B ∧ LogDerivBound177 c A B`

is proved unconditionally, with `c = min cL c₂ 1` (`cL` from Phase 236, `c₂`
the sharp-width constant of Phase 219).

## Statement integrity (why the statement is non-vacuous)

`LogDerivBound177` has no separation hypothesis from the zeros.  For
`c ≤ c₂` the strip *is* zero-free by the sharp width
`SharpWidth173 c₂` (`Phase178PsiRateSharp.lean:93`), so the hypothesis
`ζ s ≠ 0` is automatic and the bound is a genuine statement about `ζ'/ζ`
on a zero-free strip.  (This is exactly the regime in which the
distance-free form is meaningful; Phase 235 documents why it is not
provable for arbitrary `c`.)

## Route (Song–Yao ingredient split, BC + compactness patch)

* **Large height `|Im s| ≥ 3`.**  The landed Borel–Carathéodory bound
  `exists_logDerivBound177_largeIm` (Phase 236), itself the BC-only
  Song–Yao route with the separation from zeros discharged by the sharp
  width, in `log²` form (`A = AL`).
* **Middle height `2 ≤ |Im s| ≤ 3`.**  The compactness patch: the region
  `K = {2 ≤ |Im| ≤ 3, 1 - c/log(|Im|+2) ≤ Re ≤ 2}` is compact, and it is
  zero-free by the sharp width (a zero at height `≥ 2` is excluded from
  the strip at its own height, and a zero at height `< 2` is outside `K`).
  Hence `ζ'/ζ` is continuous on `K` and bounded there by some `M`
  (non-explicit, via `IsCompact.exists_bound_of_continuousOn`).

Why the middle range is not fed into the BC assembly directly: at a point
`s` with `|Im s| ∈ [2,3)` the disc needed by the BC step would have to be
zero-free, which fails for zeros `ρ` with `|Im ρ| ∈ [1/2,2)` and `Re ρ`
close to `1` — for those only the `log²`-width zero-free region
(Phase 200) applies, giving separation `≍ 1/log²`, not the `1/log`
required by `LogDerivBoundDist235`.  The compactness patch avoids the
issue because it never needs a disc around a point off the strip.

The constant `M` (hence `B = max BL M`) is non-explicit, exactly as in
the small-height patch of Song–Yao; `c` and the exponent `A = max AL 0`
are explicit.

No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Metric
open scoped Topology

noncomputable section

/-! ## 1. The compact middle region `2 ≤ |Im s| ≤ 3` -/

/-- The compact middle range of the strip: `2 ≤ |Im s| ≤ 3` and
`1 - c/log(|Im s| + 2) ≤ Re s ≤ 2`. -/
def middleRegion238 (c : ℝ) : Set ℂ :=
  {s : ℂ | 2 ≤ |s.im| ∧ |s.im| ≤ 3 ∧ 1 - c / Real.log (|s.im| + 2) ≤ s.re ∧ s.re ≤ 2}

/-- `log(|Im s| + 2) > 0` (as `|Im s| + 2 ≥ 2 > 1`). -/
theorem log_abs_im_add_two_pos238 (s : ℂ) : 0 < Real.log (|s.im| + 2) :=
  Real.log_pos (by linarith [abs_nonneg s.im])

/-- **The middle region is compact** for `0 ≤ c ≤ 1`: it is closed
(intersection of four closed conditions, the log one being continuous and
non-vanishing on `|Im| + 2 ≥ 2`) and bounded (`|Re| ≤ 2`, `|Im| ≤ 3`). -/
theorem isCompact_middleRegion238 {c : ℝ} (_hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    IsCompact (middleRegion238 c) := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  have him : Continuous fun s : ℂ => |s.im| :=
    continuous_abs.comp Complex.continuous_im
  have hlog : Continuous fun s : ℂ => Real.log (|s.im| + 2) :=
    (him.add continuous_const).log
      (fun s => ne_of_gt (by linarith [abs_nonneg s.im] : (0 : ℝ) < |s.im| + 2))
  have hlogpos : ∀ s : ℂ, 0 < Real.log (|s.im| + 2) := log_abs_im_add_two_pos238
  constructor
  · have h1 : IsClosed {s : ℂ | (2 : ℝ) ≤ |s.im|} := isClosed_le continuous_const him
    have h2 : IsClosed {s : ℂ | |s.im| ≤ (3 : ℝ)} := isClosed_le him continuous_const
    have h3 : IsClosed {s : ℂ | 1 - c / Real.log (|s.im| + 2) ≤ s.re} :=
      isClosed_le
        (continuous_const.sub
          (continuous_const.div hlog (fun s => ne_of_gt (hlogpos s))))
        Complex.continuous_re
    have h4 : IsClosed {s : ℂ | s.re ≤ (2 : ℝ)} :=
      isClosed_le Complex.continuous_re continuous_const
    have h := h1.inter (h2.inter (h3.inter h4))
    convert h using 1
    ext s
    simp only [middleRegion238, Set.mem_ofPred_eq, Set.mem_inter_iff]
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 6)).subset ?_
    intro s hs
    obtain ⟨h2, h3, h4, h5⟩ := hs
    rw [Metric.mem_closedBall, dist_zero_right]
    have hlog2 : Real.log 2 ≤ Real.log (|s.im| + 2) :=
      Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hcd : c / Real.log (|s.im| + 2) ≤ 2 := by
      have hL : 0 < Real.log (|s.im| + 2) := hlogpos s
      have h1 : c / Real.log (|s.im| + 2) ≤ 1 / Real.log (|s.im| + 2) :=
        div_le_div_of_nonneg_right hc1 hL.le
      have h2 : 1 / Real.log (|s.im| + 2) ≤ 1 / Real.log 2 :=
        one_div_le_one_div_of_le hlog2pos hlog2
      have h3 : 1 / Real.log 2 ≤ 2 := by
        rw [div_le_iff₀ hlog2pos]
        nlinarith [Real.log_two_gt_d9]
      linarith
    have hre1 : -1 ≤ s.re := by linarith
    calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      _ ≤ 2 + 3 := by
          have h1 : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith, h5⟩
          linarith
      _ ≤ 6 := by norm_num

/-! ## 2. Zero-freeness and continuity of `ζ'/ζ` on the middle region -/

/-- **The middle region is zero-free** for `c ≤ c₂`, by the sharp width
`SharpWidth173 c₂` (which has no upper bound on `Re s`). -/
theorem riemannZeta_ne_zero_of_middleRegion238 {c c2 : ℝ} (hc : c ≤ c2)
    (hSW : SharpWidth173 c2) {s : ℂ} (hs : s ∈ middleRegion238 c) :
    riemannZeta s ≠ 0 := by
  obtain ⟨h2, -, h4, -⟩ := hs
  exact hSW.2 s h2 (by
    have hL : 0 < Real.log (|s.im| + 2) := log_abs_im_add_two_pos238 s
    have h1 : c / Real.log (|s.im| + 2) ≤ c2 / Real.log (|s.im| + 2) :=
      div_le_div_of_nonneg_right hc hL.le
    linarith)

/-- **`ζ'/ζ` is continuous on the middle region** for `c ≤ c₂`: on the
zero-free region it is the quotient of the analytic functions
`(ζ)'` and `ζ` (`AnalyticAt.deriv`, `AnalyticAt.div`). -/
theorem continuousOn_logDeriv_middleRegion238 {c c2 : ℝ} (hc : c ≤ c2)
    (hSW : SharpWidth173 c2) :
    ContinuousOn (fun s : ℂ => deriv riemannZeta s / riemannZeta s)
      (middleRegion238 c) := by
  apply continuousOn_of_forall_continuousAt
  intro s hs
  have hs1 : s ≠ 1 := by
    intro h
    have h2 := hs.1
    rw [h] at h2
    norm_num at h2
  have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_middleRegion238 hc hSW hs
  have hana : AnalyticAt ℂ riemannZeta s :=
    analyticOn_riemannZeta.analyticOn.analyticAt
      (isOpen_compl_singleton.mem_nhds (by simpa using hs1))
  exact (hana.deriv.div hana hz).continuousAt

/-- **`ζ'/ζ` is bounded on the middle region** for `c ≤ c₂` and
`0 ≤ c ≤ 1`: compactness of the region plus continuity on it
(`IsCompact.exists_bound_of_continuousOn`).  The bound is non-explicit. -/
theorem exists_bound_logDeriv_middleRegion238 {c c2 : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hc : c ≤ c2) (hSW : SharpWidth173 c2) :
    ∃ M : ℝ, ∀ s ∈ middleRegion238 c, ‖deriv riemannZeta s / riemannZeta s‖ ≤ M :=
  (isCompact_middleRegion238 hc0 hc1).exists_bound_of_continuousOn
    (continuousOn_logDeriv_middleRegion238 hc hSW)

/-! ## 3. `LogDerivBound177` unconditionally at a small width -/

/-- **`LogDerivBound177` holds unconditionally at a small width**:
`c = min cL c₂ 1` (the Phase 236 width, the sharp-width constant and `1`),
`A = max AL 0`, `B = max BL M` with `M` the compact middle-range bound.

For `|Im s| ≥ 3` this is `exists_logDerivBound177_largeIm`; for
`2 ≤ |Im s| ≤ 3` the point lies in the compact middle region, where the
bound holds by `exists_bound_logDeriv_middleRegion238`.  Since
`log(|Im s|+2) ≥ 1`, a common exponent `max AL 0 ≥ 0` and a common
constant `max BL M` absorb both pieces. -/
theorem exists_logDerivBound177_smallC238 :
    ∃ c A B : ℝ, 0 < c ∧ 0 < B ∧ LogDerivBound177 c A B := by
  obtain ⟨cL, AL, BL, hcL0, hBL0, hL⟩ := exists_logDerivBound177_largeIm
  obtain ⟨c2, hc20, hSW2⟩ := exists_sharpWidth173_unconditional219
  have hc0 : 0 < min (min cL c2) 1 := lt_min (lt_min hcL0 hc20) (by norm_num)
  have hc1 : min (min cL c2) 1 ≤ 1 := min_le_right _ _
  have hccL : min (min cL c2) 1 ≤ cL := (min_le_left _ _).trans (min_le_left _ _)
  have hcc2 : min (min cL c2) 1 ≤ c2 := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨M, hM⟩ := exists_bound_logDeriv_middleRegion238 hc0.le hc1 hcc2 hSW2
  refine ⟨min (min cL c2) 1, max AL 0, max BL M, hc0,
    lt_of_lt_of_le hBL0 (le_max_left _ _), ?_⟩
  intro s hT hs1 hσlo hσhi hζs
  have hL1 : 1 ≤ Real.log (|s.im| + 2) := one_le_log_abs_add_two235 hT
  have hL0 : 0 < Real.log (|s.im| + 2) := by linarith
  have hpow1 : 1 ≤ (Real.log (|s.im| + 2)) ^ max AL 0 :=
    Real.one_le_rpow hL1 (le_max_right _ _)
  have hBLM0 : 0 ≤ max BL M := le_trans hBL0.le (le_max_left _ _)
  rcases le_or_gt 3 |s.im| with h3 | h3
  · -- large height: Phase 236
    have hstrip : 1 - cL / Real.log (|s.im| + 2) ≤ s.re := by
      have h1 : min (min cL c2) 1 / Real.log (|s.im| + 2)
          ≤ cL / Real.log (|s.im| + 2) :=
        div_le_div_of_nonneg_right hccL hL0.le
      linarith
    have h := hL s h3 hs1 hstrip hσhi hζs
    have h2 : (Real.log (|s.im| + 2)) ^ AL ≤ (Real.log (|s.im| + 2)) ^ max AL 0 :=
      Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
    have h3' : BL * (Real.log (|s.im| + 2)) ^ AL
        ≤ max BL M * (Real.log (|s.im| + 2)) ^ max AL 0 :=
      mul_le_mul (le_max_left _ _) h2 (Real.rpow_nonneg hL0.le AL) hBLM0
    linarith
  · -- middle height: compactness
    have hs : s ∈ middleRegion238 (min (min cL c2) 1) :=
      ⟨hT, le_of_lt h3, hσlo, hσhi⟩
    have h := hM s hs
    have h2 : M ≤ max BL M * (Real.log (|s.im| + 2)) ^ max AL 0 := by
      calc M ≤ max BL M := le_max_right _ _
        _ ≤ max BL M * (Real.log (|s.im| + 2)) ^ max AL 0 :=
            le_mul_of_one_le_right hBLM0 hpow1
    linarith

end

end ProofGen.Erdos479

