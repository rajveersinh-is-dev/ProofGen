module

public import ProofGen.Erdos479.Phase209WideT

/-!
# Erdős Problem 479: Phase 210 — narrow-box, moderate-`K` enclosure at `K = 64`

Region `[1/2, 1] × [1/2, 2]`, boxes of width `1/32` in each variable:

* box a: `σ ∈ [1/2, 17/32]`, `t ∈ [1/2, 17/32]`;
* box b: `σ ∈ [1/2, 17/32]`, `t ∈ [1, 33/32]`;
* box c: `σ ∈ [3/4, 25/32]`, `t ∈ [1/2, 17/32]`.

## The `K = 64` correlated enclosure (validity + width)

`enclosure210 si ti` is the Phase 208 correlated enclosure
`pairBox208` summed over `64` pairs (`n ≤ 128`, log intervals of width
`1/4` from Phase 206/207), plus a tail ball of radius `3/11`
(`‖s‖ ≤ 3/2`, `σ ≥ 1/2`: tail `≤ (3/2)·128^{-1/2}·2 ≤ 3/11`).
`mem_enclosure210` proves it contains `η(s)`, and
`sum_width_pair210_le` bounds the summed pair widths at `K = 64` by
`54·(width si + width ti) + 324` (inherited from Phase 208's
`sum_width_pair208_le` at `K = 512` by monotonicity in `K`); the
constant `324` (the log-interval/Taylor slack in Phase 208's crude
exp-box width bounds) makes this width bound vacuous for positivity,
which is recorded honestly below.

**Why there is no `norm_num` evaluation of the `K = 64` enclosure
lo endpoint.** `logI207 n` for `5 ≤ n ≤ 1024` is
`Classical.choose (exists_logRat_mem206 …)` (Phase207MiddlePrep,
`logI207` definition), hence noncomputable and opaque to the kernel:
`pairBox208`, which is built from `logPair208`/`logI207`, does not
reduce under `norm_num` for `k ≥ 2`. A direct kernel evaluation of
the 64-pair enclosure is therefore impossible with the existing log
table (independently of the cost documented in Phase 207). The
certificates below are instead analytic, through the correlated
integral form of the pair (Phase 208 `etaPair_eq_s_mul_integral208`,
Phase 209 `re_etaPair_ge209_of_bracket`): on each zone in `x` the
bracket `σ·cos(t·log x) + t·sin(t·log x)` is bounded below, the pair
weights `w_k = ∫_{2k+1}^{2k+2} x^{-σ-1} dx` are bounded above/below,
and the `K = 64` tail is bounded by
`norm_dirichletEta_tail_le205`.

For scale, simulating the `pairBox208` interval operations in
floating point with the Phase 206 quarter-grid log cells
(computational evidence only, not part of any proof) gives real-part
enclosure lower endpoints at `K = 64` of approximately `0.266`
(box a), `-0.087` (box b) and `0.254` (box c), before subtracting
the tail bounds `8/55 ≈ 0.145`, `12/55 ≈ 0.218` and `1/24 ≈ 0.042`
resp. — consistent with the analytic outcomes below.

## Certified statements (analytic zone certificates at `K = 64`)

* **Box a** (`eta_box210_a`): `‖η(s)‖ ≥ 1/100`. Zone bounds:
  bracket `≥ 1/2` on `x ≤ 8` (polynomial bounds
  `cos θ ≥ 1 - θ²/2`, `sin θ ≥ θ - θ³/6` with `σ, t ≥ 1/2`,
  `θ ≤ 357/320`), `≥ -3/10` on `x ≤ 64`, `≥ -1/2` on `x ≤ 128`;
  weights `(7/16)·S`, `7/30`, `3/40`, `5/84`; tail `≤ 8/55`.
  The arithmetic gives `Re η(s) ≥ 0.0348… ≥ 1/100`
  (proved constant recorded in `eta_box210_a` via `norm_num` on
  the explicit rational lower bound).
* **Box c** (`eta_box210_c`): `‖η(s)‖ ≥ 1/100`. Zone bounds:
  bracket `≥ 5/8` on `x ≤ 8` (`σ ≥ 3/4`), `≥ -1/5` on `x ≤ 32`,
  `≥ -3/5` on `x ≤ 64`, `≥ -3/4` on `x ≤ 128`; weights `1/3`,
  `7/30`, `3/40`, `5/84`; tail `≤ 1/24` (`128^{-σ} ≤ 1/32` for
  `σ ≥ 3/4`). The arithmetic gives `Re η(s) ≥ 0.0303… ≥ 1/100`.
* **Box b** (`eta_box210_b`): only the negative constant
  `-13/25` is proved: bracket `≥ 1/4` on `x ≤ 8`, but
  `≥ -6/5` (Cauchy bound `|σ cos θ + t sin θ| ≤ ‖s‖ ≤ 6/5`) on
  the later zones, weights as above, tail `≤ 12/55`; the zone
  arithmetic gives `Re η(s) ≥ -0.508…`, recorded as `-13/25 ≤ ‖η(s)‖`.
  No positive lower bound on box b is claimed: for `|t| ≈ 1` the
  bracket reaches `≈ -1.14` already at `x ≈ 64` (Phase 209WideT
  header), which destroys the zone arithmetic at `K = 64` (and at
  `K = 512` with these constants).

Tier achieved: **B** (two of the three boxes certified with
`c = 1/100 ≥ 1/100`; box b negative). Tier A (all three boxes)
is not achieved, for the quantitative reason above.

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Finset MeasureTheory
open scoped Topology Interval

noncomputable section

/-! ## 1. Narrow boxes, the `K = 64` correlated enclosure, and its width -/

/-- σ-box of box a: `[1/2, 17/32]`. -/
def boxS210a : RatInterval := ⟨1 / 2, 17 / 32, by norm_num⟩

/-- t-box of box a: `[1/2, 17/32]`. -/
def boxT210a : RatInterval := ⟨1 / 2, 17 / 32, by norm_num⟩

/-- σ-box of box b: `[1/2, 17/32]`. -/
def boxS210b : RatInterval := ⟨1 / 2, 17 / 32, by norm_num⟩

/-- t-box of box b: `[1, 33/32]`. -/
def boxT210b : RatInterval := ⟨1, 33 / 32, by norm_num⟩

/-- σ-box of box c: `[3/4, 25/32]`. -/
def boxS210c : RatInterval := ⟨3 / 4, 25 / 32, by norm_num⟩

/-- t-box of box c: `[1/2, 17/32]`. -/
def boxT210c : RatInterval := ⟨1 / 2, 17 / 32, by norm_num⟩

theorem boxS210a_lo : ((boxS210a.lo : ℚ) : ℝ) = (1 / 2 : ℝ) := by norm_num [boxS210a]
theorem boxS210a_hi : ((boxS210a.hi : ℚ) : ℝ) = (17 / 32 : ℝ) := by norm_num [boxS210a]
theorem boxT210a_lo : ((boxT210a.lo : ℚ) : ℝ) = (1 / 2 : ℝ) := by norm_num [boxT210a]
theorem boxT210a_hi : ((boxT210a.hi : ℚ) : ℝ) = (17 / 32 : ℝ) := by norm_num [boxT210a]
theorem boxS210b_lo : ((boxS210b.lo : ℚ) : ℝ) = (1 / 2 : ℝ) := by norm_num [boxS210b]
theorem boxS210b_hi : ((boxS210b.hi : ℚ) : ℝ) = (17 / 32 : ℝ) := by norm_num [boxS210b]
theorem boxT210b_lo : ((boxT210b.lo : ℚ) : ℝ) = (1 : ℝ) := by norm_num [boxT210b]
theorem boxT210b_hi : ((boxT210b.hi : ℚ) : ℝ) = (33 / 32 : ℝ) := by norm_num [boxT210b]
theorem boxS210c_lo : ((boxS210c.lo : ℚ) : ℝ) = (3 / 4 : ℝ) := by norm_num [boxS210c]
theorem boxS210c_hi : ((boxS210c.hi : ℚ) : ℝ) = (25 / 32 : ℝ) := by norm_num [boxS210c]
theorem boxT210c_lo : ((boxT210c.lo : ℚ) : ℝ) = (1 / 2 : ℝ) := by norm_num [boxT210c]
theorem boxT210c_hi : ((boxT210c.hi : ℚ) : ℝ) = (17 / 32 : ℝ) := by norm_num [boxT210c]

/-- `128^{-1/2} ≤ 1/11`, since `11 ≤ √128` (as `11² = 121 ≤ 128`). -/
theorem rpow128_neg_half_le210 : (128 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 11 := by
  have hsqrt : (11 : ℝ) ≤ Real.sqrt 128 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hpos : (0 : ℝ) < Real.sqrt 128 := Real.sqrt_pos.mpr (by norm_num)
  rw [show (-(1 / 2 : ℝ)) = -(1 / 2) by ring, Real.rpow_neg (by norm_num),
    ← Real.sqrt_eq_rpow, one_div]
  exact (inv_le_inv₀ hpos (by norm_num)).mpr hsqrt

/-- **Tail at `K = 64`:** for `1/2 ≤ Re s` and `‖s‖ ≤ 3/2`, the tail is
`≤ 3/11`, since `(128)^{-Re s} ≤ 128^{-1/2} ≤ 1/11` and `1/Re s ≤ 2`. -/
theorem tail_le210_64 {s : ℂ} (hσ : (1 / 2 : ℝ) ≤ s.re) (hnorm : ‖s‖ ≤ 3 / 2) :
    ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ (3 / 11 : ℝ) := by
  have hs0 : (0 : ℝ) < s.re := by linarith
  have htail := norm_dirichletEta_tail_le205 s hσ (K := 64) (by norm_num)
  rw [show (2 * (64 : ℕ) : ℝ) = 128 by norm_num] at htail
  refine htail.trans ?_
  have hpow : (128 : ℝ) ^ (-s.re) ≤ 1 / 11 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans
      rpow128_neg_half_le210
  have hinv : 1 / s.re ≤ 2 := by
    rw [div_le_iff₀ hs0]
    linarith
  calc ‖s‖ * (128 : ℝ) ^ (-s.re) / s.re
      = ‖s‖ * ((128 : ℝ) ^ (-s.re) * (1 / s.re)) := by ring
    _ ≤ (3 / 2) * ((1 / 11) * 2) := by
        have h2 : (128 : ℝ) ^ (-s.re) * (1 / s.re) ≤ (1 / 11) * 2 :=
          mul_le_mul hpow hinv (by positivity) (by norm_num)
        exact mul_le_mul hnorm h2 (by positivity) (by norm_num)
    _ = 3 / 11 := by norm_num

/-- The tail ball `[-3/11, 3/11]` for the `K = 64` enclosure. -/
def tailBall210 : RatInterval := ⟨-3 / 11, 3 / 11, by norm_num⟩

/-- Membership in the tail ball from an absolute-value bound. -/
theorem mem_tailBall210 {x : ℝ} (h : |x| ≤ (3 / 11 : ℝ)) : tailBall210.Mem x := by
  have h2 := abs_le.mp h
  have hlo : ((tailBall210.lo : ℚ) : ℝ) = -(3 / 11) := by norm_num [tailBall210]
  have hhi : ((tailBall210.hi : ℚ) : ℝ) = (3 / 11) := by norm_num [tailBall210]
  constructor
  · rw [hlo]; exact h2.1
  · rw [hhi]; exact h2.2

/-- **The `K = 64` correlated eta enclosure:** the Phase 208
correlated partial sum over `64` pairs plus the `3/11` tail ball. -/
def enclosure210 (si ti : RatInterval) : RatInterval × RatInterval :=
  ((etaPartialReal208P si ti 64).add tailBall210,
    (etaPartialIm208P si ti 64).add tailBall210)

/-- **Membership for the `K = 64` correlated enclosure:** for
`1/2 ≤ si.lo`, `s ∈ si × ti` and `‖s‖ ≤ 3/2`, `enclosure210 si ti`
contains `η(s)`. -/
theorem mem_enclosure210 (si ti : RatInterval) (h1 : (1 / 2 : ℚ) ≤ si.lo)
    (s : ℂ) (hσ : si.Mem s.re) (ht : ti.Mem s.im) (hnorm : ‖s‖ ≤ 3 / 2) :
    (enclosure210 si ti).1.Mem (dirichletEta s).re ∧
      (enclosure210 si ti).2.Mem (dirichletEta s).im := by
  have hσ1 : (1 / 2 : ℝ) ≤ s.re := by
    have h2 : ((1 / 2 : ℚ) : ℝ) ≤ ((si.lo : ℚ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith [hσ.1, h2]
  have hpart := mem_etaPartial208P si ti h1 s hσ ht 64 (by norm_num)
  have htail := tail_le210_64 hσ1 hnorm
  have hballre : tailBall210.Mem
      (dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k).re :=
    mem_tailBall210 ((Complex.abs_re_le_norm _).trans htail)
  have hballim : tailBall210.Mem
      (dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k).im :=
    mem_tailBall210 ((Complex.abs_im_le_norm _).trans htail)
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

/-- **Width analysis at `K = 64`:** the summed correlated pair widths
over `64` pairs are at most `54·(width si + width ti) + 324` in the
regime `si ⊆ [1/2, 1]`, `ti ⊆ [-1, 1]`, by monotonicity in `K` from
Phase 208's `sum_width_pair208_le`. The additive constant `324`
(the log-width/Taylor slack of Phase 208's crude exp-box bounds)
dominates for narrow boxes, so this analytic width bound alone
certifies no positivity; see the header. -/
theorem sum_width_pair210_le {si ti : RatInterval}
    (hσlo : (1 / 2 : ℚ) ≤ si.lo) (hσhi : si.hi ≤ 1)
    (htlo : (-1 : ℚ) ≤ ti.lo) (hthi : ti.hi ≤ 1) :
    (∑ k ∈ Finset.range 64,
        ((pairBox208 si ti k).1.widthR208 + (pairBox208 si ti k).2.widthR208)) ≤
      54 * (si.widthR208 + ti.widthR208) + 324 := by
  have hsub : (∑ k ∈ Finset.range 64,
        ((pairBox208 si ti k).1.widthR208 + (pairBox208 si ti k).2.widthR208)) ≤
      ∑ k ∈ Finset.range 512,
        ((pairBox208 si ti k).1.widthR208 + (pairBox208 si ti k).2.widthR208) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    · intro x _ _
      exact add_nonneg (RatInterval.widthR208_nonneg _) (RatInterval.widthR208_nonneg _)
  exact hsub.trans (sum_width_pair208_le hσlo hσhi htlo hthi)

/-! ## 2. Elementary bounds: norms, `128` powers, tails, and pair weights -/

/-- `‖s‖ ≤ 4/5` on box a (`σ, |t| ≤ 17/32`). -/
theorem norm_le210_a {s : ℂ} (hσ1 : (1 / 2 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 17 / 32)
    (ht : |s.im| ≤ 17 / 32) : ‖s‖ ≤ 4 / 5 := by
  have hre2 : s.re ^ 2 ≤ (17 / 32) ^ 2 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 17 / 32 - s.re by linarith)
      (show (0 : ℝ) ≤ 17 / 32 + s.re by linarith)]
  have him2 : s.im ^ 2 ≤ (17 / 32) ^ 2 := by
    have h := abs_le.mp ht
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 17 / 32 - s.im by linarith)
      (show (0 : ℝ) ≤ 17 / 32 + s.im by linarith)]
  have hsq : ‖s‖ ^ 2 ≤ (4 / 5) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [hre2, him2]
  nlinarith [norm_nonneg s]

/-- `‖s‖ ≤ 6/5` on box b (`σ ≤ 17/32`, `|t| ≤ 33/32`). -/
theorem norm_le210_b {s : ℂ} (hσ1 : (1 / 2 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 17 / 32)
    (ht : |s.im| ≤ 33 / 32) : ‖s‖ ≤ 6 / 5 := by
  have hre2 : s.re ^ 2 ≤ (17 / 32) ^ 2 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 17 / 32 - s.re by linarith)
      (show (0 : ℝ) ≤ 17 / 32 + s.re by linarith)]
  have him2 : s.im ^ 2 ≤ (33 / 32) ^ 2 := by
    have h := abs_le.mp ht
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 33 / 32 - s.im by linarith)
      (show (0 : ℝ) ≤ 33 / 32 + s.im by linarith)]
  have hsq : ‖s‖ ^ 2 ≤ (6 / 5) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [hre2, him2]
  nlinarith [norm_nonneg s]

/-- `‖s‖ ≤ 1` on box c (`σ ≤ 25/32`, `|t| ≤ 17/32`). -/
theorem norm_le210_c {s : ℂ} (hσ1 : (3 / 4 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 25 / 32)
    (ht : |s.im| ≤ 17 / 32) : ‖s‖ ≤ 1 := by
  have hre2 : s.re ^ 2 ≤ (25 / 32) ^ 2 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 25 / 32 - s.re by linarith)
      (show (0 : ℝ) ≤ 25 / 32 + s.re by linarith)]
  have him2 : s.im ^ 2 ≤ (17 / 32) ^ 2 := by
    have h := abs_le.mp ht
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 17 / 32 - s.im by linarith)
      (show (0 : ℝ) ≤ 17 / 32 + s.im by linarith)]
  have hsq : ‖s‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [hre2, him2]
  nlinarith [norm_nonneg s]

/-- **`128^{-3/4} ≤ 1/32`:** raise both sides to the 4th power;
`32^4 = 1048576 ≤ 2097152 = 128^3` exactly. -/
theorem rpow128_neg_three_fourths_le210 :
    (128 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 / 32 := by
  have hpow : ((128 : ℝ) ^ (-(3 / 4 : ℝ))) ^ 4 ≤ (1 / 32 : ℝ) ^ 4 := by
    have eL : ((128 : ℝ) ^ (-(3 / 4 : ℝ))) ^ 4 = ((128 : ℝ) ^ 3)⁻¹ := by
      rw [← Real.rpow_natCast ((128 : ℝ) ^ (-(3 / 4 : ℝ))) 4,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 128),
        show (-(3 / 4 : ℝ)) * ((4 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) by
          push_cast
          norm_num,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 128), Real.rpow_natCast]
    have eR : (1 / 32 : ℝ) ^ 4 = ((32 : ℝ) ^ 4)⁻¹ := by
      rw [one_div, inv_pow]
    rw [eL, eR]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by norm_num)
  exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _)
    (by norm_num) (by norm_num)).mp hpow

/-- Tail at `K = 64` on box a: `≤ 8/55`. -/
theorem tail_le210_64_a {s : ℂ} (hσ1 : (1 / 2 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 17 / 32)
    (ht : |s.im| ≤ 17 / 32) :
    ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ (8 / 55 : ℝ) := by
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
  have hnorm := norm_le210_a hσ1 hσ2 ht
  calc ‖s‖ * (128 : ℝ) ^ (-s.re) / s.re
      = ‖s‖ * ((128 : ℝ) ^ (-s.re) * (1 / s.re)) := by ring
    _ ≤ (4 / 5) * ((1 / 11) * 2) :=
        mul_le_mul hnorm
          (mul_le_mul hpow hinv (by positivity) (by norm_num))
          (by positivity) (by norm_num)
    _ = 8 / 55 := by norm_num

/-- Tail at `K = 64` on box b: `≤ 12/55`. -/
theorem tail_le210_64_b {s : ℂ} (hσ1 : (1 / 2 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 17 / 32)
    (ht : |s.im| ≤ 33 / 32) :
    ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ (12 / 55 : ℝ) := by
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
  have hnorm := norm_le210_b hσ1 hσ2 ht
  calc ‖s‖ * (128 : ℝ) ^ (-s.re) / s.re
      = ‖s‖ * ((128 : ℝ) ^ (-s.re) * (1 / s.re)) := by ring
    _ ≤ (6 / 5) * ((1 / 11) * 2) :=
        mul_le_mul hnorm
          (mul_le_mul hpow hinv (by positivity) (by norm_num))
          (by positivity) (by norm_num)
    _ = 12 / 55 := by norm_num

/-- Tail at `K = 64` on box c: `≤ 1/24`, using `128^{-σ} ≤ 1/32`
for `σ ≥ 3/4`. -/
theorem tail_le210_64_c {s : ℂ} (hσ1 : (3 / 4 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 25 / 32)
    (ht : |s.im| ≤ 17 / 32) :
    ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ (1 / 24 : ℝ) := by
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
  have hnorm := norm_le210_c hσ1 hσ2 ht
  calc ‖s‖ * (128 : ℝ) ^ (-s.re) / s.re
      = ‖s‖ * ((128 : ℝ) ^ (-s.re) * (1 / s.re)) := by ring
    _ ≤ 1 * ((1 / 32) * (4 / 3)) :=
        mul_le_mul hnorm
          (mul_le_mul hpow hinv (by positivity) (by norm_num))
          (by positivity) (by norm_num)
    _ = 1 / 24 := by norm_num

/-- `log x ≤ 7/2` for `0 < x ≤ 32`. -/
theorem log_le_32_210 {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 32) :
    Real.log x ≤ 7 / 2 := by
  refine (Real.log_le_log hx0 hx).trans ?_
  have h := log_pow_two_le209 5
  norm_num at h ⊢
  linarith [h]

theorem rpow_neg_half_31_ge210L : (1 / 6 : ℝ) ≤ (31 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have h := sqrt_inv_ge209 (x := 31) (r := 6) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  linarith [h]

theorem rpow_neg_half_31_le210L : (31 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 5 := by
  have h := inv_sqrt_le209 (x := 31) (r := 5) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  linarith [h]

/-- Zone 2a weight sum (`k = 4..15`): `≤ 7/30`. -/
theorem sum_pairWeight_zone2a_le210 {σ : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ) :
    ∑ j ∈ Finset.range 12, pairWeight209 σ (4 + j) ≤ 7 / 30 := by
  have h := sum_pairWeight_zone_le209 hσ1 12 4 (by norm_num)
  norm_num at h
  linarith [h, rpow_neg_half_7_le209, rpow_neg_half_31_ge210L]

/-- Zone 2b weight sum (`k = 16..31`): `≤ 3/40`. -/
theorem sum_pairWeight_zone2b_le210 {σ : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ) :
    ∑ j ∈ Finset.range 16, pairWeight209 σ (16 + j) ≤ 3 / 40 := by
  have h := sum_pairWeight_zone_le209 hσ1 16 16 (by norm_num)
  norm_num at h
  linarith [h, rpow_neg_half_31_le210L, rpow_neg_half_63_ge209]

/-- **Endpoint lower bound for the pair weight:** for `0 < σ ≤ 1`,
`w_k ≥ (2k+2)^{-2}`, since `w_k = ∫_{2k+1}^{2k+2} x^{-σ-1} dx` and the
integrand is at least its right-endpoint value `(2k+2)^{-σ-1} ≥ (2k+2)^{-2}`
over an interval of length `1`. -/
theorem pairWeight210_ge_endpoint {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (k : ℕ) :
    (((2 * k + 2 : ℕ)) : ℝ) ^ (-(2 : ℝ)) ≤ pairWeight209 σ k := by
  set a : ℝ := (((2 * k + 1 : ℕ)) : ℝ) with ha_def
  have ha1 : (1 : ℝ) ≤ a := by
    rw [ha_def]
    exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
  have hb : (((2 * k + 2 : ℕ)) : ℝ) = a + 1 := by
    rw [ha_def]
    push_cast
    ring
  have hmem : (0 : ℝ) ∉ Set.uIcc a (a + 1) := by
    rw [Set.uIcc_of_le (by linarith)]
    intro h
    linarith [h.1, ha1]
  have hint : IntervalIntegrable (fun x : ℝ => x ^ (-σ - 1)) volume a (a + 1) :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr hmem)
  have hweight : pairWeight209 σ k =
      ∫ x in a..(a + 1), x ^ (-σ - 1) := by
    rw [pairWeight209_eq_integral hσ0 k, ← ha_def]
  have hmono : ∫ _x in a..(a + 1), (a + 1) ^ (-σ - 1) ≤
      ∫ x in a..(a + 1), x ^ (-σ - 1) := by
    apply intervalIntegral.integral_mono_on (by linarith)
      intervalIntegrable_const hint
    intro x hx
    have hx0 : (0 : ℝ) < x := by linarith [hx.1, ha1]
    exact rpow_le_rpow_of_nonpos205 hx0 hx.2 (by linarith [hσ0])
  have hconst : ∫ _x in a..(a + 1), (a + 1) ^ (-σ - 1) = (a + 1) ^ (-σ - 1) := by
    rw [intervalIntegral.integral_const]
    simp
  rw [hconst] at hmono
  have hpow : (a + 1) ^ (-(2 : ℝ)) ≤ (a + 1) ^ (-σ - 1) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [ha1]) (by linarith)
  rw [hweight, hb]
  linarith [hmono, hpow]

/-- **Zone 1 weight sum lower bound for `σ ≤ 1`:** `1/3 ≤ Σ_{k<4} w_k`,
from `w_k ≥ (2k+2)^{-2}` and `1/4 + 1/16 + 1/36 + 1/64 ≥ 1/3`. -/
theorem sum_pairWeight_zone1_ge210 {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    (1 / 3 : ℝ) ≤ ∑ k ∈ Finset.range 4, pairWeight209 σ k := by
  have hk0 := pairWeight210_ge_endpoint hσ0 hσ1 0
  have hk1 := pairWeight210_ge_endpoint hσ0 hσ1 1
  have hk2 := pairWeight210_ge_endpoint hσ0 hσ1 2
  have hk3 := pairWeight210_ge_endpoint hσ0 hσ1 3
  have e0 : (((2 * 0 + 2 : ℕ)) : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
    rw [show (-(2 : ℝ)) = -(((2 : ℕ)) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  have e1 : (((2 * 1 + 2 : ℕ)) : ℝ) ^ (-(2 : ℝ)) = 1 / 16 := by
    rw [show (-(2 : ℝ)) = -(((2 : ℕ)) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  have e2 : (((2 * 2 + 2 : ℕ)) : ℝ) ^ (-(2 : ℝ)) = 1 / 36 := by
    rw [show (-(2 : ℝ)) = -(((2 : ℕ)) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  have e3 : (((2 * 3 + 2 : ℕ)) : ℝ) ^ (-(2 : ℝ)) = 1 / 64 := by
    rw [show (-(2 : ℝ)) = -(((2 : ℕ)) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  rw [e0] at hk0
  rw [e1] at hk1
  rw [e2] at hk2
  rw [e3] at hk3
  have hsum : ∑ k ∈ Finset.range 4, pairWeight209 σ k =
      pairWeight209 σ 0 + pairWeight209 σ 1 + pairWeight209 σ 2 + pairWeight209 σ 3 := by
    norm_num [Finset.sum_range_succ]
  rw [hsum]
  linarith [hk0, hk1, hk2, hk3]

/-! ## 3. Bracket lower bounds on the narrow boxes -/

/-- **Generic bracket bound from cos/sin lower bounds:** if
`cos θ ≥ c₀ ≤ 0`, `sin θ ≥ s₀ ≥ 0`, `0 ≤ σ ≤ σmax` and `t ≥ tmin ≥ 0`,
then `σmax·c₀ + tmin·s₀ ≤ σ·cos θ + t·sin θ`. -/
theorem bracket210_of_cos_sin {σ t θ c0 s0 σmax tmin : ℝ}
    (hσ0 : 0 ≤ σ) (hσmax : σ ≤ σmax) (ht0 : 0 ≤ t) (htmin : tmin ≤ t)
    (hcos : c0 ≤ Real.cos θ) (hsin : s0 ≤ Real.sin θ)
    (hc0 : c0 ≤ 0) (hs0 : 0 ≤ s0) :
    σmax * c0 + tmin * s0 ≤ σ * Real.cos θ + t * Real.sin θ := by
  have h1 : σ * c0 ≤ σ * Real.cos θ := mul_le_mul_of_nonneg_left hcos hσ0
  have h2 : σmax * c0 ≤ σ * c0 := mul_le_mul_of_nonpos_right hσmax hc0
  have h3 : tmin * s0 ≤ t * Real.sin θ :=
    (mul_le_mul_of_nonneg_right htmin hs0).trans (mul_le_mul_of_nonneg_left hsin ht0)
  linarith [h1, h2, h3]

/-- `sin θ ≥ 4/5` on `[24/25, 21/20]`, since the polynomial
`θ - θ³/6` is increasing there and equals `≈0.813` at `24/25`. -/
theorem sin_ge210_u {θ : ℝ} (h1 : (24 / 25 : ℝ) ≤ θ) (h2 : θ ≤ 21 / 20) :
    (4 / 5 : ℝ) ≤ Real.sin θ := by
  have hpoly : (4 / 5 : ℝ) ≤ θ - θ ^ 3 / 6 := by
    have hfac : (0 : ℝ) ≤ 1 - (θ ^ 2 + (24 / 25) * θ + (24 / 25) ^ 2) / 6 := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ θ + 24 / 25 by linarith)
        (show (0 : ℝ) ≤ 21 / 20 - θ by linarith), h1, h2]
    have hprod : (0 : ℝ) ≤ (θ - 24 / 25) *
        (1 - (θ ^ 2 + (24 / 25) * θ + (24 / 25) ^ 2) / 6) :=
      mul_nonneg (by linarith) hfac
    nlinarith [hprod]
  exact hpoly.trans (Real.sin_ge_sub_cube (by linarith))

/-- **Polynomial bracket bound on zone 1:** for `σ ≥ σ0 ≥ 0`, `t ≥ t0 ≥ 0`,
`t ≤ 17/32` and `1 ≤ x ≤ 8` (so `θ = t·log x ≤ 357/320`),
`σ0·(1 - θ²/2) + t0·(θ - θ³/6) ≤ σ·cos θ + t·sin θ`, from
`cos θ ≥ 1 - θ²/2` and `sin θ ≥ θ - θ³/6` with both polynomial factors
nonnegative on the range. -/
theorem bracket210_ge_poly {σ t x σ0 t0 : ℝ}
    (hσ00 : 0 ≤ σ0) (hσ : σ0 ≤ σ) (ht00 : 0 ≤ t0) (ht : t0 ≤ t)
    (htT : t ≤ 17 / 32) (hx1 : (1 : ℝ) ≤ x) (hx8 : x ≤ 8) :
    σ0 * (1 - (t * Real.log x) ^ 2 / 2) + t0 * ((t * Real.log x) - (t * Real.log x) ^ 3 / 6) ≤
      σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hL0 : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx1
  have hL : Real.log x ≤ 21 / 10 := log_le_eight209 hx0 hx8
  have hθ0 : (0 : ℝ) ≤ t * Real.log x :=
    mul_nonneg ((ht00.trans ht)) hL0
  have hθmax : t * Real.log x ≤ 357 / 320 := by
    have h := mul_le_mul htT hL hL0 (by norm_num)
    norm_num at h ⊢
    linarith [h]
  have hθ2 : (t * Real.log x) ^ 2 ≤ (357 / 320) ^ 2 :=
    pow_le_pow_left₀ hθ0 hθmax 2
  norm_num at hθ2
  have hcosfactor : (0 : ℝ) ≤ 1 - (t * Real.log x) ^ 2 / 2 := by linarith [hθ2]
  have hpolyfactor : (0 : ℝ) ≤ (t * Real.log x) - (t * Real.log x) ^ 3 / 6 := by
    have hprod : (0 : ℝ) ≤ (t * Real.log x) * (1 - (t * Real.log x) ^ 2 / 6) :=
      mul_nonneg hθ0 (by linarith [hθ2])
    have e : (t * Real.log x) - (t * Real.log x) ^ 3 / 6 =
        (t * Real.log x) * (1 - (t * Real.log x) ^ 2 / 6) := by ring
    rw [e]
    exact hprod
  have hσpart : σ0 * (1 - (t * Real.log x) ^ 2 / 2) ≤
      σ * Real.cos (t * Real.log x) :=
    (mul_le_mul_of_nonneg_right hσ hcosfactor).trans
      (mul_le_mul_of_nonneg_left Real.one_sub_sq_div_two_le_cos (hσ00.trans hσ))
  have htpart : t0 * ((t * Real.log x) - (t * Real.log x) ^ 3 / 6) ≤
      t * Real.sin (t * Real.log x) :=
    (mul_le_mul_of_nonneg_right ht hpolyfactor).trans
      (mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube hθ0) (ht00.trans ht))
  linarith [hσpart, htpart]

/-- **Zone 1 bracket bound, box a:** `σ, t ∈ [1/2, 17/32]`, `1 ≤ x ≤ 8`:
bracket `≥ 1/2`, since with `θ ≤ 357/320`,
`(1/2)(1 - θ²/2) + (1/2)(θ - θ³/6) ≥ 1/2` (i.e.
`θ - θ²/2 - θ³/6 ≥ 0`). -/
theorem bracket210_zone1_a {σ t x : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ)
    (ht1 : (1 / 2 : ℝ) ≤ t) (ht2 : t ≤ 17 / 32) (hx1 : (1 : ℝ) ≤ x) (hx8 : x ≤ 8) :
    (1 / 2 : ℝ) ≤ σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x) := by
  have h := bracket210_ge_poly (σ0 := (1 / 2 : ℝ)) (t0 := (1 / 2 : ℝ))
    (by norm_num) hσ1 (by norm_num) ht1 ht2 hx1 hx8
  have hx0 : (0 : ℝ) < x := by linarith
  have hL0 : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx1
  have hL : Real.log x ≤ 21 / 10 := log_le_eight209 hx0 hx8
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hθ0 : (0 : ℝ) ≤ t * Real.log x := mul_nonneg ht0 hL0
  have hθmax : t * Real.log x ≤ 357 / 320 := by
    have hh := mul_le_mul ht2 hL hL0 (by norm_num)
    norm_num at hh ⊢
    linarith [hh]
  have hnum : (1 / 2 : ℝ) ≤ (1 / 2) * (1 - (t * Real.log x) ^ 2 / 2) +
      (1 / 2) * ((t * Real.log x) - (t * Real.log x) ^ 3 / 6) := by
    nlinarith [mul_nonneg hθ0 (show (0 : ℝ) ≤ 357 / 320 - t * Real.log x by linarith),
      mul_nonneg (sq_nonneg (t * Real.log x))
        (show (0 : ℝ) ≤ 357 / 320 - t * Real.log x by linarith), hθ0, hθmax]
  linarith [h, hnum]

/-- **Zone 1 bracket bound, box c:** `σ ∈ [3/4, 25/32]`, `t ∈ [1/2, 17/32]`,
`1 ≤ x ≤ 8`: bracket `≥ 5/8`, since with `θ ≤ 357/320`,
`(3/4)(1 - θ²/2) + (1/2)(θ - θ³/6) ≥ 5/8`. -/
theorem bracket210_zone1_c {σ t x : ℝ} (hσ1 : (3 / 4 : ℝ) ≤ σ)
    (ht1 : (1 / 2 : ℝ) ≤ t) (ht2 : t ≤ 17 / 32) (hx1 : (1 : ℝ) ≤ x) (hx8 : x ≤ 8) :
    (5 / 8 : ℝ) ≤ σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x) := by
  have h := bracket210_ge_poly (σ0 := (3 / 4 : ℝ)) (t0 := (1 / 2 : ℝ))
    (by norm_num) hσ1 (by norm_num) ht1 ht2 hx1 hx8
  have hx0 : (0 : ℝ) < x := by linarith
  have hL0 : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx1
  have hL : Real.log x ≤ 21 / 10 := log_le_eight209 hx0 hx8
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hθ0 : (0 : ℝ) ≤ t * Real.log x := mul_nonneg ht0 hL0
  have hθmax : t * Real.log x ≤ 357 / 320 := by
    have hh := mul_le_mul ht2 hL hL0 (by norm_num)
    norm_num at hh ⊢
    linarith [hh]
  have hnum : (5 / 8 : ℝ) ≤ (3 / 4) * (1 - (t * Real.log x) ^ 2 / 2) +
      (1 / 2) * ((t * Real.log x) - (t * Real.log x) ^ 3 / 6) := by
    nlinarith [mul_nonneg hθ0 (show (0 : ℝ) ≤ 357 / 320 - t * Real.log x by linarith),
      mul_nonneg (sq_nonneg (t * Real.log x))
        (show (0 : ℝ) ≤ 357 / 320 - t * Real.log x by linarith), hθ0, hθmax]
  linarith [h, hnum]

/-- **Zone 2 bracket bound, box a:** `σ, t ∈ [1/2, 17/32]`, `1 ≤ x ≤ 64`:
bracket `≥ -3/10` (`θ ≤ 357/160`; worst case `θ ∈ [21/10, 49/20]` gives
`-17/32 + 1/4 = -9/32 ≥ -3/10`). -/
theorem bracket210_zone2_a {σ t x : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ)
    (hσ2 : σ ≤ 17 / 32) (ht1 : (1 / 2 : ℝ) ≤ t) (ht2 : t ≤ 17 / 32)
    (hx1 : (1 : ℝ) ≤ x) (hx64 : x ≤ 64) :
    (-3 / 10 : ℝ) ≤ σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hL0 : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx1
  have hL : Real.log x ≤ 21 / 5 := log_le_sixtyfour209 hx0 hx64
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hσ0 : (0 : ℝ) ≤ σ := by linarith
  have hθ0 : (0 : ℝ) ≤ t * Real.log x := mul_nonneg ht0 hL0
  have hθmax : t * Real.log x ≤ 357 / 160 := by
    have h := mul_le_mul ht2 hL hL0 (by norm_num)
    norm_num at h ⊢
    linarith [h]
  rcases le_or_gt (t * Real.log x) 1 with hθ | hθ
  · have h := bracket_ge209_small hσ1 ht0 hL0 hθ
    linarith [h]
  · rcases le_or_gt (t * Real.log x) (3 / 2) with hθ2 | hθ2
    · have hcos : (-1 / 8 : ℝ) ≤ Real.cos (t * Real.log x) := by
        have h := Real.one_sub_sq_div_two_le_cos (x := t * Real.log x)
        have hθ2' : (t * Real.log x) ^ 2 ≤ (3 / 2) ^ 2 :=
          pow_le_pow_left₀ hθ0 hθ2 2
        nlinarith [h, hθ2']
      have hB := bracket210_of_cos_sin (σmax := (17 / 32 : ℝ)) (tmin := (1 / 2 : ℝ))
        hσ0 hσ2 ht0 ht1 hcos (sin_ge209_a hθ.le hθ2) (by norm_num) (by norm_num)
      have hnum : (-3 / 10 : ℝ) ≤ (17 / 32) * (-1 / 8) + (1 / 2) * (5 / 6) := by norm_num
      linarith [hB, hnum]
    · rcases le_or_gt (t * Real.log x) (9 / 5) with hθ3 | hθ3
      · have hcos : (-31 / 50 : ℝ) ≤ Real.cos (t * Real.log x) := by
          have h := Real.one_sub_sq_div_two_le_cos (x := t * Real.log x)
          have hθ2' : (t * Real.log x) ^ 2 ≤ (9 / 5) ^ 2 :=
            pow_le_pow_left₀ hθ0 hθ3 2
          nlinarith [h, hθ2']
        have hB := bracket210_of_cos_sin (σmax := (17 / 32 : ℝ)) (tmin := (1 / 2 : ℝ))
          hσ0 hσ2 ht0 ht1 hcos (sin_ge209_b hθ2.le hθ3) (by norm_num) (by norm_num)
        have hnum : (-3 / 10 : ℝ) ≤ (17 / 32) * (-31 / 50) + (1 / 2) * (4 / 5) := by norm_num
        linarith [hB, hnum]
      · rcases le_or_gt (t * Real.log x) (21 / 10) with hθ4 | hθ4
        · have hB := bracket210_of_cos_sin (σmax := (17 / 32 : ℝ)) (tmin := (1 / 2 : ℝ))
            hσ0 hσ2 ht0 ht1 (cos_ge209_c hθ3.le hθ4) (sin_ge209_c hθ3.le hθ4)
            (by norm_num) (by norm_num)
          have hnum : (-3 / 10 : ℝ) ≤ (17 / 32) * (-17 / 20) + (1 / 2) * (3 / 4) := by norm_num
          linarith [hB, hnum]
        · have hB := bracket210_of_cos_sin (σmax := (17 / 32 : ℝ)) (tmin := (1 / 2 : ℝ))
            hσ0 hσ2 ht0 ht1 (Real.neg_one_le_cos _) (sin_ge209_d hθ4.le (by linarith [hθmax]))
            (by norm_num) (by norm_num)
          have hnum : (-3 / 10 : ℝ) ≤ (17 / 32) * (-1) + (1 / 2) * (1 / 2) := by norm_num
          linarith [hB, hnum]

/-- **Zone 3 bracket bound, box a:** `σ, t ∈ [1/2, 17/32]`, `1 ≤ x ≤ 128`:
bracket `≥ -1/2` (`θ ≤ 833/320`; worst case `θ ∈ [49/20, 14/5]` gives
`-17/32 + 3/40 = -29/64 ≥ -1/2`). -/
theorem bracket210_zone3_a {σ t x : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ)
    (hσ2 : σ ≤ 17 / 32) (ht1 : (1 / 2 : ℝ) ≤ t) (ht2 : t ≤ 17 / 32)
    (hx1 : (1 : ℝ) ≤ x) (hx128 : x ≤ 128) :
    (-1 / 2 : ℝ) ≤ σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hL0 : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx1
  have hL : Real.log x ≤ 49 / 10 := log_le_128209 hx0 hx128
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hσ0 : (0 : ℝ) ≤ σ := by linarith
  have hθ0 : (0 : ℝ) ≤ t * Real.log x := mul_nonneg ht0 hL0
  have hθmax : t * Real.log x ≤ 833 / 320 := by
    have h := mul_le_mul ht2 hL hL0 (by norm_num)
    norm_num at h ⊢
    linarith [h]
  rcases le_or_gt (t * Real.log x) 1 with hθ | hθ
  · have h := bracket_ge209_small hσ1 ht0 hL0 hθ
    linarith [h]
  · rcases le_or_gt (t * Real.log x) (3 / 2) with hθ2 | hθ2
    · have hcos : (-1 / 8 : ℝ) ≤ Real.cos (t * Real.log x) := by
        have h := Real.one_sub_sq_div_two_le_cos (x := t * Real.log x)
        have hθ2' : (t * Real.log x) ^ 2 ≤ (3 / 2) ^ 2 :=
          pow_le_pow_left₀ hθ0 hθ2 2
        nlinarith [h, hθ2']
      have hB := bracket210_of_cos_sin (σmax := (17 / 32 : ℝ)) (tmin := (1 / 2 : ℝ))
        hσ0 hσ2 ht0 ht1 hcos (sin_ge209_a hθ.le hθ2) (by norm_num) (by norm_num)
      have hnum : (-1 / 2 : ℝ) ≤ (17 / 32) * (-1 / 8) + (1 / 2) * (5 / 6) := by norm_num
      linarith [hB, hnum]
    · rcases le_or_gt (t * Real.log x) (9 / 5) with hθ3 | hθ3
      · have hcos : (-31 / 50 : ℝ) ≤ Real.cos (t * Real.log x) := by
          have h := Real.one_sub_sq_div_two_le_cos (x := t * Real.log x)
          have hθ2' : (t * Real.log x) ^ 2 ≤ (9 / 5) ^ 2 :=
            pow_le_pow_left₀ hθ0 hθ3 2
          nlinarith [h, hθ2']
        have hB := bracket210_of_cos_sin (σmax := (17 / 32 : ℝ)) (tmin := (1 / 2 : ℝ))
          hσ0 hσ2 ht0 ht1 hcos (sin_ge209_b hθ2.le hθ3) (by norm_num) (by norm_num)
        have hnum : (-1 / 2 : ℝ) ≤ (17 / 32) * (-31 / 50) + (1 / 2) * (4 / 5) := by norm_num
        linarith [hB, hnum]
      · rcases le_or_gt (t * Real.log x) (21 / 10) with hθ4 | hθ4
        · have hB := bracket210_of_cos_sin (σmax := (17 / 32 : ℝ)) (tmin := (1 / 2 : ℝ))
            hσ0 hσ2 ht0 ht1 (cos_ge209_c hθ3.le hθ4) (sin_ge209_c hθ3.le hθ4)
            (by norm_num) (by norm_num)
          have hnum : (-1 / 2 : ℝ) ≤ (17 / 32) * (-17 / 20) + (1 / 2) * (3 / 4) := by norm_num
          linarith [hB, hnum]
        · rcases le_or_gt (t * Real.log x) (49 / 20) with hθ5 | hθ5
          · have hB := bracket210_of_cos_sin (σmax := (17 / 32 : ℝ)) (tmin := (1 / 2 : ℝ))
              hσ0 hσ2 ht0 ht1 (Real.neg_one_le_cos _) (sin_ge209_d hθ4.le hθ5)
              (by norm_num) (by norm_num)
            have hnum : (-1 / 2 : ℝ) ≤ (17 / 32) * (-1) + (1 / 2) * (1 / 2) := by norm_num
            linarith [hB, hnum]
          · have hB := bracket210_of_cos_sin (σmax := (17 / 32 : ℝ)) (tmin := (1 / 2 : ℝ))
              hσ0 hσ2 ht0 ht1 (Real.neg_one_le_cos _)
              (sin_ge209_e hθ5.le (by linarith [hθmax])) (by norm_num) (by norm_num)
            have hnum : (-1 / 2 : ℝ) ≤ (17 / 32) * (-1) + (1 / 2) * (3 / 20) := by norm_num
            linarith [hB, hnum]

/-- **Zone 2a bracket bound, box c:** `σ ∈ [3/4, 25/32]`,
`t ∈ [1/2, 17/32]`, `1 ≤ x ≤ 32`: bracket `≥ -1/5` (`θ ≤ 119/64`;
worst case `θ ∈ [9/5, 119/64]` with `cos θ ≥ 1 - θ²/2 ≥ -5969/8192`
gives `-(25/32)(5969/8192) + 3/8 ≥ -1/5`). -/
theorem bracket210_zone2a_c {σ t x : ℝ} (hσ1 : (3 / 4 : ℝ) ≤ σ)
    (hσ2 : σ ≤ 25 / 32) (ht1 : (1 / 2 : ℝ) ≤ t) (ht2 : t ≤ 17 / 32)
    (hx1 : (1 : ℝ) ≤ x) (hx32 : x ≤ 32) :
    (-1 / 5 : ℝ) ≤ σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hL0 : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx1
  have hL : Real.log x ≤ 7 / 2 := log_le_32_210 hx0 hx32
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hσ0 : (0 : ℝ) ≤ σ := by linarith
  have hθ0 : (0 : ℝ) ≤ t * Real.log x := mul_nonneg ht0 hL0
  have hθmax : t * Real.log x ≤ 119 / 64 := by
    have h := mul_le_mul ht2 hL hL0 (by norm_num)
    norm_num at h ⊢
    linarith [h]
  rcases le_or_gt (t * Real.log x) 1 with hθ | hθ
  · have h := bracket_ge209_small (show (1 / 2 : ℝ) ≤ σ by linarith) ht0 hL0 hθ
    linarith [h]
  · rcases le_or_gt (t * Real.log x) (3 / 2) with hθ2 | hθ2
    · have hcos : (-1 / 8 : ℝ) ≤ Real.cos (t * Real.log x) := by
        have h := Real.one_sub_sq_div_two_le_cos (x := t * Real.log x)
        have hθ2' : (t * Real.log x) ^ 2 ≤ (3 / 2) ^ 2 :=
          pow_le_pow_left₀ hθ0 hθ2 2
        nlinarith [h, hθ2']
      have hB := bracket210_of_cos_sin (σmax := (25 / 32 : ℝ)) (tmin := (1 / 2 : ℝ))
        hσ0 hσ2 ht0 ht1 hcos (sin_ge209_a hθ.le hθ2) (by norm_num) (by norm_num)
      have hnum : (-1 / 5 : ℝ) ≤ (25 / 32) * (-1 / 8) + (1 / 2) * (5 / 6) := by norm_num
      linarith [hB, hnum]
    · rcases le_or_gt (t * Real.log x) (9 / 5) with hθ3 | hθ3
      · have hcos : (-31 / 50 : ℝ) ≤ Real.cos (t * Real.log x) := by
          have h := Real.one_sub_sq_div_two_le_cos (x := t * Real.log x)
          have hθ2' : (t * Real.log x) ^ 2 ≤ (9 / 5) ^ 2 :=
            pow_le_pow_left₀ hθ0 hθ3 2
          nlinarith [h, hθ2']
        have hB := bracket210_of_cos_sin (σmax := (25 / 32 : ℝ)) (tmin := (1 / 2 : ℝ))
          hσ0 hσ2 ht0 ht1 hcos (sin_ge209_b hθ2.le hθ3) (by norm_num) (by norm_num)
        have hnum : (-1 / 5 : ℝ) ≤ (25 / 32) * (-31 / 50) + (1 / 2) * (4 / 5) := by norm_num
        linarith [hB, hnum]
      · have hcos : (-5969 / 8192 : ℝ) ≤ Real.cos (t * Real.log x) := by
          have h := Real.one_sub_sq_div_two_le_cos (x := t * Real.log x)
          have hθ2' : (t * Real.log x) ^ 2 ≤ (119 / 64) ^ 2 :=
            pow_le_pow_left₀ hθ0 hθmax 2
          norm_num at hθ2'
          nlinarith [h, hθ2']
        have hB := bracket210_of_cos_sin (σmax := (25 / 32 : ℝ)) (tmin := (1 / 2 : ℝ))
          hσ0 hσ2 ht0 ht1 hcos (sin_ge209_c hθ3.le (by linarith [hθmax]))
          (by norm_num) (by norm_num)
        have hnum : (-1 / 5 : ℝ) ≤ (25 / 32) * (-5969 / 8192) + (1 / 2) * (3 / 4) := by norm_num
        linarith [hB, hnum]

/-- **Zone 2b bracket bound, box c:** `σ ∈ [3/4, 25/32]`,
`t ∈ [1/2, 17/32]`, `1 ≤ x ≤ 64`: bracket `≥ -3/5` (`θ ≤ 357/160`;
worst case gives `-25/32 + 1/4 = -17/32 ≥ -3/5`). -/
theorem bracket210_zone2b_c {σ t x : ℝ} (hσ1 : (3 / 4 : ℝ) ≤ σ)
    (hσ2 : σ ≤ 25 / 32) (ht1 : (1 / 2 : ℝ) ≤ t) (ht2 : t ≤ 17 / 32)
    (hx1 : (1 : ℝ) ≤ x) (hx64 : x ≤ 64) :
    (-3 / 5 : ℝ) ≤ σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hL0 : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx1
  have hL : Real.log x ≤ 21 / 5 := log_le_sixtyfour209 hx0 hx64
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hσ0 : (0 : ℝ) ≤ σ := by linarith
  have hθ0 : (0 : ℝ) ≤ t * Real.log x := mul_nonneg ht0 hL0
  have hθmax : t * Real.log x ≤ 357 / 160 := by
    have h := mul_le_mul ht2 hL hL0 (by norm_num)
    norm_num at h ⊢
    linarith [h]
  rcases le_or_gt (t * Real.log x) 1 with hθ | hθ
  · have h := bracket_ge209_small (show (1 / 2 : ℝ) ≤ σ by linarith) ht0 hL0 hθ
    linarith [h]
  · rcases le_or_gt (t * Real.log x) (3 / 2) with hθ2 | hθ2
    · have hcos : (-1 / 8 : ℝ) ≤ Real.cos (t * Real.log x) := by
        have h := Real.one_sub_sq_div_two_le_cos (x := t * Real.log x)
        have hθ2' : (t * Real.log x) ^ 2 ≤ (3 / 2) ^ 2 :=
          pow_le_pow_left₀ hθ0 hθ2 2
        nlinarith [h, hθ2']
      have hB := bracket210_of_cos_sin (σmax := (25 / 32 : ℝ)) (tmin := (1 / 2 : ℝ))
        hσ0 hσ2 ht0 ht1 hcos (sin_ge209_a hθ.le hθ2) (by norm_num) (by norm_num)
      have hnum : (-3 / 5 : ℝ) ≤ (25 / 32) * (-1 / 8) + (1 / 2) * (5 / 6) := by norm_num
      linarith [hB, hnum]
    · rcases le_or_gt (t * Real.log x) (9 / 5) with hθ3 | hθ3
      · have hcos : (-31 / 50 : ℝ) ≤ Real.cos (t * Real.log x) := by
          have h := Real.one_sub_sq_div_two_le_cos (x := t * Real.log x)
          have hθ2' : (t * Real.log x) ^ 2 ≤ (9 / 5) ^ 2 :=
            pow_le_pow_left₀ hθ0 hθ3 2
          nlinarith [h, hθ2']
        have hB := bracket210_of_cos_sin (σmax := (25 / 32 : ℝ)) (tmin := (1 / 2 : ℝ))
          hσ0 hσ2 ht0 ht1 hcos (sin_ge209_b hθ2.le hθ3) (by norm_num) (by norm_num)
        have hnum : (-3 / 5 : ℝ) ≤ (25 / 32) * (-31 / 50) + (1 / 2) * (4 / 5) := by norm_num
        linarith [hB, hnum]
      · rcases le_or_gt (t * Real.log x) (21 / 10) with hθ4 | hθ4
        · have hB := bracket210_of_cos_sin (σmax := (25 / 32 : ℝ)) (tmin := (1 / 2 : ℝ))
            hσ0 hσ2 ht0 ht1 (cos_ge209_c hθ3.le hθ4) (sin_ge209_c hθ3.le hθ4)
            (by norm_num) (by norm_num)
          have hnum : (-3 / 5 : ℝ) ≤ (25 / 32) * (-17 / 20) + (1 / 2) * (3 / 4) := by norm_num
          linarith [hB, hnum]
        · have hB := bracket210_of_cos_sin (σmax := (25 / 32 : ℝ)) (tmin := (1 / 2 : ℝ))
            hσ0 hσ2 ht0 ht1 (Real.neg_one_le_cos _) (sin_ge209_d hθ4.le (by linarith [hθmax]))
            (by norm_num) (by norm_num)
          have hnum : (-3 / 5 : ℝ) ≤ (25 / 32) * (-1) + (1 / 2) * (1 / 2) := by norm_num
          linarith [hB, hnum]

/-- **Zone 3 bracket bound, box c:** `σ ∈ [3/4, 25/32]`,
`t ∈ [1/2, 17/32]`, `1 ≤ x ≤ 128`: bracket `≥ -3/4` (`θ ≤ 833/320`;
worst case gives `-25/32 + 3/40 = -113/160 ≥ -3/4`). -/
theorem bracket210_zone3_c {σ t x : ℝ} (hσ1 : (3 / 4 : ℝ) ≤ σ)
    (hσ2 : σ ≤ 25 / 32) (ht1 : (1 / 2 : ℝ) ≤ t) (ht2 : t ≤ 17 / 32)
    (hx1 : (1 : ℝ) ≤ x) (hx128 : x ≤ 128) :
    (-3 / 4 : ℝ) ≤ σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hL0 : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx1
  have hL : Real.log x ≤ 49 / 10 := log_le_128209 hx0 hx128
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hσ0 : (0 : ℝ) ≤ σ := by linarith
  have hθ0 : (0 : ℝ) ≤ t * Real.log x := mul_nonneg ht0 hL0
  have hθmax : t * Real.log x ≤ 833 / 320 := by
    have h := mul_le_mul ht2 hL hL0 (by norm_num)
    norm_num at h ⊢
    linarith [h]
  rcases le_or_gt (t * Real.log x) 1 with hθ | hθ
  · have h := bracket_ge209_small (show (1 / 2 : ℝ) ≤ σ by linarith) ht0 hL0 hθ
    linarith [h]
  · rcases le_or_gt (t * Real.log x) (3 / 2) with hθ2 | hθ2
    · have hcos : (-1 / 8 : ℝ) ≤ Real.cos (t * Real.log x) := by
        have h := Real.one_sub_sq_div_two_le_cos (x := t * Real.log x)
        have hθ2' : (t * Real.log x) ^ 2 ≤ (3 / 2) ^ 2 :=
          pow_le_pow_left₀ hθ0 hθ2 2
        nlinarith [h, hθ2']
      have hB := bracket210_of_cos_sin (σmax := (25 / 32 : ℝ)) (tmin := (1 / 2 : ℝ))
        hσ0 hσ2 ht0 ht1 hcos (sin_ge209_a hθ.le hθ2) (by norm_num) (by norm_num)
      have hnum : (-3 / 4 : ℝ) ≤ (25 / 32) * (-1 / 8) + (1 / 2) * (5 / 6) := by norm_num
      linarith [hB, hnum]
    · rcases le_or_gt (t * Real.log x) (9 / 5) with hθ3 | hθ3
      · have hcos : (-31 / 50 : ℝ) ≤ Real.cos (t * Real.log x) := by
          have h := Real.one_sub_sq_div_two_le_cos (x := t * Real.log x)
          have hθ2' : (t * Real.log x) ^ 2 ≤ (9 / 5) ^ 2 :=
            pow_le_pow_left₀ hθ0 hθ3 2
          nlinarith [h, hθ2']
        have hB := bracket210_of_cos_sin (σmax := (25 / 32 : ℝ)) (tmin := (1 / 2 : ℝ))
          hσ0 hσ2 ht0 ht1 hcos (sin_ge209_b hθ2.le hθ3) (by norm_num) (by norm_num)
        have hnum : (-3 / 4 : ℝ) ≤ (25 / 32) * (-31 / 50) + (1 / 2) * (4 / 5) := by norm_num
        linarith [hB, hnum]
      · rcases le_or_gt (t * Real.log x) (21 / 10) with hθ4 | hθ4
        · have hB := bracket210_of_cos_sin (σmax := (25 / 32 : ℝ)) (tmin := (1 / 2 : ℝ))
            hσ0 hσ2 ht0 ht1 (cos_ge209_c hθ3.le hθ4) (sin_ge209_c hθ3.le hθ4)
            (by norm_num) (by norm_num)
          have hnum : (-3 / 4 : ℝ) ≤ (25 / 32) * (-17 / 20) + (1 / 2) * (3 / 4) := by norm_num
          linarith [hB, hnum]
        · rcases le_or_gt (t * Real.log x) (49 / 20) with hθ5 | hθ5
          · have hB := bracket210_of_cos_sin (σmax := (25 / 32 : ℝ)) (tmin := (1 / 2 : ℝ))
              hσ0 hσ2 ht0 ht1 (Real.neg_one_le_cos _) (sin_ge209_d hθ4.le hθ5)
              (by norm_num) (by norm_num)
            have hnum : (-3 / 4 : ℝ) ≤ (25 / 32) * (-1) + (1 / 2) * (1 / 2) := by norm_num
            linarith [hB, hnum]
          · have hB := bracket210_of_cos_sin (σmax := (25 / 32 : ℝ)) (tmin := (1 / 2 : ℝ))
              hσ0 hσ2 ht0 ht1 (Real.neg_one_le_cos _)
              (sin_ge209_e hθ5.le (by linarith [hθmax])) (by norm_num) (by norm_num)
            have hnum : (-3 / 4 : ℝ) ≤ (25 / 32) * (-1) + (1 / 2) * (3 / 20) := by norm_num
            linarith [hB, hnum]

/-- **Zone 1 bracket bound, box b:** `σ ∈ [1/2, 17/32]`,
`t ∈ [1, 33/32]`, `1 ≤ x ≤ 8`: bracket `≥ 1/4` (`θ ≤ 693/320`;
the last case uses `sin θ = sin(π - θ) ≥ 4/5` for
`π - θ ∈ [24/25, 21/20]`). -/
theorem bracket210_zone1_b {σ t x : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ)
    (hσ2 : σ ≤ 17 / 32) (ht1 : (1 : ℝ) ≤ t) (ht2 : t ≤ 33 / 32)
    (hx1 : (1 : ℝ) ≤ x) (hx8 : x ≤ 8) :
    (1 / 4 : ℝ) ≤ σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hL0 : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx1
  have hL : Real.log x ≤ 21 / 10 := log_le_eight209 hx0 hx8
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hσ0 : (0 : ℝ) ≤ σ := by linarith
  have hθ0 : (0 : ℝ) ≤ t * Real.log x := mul_nonneg ht0 hL0
  have hθmax : t * Real.log x ≤ 693 / 320 := by
    have h := mul_le_mul ht2 hL hL0 (by norm_num)
    norm_num at h ⊢
    linarith [h]
  rcases le_or_gt (t * Real.log x) 1 with hθ | hθ
  · have h := bracket_ge209_small hσ1 ht0 hL0 hθ
    linarith [h]
  · rcases le_or_gt (t * Real.log x) (3 / 2) with hθ2 | hθ2
    · have hcos : (-1 / 8 : ℝ) ≤ Real.cos (t * Real.log x) := by
        have h := Real.one_sub_sq_div_two_le_cos (x := t * Real.log x)
        have hθ2' : (t * Real.log x) ^ 2 ≤ (3 / 2) ^ 2 :=
          pow_le_pow_left₀ hθ0 hθ2 2
        nlinarith [h, hθ2']
      have hB := bracket210_of_cos_sin (σmax := (17 / 32 : ℝ)) (tmin := (1 : ℝ))
        hσ0 hσ2 ht0 ht1 hcos (sin_ge209_a hθ.le hθ2) (by norm_num) (by norm_num)
      have hnum : (1 / 4 : ℝ) ≤ (17 / 32) * (-1 / 8) + 1 * (5 / 6) := by norm_num
      linarith [hB, hnum]
    · rcases le_or_gt (t * Real.log x) (9 / 5) with hθ3 | hθ3
      · have hcos : (-31 / 50 : ℝ) ≤ Real.cos (t * Real.log x) := by
          have h := Real.one_sub_sq_div_two_le_cos (x := t * Real.log x)
          have hθ2' : (t * Real.log x) ^ 2 ≤ (9 / 5) ^ 2 :=
            pow_le_pow_left₀ hθ0 hθ3 2
          nlinarith [h, hθ2']
        have hB := bracket210_of_cos_sin (σmax := (17 / 32 : ℝ)) (tmin := (1 : ℝ))
          hσ0 hσ2 ht0 ht1 hcos (sin_ge209_b hθ2.le hθ3) (by norm_num) (by norm_num)
        have hnum : (1 / 4 : ℝ) ≤ (17 / 32) * (-31 / 50) + 1 * (4 / 5) := by norm_num
        linarith [hB, hnum]
      · rcases le_or_gt (t * Real.log x) (21 / 10) with hθ4 | hθ4
        · have hB := bracket210_of_cos_sin (σmax := (17 / 32 : ℝ)) (tmin := (1 : ℝ))
            hσ0 hσ2 ht0 ht1 (cos_ge209_c hθ3.le hθ4) (sin_ge209_c hθ3.le hθ4)
            (by norm_num) (by norm_num)
          have hnum : (1 / 4 : ℝ) ≤ (17 / 32) * (-17 / 20) + 1 * (3 / 4) := by norm_num
          linarith [hB, hnum]
        · have hu1 : (24 / 25 : ℝ) ≤ Real.pi - t * Real.log x := by
            have h1 := pi_gt209
            linarith [h1, hθmax]
          have hu2 : Real.pi - t * Real.log x ≤ 21 / 20 := by
            have h1 := pi_lt209
            linarith [h1, hθ4]
          have hsin : (4 / 5 : ℝ) ≤ Real.sin (t * Real.log x) := by
            have h := sin_ge210_u hu1 hu2
            rw [Real.sin_pi_sub] at h
            exact h
          have hB := bracket210_of_cos_sin (σmax := (17 / 32 : ℝ)) (tmin := (1 : ℝ))
            hσ0 hσ2 ht0 ht1 (Real.neg_one_le_cos _) hsin (by norm_num) (by norm_num)
          have hnum : (1 / 4 : ℝ) ≤ (17 / 32) * (-1) + 1 * (4 / 5) := by norm_num
          linarith [hB, hnum]

/-- **Cauchy bracket bound on box b:** `|σ·cos θ + t·sin θ| ≤ 6/5`
when `|σ| ≤ 17/32` and `|t| ≤ 33/32`, since
`(σ cos θ + t sin θ)² + (σ sin θ - t cos θ)² = σ² + t² ≤ 1378/1024 ≤ (6/5)²`. -/
theorem bracket_abs210_b {σ t θ : ℝ} (hσ : |σ| ≤ 17 / 32) (ht : |t| ≤ 33 / 32) :
    |σ * Real.cos θ + t * Real.sin θ| ≤ 6 / 5 := by
  have hσa := abs_le.mp hσ
  have hta := abs_le.mp ht
  have hσ2 : σ ^ 2 ≤ (17 / 32) ^ 2 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 17 / 32 - σ by linarith)
      (show (0 : ℝ) ≤ 17 / 32 + σ by linarith)]
  have ht2 : t ^ 2 ≤ (33 / 32) ^ 2 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 33 / 32 - t by linarith)
      (show (0 : ℝ) ≤ 33 / 32 + t by linarith)]
  have e : (σ * Real.cos θ + t * Real.sin θ) ^ 2 +
        (σ * Real.sin θ - t * Real.cos θ) ^ 2 =
      (σ ^ 2 + t ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
  rw [Real.cos_sq_add_sin_sq, mul_one] at e
  have hle : (σ * Real.cos θ + t * Real.sin θ) ^ 2 ≤ (6 / 5) ^ 2 := by
    nlinarith [sq_nonneg (σ * Real.sin θ - t * Real.cos θ), e, hσ2, ht2]
  exact abs_le_of_sq_le_sq hle (by norm_num)

/-! ## 4. Assembly at `K = 64` and the box certificates -/

/-- **Generic four-zone assembly at `K = 64`:** if the bracket is at
least `b1` on `1 ≤ x ≤ 8`, `b2a` on `x ≤ 32`, `b2b` on `x ≤ 64` and
`b3` on `x ≤ 128`, the zone-1 pair weights sum to at least `W1`, the
later zone weights sum to at most `W2a`, `W2b`, `W3`, and the
`K = 64` tail is at most `T`, with `b1 ≥ 0 ≥ b2a, b2b, b3`, then
`b1·W1 + b2a·W2a + b2b·W2b + b3·W3 - T ≤ Re η(s)`. -/
theorem re_eta_ge210 {s : ℂ} (hspos : 0 < s.re)
    {b1 b2a b2b b3 W1 W2a W2b W3 T : ℝ}
    (hb1 : ∀ x : ℝ, (1 : ℝ) ≤ x → x ≤ 8 →
      b1 ≤ s.re * Real.cos (s.im * Real.log x) + s.im * Real.sin (s.im * Real.log x))
    (hb2a : ∀ x : ℝ, (1 : ℝ) ≤ x → x ≤ 32 →
      b2a ≤ s.re * Real.cos (s.im * Real.log x) + s.im * Real.sin (s.im * Real.log x))
    (hb2b : ∀ x : ℝ, (1 : ℝ) ≤ x → x ≤ 64 →
      b2b ≤ s.re * Real.cos (s.im * Real.log x) + s.im * Real.sin (s.im * Real.log x))
    (hb3 : ∀ x : ℝ, (1 : ℝ) ≤ x → x ≤ 128 →
      b3 ≤ s.re * Real.cos (s.im * Real.log x) + s.im * Real.sin (s.im * Real.log x))
    (hW1 : W1 ≤ ∑ k ∈ Finset.range 4, pairWeight209 s.re k)
    (hW2a : ∑ j ∈ Finset.range 12, pairWeight209 s.re (4 + j) ≤ W2a)
    (hW2b : ∑ j ∈ Finset.range 16, pairWeight209 s.re (16 + j) ≤ W2b)
    (hW3 : ∑ j ∈ Finset.range 32, pairWeight209 s.re (32 + j) ≤ W3)
    (hb1nn : 0 ≤ b1) (hb2ann : b2a ≤ 0) (hb2bnn : b2b ≤ 0) (hb3nn : b3 ≤ 0)
    (htail : ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ T) :
    b1 * W1 + b2a * W2a + b2b * W2b + b3 * W3 - T ≤ (dirichletEta s).re := by
  -- Zone 1: k < 4, bracket ≥ b1 on [1, 8].
  have hZ1 : b1 * (∑ k ∈ Finset.range 4, pairWeight209 s.re k) ≤
      ∑ k ∈ Finset.range 4, (etaPair203 s k).re := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hk4 : k < 4 := Finset.mem_range.mp hk
    apply re_etaPair_ge209_of_bracket hspos
    intro x hx1 hx2
    apply hb1 _ _
    · refine hx2.trans ?_
      exact_mod_cast (by omega : 2 * k + 2 ≤ 8)
    · exact (by exact_mod_cast (by omega : 1 ≤ 2 * k + 1) :
        (1 : ℝ) ≤ (((2 * k + 1 : ℕ)) : ℝ)).trans hx1
  -- Zone 2a: k = 4 + j, j < 12, bracket ≥ b2a on [9, 32].
  have hZ2a : b2a * (∑ j ∈ Finset.range 12, pairWeight209 s.re (4 + j)) ≤
      ∑ j ∈ Finset.range 12, (etaPair203 s (4 + j)).re := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hj12 : j < 12 := Finset.mem_range.mp hj
    apply re_etaPair_ge209_of_bracket hspos
    intro x hx1 hx2
    apply hb2a _ _
    · refine hx2.trans ?_
      exact_mod_cast (by omega : 2 * (4 + j) + 2 ≤ 32)
    · exact (by exact_mod_cast (by omega : 1 ≤ 2 * (4 + j) + 1) :
        (1 : ℝ) ≤ (((2 * (4 + j) + 1 : ℕ)) : ℝ)).trans hx1
  -- Zone 2b: k = 16 + j, j < 16, bracket ≥ b2b on [33, 64].
  have hZ2b : b2b * (∑ j ∈ Finset.range 16, pairWeight209 s.re (16 + j)) ≤
      ∑ j ∈ Finset.range 16, (etaPair203 s (16 + j)).re := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hj16 : j < 16 := Finset.mem_range.mp hj
    apply re_etaPair_ge209_of_bracket hspos
    intro x hx1 hx2
    apply hb2b _ _
    · refine hx2.trans ?_
      exact_mod_cast (by omega : 2 * (16 + j) + 2 ≤ 64)
    · exact (by exact_mod_cast (by omega : 1 ≤ 2 * (16 + j) + 1) :
        (1 : ℝ) ≤ (((2 * (16 + j) + 1 : ℕ)) : ℝ)).trans hx1
  -- Zone 3: k = 32 + j, j < 32, bracket ≥ b3 on [65, 128].
  have hZ3 : b3 * (∑ j ∈ Finset.range 32, pairWeight209 s.re (32 + j)) ≤
      ∑ j ∈ Finset.range 32, (etaPair203 s (32 + j)).re := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hj32 : j < 32 := Finset.mem_range.mp hj
    apply re_etaPair_ge209_of_bracket hspos
    intro x hx1 hx2
    apply hb3 _ _
    · refine hx2.trans ?_
      exact_mod_cast (by omega : 2 * (32 + j) + 2 ≤ 128)
    · exact (by exact_mod_cast (by omega : 1 ≤ 2 * (32 + j) + 1) :
        (1 : ℝ) ≤ (((2 * (32 + j) + 1 : ℕ)) : ℝ)).trans hx1
  -- Numeric zone bounds.
  have hZ1num : b1 * W1 ≤ ∑ k ∈ Finset.range 4, (etaPair203 s k).re :=
    (mul_le_mul_of_nonneg_left hW1 hb1nn).trans hZ1
  have hZ2anum : b2a * W2a ≤ ∑ j ∈ Finset.range 12, (etaPair203 s (4 + j)).re :=
    (mul_le_mul_of_nonpos_left hW2a hb2ann).trans hZ2a
  have hZ2bnum : b2b * W2b ≤ ∑ j ∈ Finset.range 16, (etaPair203 s (16 + j)).re :=
    (mul_le_mul_of_nonpos_left hW2b hb2bnn).trans hZ2b
  have hZ3num : b3 * W3 ≤ ∑ j ∈ Finset.range 32, (etaPair203 s (32 + j)).re :=
    (mul_le_mul_of_nonpos_left hW3 hb3nn).trans hZ3
  -- Split the 64-term partial sum into zones.
  have e64 : (∑ k ∈ Finset.range 64, (etaPair203 s k).re) =
      (∑ k ∈ Finset.range 32, (etaPair203 s k).re) +
        ∑ j ∈ Finset.range 32, (etaPair203 s (32 + j)).re := by
    have h := Finset.sum_range_add (fun k => (etaPair203 s k).re) 32 32
    norm_num at h
    exact h
  have e32 : (∑ k ∈ Finset.range 32, (etaPair203 s k).re) =
      (∑ k ∈ Finset.range 16, (etaPair203 s k).re) +
        ∑ j ∈ Finset.range 16, (etaPair203 s (16 + j)).re := by
    have h := Finset.sum_range_add (fun k => (etaPair203 s k).re) 16 16
    norm_num at h
    exact h
  have e16 : (∑ k ∈ Finset.range 16, (etaPair203 s k).re) =
      (∑ k ∈ Finset.range 4, (etaPair203 s k).re) +
        ∑ j ∈ Finset.range 12, (etaPair203 s (4 + j)).re := by
    have h := Finset.sum_range_add (fun k => (etaPair203 s k).re) 4 12
    norm_num at h
    exact h
  have hpart : b1 * W1 + b2a * W2a + b2b * W2b + b3 * W3 - T ≤
      (∑ k ∈ Finset.range 64, (etaPair203 s k).re) - T := by
    rw [e64, e32, e16]
    linarith [hZ1num, hZ2anum, hZ2bnum, hZ3num]
  -- Add the tail.
  have hre : (dirichletEta s).re =
      (∑ k ∈ Finset.range 64, etaPair203 s k).re +
        (dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k).re := by
    rw [← Complex.add_re]
    ring
  have htail_re : -T ≤
      (dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k).re := by
    have h := Complex.abs_re_le_norm (dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k)
    have h2 := abs_le.mp (h.trans htail)
    linarith [h2.1]
  rw [hre, re_sum206]
  linarith [hpart, htail_re]

/-- **Box a certificate:** for every complex `s` with
`1/2 ≤ Re s ≤ 17/32` and `1/2 ≤ Im s ≤ 17/32`, `‖η(s)‖ ≥ 1/100`.
The zone arithmetic at `K = 64` gives in fact
`Re η(s) ≥ (1/2)·((7/16)·S) - (3/10)(7/30) - (3/10)(3/40)
- (1/2)(5/84) - 8/55 ≥ 1/100` (`S` as in
`sum_pairWeight_zone1_ge209`), checked by `norm_num`. -/
theorem eta_box210_a :
    ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 17 / 32 → (1 / 2 : ℝ) ≤ s.im →
      s.im ≤ 17 / 32 → (1 / 100 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht1 ht2
  have hspos : (0 : ℝ) < s.re := by linarith
  have htabs : |s.im| ≤ 17 / 32 := abs_le.mpr ⟨by linarith, ht2⟩
  have hge := re_eta_ge210 (s := s) (b1 := (1 / 2 : ℝ)) (b2a := (-3 / 10 : ℝ))
    (b2b := (-3 / 10 : ℝ)) (b3 := (-1 / 2 : ℝ))
    (W1 := (7 / 16) * ((27 / 50 + 1 / 3) + (3 / 20 + 1 / 8) +
      (1 / 13 + 1 / 15) + (1 / 21 + 1 / 23)))
    (W2a := (7 / 30 : ℝ)) (W2b := (3 / 40 : ℝ)) (W3 := (5 / 84 : ℝ)) (T := (8 / 55 : ℝ))
    hspos
    (fun x hx1 hx8 => bracket210_zone1_a hσ1 ht1 ht2 hx1 hx8)
    (fun x hx1 hx32 => bracket210_zone2_a hσ1 hσ2 ht1 ht2 hx1 (hx32.trans (by norm_num)))
    (fun x hx1 hx64 => bracket210_zone2_a hσ1 hσ2 ht1 ht2 hx1 hx64)
    (fun x hx1 hx128 => bracket210_zone3_a hσ1 hσ2 ht1 ht2 hx1 hx128)
    (sum_pairWeight_zone1_ge209 hσ1 (by linarith))
    (sum_pairWeight_zone2a_le210 hσ1)
    (sum_pairWeight_zone2b_le210 hσ1)
    (sum_pairWeight_zone3a_le209 hσ1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (tail_le210_64_a hσ1 hσ2 htabs)
  calc (1 / 100 : ℝ) ≤ (1 / 2) * ((7 / 16) * ((27 / 50 + 1 / 3) + (3 / 20 + 1 / 8) +
        (1 / 13 + 1 / 15) + (1 / 21 + 1 / 23))) +
      (-3 / 10) * (7 / 30) + (-3 / 10) * (3 / 40) + (-1 / 2) * (5 / 84) - 8 / 55 := by norm_num
    _ ≤ (dirichletEta s).re := hge
    _ ≤ |(dirichletEta s).re| := le_abs_self _
    _ ≤ ‖dirichletEta s‖ := Complex.abs_re_le_norm _

/-- **Box c certificate:** for every complex `s` with
`3/4 ≤ Re s ≤ 25/32` and `1/2 ≤ Im s ≤ 17/32`, `‖η(s)‖ ≥ 1/100`.
The zone arithmetic at `K = 64` gives in fact
`Re η(s) ≥ (5/8)(1/3) - (1/5)(7/30) - (3/5)(3/40) - (3/4)(5/84)
- 1/24 ≥ 1/100`, checked by `norm_num`. -/
theorem eta_box210_c :
    ∀ s : ℂ, (3 / 4 : ℝ) ≤ s.re → s.re ≤ 25 / 32 → (1 / 2 : ℝ) ≤ s.im →
      s.im ≤ 17 / 32 → (1 / 100 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht1 ht2
  have hspos : (0 : ℝ) < s.re := by linarith
  have hσ1' : (1 / 2 : ℝ) ≤ s.re := by linarith
  have htabs : |s.im| ≤ 17 / 32 := abs_le.mpr ⟨by linarith, ht2⟩
  have hge := re_eta_ge210 (s := s) (b1 := (5 / 8 : ℝ)) (b2a := (-1 / 5 : ℝ))
    (b2b := (-3 / 5 : ℝ)) (b3 := (-3 / 4 : ℝ))
    (W1 := (1 / 3 : ℝ)) (W2a := (7 / 30 : ℝ)) (W2b := (3 / 40 : ℝ))
    (W3 := (5 / 84 : ℝ)) (T := (1 / 24 : ℝ))
    hspos
    (fun x hx1 hx8 => bracket210_zone1_c hσ1 ht1 ht2 hx1 hx8)
    (fun x hx1 hx32 => bracket210_zone2a_c hσ1 hσ2 ht1 ht2 hx1 hx32)
    (fun x hx1 hx64 => bracket210_zone2b_c hσ1 hσ2 ht1 ht2 hx1 hx64)
    (fun x hx1 hx128 => bracket210_zone3_c hσ1 hσ2 ht1 ht2 hx1 hx128)
    (sum_pairWeight_zone1_ge210 hspos (by linarith))
    (sum_pairWeight_zone2a_le210 hσ1')
    (sum_pairWeight_zone2b_le210 hσ1')
    (sum_pairWeight_zone3a_le209 hσ1')
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (tail_le210_64_c hσ1 hσ2 htabs)
  calc (1 / 100 : ℝ) ≤ (5 / 8) * (1 / 3) + (-1 / 5) * (7 / 30) +
        (-3 / 5) * (3 / 40) + (-3 / 4) * (5 / 84) - 1 / 24 := by norm_num
    _ ≤ (dirichletEta s).re := hge
    _ ≤ |(dirichletEta s).re| := le_abs_self _
    _ ≤ ‖dirichletEta s‖ := Complex.abs_re_le_norm _

/-- **Box b, negative constant:** for every complex `s` with
`1/2 ≤ Re s ≤ 17/32` and `1 ≤ Im s ≤ 33/32`, `-13/25 ≤ ‖η(s)‖`.
This is the honest output of the `K = 64` zone arithmetic on box b:
bracket `≥ 1/4` on zone 1 but only `≥ -6/5` (Cauchy) later gives
`Re η(s) ≥ (1/4)·((7/16)·S) - (6/5)(7/30) - (6/5)(3/40)
- (6/5)(5/84) - 12/55 ≥ -13/25`, checked by `norm_num`.
No positive lower bound on box b is claimed. -/
theorem eta_box210_b :
    ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 17 / 32 → (1 : ℝ) ≤ s.im →
      s.im ≤ 33 / 32 → (-13 / 25 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht1 ht2
  have hspos : (0 : ℝ) < s.re := by linarith
  have htabs : |s.im| ≤ 33 / 32 := abs_le.mpr ⟨by linarith, ht2⟩
  have hσabs : |s.re| ≤ 17 / 32 := abs_le.mpr ⟨by linarith, hσ2⟩
  have hb : ∀ x : ℝ, (1 : ℝ) ≤ x →
      (-6 / 5 : ℝ) ≤ s.re * Real.cos (s.im * Real.log x) +
        s.im * Real.sin (s.im * Real.log x) := by
    intro x _hx1
    have h := bracket_abs210_b (σ := s.re) (t := s.im) (θ := s.im * Real.log x)
      hσabs htabs
    have h' := (abs_le.mp h).1
    linarith [h']
  have hge := re_eta_ge210 (s := s) (b1 := (1 / 4 : ℝ)) (b2a := (-6 / 5 : ℝ))
    (b2b := (-6 / 5 : ℝ)) (b3 := (-6 / 5 : ℝ))
    (W1 := (7 / 16) * ((27 / 50 + 1 / 3) + (3 / 20 + 1 / 8) +
      (1 / 13 + 1 / 15) + (1 / 21 + 1 / 23)))
    (W2a := (7 / 30 : ℝ)) (W2b := (3 / 40 : ℝ)) (W3 := (5 / 84 : ℝ)) (T := (12 / 55 : ℝ))
    hspos
    (fun x hx1 hx8 => bracket210_zone1_b hσ1 hσ2 ht1 ht2 hx1 hx8)
    (fun x hx1 _hx32 => hb x hx1)
    (fun x hx1 _hx64 => hb x hx1)
    (fun x hx1 _hx128 => hb x hx1)
    (sum_pairWeight_zone1_ge209 hσ1 (by linarith))
    (sum_pairWeight_zone2a_le210 hσ1)
    (sum_pairWeight_zone2b_le210 hσ1)
    (sum_pairWeight_zone3a_le209 hσ1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (tail_le210_64_b hσ1 hσ2 htabs)
  calc (-13 / 25 : ℝ) ≤ (1 / 4) * ((7 / 16) * ((27 / 50 + 1 / 3) + (3 / 20 + 1 / 8) +
        (1 / 13 + 1 / 15) + (1 / 21 + 1 / 23))) +
      (-6 / 5) * (7 / 30) + (-6 / 5) * (3 / 40) + (-6 / 5) * (5 / 84) - 12 / 55 := by norm_num
    _ ≤ (dirichletEta s).re := hge
    _ ≤ |(dirichletEta s).re| := le_abs_self _
    _ ≤ ‖dirichletEta s‖ := Complex.abs_re_le_norm _

/-- **Box a enclosure instance:** the `K = 64` correlated enclosure
on box a contains `η(s)` (validity; positivity is
`eta_box210_a`). -/
theorem mem_enclosure210_a (s : ℂ) (hσ1 : (1 / 2 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 17 / 32)
    (ht1 : (1 / 2 : ℝ) ≤ s.im) (ht2 : s.im ≤ 17 / 32) :
    (enclosure210 boxS210a boxT210a).1.Mem (dirichletEta s).re ∧
      (enclosure210 boxS210a boxT210a).2.Mem (dirichletEta s).im := by
  have htabs : |s.im| ≤ 17 / 32 := abs_le.mpr ⟨by linarith, ht2⟩
  refine mem_enclosure210 boxS210a boxT210a (by norm_num [boxS210a]) s ?_ ?_ ?_
  · constructor
    · rw [boxS210a_lo]; exact hσ1
    · rw [boxS210a_hi]; exact hσ2
  · constructor
    · rw [boxT210a_lo]; exact ht1
    · rw [boxT210a_hi]; exact ht2
  · exact (norm_le210_a hσ1 hσ2 htabs).trans (by norm_num)

/-- **Box b enclosure instance:** the `K = 64` correlated enclosure
on box b contains `η(s)` (validity only; the enclosure lower
endpoint minus tail is negative, cf. `eta_box210_b`). -/
theorem mem_enclosure210_b (s : ℂ) (hσ1 : (1 / 2 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 17 / 32)
    (ht1 : (1 : ℝ) ≤ s.im) (ht2 : s.im ≤ 33 / 32) :
    (enclosure210 boxS210b boxT210b).1.Mem (dirichletEta s).re ∧
      (enclosure210 boxS210b boxT210b).2.Mem (dirichletEta s).im := by
  have htabs : |s.im| ≤ 33 / 32 := abs_le.mpr ⟨by linarith, ht2⟩
  refine mem_enclosure210 boxS210b boxT210b (by norm_num [boxS210b]) s ?_ ?_ ?_
  · constructor
    · rw [boxS210b_lo]; exact hσ1
    · rw [boxS210b_hi]; exact hσ2
  · constructor
    · rw [boxT210b_lo]; exact ht1
    · rw [boxT210b_hi]; exact ht2
  · exact (norm_le210_b hσ1 hσ2 htabs).trans (by norm_num)

/-- **Box c enclosure instance:** the `K = 64` correlated enclosure
on box c contains `η(s)` (validity; positivity is
`eta_box210_c`). -/
theorem mem_enclosure210_c (s : ℂ) (hσ1 : (3 / 4 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 25 / 32)
    (ht1 : (1 / 2 : ℝ) ≤ s.im) (ht2 : s.im ≤ 17 / 32) :
    (enclosure210 boxS210c boxT210c).1.Mem (dirichletEta s).re ∧
      (enclosure210 boxS210c boxT210c).2.Mem (dirichletEta s).im := by
  have htabs : |s.im| ≤ 17 / 32 := abs_le.mpr ⟨by linarith, ht2⟩
  refine mem_enclosure210 boxS210c boxT210c (by norm_num [boxS210c]) s ?_ ?_ ?_
  · constructor
    · rw [boxS210c_lo]; exact hσ1
    · rw [boxS210c_hi]; exact hσ2
  · constructor
    · rw [boxT210c_lo]; exact ht1
    · rw [boxT210c_hi]; exact ht2
  · exact (norm_le210_c hσ1 hσ2 htabs).trans (by norm_num)

end

end ProofGen.Erdos479
