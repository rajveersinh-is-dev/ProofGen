module

public import ProofGen.Erdos479.Phase212LogTable128
public import ProofGen.Erdos479.Phase210LargeKEnclosure

/-!
# Erdős 479: Phase 213 — kernel-certified complex-eta boxes at `K = 64`

Region `[1/2, 1] × [3/4, 2]`.  This file rebuilds the Phase 208 correlated
pair enclosure with the *computable* Phase 212 log table `logI212`
(`n ≤ 128`, quarter cells `[k/4, (k+1)/4]` with `k = k212 n` a plain
threshold chain, so endpoints evaluate in the kernel):

* `logPair213 k`: hull of `logI212` at `2k+1` and `2k+2` (no `dite` in the
  data fields; junk `[0, 1/4]` hull for `2k+2 > 128`).  `mem_logPair213`
  for `k < 64`.
* `pairBox213 si ti k`: the Phase 208 correlated pair box
  `s · ∫_{2k+1}^{2k+2} x^{-s-1} dx` (integral box = integrand box over the
  unit interval), with `RatInterval.expAll208` and the midpoint-Lipschitz
  `cosRatLip`/`sinRatLip` at order 10, but driven by `logPair213`.
  `mem_pairBox213` for `k < 64`, `1/2 ≤ si.lo`.
* `partialReal213/partialIm213 si ti 64`: `sumRange206` over the 64 pairs.
* `enclosure213 si ti`: partial sum plus the generic tail ball
  `[-9/22, 9/22]`.  The tail bound is
  `‖s‖·128^{-σ}/σ ≤ (9/4)·(1/11)·2 = 9/22` for `σ ∈ [1/2, 1]`,
  `t ∈ [3/4, 2]` (`‖s‖ ≤ 9/4`, `128^{-1/2} ≤ 1/11`, `1/σ ≤ 2`).
  (The cruder estimate `2·128^{-1/2}/0.5 ≈ 0.354` sometimes quoted would
  need `‖s‖ ≤ 2`, which fails near `(σ, t) = (1/2, 2)`; `9/22` is the
  honest uniform ball from the product bound.)
  `mem_enclosure213`: for `S ⊆ [1/2, 1]`, `T ⊆ [3/4, 2]`, `s ∈ S × T`,
  both components of `η(s)` lie in `enclosure213 S T`.
* Narrow boxes of width `1/64` (see `boxS213a` etc.) and per-box tail
  bounds (sharper than the generic `9/22`), giving
  `eta_box213_a/b/c/d : (c : ℝ) ≤ ‖η(s)‖` on each box with `c` read off
  the kernel-evaluated (`norm_num`) real-part lower endpoint of the
  `K = 64` partial enclosure minus the per-box tail.  The achieved `c`
  per box is stated in each theorem; boxes where the enclosure lower
  endpoint minus tail is negative honestly record a negative constant.

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Finset MeasureTheory
open scoped Topology Interval

/-! ## 1. The computable log hull over `[2k+1, 2k+2]` -/

/-- `k212 n = 0` for `n > 128` (junk range of the Phase 212 table), by
unfolding the threshold chain. -/
theorem k212_eq_zero_of_gt128 {n : ℕ} (hn : 128 < n) : k212 n = 0 := by
  unfold k212 k212Raw
  rw [ite_eq_right (by omega : ¬ n ≤ 128)]
  norm_num

/-- **Log hull over the unit interval `[2k+1, 2k+2]`, from `logI212`:**
lower endpoint `(logI212 (2k+1)).lo`, upper endpoint
`(logI212 (2k+2)).hi`.  No `dite` in the data: for `2k+2 > 128` both
`logI212` values are the junk cell `[0, 1/4]`, so the hull is `[0, 1/4]`
and validity is immediate.  The endpoints are definitionally the
`logI212` endpoints, hence kernel-computable for numerals. -/
def logPair213 (k : ℕ) : RatInterval where
  lo := (logI212 (2 * k + 1)).lo
  hi := (logI212 (2 * k + 2)).hi
  valid := by
    by_cases h : 2 * k + 2 ≤ 128
    · have hm1 := mem_logI212 (2 * k + 1) (by omega) (by omega)
      have hm2 := mem_logI212 (2 * k + 2) (by omega) (by omega)
      have hle : ((logI212 (2 * k + 1)).lo : ℝ) ≤ ((logI212 (2 * k + 2)).hi : ℝ) :=
        hm1.1.trans ((Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * k + 1))
          (by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2))).trans hm2.2)
      exact_mod_cast hle
    · have e1 : (logI212 (2 * k + 1)).lo = 0 := by
        rw [logI212_lo, k212_eq_zero_of_gt128 (by omega)]
        norm_num
      have e2 : (logI212 (2 * k + 2)).hi = 1 / 4 := by
        rw [logI212_hi, k212_eq_zero_of_gt128 (by omega)]
        norm_num
      rw [e1, e2]
      norm_num

/-- Lower endpoint of `logPair213` is definitionally `(logI212 (2k+1)).lo`. -/
theorem logPair213_lo (k : ℕ) : (logPair213 k).lo = (logI212 (2 * k + 1)).lo := rfl

/-- Upper endpoint of `logPair213` is definitionally `(logI212 (2k+2)).hi`. -/
theorem logPair213_hi (k : ℕ) : (logPair213 k).hi = (logI212 (2 * k + 2)).hi := rfl

/-- **Membership:** `log x ∈ logPair213 k` for `x ∈ [2k+1, 2k+2]`, `k < 64`,
by monotonicity of `log` and `mem_logI212` at the endpoints. -/
theorem mem_logPair213 {k : ℕ} (hk : k < 64) {x : ℝ}
    (hx1 : (((2 * k + 1 : ℕ)) : ℝ) ≤ x) (hx2 : x ≤ (((2 * k + 2 : ℕ)) : ℝ)) :
    (logPair213 k).Mem (Real.log x) := by
  have hm1 := mem_logI212 (2 * k + 1) (by omega) (by omega)
  have hm2 := mem_logI212 (2 * k + 2) (by omega) (by omega)
  have hxpos : 0 < x :=
    lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < 2 * k + 1)) hx1
  constructor
  · exact hm1.1.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * k + 1)) hx1)
  · exact (Real.log_le_log hxpos hx2).trans hm2.2

/-- Lower endpoint of `logPair213 k` is nonnegative for `k < 64`:
`(logI212 n).lo = (k212 n)/4 ≥ 0`. -/
theorem logPair213_lo_nonneg {k : ℕ} (_hk : k < 64) : 0 ≤ (logPair213 k).lo := by
  rw [logPair213_lo, logI212_lo]
  positivity

/-- Upper endpoint of `logPair213 k` is at most `5` for `k < 64`:
`(logI212 n).hi = (k212 n + 1)/4 ≤ 20/4` since `k212 n ≤ 19` for `n ≤ 128`. -/
theorem logPair213_hi_le {k : ℕ} (hk : k < 64) : (logPair213 k).hi ≤ 5 := by
  have h19 := k212_le19_of_le128 (n := 2 * k + 2) (by omega)
  rw [logPair213_hi, logI212_hi]
  have h20 : (((k212 (2 * k + 2) + 1 : ℕ)) : ℚ) ≤ 20 := by
    exact_mod_cast (by omega : k212 (2 * k + 2) + 1 ≤ 20)
  linarith

/-! ## 2. The correlated pair box with `logI212` -/

/-- Real-exponent box `-(σ+1)·L` of the integrand `x^{-s-1}`, `L ∈ logPair213 k`. -/
def expReBox213 (si : RatInterval) (k : ℕ) : RatInterval :=
  (si.add RatInterval.one).neg.mul (logPair213 k)

/-- Imaginary-exponent box `-t·L` of the integrand. -/
def expImBox213 (ti : RatInterval) (k : ℕ) : RatInterval :=
  ti.neg.mul (logPair213 k)

/-- Enclosure of `x^{-s-1}` (real and imaginary parts) for `x ∈ [2k+1, 2k+2]`
and `s` in `si × ti`, via `expAll208` and the `cos`/`sin` Lipschitz boxes. -/
def integrandBox213 (si ti : RatInterval) (k : ℕ) : RatInterval × RatInterval :=
  ((RatInterval.expAll208 (expReBox213 si k)).mul
      (RatInterval.cosRatLip (expImBox213 ti k) 10),
    (RatInterval.expAll208 (expReBox213 si k)).mul
      (RatInterval.sinRatLip (expImBox213 ti k) 10))

/-- The integral box over the unit interval `[2k+1, 2k+2]` (length `1`, so the
integral box is the integrand box itself). -/
def integralBox213 (si ti : RatInterval) (k : ℕ) : RatInterval × RatInterval :=
  integrandBox213 si ti k

/-- **Membership for the integrand box:** for `x > 0` with
`log x ∈ logPair213 k` and `s ∈ si × ti`, the box encloses `x^{-s-1}`. -/
theorem mem_integrandBox213 {si ti : RatInterval} {s : ℂ} {x : ℝ} {k : ℕ}
    (hx : 0 < x) (hσ : si.Mem s.re) (ht : ti.Mem s.im)
    (hlog : (logPair213 k).Mem (Real.log x)) :
    (integrandBox213 si ti k).1.Mem (((x : ℂ)) ^ (-s - 1)).re ∧
      (integrandBox213 si ti k).2.Mem (((x : ℂ)) ^ (-s - 1)).im := by
  have hU : (expReBox213 si k).Mem (-(s.re + 1) * Real.log x) :=
    RatInterval.mem_mul
      (RatInterval.mem_neg (RatInterval.mem_add hσ RatInterval.mem_one)) hlog
  have hV : (expImBox213 ti k).Mem (-s.im * Real.log x) :=
    RatInterval.mem_mul (RatInterval.mem_neg ht) hlog
  have hce := RatInterval.cexp_mem_cexpAll208 hU hV
  have hform : ((x : ℂ)) ^ (-s - 1) =
      Complex.exp (((-(s.re + 1) * Real.log x : ℝ) : ℂ) +
        ((-s.im * Real.log x : ℝ) : ℂ) * Complex.I) := by
    have h := cpow_real_eq_exp208 hx (s + 1)
    rw [show (-s - 1) = -(s + 1) by ring]
    simpa using h
  rw [hform]
  exact hce

/-- **The correlated pair box (Phase 213 version):** `s · ∫_{2k+1}^{2k+2}
x^{-s-1} dx` enclosed by multiplying the `s`-box with the integral box:
`Re = σ·Jre - t·Jim`, `Im = σ·Jim + t·Jre`.  Identical in form to
`pairBox208`, but with the computable `logPair213` (hence `logI212`) in
place of `logPair208`/`logI207`. -/
def pairBox213 (si ti : RatInterval) (k : ℕ) : RatInterval × RatInterval :=
  ((si.mul (integralBox213 si ti k).1).sub (ti.mul (integralBox213 si ti k).2),
    (si.mul (integralBox213 si ti k).2).add (ti.mul (integralBox213 si ti k).1))

/-- **Membership for the correlated pair box:** for `k < 64`, `1/2 ≤ si.lo`
(hence `0 < Re s`), and `s ∈ si × ti`, `pairBox213 si ti k` encloses the
paired eta term `(2k+1)^{-s} - (2k+2)^{-s}`.  Adapted from
`mem_pairBox208`. -/
theorem mem_pairBox213 (si ti : RatInterval) (h1 : (1 / 2 : ℚ) ≤ si.lo)
    (s : ℂ) (hσ : si.Mem s.re) (ht : ti.Mem s.im) {k : ℕ} (hk : k < 64) :
    (pairBox213 si ti k).1.Mem (etaPair203 s k).re ∧
      (pairBox213 si ti k).2.Mem (etaPair203 s k).im := by
  have hσpos : (0 : ℝ) < s.re := by
    have h2 : ((1 / 2 : ℚ) : ℝ) ≤ ((si.lo : ℚ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith [hσ.1, h2]
  set a : ℝ := (((2 * k + 1 : ℕ)) : ℝ) with ha_def
  set b : ℝ := (((2 * k + 2 : ℕ)) : ℝ) with hb_def
  have hab : a ≤ b := by
    rw [ha_def, hb_def]
    exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2)
  have hlen : b - a = 1 := by
    rw [ha_def, hb_def]
    push_cast
    ring
  have hcont : ContinuousOn (fun x : ℝ => ((x : ℂ)) ^ (-s - 1)) (Set.Icc a b) := by
    have h := continuousOn_cpow208 (s := s) (a := a) (by
      rw [ha_def]; exact_mod_cast (by omega : 0 < 2 * k + 1))
    have hb2 : b = a + 1 := by
      rw [ha_def, hb_def]; push_cast; ring
    rw [hb2]
    exact h
  have hInt : IntervalIntegrable (fun x : ℝ => ((x : ℂ)) ^ (-s - 1)) volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hIntRe : IntervalIntegrable (fun x : ℝ => (((x : ℂ)) ^ (-s - 1)).re) volume a b :=
    (Complex.continuous_re.comp_continuousOn hcont).intervalIntegrable_of_Icc hab
  have hIntIm : IntervalIntegrable (fun x : ℝ => (((x : ℂ)) ^ (-s - 1)).im) volume a b :=
    (Complex.continuous_im.comp_continuousOn hcont).intervalIntegrable_of_Icc hab
  have hmemInt : ∀ x ∈ Set.Icc a b,
      (integrandBox213 si ti k).1.Mem (((x : ℂ)) ^ (-s - 1)).re ∧
        (integrandBox213 si ti k).2.Mem (((x : ℂ)) ^ (-s - 1)).im := by
    intro x hx
    have hxpos : 0 < x := by
      have h1 : (0 : ℝ) < a := by
        rw [ha_def]; exact_mod_cast (by omega : 0 < 2 * k + 1)
      linarith [hx.1]
    have hlog : (logPair213 k).Mem (Real.log x) :=
      mem_logPair213 hk hx.1 hx.2
    exact mem_integrandBox213 hxpos hσ ht hlog
  have hJre : (integralBox213 si ti k).1.Mem ((∫ x in a..b, ((x : ℂ)) ^ (-s - 1)).re) := by
    have hre : (∫ x in a..b, ((x : ℂ)) ^ (-s - 1)).re =
        ∫ x in a..b, (((x : ℂ)) ^ (-s - 1)).re := by
      simpa using (intervalIntegral.intervalIntegral_re hInt).symm
    rw [hre]
    exact mem_intervalIntegral208 hab hIntRe (fun x hx => (hmemInt x hx).1) hlen
  have hJim : (integralBox213 si ti k).2.Mem ((∫ x in a..b, ((x : ℂ)) ^ (-s - 1)).im) := by
    have him : (∫ x in a..b, ((x : ℂ)) ^ (-s - 1)).im =
        ∫ x in a..b, (((x : ℂ)) ^ (-s - 1)).im := by
      simpa using (intervalIntegral.intervalIntegral_im hInt).symm
    rw [him]
    exact mem_intervalIntegral208 hab hIntIm (fun x hx => (hmemInt x hx).2) hlen
  have hform := etaPair_eq_s_mul_integral208 s hσpos k
  constructor
  · have hre : (etaPair203 s k).re =
        s.re * (∫ x in a..b, ((x : ℂ)) ^ (-s - 1)).re -
          s.im * (∫ x in a..b, ((x : ℂ)) ^ (-s - 1)).im := by
      rw [hform, Complex.mul_re]
    rw [hre]
    exact RatInterval.mem_sub (RatInterval.mem_mul hσ hJre) (RatInterval.mem_mul ht hJim)
  · have him : (etaPair203 s k).im =
        s.re * (∫ x in a..b, ((x : ℂ)) ^ (-s - 1)).im +
          s.im * (∫ x in a..b, ((x : ℂ)) ^ (-s - 1)).re := by
      rw [hform, Complex.mul_im]
    rw [him]
    exact RatInterval.mem_add (RatInterval.mem_mul hσ hJim) (RatInterval.mem_mul ht hJre)

/-- Real part of the correlated partial-sum box over `K` pairs. -/
def partialReal213 (si ti : RatInterval) (K : ℕ) : RatInterval :=
  RatInterval.sumRange206 (fun k => (pairBox213 si ti k).1) K

/-- Imaginary part of the correlated partial-sum box over `K` pairs. -/
def partialIm213 (si ti : RatInterval) (K : ℕ) : RatInterval :=
  RatInterval.sumRange206 (fun k => (pairBox213 si ti k).2) K

/-- **Membership for the correlated partial sum** for `K ≤ 64`. -/
theorem mem_partial213 (si ti : RatInterval) (h1 : (1 / 2 : ℚ) ≤ si.lo)
    (s : ℂ) (hσ : si.Mem s.re) (ht : ti.Mem s.im) (K : ℕ) (hK : K ≤ 64) :
    (partialReal213 si ti K).Mem (∑ k ∈ Finset.range K, (etaPair203 s k).re) ∧
      (partialIm213 si ti K).Mem (∑ k ∈ Finset.range K, (etaPair203 s k).im) :=
  ⟨RatInterval.mem_sumRange206 _ _ K
      fun k hk => (mem_pairBox213 si ti h1 s hσ ht (by omega)).1,
    RatInterval.mem_sumRange206 _ _ K
      fun k hk => (mem_pairBox213 si ti h1 s hσ ht (by omega)).2⟩

/-! ## 3. The generic tail ball and the `K = 64` enclosure -/

/-- Generic norm bound on `[1/2, 1] × [3/4, 2]`: `‖s‖ ≤ 9/4`
(since `‖s‖² ≤ 1 + 4 = 5 ≤ (9/4)²`). -/
theorem norm_le213_generic {s : ℂ} (hσ1 : (1 / 2 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 1)
    (ht1 : (3 / 4 : ℝ) ≤ s.im) (ht2 : s.im ≤ 2) : ‖s‖ ≤ 9 / 4 := by
  have hre2 : s.re ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - s.re by linarith)
      (show (0 : ℝ) ≤ 1 + s.re by linarith)]
  have him2 : s.im ^ 2 ≤ 4 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 - s.im by linarith)
      (show (0 : ℝ) ≤ 2 + s.im by linarith)]
  have hsq : ‖s‖ ^ 2 ≤ (9 / 4 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [hre2, him2]
  nlinarith [norm_nonneg s]

/-- **Generic tail at `K = 64`:** for `1/2 ≤ Re s ≤ 1`, `3/4 ≤ Im s ≤ 2`,
the tail is `≤ 9/22`, since `‖s‖ ≤ 9/4`, `128^{-Re s} ≤ 128^{-1/2} ≤ 1/11`
and `1/Re s ≤ 2`. -/
theorem tail_le213_generic {s : ℂ} (hσ1 : (1 / 2 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 1)
    (ht1 : (3 / 4 : ℝ) ≤ s.im) (ht2 : s.im ≤ 2) :
    ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ (9 / 22 : ℝ) := by
  have hs0 : (0 : ℝ) < s.re := by linarith
  have htail := norm_dirichletEta_tail_le205 s hσ1 (K := 64) (by norm_num)
  rw [show (2 * (64 : ℕ) : ℝ) = 128 by norm_num] at htail
  refine htail.trans ?_
  have hpow : (128 : ℝ) ^ (-s.re) ≤ 1 / 11 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans
      rpow128_neg_half_le210
  have hinv : 1 / s.re ≤ 2 := by
    rw [div_le_iff₀ hs0]
    linarith
  have hnorm := norm_le213_generic hσ1 hσ2 ht1 ht2
  calc ‖s‖ * (128 : ℝ) ^ (-s.re) / s.re
      = ‖s‖ * ((128 : ℝ) ^ (-s.re) * (1 / s.re)) := by ring
    _ ≤ (9 / 4) * ((1 / 11) * 2) := by
        have h2 : (128 : ℝ) ^ (-s.re) * (1 / s.re) ≤ (1 / 11) * 2 :=
          mul_le_mul hpow hinv (by positivity) (by norm_num)
        exact mul_le_mul hnorm h2 (by positivity) (by norm_num)
    _ = 9 / 22 := by norm_num

/-- The generic tail ball `[-9/22, 9/22]` for the `K = 64` enclosure. -/
def tailBall213 : RatInterval := ⟨-9 / 22, 9 / 22, by norm_num⟩

/-- Membership in the generic tail ball from an absolute-value bound. -/
theorem mem_tailBall213 {x : ℝ} (h : |x| ≤ (9 / 22 : ℝ)) : tailBall213.Mem x := by
  have h2 := abs_le.mp h
  have hlo : ((tailBall213.lo : ℚ) : ℝ) = -(9 / 22) := by norm_num [tailBall213]
  have hhi : ((tailBall213.hi : ℚ) : ℝ) = (9 / 22) := by norm_num [tailBall213]
  constructor
  · rw [hlo]; exact h2.1
  · rw [hhi]; exact h2.2

/-- **The `K = 64` correlated eta enclosure with the computable log table:**
the Phase 213 partial sum over `64` pairs plus the generic `9/22` tail ball. -/
def enclosure213 (si ti : RatInterval) : RatInterval × RatInterval :=
  ((partialReal213 si ti 64).add tailBall213,
    (partialIm213 si ti 64).add tailBall213)

/-- **Membership for the `K = 64` enclosure:** for `S ⊆ [1/2, 1]`,
`T ⊆ [3/4, 2]` and `s ∈ S × T`, both components of `η(s)` lie in
`enclosure213 S T`. -/
theorem mem_enclosure213 (si ti : RatInterval) (h1 : (1 / 2 : ℚ) ≤ si.lo)
    (hσhi : si.hi ≤ 1) (htlo : (3 / 4 : ℚ) ≤ ti.lo) (hthi : ti.hi ≤ 2)
    (s : ℂ) (hσ : si.Mem s.re) (ht : ti.Mem s.im) :
    (enclosure213 si ti).1.Mem (dirichletEta s).re ∧
      (enclosure213 si ti).2.Mem (dirichletEta s).im := by
  have hσ1R : (1 / 2 : ℝ) ≤ s.re := by
    have h2 : ((1 / 2 : ℚ) : ℝ) ≤ ((si.lo : ℚ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith [hσ.1, h2]
  have hσ2R : s.re ≤ 1 := by
    have h2 : ((si.hi : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) := by exact_mod_cast hσhi
    push_cast at h2
    linarith [hσ.2, h2]
  have ht1R : (3 / 4 : ℝ) ≤ s.im := by
    have h2 : ((3 / 4 : ℚ) : ℝ) ≤ ((ti.lo : ℚ) : ℝ) := by exact_mod_cast htlo
    push_cast at h2
    linarith [ht.1, h2]
  have ht2R : s.im ≤ 2 := by
    have h2 : ((ti.hi : ℚ) : ℝ) ≤ ((2 : ℚ) : ℝ) := by exact_mod_cast hthi
    push_cast at h2
    linarith [ht.2, h2]
  have hpart := mem_partial213 si ti h1 s hσ ht 64 (by norm_num)
  have htail := tail_le213_generic hσ1R hσ2R ht1R ht2R
  have hballre : tailBall213.Mem
      (dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k).re :=
    mem_tailBall213 ((Complex.abs_re_le_norm _).trans htail)
  have hballim : tailBall213.Mem
      (dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k).im :=
    mem_tailBall213 ((Complex.abs_im_le_norm _).trans htail)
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

/-! ## 4. Narrow boxes (width `1/64`) -/

/-- σ-box of boxes a and b: `[1/2, 33/64]`. -/
def boxS213a : RatInterval := ⟨1 / 2, 33 / 64, by norm_num⟩

/-- σ-box of boxes c and d: `[3/4, 49/64]`. -/
def boxS213c : RatInterval := ⟨3 / 4, 49 / 64, by norm_num⟩

/-- t-box of boxes a and c: `[3/4, 49/64]`. -/
def boxT213a : RatInterval := ⟨3 / 4, 49 / 64, by norm_num⟩

/-- t-box of boxes b and d: `[1, 65/64]`. -/
def boxT213b : RatInterval := ⟨1, 65 / 64, by norm_num⟩

theorem boxS213a_lo : ((boxS213a.lo : ℚ) : ℝ) = (1 / 2 : ℝ) := by norm_num [boxS213a]
theorem boxS213a_hi : ((boxS213a.hi : ℚ) : ℝ) = (33 / 64 : ℝ) := by norm_num [boxS213a]
theorem boxS213c_lo : ((boxS213c.lo : ℚ) : ℝ) = (3 / 4 : ℝ) := by norm_num [boxS213c]
theorem boxS213c_hi : ((boxS213c.hi : ℚ) : ℝ) = (49 / 64 : ℝ) := by norm_num [boxS213c]
theorem boxT213a_lo : ((boxT213a.lo : ℚ) : ℝ) = (3 / 4 : ℝ) := by norm_num [boxT213a]
theorem boxT213a_hi : ((boxT213a.hi : ℚ) : ℝ) = (49 / 64 : ℝ) := by norm_num [boxT213a]
theorem boxT213b_lo : ((boxT213b.lo : ℚ) : ℝ) = (1 : ℝ) := by norm_num [boxT213b]
theorem boxT213b_hi : ((boxT213b.hi : ℚ) : ℝ) = (65 / 64 : ℝ) := by norm_num [boxT213b]

/-! ## 5. Per-box norm and tail bounds -/

/-- Norm bound from a bound on `re² + im²`. -/
theorem norm_le213_of_sq {s : ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : s.re ^ 2 + s.im ^ 2 ≤ c ^ 2) : ‖s‖ ≤ c := by
  have hsq : ‖s‖ ^ 2 ≤ c ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [h]
  nlinarith [norm_nonneg s]

/-- `‖s‖ ≤ 15/16` on box a (`σ ≤ 33/64`, `t ≤ 49/64`): `σ² + t² ≤ 3490/4096 ≤ (15/16)²`. -/
theorem norm_le213_a {s : ℂ} (hσ1 : (1 / 2 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 33 / 64)
    (ht1 : (3 / 4 : ℝ) ≤ s.im) (ht2 : s.im ≤ 49 / 64) : ‖s‖ ≤ 15 / 16 := by
  apply norm_le213_of_sq (by norm_num)
  have hre2 : s.re ^ 2 ≤ (33 / 64) ^ 2 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 33 / 64 - s.re by linarith)
      (show (0 : ℝ) ≤ 33 / 64 + s.re by linarith)]
  have him2 : s.im ^ 2 ≤ (49 / 64) ^ 2 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 49 / 64 - s.im by linarith)
      (show (0 : ℝ) ≤ 49 / 64 + s.im by linarith)]
  nlinarith [hre2, him2]

/-- `‖s‖ ≤ 8/7` on box b (`σ ≤ 33/64`, `t ≤ 65/64`). -/
theorem norm_le213_b {s : ℂ} (hσ1 : (1 / 2 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 33 / 64)
    (ht1 : (1 : ℝ) ≤ s.im) (ht2 : s.im ≤ 65 / 64) : ‖s‖ ≤ 8 / 7 := by
  apply norm_le213_of_sq (by norm_num)
  have hre2 : s.re ^ 2 ≤ (33 / 64) ^ 2 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 33 / 64 - s.re by linarith)
      (show (0 : ℝ) ≤ 33 / 64 + s.re by linarith)]
  have him2 : s.im ^ 2 ≤ (65 / 64) ^ 2 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 65 / 64 - s.im by linarith)
      (show (0 : ℝ) ≤ 65 / 64 + s.im by linarith)]
  nlinarith [hre2, him2]

/-- `‖s‖ ≤ 9/8` on box c (`σ, t ≤ 49/64`). -/
theorem norm_le213_c {s : ℂ} (hσ1 : (3 / 4 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 49 / 64)
    (ht1 : (3 / 4 : ℝ) ≤ s.im) (ht2 : s.im ≤ 49 / 64) : ‖s‖ ≤ 9 / 8 := by
  apply norm_le213_of_sq (by norm_num)
  have hre2 : s.re ^ 2 ≤ (49 / 64) ^ 2 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 49 / 64 - s.re by linarith)
      (show (0 : ℝ) ≤ 49 / 64 + s.re by linarith)]
  have him2 : s.im ^ 2 ≤ (49 / 64) ^ 2 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 49 / 64 - s.im by linarith)
      (show (0 : ℝ) ≤ 49 / 64 + s.im by linarith)]
  nlinarith [hre2, him2]

/-- `‖s‖ ≤ 9/7` on box d (`σ ≤ 49/64`, `t ≤ 65/64`). -/
theorem norm_le213_d {s : ℂ} (hσ1 : (3 / 4 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 49 / 64)
    (ht1 : (1 : ℝ) ≤ s.im) (ht2 : s.im ≤ 65 / 64) : ‖s‖ ≤ 9 / 7 := by
  apply norm_le213_of_sq (by norm_num)
  have hre2 : s.re ^ 2 ≤ (49 / 64) ^ 2 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 49 / 64 - s.re by linarith)
      (show (0 : ℝ) ≤ 49 / 64 + s.re by linarith)]
  have him2 : s.im ^ 2 ≤ (65 / 64) ^ 2 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 65 / 64 - s.im by linarith)
      (show (0 : ℝ) ≤ 65 / 64 + s.im by linarith)]
  nlinarith [hre2, him2]

/-- Tail at `K = 64` on box a: `≤ 15/88 = (15/16)·(1/11)·2`. -/
theorem tail_le213_a {s : ℂ} (hσ1 : (1 / 2 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 33 / 64)
    (ht1 : (3 / 4 : ℝ) ≤ s.im) (ht2 : s.im ≤ 49 / 64) :
    ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ (15 / 88 : ℝ) := by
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
  have hnorm := norm_le213_a hσ1 hσ2 ht1 ht2
  calc ‖s‖ * (128 : ℝ) ^ (-s.re) / s.re
      = ‖s‖ * ((128 : ℝ) ^ (-s.re) * (1 / s.re)) := by ring
    _ ≤ (15 / 16) * ((1 / 11) * 2) :=
        mul_le_mul hnorm
          (mul_le_mul hpow hinv (by positivity) (by norm_num))
          (by positivity) (by norm_num)
    _ = 15 / 88 := by norm_num

/-- Tail at `K = 64` on box b: `≤ 16/77 = (8/7)·(1/11)·2`. -/
theorem tail_le213_b {s : ℂ} (hσ1 : (1 / 2 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 33 / 64)
    (ht1 : (1 : ℝ) ≤ s.im) (ht2 : s.im ≤ 65 / 64) :
    ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ (16 / 77 : ℝ) := by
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
  have hnorm := norm_le213_b hσ1 hσ2 ht1 ht2
  calc ‖s‖ * (128 : ℝ) ^ (-s.re) / s.re
      = ‖s‖ * ((128 : ℝ) ^ (-s.re) * (1 / s.re)) := by ring
    _ ≤ (8 / 7) * ((1 / 11) * 2) :=
        mul_le_mul hnorm
          (mul_le_mul hpow hinv (by positivity) (by norm_num))
          (by positivity) (by norm_num)
    _ = 16 / 77 := by norm_num

/-- Tail at `K = 64` on box c: `≤ 3/64 = (9/8)·(1/32)·(4/3)`, using
`128^{-σ} ≤ 1/32` for `σ ≥ 3/4` (Phase 210). -/
theorem tail_le213_c {s : ℂ} (hσ1 : (3 / 4 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 49 / 64)
    (ht1 : (3 / 4 : ℝ) ≤ s.im) (ht2 : s.im ≤ 49 / 64) :
    ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ (3 / 64 : ℝ) := by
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
  have hnorm := norm_le213_c hσ1 hσ2 ht1 ht2
  calc ‖s‖ * (128 : ℝ) ^ (-s.re) / s.re
      = ‖s‖ * ((128 : ℝ) ^ (-s.re) * (1 / s.re)) := by ring
    _ ≤ (9 / 8) * ((1 / 32) * (4 / 3)) :=
        mul_le_mul hnorm
          (mul_le_mul hpow hinv (by positivity) (by norm_num))
          (by positivity) (by norm_num)
    _ = 3 / 64 := by norm_num

/-- Tail at `K = 64` on box d: `≤ 3/56 = (9/7)·(1/32)·(4/3)`. -/
theorem tail_le213_d {s : ℂ} (hσ1 : (3 / 4 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 49 / 64)
    (ht1 : (1 : ℝ) ≤ s.im) (ht2 : s.im ≤ 65 / 64) :
    ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ (3 / 56 : ℝ) := by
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
  have hnorm := norm_le213_d hσ1 hσ2 ht1 ht2
  calc ‖s‖ * (128 : ℝ) ^ (-s.re) / s.re
      = ‖s‖ * ((128 : ℝ) ^ (-s.re) * (1 / s.re)) := by ring
    _ ≤ (9 / 7) * ((1 / 32) * (4 / 3)) :=
        mul_le_mul hnorm
          (mul_le_mul hpow hinv (by positivity) (by norm_num))
          (by positivity) (by norm_num)
    _ = 3 / 56 := by norm_num

/-! ## 6. Kernel certificates: `norm_num` on the `K = 64` partial lower endpoints

Each certificate unfolds the full 64-pair sum (with the computable
`logI212` table) and checks the resulting exact-rational lower endpoint.
Exact-rational simulation of the same interval operations (evidence only)
gives partial real lower endpoints `≈ 0.148` (a), `≈ -0.0716` (b),
`≈ 0.1548` (c), `≈ -0.0009` (d); the thresholds below are those values
rounded down to the stated rationals, so that subtracting the per-box
tail gives the `c` in `eta_box213_a/b/c/d`. -/

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
/-- **Kernel certificate, box a:** the real-part lower endpoint of the
`K = 64` partial enclosure on `[1/2, 33/64] × [3/4, 49/64]` is at least
`53/440` (so minus the tail `15/88` it is `≥ -1/20`), by exact rational
`norm_num` unfolding the whole 64-pair sum through `logI212`. -/
theorem partialReal213_a_lo :
    (53 / 440 : ℚ) ≤ (partialReal213 boxS213a boxT213a 64).lo := by
  norm_num (config := { maxSteps := 10000000 }) [partialReal213, pairBox213,
    integralBox213, integrandBox213, expReBox213, expImBox213, logPair213,
    logI212, logCell212, logCell211, k212, k212Raw, boxS213a, boxS213c,
    boxT213a, boxT213b, RatInterval.sumRange206, RatInterval.expAll208,
    RatInterval.expRatAll, RatInterval.expScale, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, RatInterval.pow,
    RatInterval.cosRatLip, RatInterval.sinRatLip, RatInterval.cosTaylorRat,
    RatInterval.sinTaylorRat, RatInterval.cosRem, RatInterval.sinRem,
    RatInterval.mid, RatInterval.radius, RatInterval.add, RatInterval.sub,
    RatInterval.neg, RatInterval.mul, RatInterval.point, RatInterval.one]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
/-- **Kernel certificate, box b:** the real-part lower endpoint of the
`K = 64` partial enclosure on `[1/2, 33/64] × [1, 65/64]` is at least
`-71/770` (so minus the tail `16/77` it is `≥ -3/10`), by exact rational
`norm_num`. -/
theorem partialReal213_b_lo :
    (-71 / 770 : ℚ) ≤ (partialReal213 boxS213a boxT213b 64).lo := by
  norm_num (config := { maxSteps := 10000000 }) [partialReal213, pairBox213,
    integralBox213, integrandBox213, expReBox213, expImBox213, logPair213,
    logI212, logCell212, logCell211, k212, k212Raw, boxS213a, boxS213c,
    boxT213a, boxT213b, RatInterval.sumRange206, RatInterval.expAll208,
    RatInterval.expRatAll, RatInterval.expScale, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, RatInterval.pow,
    RatInterval.cosRatLip, RatInterval.sinRatLip, RatInterval.cosTaylorRat,
    RatInterval.sinTaylorRat, RatInterval.cosRem, RatInterval.sinRem,
    RatInterval.mid, RatInterval.radius, RatInterval.add, RatInterval.sub,
    RatInterval.neg, RatInterval.mul, RatInterval.point, RatInterval.one]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
/-- **Kernel certificate, box c:** the real-part lower endpoint of the
`K = 64` partial enclosure on `[3/4, 49/64] × [3/4, 49/64]` is at least
`47/320` (so minus the tail `3/64` it is `≥ 1/10`), by exact rational
`norm_num`. -/
theorem partialReal213_c_lo :
    (47 / 320 : ℚ) ≤ (partialReal213 boxS213c boxT213a 64).lo := by
  norm_num (config := { maxSteps := 10000000 }) [partialReal213, pairBox213,
    integralBox213, integrandBox213, expReBox213, expImBox213, logPair213,
    logI212, logCell212, logCell211, k212, k212Raw, boxS213a, boxS213c,
    boxT213a, boxT213b, RatInterval.sumRange206, RatInterval.expAll208,
    RatInterval.expRatAll, RatInterval.expScale, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, RatInterval.pow,
    RatInterval.cosRatLip, RatInterval.sinRatLip, RatInterval.cosTaylorRat,
    RatInterval.sinTaylorRat, RatInterval.cosRem, RatInterval.sinRem,
    RatInterval.mid, RatInterval.radius, RatInterval.add, RatInterval.sub,
    RatInterval.neg, RatInterval.mul, RatInterval.point, RatInterval.one]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
/-- **Kernel certificate, box d:** the real-part lower endpoint of the
`K = 64` partial enclosure on `[3/4, 49/64] × [1, 65/64]` is at least
`-5/168` (so minus the tail `3/56` it is `≥ -1/12`), by exact rational
`norm_num`. -/
theorem partialReal213_d_lo :
    (-5 / 168 : ℚ) ≤ (partialReal213 boxS213c boxT213b 64).lo := by
  norm_num (config := { maxSteps := 10000000 }) [partialReal213, pairBox213,
    integralBox213, integrandBox213, expReBox213, expImBox213, logPair213,
    logI212, logCell212, logCell211, k212, k212Raw, boxS213a, boxS213c,
    boxT213a, boxT213b, RatInterval.sumRange206, RatInterval.expAll208,
    RatInterval.expRatAll, RatInterval.expScale, RatInterval.expRat,
    RatInterval.expTaylor, RatInterval.expRem, RatInterval.pow,
    RatInterval.cosRatLip, RatInterval.sinRatLip, RatInterval.cosTaylorRat,
    RatInterval.sinTaylorRat, RatInterval.cosRem, RatInterval.sinRem,
    RatInterval.mid, RatInterval.radius, RatInterval.add, RatInterval.sub,
    RatInterval.neg, RatInterval.mul, RatInterval.point, RatInterval.one]

/-! ## 7. Box lower bounds for `‖η(s)‖` -/

/-- Helper: from a lower bound `c + t` on the partial-enclosure real lower
endpoint and a tail bound `t`, conclude `c ≤ ‖η(s)‖` on `si × ti`. -/
theorem eta_norm_ge213_of_partial (si ti : RatInterval) (h1 : (1 / 2 : ℚ) ≤ si.lo)
    (s : ℂ) (hσ : si.Mem s.re) (ht : ti.Mem s.im) {c t : ℝ}
    (hlo : c + t ≤ ((partialReal213 si ti 64).lo : ℝ))
    (htail : ‖dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k‖ ≤ t) :
    c ≤ ‖dirichletEta s‖ := by
  have hpart := (mem_partial213 si ti h1 s hσ ht 64 (by norm_num)).1
  have htailre : |(dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k).re| ≤ t :=
    (Complex.abs_re_le_norm _).trans htail
  have hre : (dirichletEta s).re
      = (∑ k ∈ Finset.range 64, (etaPair203 s k).re)
        + (dirichletEta s - ∑ k ∈ Finset.range 64, etaPair203 s k).re := by
    rw [← re_sum206, ← Complex.add_re]
    ring_nf
  calc c ≤ ((partialReal213 si ti 64).lo : ℝ) - t := by linarith [hlo]
    _ ≤ (∑ k ∈ Finset.range 64, (etaPair203 s k).re) - t := by linarith [hpart.1]
    _ ≤ (dirichletEta s).re := by
        have h2 := (abs_le.mp htailre).1
        linarith [hre, h2]
    _ ≤ |(dirichletEta s).re| := le_abs_self _
    _ ≤ ‖dirichletEta s‖ := Complex.abs_re_le_norm _

/-- **Box a certificate:** for `s` with `1/2 ≤ Re s ≤ 33/64` and
`3/4 ≤ Im s ≤ 49/64`, `‖η(s)‖ ≥ -1/20`.  The kernel lower endpoint
(`53/440`) minus the per-box tail (`15/88`) is exactly `-1/20`; the
honest achieved constant on this box is negative (the partial endpoint
`≈ 0.148` does not beat the `K = 64` tail bound `≈ 0.170`). -/
theorem eta_box213_a :
    ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 33 / 64 → (3 / 4 : ℝ) ≤ s.im →
      s.im ≤ 49 / 64 → (-1 / 20 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht1 ht2
  have hσ : boxS213a.Mem s.re := by
    constructor
    · rw [boxS213a_lo]; exact hσ1
    · rw [boxS213a_hi]; exact hσ2
  have ht : boxT213a.Mem s.im := by
    constructor
    · rw [boxT213a_lo]; exact ht1
    · rw [boxT213a_hi]; exact ht2
  have hR : ((53 / 440 : ℚ) : ℝ) ≤ ((partialReal213 boxS213a boxT213a 64).lo : ℝ) := by
    exact_mod_cast partialReal213_a_lo
  norm_num at hR
  refine eta_norm_ge213_of_partial boxS213a boxT213a (by norm_num [boxS213a]) s hσ ht
    (c := (-1 / 20 : ℝ)) (t := (15 / 88 : ℝ)) ?_ (tail_le213_a hσ1 hσ2 ht1 ht2)
  linarith [hR]

/-- **Box b certificate:** for `s` with `1/2 ≤ Re s ≤ 33/64` and
`1 ≤ Im s ≤ 65/64`, `‖η(s)‖ ≥ -3/10`.  Honest achieved constant:
kernel endpoint (`-71/770`) minus tail (`16/77`) is `-3/10`. -/
theorem eta_box213_b :
    ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 33 / 64 → (1 : ℝ) ≤ s.im →
      s.im ≤ 65 / 64 → (-3 / 10 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht1 ht2
  have hσ : boxS213a.Mem s.re := by
    constructor
    · rw [boxS213a_lo]; exact hσ1
    · rw [boxS213a_hi]; exact hσ2
  have ht : boxT213b.Mem s.im := by
    constructor
    · rw [boxT213b_lo]; exact ht1
    · rw [boxT213b_hi]; exact ht2
  have hR : (((-71 / 770 : ℚ)) : ℝ) ≤ ((partialReal213 boxS213a boxT213b 64).lo : ℝ) := by
    exact_mod_cast partialReal213_b_lo
  norm_num at hR
  refine eta_norm_ge213_of_partial boxS213a boxT213b (by norm_num [boxS213a]) s hσ ht
    (c := (-3 / 10 : ℝ)) (t := (16 / 77 : ℝ)) ?_ (tail_le213_b hσ1 hσ2 ht1 ht2)
  linarith [hR]

/-- **Box c certificate:** for `s` with `3/4 ≤ Re s ≤ 49/64` and
`3/4 ≤ Im s ≤ 49/64`, `‖η(s)‖ ≥ 1/10`.  Kernel endpoint (`47/320`)
minus tail (`3/64`) is `1/10`, by `norm_num` on the enclosure. -/
theorem eta_box213_c :
    ∀ s : ℂ, (3 / 4 : ℝ) ≤ s.re → s.re ≤ 49 / 64 → (3 / 4 : ℝ) ≤ s.im →
      s.im ≤ 49 / 64 → (1 / 10 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht1 ht2
  have hσ : boxS213c.Mem s.re := by
    constructor
    · rw [boxS213c_lo]; exact hσ1
    · rw [boxS213c_hi]; exact hσ2
  have ht : boxT213a.Mem s.im := by
    constructor
    · rw [boxT213a_lo]; exact ht1
    · rw [boxT213a_hi]; exact ht2
  have hR : ((47 / 320 : ℚ) : ℝ) ≤ ((partialReal213 boxS213c boxT213a 64).lo : ℝ) := by
    exact_mod_cast partialReal213_c_lo
  norm_num at hR
  refine eta_norm_ge213_of_partial boxS213c boxT213a (by norm_num [boxS213c]) s hσ ht
    (c := (1 / 10 : ℝ)) (t := (3 / 64 : ℝ)) ?_ (tail_le213_c hσ1 hσ2 ht1 ht2)
  linarith [hR]

/-- **Box d certificate:** for `s` with `3/4 ≤ Re s ≤ 49/64` and
`1 ≤ Im s ≤ 65/64`, `‖η(s)‖ ≥ -1/12`.  Honest achieved constant:
kernel endpoint (`-5/168`) minus tail (`3/56`) is `-1/12`. -/
theorem eta_box213_d :
    ∀ s : ℂ, (3 / 4 : ℝ) ≤ s.re → s.re ≤ 49 / 64 → (1 : ℝ) ≤ s.im →
      s.im ≤ 65 / 64 → (-1 / 12 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht1 ht2
  have hσ : boxS213c.Mem s.re := by
    constructor
    · rw [boxS213c_lo]; exact hσ1
    · rw [boxS213c_hi]; exact hσ2
  have ht : boxT213b.Mem s.im := by
    constructor
    · rw [boxT213b_lo]; exact ht1
    · rw [boxT213b_hi]; exact ht2
  have hR : (((-5 / 168 : ℚ)) : ℝ) ≤ ((partialReal213 boxS213c boxT213b 64).lo : ℝ) := by
    exact_mod_cast partialReal213_d_lo
  norm_num at hR
  refine eta_norm_ge213_of_partial boxS213c boxT213b (by norm_num [boxS213c]) s hσ ht
    (c := (-1 / 12 : ℝ)) (t := (3 / 56 : ℝ)) ?_ (tail_le213_d hσ1 hσ2 ht1 ht2)
  linarith [hR]

/-! ## 8. Enclosure instances on the four boxes -/

/-- Box a enclosure instance (generic `9/22` tail ball). -/
theorem mem_enclosure213_a (s : ℂ) (hσ1 : (1 / 2 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 33 / 64)
    (ht1 : (3 / 4 : ℝ) ≤ s.im) (ht2 : s.im ≤ 49 / 64) :
    (enclosure213 boxS213a boxT213a).1.Mem (dirichletEta s).re ∧
      (enclosure213 boxS213a boxT213a).2.Mem (dirichletEta s).im := by
  refine mem_enclosure213 boxS213a boxT213a (by norm_num [boxS213a])
    (by norm_num [boxS213a]) (by norm_num [boxT213a]) (by norm_num [boxT213a]) s ?_ ?_
  · constructor
    · rw [boxS213a_lo]; exact hσ1
    · rw [boxS213a_hi]; exact hσ2
  · constructor
    · rw [boxT213a_lo]; exact ht1
    · rw [boxT213a_hi]; exact ht2

/-- Box b enclosure instance (generic `9/22` tail ball). -/
theorem mem_enclosure213_b (s : ℂ) (hσ1 : (1 / 2 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 33 / 64)
    (ht1 : (1 : ℝ) ≤ s.im) (ht2 : s.im ≤ 65 / 64) :
    (enclosure213 boxS213a boxT213b).1.Mem (dirichletEta s).re ∧
      (enclosure213 boxS213a boxT213b).2.Mem (dirichletEta s).im := by
  refine mem_enclosure213 boxS213a boxT213b (by norm_num [boxS213a])
    (by norm_num [boxS213a]) (by norm_num [boxT213b]) (by norm_num [boxT213b]) s ?_ ?_
  · constructor
    · rw [boxS213a_lo]; exact hσ1
    · rw [boxS213a_hi]; exact hσ2
  · constructor
    · rw [boxT213b_lo]; exact ht1
    · rw [boxT213b_hi]; exact ht2

/-- Box c enclosure instance (generic `9/22` tail ball). -/
theorem mem_enclosure213_c (s : ℂ) (hσ1 : (3 / 4 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 49 / 64)
    (ht1 : (3 / 4 : ℝ) ≤ s.im) (ht2 : s.im ≤ 49 / 64) :
    (enclosure213 boxS213c boxT213a).1.Mem (dirichletEta s).re ∧
      (enclosure213 boxS213c boxT213a).2.Mem (dirichletEta s).im := by
  refine mem_enclosure213 boxS213c boxT213a (by norm_num [boxS213c])
    (by norm_num [boxS213c]) (by norm_num [boxT213a]) (by norm_num [boxT213a]) s ?_ ?_
  · constructor
    · rw [boxS213c_lo]; exact hσ1
    · rw [boxS213c_hi]; exact hσ2
  · constructor
    · rw [boxT213a_lo]; exact ht1
    · rw [boxT213a_hi]; exact ht2

/-- Box d enclosure instance (generic `9/22` tail ball). -/
theorem mem_enclosure213_d (s : ℂ) (hσ1 : (3 / 4 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 49 / 64)
    (ht1 : (1 : ℝ) ≤ s.im) (ht2 : s.im ≤ 65 / 64) :
    (enclosure213 boxS213c boxT213b).1.Mem (dirichletEta s).re ∧
      (enclosure213 boxS213c boxT213b).2.Mem (dirichletEta s).im := by
  refine mem_enclosure213 boxS213c boxT213b (by norm_num [boxS213c])
    (by norm_num [boxS213c]) (by norm_num [boxT213b]) (by norm_num [boxT213b]) s ?_ ?_
  · constructor
    · rw [boxS213c_lo]; exact hσ1
    · rw [boxS213c_hi]; exact hσ2
  · constructor
    · rw [boxT213b_lo]; exact ht1
    · rw [boxT213b_hi]; exact ht2

end ProofGen.Erdos479
