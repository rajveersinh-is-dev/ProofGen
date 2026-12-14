module

public import ProofGen.Erdos479.Phase210ZoneBrackets
public import ProofGen.Erdos479.Phase209LowerMid
public import ProofGen.Erdos479.Phase208MiddleTiling

/-!
# Erdős Problem 479: Phase 231 — eta on the critical line `Re s = 1/2`, `|t| ≤ 2`

## Target and outcome (Tier B: exact closed form + tail + conditional reduction)

The target is `‖η(1/2 + it)‖ ≥ 1/10` for `|t| ≤ 2`. **That statement is not
proved unconditionally here.** What is proved:

* **Exact closed forms at `σ = 1/2`** (Section 1):
  `integral_cpow_succ231` (the FTC antiderivative `x ↦ x^{-s}/(-s)` gives
  `∫_a^{a+1} x^{-s-1} dx = (a^{-s} - (a+1)^{-s})/s` for every `s ≠ 0`);
  `cpow_half231_re`/`cpow_half231_im`
  (`(n^{-1/2-it}).re = n^{-1/2} cos(t log n)`, `.im = -n^{-1/2} sin(t log n)`);
  `etaPair_half_re231` (trig closed form of each pair's real part);
  `re_etaPair_half231` (real part as the integral
  `∫_a^{a+1} x^{-3/2} ((1/2) cos(t log x) + t sin(t log x)) dx`);
  `hasDerivAt_u231` / `integral_u_half231` (the `x = e^u` substitution form:
  the integrand in `u` is `e^{-u/2}((1/2) cos(tu) + t sin(tu))` with exact
  antiderivative `-e^{-u/2} cos(tu)`, cf. Phase 211's `A211` in the `x` variable);
  and `etaPartial_half_re231` (alternating trig closed form of the partial sums).
* **Tail and reduction** (Section 2): `tail_half_2048_231`:
  `‖η(1/2+it) - ∑_{k<2048} P_k‖ ≤ 3/32` for `|t| ≤ 2`, from
  `norm_dirichletEta_tail_le205` (`‖s‖(2K)^{-1/2}/(1/2) ≤ 3/32` at `K = 2048`);
  `norm_eta_half_ge231` (`‖partial‖ - 3/32 ≤ ‖η‖`); and the conditional headline
  `eta_half_lower231_of_partialRe231`: the named hypothesis
  `PartialReHalf231` (`Re` of the `2048`-pair partial is `≥ 1/5` for all
  `|t| ≤ 2`) implies `‖η(1/2+it)‖ ≥ 1/10`. Numerically
  `Re ∑_{k<2048} P_k ≈ 0.59`–`0.76` on `|t| ≤ 2` (evidence only), so the
  hypothesis has large margin, but it is a finite trig-sum certificate that is
  **not** kernel-verified here.
* **Unconditional subrange** (Section 3): `eta_half_lower_small231`:
  `‖η(1/2+it)‖ ≥ 1/100` for `|t| ≤ 3/4`, assembled from Phase 209
  (`[1/2, 9/16] × [-1/2, 1/2]`) and Phase 210 (`[1/2, 1] × {1/2 ≤ |t| ≤ 3/4}`).
* **Certified region** (Section 4): `eta_lower_certified_region231`:
  `‖η(s)‖ ≥ 1/100` on the union of `[1/2,1]×[-1/8,1/8]`,
  `[1/2,9/16]×[-1/2,1/2]`, `[1/2,1]×{1/2≤|t|≤3/4}`, `[1,3/2]×[-2,2]`
  (Phase 208 tiling, `c = 1/20` there) and `[3/2,2]×[-1/2,1/2]`
  (Phase 206, `c = 1/10` there); hence `ζ ≠ 0` on that region
  (`riemannZeta_ne_zero_of_region231`, using `ζ(1) ≠ 0` at the single point
  `s = 1` of the region). The real segment `σ ≥ 1/2`, `t = 0` is covered
  separately by `eta_lower_real231` (Phase 203 alternating-series bound).

## Why Tier A (full line, unconditional) is not claimed

* The Phase 209/210 uniform-bracket zone scheme cannot reach `|t| ≥ 5/4`:
  on a `(t-tile) × (x-zone)` rectangle the bracket minimum is essentially
  `-√(1/4 + t²)` once the rectangle covers a negativity dip
  (Phase 211 proves the dip is attained in every period zone and records the
  resulting negative net for the coarse scheme on `[3/4, 1]`). A fine-cell
  screen (evidence only) stays negative near `t ≈ 1.5`.
* A kernel interval certificate for the `2048`-pair partial is not feasible
  with the current `norm_num`/Taylor machinery (cf. Phase 207 on the cost at
  `K = 512` and the chunked `K = 64` certificates of Phases 213–218, which
  certify scattered `1/64`-boxes but do not cover the line `σ = 1/2`,
  `|t| ≤ 2`). The exact missing finite input is precisely
  `PartialReHalf231` above.

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Finset MeasureTheory
open scoped Topology Interval

noncomputable section

/-! ## 1. The point `1/2 + it` and exact closed forms -/

/-- The point `1/2 + it` on the critical line. -/
def halfLine231 (t : ℝ) : ℂ := ((1 / 2 : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I

/-- Real part of `1/2 + it`. -/
theorem halfLine231_re (t : ℝ) : (halfLine231 t).re = 1 / 2 := by
  simp [halfLine231]

/-- Imaginary part of `1/2 + it`. -/
theorem halfLine231_im (t : ℝ) : (halfLine231 t).im = t := by
  simp [halfLine231]

/-- `1/2 + it ≠ 0`. -/
theorem halfLine231_ne_zero (t : ℝ) : halfLine231 t ≠ 0 := by
  intro h
  have hre := halfLine231_re t
  rw [h] at hre
  simp at hre

/-- `‖1/2 + it‖ ≤ 3` for `|t| ≤ 2`. -/
theorem norm_halfLine231_le {t : ℝ} (ht : |t| ≤ 2) : ‖halfLine231 t‖ ≤ 3 := by
  have ht2 : t ^ 2 ≤ 4 := by
    have h := abs_le.mp ht
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 - t by linarith)
      (show (0 : ℝ) ≤ 2 + t by linarith)]
  have hsq : ‖halfLine231 t‖ ^ 2 = 1 / 4 + t ^ 2 := by
    rw [Complex.sq_norm]
    simp [halfLine231, Complex.normSq_apply]
    ring
  nlinarith [norm_nonneg (halfLine231 t)]

/-- **Exact antiderivative (complex closed form):** for `s ≠ 0` and `a > 0`,
`∫_a^{a+1} x^{-s-1} dx = (a^{-s} - (a+1)^{-s})/s`, by FTC applied to
`y ↦ (y:ℂ)^{-s}/(-s)` (Phase 208's derivative computation). -/
theorem integral_cpow_succ231 {s : ℂ} (hs : s ≠ 0) {a : ℝ} (ha : 0 < a) :
    ∫ x in a..(a + 1), ((x : ℂ)) ^ (-s - 1) =
      (((a : ℂ)) ^ (-s) - (((a + 1 : ℝ)) : ℂ) ^ (-s)) / s := by
  have hderiv : ∀ x ∈ Set.uIcc a (a + 1),
      HasDerivAt (fun y : ℝ => ((y : ℂ)) ^ (-s) / (-s)) (((x : ℂ)) ^ (-s - 1)) x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith : a ≤ a + 1)] at hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    have h := hasDerivAt_ofReal_cpow_const' hxpos.ne' (r := -s - 1) (by
      intro hrr
      apply hs
      linear_combination -hrr)
    have e : (-s - 1) + 1 = -s := by ring
    rw [e] at h
    exact h
  have hint : IntervalIntegrable (fun x : ℝ => ((x : ℂ)) ^ (-s - 1)) volume a (a + 1) :=
    intervalIntegrable_cpow208 ha
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hFTC]
  field_simp
  ring

/-- **Trig closed form, real part:** `(n^{-1/2-it}).re = n^{-1/2} cos(t log n)`
for `n ≥ 1`, from Phase 208's exponential form `cpow_real_eq_exp208`. -/
theorem cpow_half231_re {t : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    (((n : ℂ)) ^ (-(halfLine231 t))).re =
      ((n : ℝ)) ^ (-(1 / 2 : ℝ)) * Real.cos (t * Real.log n) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have e : ((n : ℂ)) = (((n : ℝ)) : ℂ) := by push_cast; ring
  have hform := cpow_real_eq_exp208 hn0 (halfLine231 t)
  rw [e, hform, Complex.exp_re]
  have hzre : (((-(halfLine231 t).re * Real.log (n : ℝ) : ℝ) : ℂ) +
      (((-(halfLine231 t).im * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)).re =
      -(1 / 2) * Real.log (n : ℝ) := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, halfLine231_re, halfLine231_im,
      mul_zero, mul_one, sub_zero, add_zero]
  have hzim : (((-(halfLine231 t).re * Real.log (n : ℝ) : ℝ) : ℂ) +
      (((-(halfLine231 t).im * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)).im =
      -t * Real.log (n : ℝ) := by
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, halfLine231_re, halfLine231_im,
      mul_zero, mul_one, add_zero, zero_add]
  rw [hzre, hzim]
  have hexp : Real.exp (-(1 / 2) * Real.log (n : ℝ)) = ((n : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_def_of_pos hn0]
    congr 1
    ring
  rw [hexp, show (-t * Real.log (n : ℝ)) = -(t * Real.log (n : ℝ)) by ring, Real.cos_neg]

/-- **Trig closed form, imaginary part:** `(n^{-1/2-it}).im = -n^{-1/2} sin(t log n)`. -/
theorem cpow_half231_im {t : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    (((n : ℂ)) ^ (-(halfLine231 t))).im =
      -(((n : ℝ)) ^ (-(1 / 2 : ℝ)) * Real.sin (t * Real.log n)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have e : ((n : ℂ)) = (((n : ℝ)) : ℂ) := by push_cast; ring
  have hform := cpow_real_eq_exp208 hn0 (halfLine231 t)
  rw [e, hform, Complex.exp_im]
  have hzre : (((-(halfLine231 t).re * Real.log (n : ℝ) : ℝ) : ℂ) +
      (((-(halfLine231 t).im * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)).re =
      -(1 / 2) * Real.log (n : ℝ) := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, halfLine231_re, halfLine231_im,
      mul_zero, mul_one, sub_zero, add_zero]
  have hzim : (((-(halfLine231 t).re * Real.log (n : ℝ) : ℝ) : ℂ) +
      (((-(halfLine231 t).im * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)).im =
      -t * Real.log (n : ℝ) := by
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, halfLine231_re, halfLine231_im,
      mul_zero, mul_one, add_zero, zero_add]
  rw [hzre, hzim]
  have hexp : Real.exp (-(1 / 2) * Real.log (n : ℝ)) = ((n : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_def_of_pos hn0]
    congr 1
    ring
  rw [hexp, show (-t * Real.log (n : ℝ)) = -(t * Real.log (n : ℝ)) by ring, Real.sin_neg]
  ring

/-- **Trig closed form of a pair's real part** on the critical line:
`Re P_k = (2k+1)^{-1/2} cos(t log(2k+1)) - (2k+2)^{-1/2} cos(t log(2k+2))`. -/
theorem etaPair_half_re231 (t : ℝ) (k : ℕ) :
    (etaPair203 (halfLine231 t) k).re =
      (((2 * k + 1 : ℕ)) : ℝ) ^ (-(1 / 2 : ℝ)) *
          Real.cos (t * Real.log (((2 * k + 1 : ℕ)) : ℝ)) -
        (((2 * k + 2 : ℕ)) : ℝ) ^ (-(1 / 2 : ℝ)) *
          Real.cos (t * Real.log (((2 * k + 2 : ℕ)) : ℝ)) := by
  rw [etaPair203, Complex.sub_re, cpow_half231_re (by omega : 1 ≤ 2 * k + 1),
    cpow_half231_re (by omega : 1 ≤ 2 * k + 2)]

/-- **Real integral form of a pair:** `Re P_k` is the integral of
`x^{-3/2} ((1/2) cos(t log x) + t sin(t log x))` over `[2k+1, 2k+2]`
(Phase 208's integral form specialised to `σ = 1/2`). -/
theorem re_etaPair_half231 (t : ℝ) (k : ℕ) :
    (etaPair203 (halfLine231 t) k).re =
      ∫ x in (((2 * k + 1 : ℕ)) : ℝ)..(((2 * k + 1 : ℕ)) : ℝ) + 1,
        x ^ (-(3 / 2 : ℝ)) * ((1 / 2) * Real.cos (t * Real.log x) +
          t * Real.sin (t * Real.log x)) := by
  set s : ℂ := halfLine231 t with hs_def
  have hsre : s.re = 1 / 2 := halfLine231_re t
  have hsim : s.im = t := halfLine231_im t
  have hspos : 0 < s.re := by rw [hsre]; norm_num
  set a : ℝ := (((2 * k + 1 : ℕ)) : ℝ) with ha_def
  set b : ℝ := (((2 * k + 2 : ℕ)) : ℝ) with hb_def
  have ha1 : (1 : ℝ) ≤ a := by
    rw [ha_def]
    exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
  have hab : a ≤ b := by
    rw [ha_def, hb_def]
    exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2)
  have hb_eq : b = a + 1 := by
    rw [ha_def, hb_def]
    push_cast
    ring
  have hcont : ContinuousOn (fun x : ℝ => ((x : ℂ)) ^ (-s - 1)) (Set.Icc a b) := by
    have h := continuousOn_cpow208 (s := s) (a := a) (by linarith)
    rw [hb_eq]
    exact h
  have hIntSF : IntervalIntegrable (fun x : ℝ => s * ((x : ℂ)) ^ (-s - 1)) volume a b :=
    (hcont.const_mul s).intervalIntegrable_of_Icc hab
  have hform := etaPair_eq_s_mul_integral208 s hspos k
  have hre_eq : (etaPair203 s k).re =
      ∫ x in a..b, (s * ((x : ℂ)) ^ (-s - 1)).re := by
    calc (etaPair203 s k).re
        = (s * ∫ x in a..b, ((x : ℂ)) ^ (-s - 1)).re := by
          rw [hform]
      _ = (∫ x in a..b, s * ((x : ℂ)) ^ (-s - 1)).re := by
          rw [intervalIntegral.integral_const_mul]
      _ = ∫ x in a..b, (s * ((x : ℂ)) ^ (-s - 1)).re := by
          simpa using (intervalIntegral.intervalIntegral_re hIntSF).symm
  rw [hre_eq, hb_eq]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (by rw [ha_def]; linarith : a ≤ a + 1)] at hx
  have hxpos : 0 < x := by linarith [hx.1, ha1]
  show (s * ((x : ℂ)) ^ (-s - 1)).re =
    x ^ (-(3 / 2 : ℝ)) * ((1 / 2) * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x))
  rw [mul_cpow_re208 hxpos s, hsre, hsim]
  have e : (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) := by norm_num
  rw [e]

/-- **Exact antiderivative in the `u = log x` variable:** the derivative of
`-e^{-u/2} cos(tu)` is `e^{-u/2} ((1/2) cos(tu) + t sin(tu))`. -/
theorem hasDerivAt_u231 (t u : ℝ) :
    HasDerivAt (fun u : ℝ => -Real.exp (-u / 2) * Real.cos (t * u))
      (Real.exp (-u / 2) * ((1 / 2) * Real.cos (t * u) + t * Real.sin (t * u))) u := by
  have h1 : HasDerivAt (fun u : ℝ => -u / 2) (-1 / 2) u := by
    have h := (hasDerivAt_id u).neg.div_const (2 : ℝ)
    simpa using h
  have hexp : HasDerivAt (fun u : ℝ => Real.exp (-u / 2))
      (Real.exp (-u / 2) * (-1 / 2)) u := by
    have h := (Real.hasDerivAt_exp (-u / 2)).comp u h1
    simpa [Function.comp_def] using h
  have hcos : HasDerivAt (fun u : ℝ => Real.cos (t * u))
      (-Real.sin (t * u) * t) u := by
    have h := (Real.hasDerivAt_cos (t * u)).comp u ((hasDerivAt_id u).const_mul t)
    simpa [Function.comp_def] using h
  have h := hexp.neg.mul hcos
  convert h using 1
  simp only [Pi.neg_apply]
  ring

/-- **The `u`-integral closed form:** integrating the `u`-integrand between
`log(2k+1)` and `log(2k+2)` gives `Re P_k` (the `x = e^u` form of
`re_etaPair_half231`, with the exact antiderivative `-e^{-u/2} cos(tu)`). -/
theorem integral_u_half231 (t : ℝ) (k : ℕ) :
    (∫ u in Real.log (((2 * k + 1 : ℕ)) : ℝ)..Real.log ((((2 * k + 1 : ℕ)) : ℝ) + 1),
        Real.exp (-u / 2) * ((1 / 2) * Real.cos (t * u) + t * Real.sin (t * u))) =
      (etaPair203 (halfLine231 t) k).re := by
  set a : ℝ := (((2 * k + 1 : ℕ)) : ℝ) with ha_def
  have ha0 : (0 : ℝ) < a := by
    rw [ha_def]
    exact_mod_cast (by omega : 0 < 2 * k + 1)
  have hcont : Continuous (fun u : ℝ => Real.exp (-u / 2) *
      ((1 / 2) * Real.cos (t * u) + t * Real.sin (t * u))) := by fun_prop
  have hint : IntervalIntegrable (fun u : ℝ => Real.exp (-u / 2) *
      ((1 / 2) * Real.cos (t * u) + t * Real.sin (t * u))) volume
      (Real.log a) (Real.log (a + 1)) :=
    hcont.intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hasDerivAt_u231 t u) hint
  have hb : a + 1 = (((2 * k + 2 : ℕ)) : ℝ) := by
    rw [ha_def]
    push_cast
    ring
  have hexpa : Real.exp (-Real.log a / 2) = a ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_def_of_pos ha0]
    congr 1
    ring
  have hexpb : Real.exp (-Real.log (a + 1) / 2) = (a + 1) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_def_of_pos (by linarith)]
    congr 1
    ring
  rw [etaPair_half_re231, hFTC]
  simp only [hexpa, hexpb]
  rw [hb, ← ha_def]
  ring

/-- **Alternating trig closed form of the partial sums:** the real part of
`η_N(1/2+it)` is `∑_{i<N} (-1)^i (i+1)^{-1/2} cos(t log(i+1))`. -/
theorem etaPartial_half_re231 (t : ℝ) (N : ℕ) :
    (etaPartial (halfLine231 t) N).re =
      ∑ i ∈ Finset.range N, (-1 : ℝ) ^ i * (((i + 1 : ℕ)) : ℝ) ^ (-(1 / 2 : ℝ)) *
        Real.cos (t * Real.log (((i + 1 : ℕ)) : ℝ)) := by
  have hterm : ∀ i : ℕ, ((-1 : ℂ) ^ i * (((i + 1 : ℕ)) : ℂ) ^ (-(halfLine231 t))).re =
      (-1 : ℝ) ^ i * (((i + 1 : ℕ)) : ℝ) ^ (-(1 / 2 : ℝ)) *
        Real.cos (t * Real.log (((i + 1 : ℕ)) : ℝ)) := by
    intro i
    have h1 : (-1 : ℂ) ^ i = (((-1 : ℝ) ^ i : ℝ) : ℂ) := by
      simp only [Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
    rw [h1, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul]
    rw [cpow_half231_re (by omega : 1 ≤ i + 1)]
    ring
  unfold etaPartial
  rw [re_sum206]
  exact Finset.sum_congr rfl fun i _ => hterm i

/-! ## 2. Tail bound at `K = 2048` and the conditional lower bound -/

/-- **Tail on the critical line:** `‖η(1/2+it) - ∑_{k<K} P_k‖ ≤ ‖s‖ (2K)^{-1/2}/(1/2)`,
from `norm_dirichletEta_tail_le205`. -/
theorem tail_half231 {t : ℝ} {K : ℕ} (hK : 1 ≤ K) :
    ‖dirichletEta (halfLine231 t) -
        ∑ k ∈ Finset.range K, etaPair203 (halfLine231 t) k‖ ≤
      ‖halfLine231 t‖ * (2 * (K : ℝ)) ^ (-(1 / 2 : ℝ)) / (1 / 2) := by
  have h := norm_dirichletEta_tail_le205 (halfLine231 t)
    (by rw [halfLine231_re]) hK
  rwa [halfLine231_re] at h

/-- **Tail at `K = 2048`:** at most `3/32` for `|t| ≤ 2`
(`(4096)^{-1/2} = 1/64`, `‖s‖ ≤ 3`). -/
theorem tail_half_2048_231 {t : ℝ} (ht : |t| ≤ 2) :
    ‖dirichletEta (halfLine231 t) -
        ∑ k ∈ Finset.range 2048, etaPair203 (halfLine231 t) k‖ ≤ (3 / 32 : ℝ) := by
  have htail := tail_half231 (t := t) (K := 2048) (by norm_num)
  rw [show (2 : ℝ) * ((2048 : ℕ) : ℝ) = 4096 by norm_num] at htail
  have hpow : (4096 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 64 := by
    rw [show (-(1 / 2 : ℝ)) = -(1 / 2) by ring, Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow, show (4096 : ℝ) = 64 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have e : ‖halfLine231 t‖ * (4096 : ℝ) ^ (-(1 / 2 : ℝ)) / (1 / 2) =
      ‖halfLine231 t‖ / 32 := by
    rw [hpow]
    ring
  rw [e] at htail
  have hnorm := norm_halfLine231_le ht
  linarith [htail, hnorm]

/-- **Norm reduction:** `‖∑_{k<2048} P_k‖ - 3/32 ≤ ‖η(1/2+it)‖` for `|t| ≤ 2`. -/
theorem norm_eta_half_ge231 {t : ℝ} (ht : |t| ≤ 2) :
    ‖∑ k ∈ Finset.range 2048, etaPair203 (halfLine231 t) k‖ - (3 / 32 : ℝ) ≤
      ‖dirichletEta (halfLine231 t)‖ := by
  have h1 : ‖∑ k ∈ Finset.range 2048, etaPair203 (halfLine231 t) k‖ -
        ‖dirichletEta (halfLine231 t)‖ ≤
      ‖(∑ k ∈ Finset.range 2048, etaPair203 (halfLine231 t) k) -
        dirichletEta (halfLine231 t)‖ :=
    (le_abs_self _).trans (abs_norm_sub_norm_le _ _)
  rw [norm_sub_rev] at h1
  have htail := tail_half_2048_231 ht
  linarith [h1, htail]

/-- The exact finite-certificate hypothesis of Tier B: the real part of the
`2048`-pair partial sum is at least `1/5` for every `|t| ≤ 2`. Numerically
true with large margin (evidence only); **not proved** in this file. -/
def PartialReHalf231 : Prop :=
  ∀ t : ℝ, |t| ≤ 2 →
    (1 / 5 : ℝ) ≤ (∑ k ∈ Finset.range 2048, etaPair203 (halfLine231 t) k).re

/-- Auxiliary single-point form of the conditional bound. -/
theorem eta_half_lower231_aux {t : ℝ} (ht : |t| ≤ 2)
    (hpart : (1 / 5 : ℝ) ≤
      (∑ k ∈ Finset.range 2048, etaPair203 (halfLine231 t) k).re) :
    (1 / 10 : ℝ) ≤ ‖dirichletEta (halfLine231 t)‖ := by
  have htail := tail_half_2048_231 ht
  have hre : (dirichletEta (halfLine231 t)).re =
      (∑ k ∈ Finset.range 2048, etaPair203 (halfLine231 t) k).re +
        (dirichletEta (halfLine231 t) -
          ∑ k ∈ Finset.range 2048, etaPair203 (halfLine231 t) k).re := by
    rw [← Complex.add_re]
    ring
  have htail_re : -(3 / 32 : ℝ) ≤
      (dirichletEta (halfLine231 t) -
        ∑ k ∈ Finset.range 2048, etaPair203 (halfLine231 t) k).re := by
    have h1 := Complex.abs_re_le_norm (dirichletEta (halfLine231 t) -
      ∑ k ∈ Finset.range 2048, etaPair203 (halfLine231 t) k)
    have h2 := abs_le.mp (h1.trans htail)
    exact h2.1
  have hnorm_re : (1 / 10 : ℝ) ≤ (dirichletEta (halfLine231 t)).re := by
    linarith [hpart, htail_re]
  calc (1 / 10 : ℝ) ≤ (dirichletEta (halfLine231 t)).re := hnorm_re
    _ ≤ |(dirichletEta (halfLine231 t)).re| := le_abs_self _
    _ ≤ ‖dirichletEta (halfLine231 t)‖ := Complex.abs_re_le_norm _

/-- **Tier B headline (conditional):** `PartialReHalf231` implies
`‖η(1/2+it)‖ ≥ 1/10` for all `|t| ≤ 2`, since
`Re η ≥ Re(partial) - 3/32 ≥ 1/5 - 3/32 = 17/160 ≥ 1/10`. -/
theorem eta_half_lower231_of_partialRe231 (h : PartialReHalf231) :
    ∀ t : ℝ, |t| ≤ 2 → (1 / 10 : ℝ) ≤ ‖dirichletEta (halfLine231 t)‖ :=
  fun t ht => eta_half_lower231_aux ht (h t ht)

/-- Direct form of the conditional bound (hypothesis stated inline). -/
theorem eta_half_lower231_of_partial {t : ℝ} (ht : |t| ≤ 2)
    (hpart : (1 / 5 : ℝ) ≤
      (∑ k ∈ Finset.range 2048, etaPair203 (halfLine231 t) k).re) :
    (1 / 10 : ℝ) ≤ ‖dirichletEta (halfLine231 t)‖ :=
  eta_half_lower231_aux ht hpart

/-! ## 3. Unconditional bound for `|t| ≤ 3/4` on the critical line -/

/-- **Unconditional subrange:** `‖η(1/2+it)‖ ≥ 1/100` for `|t| ≤ 3/4`, from
Phase 209 (`|t| ≤ 1/2`) and Phase 210 (`1/2 ≤ |t| ≤ 3/4`). -/
theorem eta_half_lower_small231 (t : ℝ) (ht : |t| ≤ 3 / 4) :
    (1 / 100 : ℝ) ≤ ‖dirichletEta (halfLine231 t)‖ := by
  have hre : (halfLine231 t).re = 1 / 2 := halfLine231_re t
  have him : (halfLine231 t).im = t := halfLine231_im t
  rcases le_or_gt |t| (1 / 2) with ht12 | ht12
  · exact eta_lower_half_box209 (halfLine231 t) (by rw [hre])
      (by rw [hre]; norm_num) (by rw [him]; exact ht12)
  · exact eta_lower_half_strip210 (halfLine231 t) (by rw [hre])
      (by rw [hre]; norm_num) (by rw [him]; exact ht12.le) (by rw [him]; exact ht)

/-! ## 4. The certified region and zero-freeness -/

/-- Membership predicate for the certified region of Section 4 (the union of
the five boxes listed in the module docstring). -/
def CertifiedRegion231 (s : ℂ) : Prop :=
  ((1 / 2 : ℝ) ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ 1 / 8) ∨
    ((1 / 2 : ℝ) ≤ s.re ∧ s.re ≤ 9 / 16 ∧ |s.im| ≤ 1 / 2) ∨
    ((1 / 2 : ℝ) ≤ s.re ∧ s.re ≤ 1 ∧ (1 / 2 : ℝ) ≤ |s.im| ∧ |s.im| ≤ 3 / 4) ∨
    ((1 : ℝ) ≤ s.re ∧ s.re ≤ 3 / 2 ∧ |s.im| ≤ 2) ∨
    ((3 / 2 : ℝ) ≤ s.re ∧ s.re ≤ 2 ∧ |s.im| ≤ 1 / 2)

/-- **Certified region:** `‖η(s)‖ ≥ 1/100` on the union of
`[1/2,1]×[-1/8,1/8]` (Phases 208 + 209LowerMid), `[1/2,9/16]×[-1/2,1/2]`
(Phase 209Wide), `[1/2,1]×{1/2≤|t|≤3/4}` (Phase 210ZoneBrackets),
`[1,3/2]×[-2,2]` (Phase 208MiddleTiling, `c = 1/20` there) and
`[3/2,2]×[-1/2,1/2]` (Phase 206EtaBox, `c = 1/10` there). -/
theorem eta_lower_certified_region231 {s : ℂ} (hs : CertifiedRegion231 s) :
    (1 / 100 : ℝ) ≤ ‖dirichletEta s‖ := by
  rcases hs with h | h | h | h | h
  · rcases le_or_gt s.re (9 / 16) with hle | hgt
    · exact eta_lower_half_box208 s h.1 hle h.2.2
    · exact eta_lower_lowermid_box209 s hgt.le h.2.1 h.2.2
  · exact eta_lower_half_box209 s h.1 h.2.1 h.2.2
  · exact eta_lower_half_strip210 s h.1 h.2.1 h.2.2.1 h.2.2.2
  · exact (by norm_num : (1 / 100 : ℝ) ≤ 1 / 20).trans
      (eta_lower_middle_upper208 s h.1 h.2.1 h.2.2)
  · exact (by norm_num : (1 / 100 : ℝ) ≤ 1 / 10).trans
      (eta_lower_right_strip206 s h.1 h.2.1 h.2.2)

/-- **Zero-freeness on the certified region:** `ζ(s) ≠ 0` there (at `s = 1`,
which lies in the region, `ζ(1) ≠ 0` is used directly). -/
theorem riemannZeta_ne_zero_of_region231 {s : ℂ} (hs : CertifiedRegion231 s) :
    riemannZeta s ≠ 0 := by
  intro hz
  rcases eq_or_ne s 1 with rfl | hne
  · exact riemannZeta_one_ne_zero hz
  · have hre : 0 < s.re := by
      rcases hs with h | h | h | h | h <;> linarith [h.1]
    have hη : (1 / 100 : ℝ) ≤ ‖dirichletEta s‖ :=
      eta_lower_certified_region231 hs
    rw [dirichletEta_eq hre hne, hz, mul_zero, norm_zero] at hη
    linarith

/-- **Real segment:** `‖η(x)‖ ≥ 1/100` for real `x ≥ 1/2`, from Phase 203's
`‖η(x)‖ ≥ 1 - 2^{-x}` and `2^{-x} ≤ 2^{-1/2} ≤ 99/100`. -/
theorem eta_lower_real231 {x : ℝ} (hx : 1 / 2 ≤ x) :
    (1 / 100 : ℝ) ≤ ‖dirichletEta ((x : ℂ))‖ := by
  have h := norm_dirichletEta_ofReal_ge203 hx
  have hpow : (2 : ℝ) ^ (-x) ≤ 99 / 100 := by
    have h1 : (2 : ℝ) ^ (-x) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 99 / 100 := by
      rw [show (-(1 / 2 : ℝ)) = -(1 / 2) by ring, Real.rpow_neg (by norm_num),
        ← Real.sqrt_eq_rpow, show (99 / 100 : ℝ) = (100 / 99 : ℝ)⁻¹ by norm_num]
      have hle : (100 / 99 : ℝ) ≤ Real.sqrt 2 :=
        (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
      exact (inv_le_inv₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)).mpr hle
    exact h1.trans h2
  linarith [h, hpow]

end

end ProofGen.Erdos479
