module

public import ProofGen.Erdos479.Phase209WideT
public import ProofGen.Erdos479.Phase205Trig
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Erdős Problem 479: Phase 210 — zone brackets on `[1/2, 1] × [1/2, 3/4]`

Phase 209 certifies `‖η(s)‖ ≥ 1/100` on `[1/2, 9/16] × [-1/2, 1/2]`: for
`|t| ≤ 1/2` the angle `θ = t·log x` stays below `14/5` on `x ≤ 1024`, and
zone-wise bracket bounds (from `sin θ ≥ θ - θ³/6`, `cos θ ≥ 1 - θ²/2` and
reflection at `π`) beat the decaying pair weights.

For `|t|` up to `2` and `x ≤ 1024` the angle reaches `2·log 1024 ≈ 13.9`:
the bracket `σ·cos θ + t·sin θ` oscillates through several periods and a
uniform bound is useless. This file proves the zone infrastructure and a
headline bound on **one `t`-strip**: `σ ∈ [1/2, 1]`, `1/2 ≤ |t| ≤ 3/4`
(Tier B). The remaining strips `[3/4, 1]`, `[1, 3/2]`, `[3/2, 2]` are not
claimed; the obstruction is recorded in the module docstring of the
assembly section.

## Method on the strip `1/2 ≤ t ≤ 3/4` (by evenness in `t`)

Write `θ = t·log x`. Zones in `x` are powers of two (pair ranges
`k < 4`, `4 ≤ k < 8`, `8 ≤ k < 16`, `16 ≤ k < 32`, then Cauchy zones up to
`K = 2048`). On each zone `θ` ranges over a rectangle
`[(1/2)·log X₁, (3/4)·log X₂]`; on the first three nontrivial zones the
rectangle lies in `[0, π]` (up to `63/20` in the last, split at `π`), where
`cos` is antitone and `sin` attains its minimum at an endpoint, so bracket
bounds reduce to sin/cos values at rational endpoints. Those are certified
by the Phase 205 Taylor bounds (`RatInterval.abs_sin_sub_sinTaylor_le`,
`abs_cos_sub_cosTaylor_le`) at `n = 7` evaluated by `norm_num`.

* Zone 1 `x ≤ 8`: `θ ≤ (3/4)·3·log 2 ≤ 5199/2500·(3/4) < π/2` (using
  `log 2 ≤ 1733/2500` from `Real.log_two_lt_d9`), so `cos θ, sin θ ≥ 0` and
  bracket `≥ (1/2)(cos θ + sin θ) ≥ 1/2`. Weight lower bound
  `w_k = ∫ x^{-σ-1} ≥ ∫ x^{-2} = 1/a - 1/(a+1)`, sum `533/840` over `k < 4`.
* Zone 2 `9 ≤ x ≤ 16`: `θ ∈ [1, 21/10]`, bracket `≥ -1/10`.
* Zone 3 `17 ≤ x ≤ 32`: `θ ∈ [69/50, 21/8]`, bracket `≥ -127/200`.
* Zone 4 `33 ≤ x ≤ 64`: `θ ∈ [17/10, 63/20]`, bracket `≥ -403/400`.
* Zones `x ≥ 65`: Cauchy bracket `≥ -5/4` (`σ² + t² ≤ 25/16`).
* Tail at `K = 2048`: `≤ (5/4)·(1/64)·2 = 5/128`.

Weight sums on zones `k ≥ 4` use Phase 209's telescoping bound
`w_k ≤ (2k+1)^{-3/2}` summed by two-step secants, with sharp rational
`√x` comparisons. The certified arithmetic is
`533/1680 - 1/78 - 7747/151200 - 11687/211152 - 515/10744 - 355/10816
- 2015/86768 - 235/14464 - 1335/115478 - 235/28928 - 5/128 ≥ 1/100`
(net `≈ 0.01888`).

## Certified statement (Tier B)

`eta_lower_half_strip210`: for `1/2 ≤ σ ≤ 1` and `1/2 ≤ |t| ≤ 3/4`,
`‖η(s)‖ ≥ 1/100`.

Tier A (`[1/2,1] × [1/2,2]`, `c ≥ 1/1000`) is **not** claimed. For
`|t| ≥ 3/4` the rectangle for a power-of-two `x`-zone covers a whole
negativity dip of the bracket (`σ·cos θ + t·sin θ ≥ -√(σ²+t²)` is then
essentially sharp on the zone), and extending `x` only adds Cauchy zones
whose weight×amplitude product decreases too slowly; a proof there needs
`θ`-period zones `[2πm/t, 2π(m+1)/t]` in `x` (multiplicative width
`e^{2π/t}`), i.e. genuinely `t`-dependent zone boundaries, which is beyond
this file. The reusable infrastructure proved here is: the θ-interval
bracket lemma `bracket_ge210_aux` (from sin/cos lower bounds), the
Cauchy bound `bracket_abs_le210`, the zone-1 weight lower bound
`pairWeight210_ge` (valid for all `0 < σ ≤ 1`), and the telescoping
weight machinery of Phase 209 reused at `K = 2048`.

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Finset MeasureTheory
open scoped Topology Interval

noncomputable section

/-! ## 1. Elementary bounds: `log 2`, `π`, norm, and the Cauchy bracket bound -/

/-- Sharp upper bound `log 2 ≤ 1733/2500 = 0.6932`, from `Real.log_two_lt_d9`. -/
theorem log_two_le210 : Real.log 2 ≤ 1733 / 2500 := by
  have h := Real.log_two_lt_d9.le
  norm_num at h ⊢
  linarith [h]

/-- Lower bound `69/100 ≤ log 2`, from `Real.log_two_gt_d9`. -/
theorem log_two_ge210 : (69 / 100 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_two_gt_d9.le
  norm_num at h ⊢
  linarith [h]

/-- `log (2^n) ≤ (7/10)·n` for natural `n` (Phase 209's lemma, restated). -/
theorem log_pow_two_le210 (n : ℕ) : Real.log ((2 : ℝ) ^ n) ≤ 7 / 10 * n := by
  rw [Real.log_pow]
  have h := mul_le_mul_of_nonneg_left log_two_le209 (Nat.cast_nonneg (α := ℝ) n)
  linarith [h]

/-- `log (2^n) ≥ (69/100)·n` for natural `n`. -/
theorem log_pow_two_ge210 (n : ℕ) : (69 / 100 : ℝ) * n ≤ Real.log ((2 : ℝ) ^ n) := by
  rw [Real.log_pow]
  have h := mul_le_mul_of_nonneg_right log_two_ge210 (Nat.cast_nonneg (α := ℝ) n)
  linarith [h]

/-- `log x ≤ 5199/2500` for `0 < x ≤ 8` (sharp: `3·log 2 ≤ 3·1733/2500`). -/
theorem log_le_eight210 {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 8) :
    Real.log x ≤ 5199 / 2500 := by
  refine (Real.log_le_log hx0 hx).trans ?_
  have h := log_two_le210
  have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]
    norm_num
  linarith [h, h8]

/-- `log x ≤ 14/5` for `0 < x ≤ 16`. -/
theorem log_le_sixteen210 {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 16) :
    Real.log x ≤ 14 / 5 := by
  refine (Real.log_le_log hx0 hx).trans ?_
  have h := log_pow_two_le210 4
  norm_num at h ⊢
  linarith [h]

/-- `log x ≤ 7/2` for `0 < x ≤ 32`. -/
theorem log_le_thirtytwo210 {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 32) :
    Real.log x ≤ 7 / 2 := by
  refine (Real.log_le_log hx0 hx).trans ?_
  have h := log_pow_two_le210 5
  norm_num at h ⊢
  linarith [h]

/-- `log x ≥ 69/50 · 2` lower bound version: `log x ≥ 276/100` for `16 ≤ x`. -/
theorem log_ge_sixteen210 {x : ℝ} (hx : (16 : ℝ) ≤ x) :
    (69 / 25 : ℝ) ≤ Real.log x := by
  have h16 : (16 : ℝ) ≤ x := hx
  have h := log_pow_two_ge210 4
  have hlog16 : Real.log (16 : ℝ) = Real.log ((2 : ℝ) ^ 4) := by norm_num
  have hle : Real.log (16 : ℝ) ≤ Real.log x :=
    Real.log_le_log (by norm_num) h16
  norm_num at h ⊢
  linarith [h, hle, hlog16.le]

/-- `log x ≥ 345/100` for `32 ≤ x`. -/
theorem log_ge_thirtytwo210 {x : ℝ} (hx : (32 : ℝ) ≤ x) :
    (69 / 20 : ℝ) ≤ Real.log x := by
  have h := log_pow_two_ge210 5
  have hlog32 : Real.log (32 : ℝ) = Real.log ((2 : ℝ) ^ 5) := by norm_num
  have hle : Real.log (32 : ℝ) ≤ Real.log x :=
    Real.log_le_log (by norm_num) hx
  norm_num at h ⊢
  linarith [h, hle, hlog32.le]

/-- `log x ≥ 207/100` for `8 ≤ x`. -/
theorem log_ge_eight210 {x : ℝ} (hx : (8 : ℝ) ≤ x) :
    (207 / 100 : ℝ) ≤ Real.log x := by
  have h := log_pow_two_ge210 3
  have hlog8 : Real.log (8 : ℝ) = Real.log ((2 : ℝ) ^ 3) := by norm_num
  have hle : Real.log (8 : ℝ) ≤ Real.log x :=
    Real.log_le_log (by norm_num) hx
  norm_num at h ⊢
  linarith [h, hle, hlog8.le]

/-- `‖s‖ ≤ 5/4` on `[1/2, 1] × [-3/4, 3/4]`. -/
theorem norm_le210 {s : ℂ} (hσ1 : (0 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 1)
    (ht : |s.im| ≤ 3 / 4) :
    ‖s‖ ≤ 5 / 4 := by
  have hre2 : s.re ^ 2 ≤ (1 : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - s.re by linarith)
      (show (0 : ℝ) ≤ 1 + s.re by linarith)]
  have him2 : s.im ^ 2 ≤ (3 / 4) ^ 2 := by
    have h := abs_le.mp ht
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 3 / 4 - s.im by linarith)
      (show (0 : ℝ) ≤ 3 / 4 + s.im by linarith)]
  have hsq : ‖s‖ ^ 2 ≤ (5 / 4) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  nlinarith [norm_nonneg s]

/-- **Cauchy bracket bound (strip):** `|σ·cos θ + t·sin θ| ≤ 5/4` when
`|σ| ≤ 1` and `|t| ≤ 3/4`, since `σ² + t² ≤ 25/16`. -/
theorem bracket_abs_le210 {σ t θ : ℝ} (hσ : |σ| ≤ 1) (ht : |t| ≤ 3 / 4) :
    |σ * Real.cos θ + t * Real.sin θ| ≤ 5 / 4 := by
  have hσ2 : σ ^ 2 ≤ (1 : ℝ) ^ 2 := by
    have h := abs_le.mp hσ
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - σ by linarith)
      (show (0 : ℝ) ≤ 1 + σ by linarith)]
  have ht2 : t ^ 2 ≤ (3 / 4) ^ 2 := by
    have h := abs_le.mp ht
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 3 / 4 - t by linarith)
      (show (0 : ℝ) ≤ 3 / 4 + t by linarith)]
  have e : (σ * Real.cos θ + t * Real.sin θ) ^ 2 +
        (σ * Real.sin θ - t * Real.cos θ) ^ 2 =
      (σ ^ 2 + t ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
  rw [Real.cos_sq_add_sin_sq, mul_one] at e
  have hle : (σ * Real.cos θ + t * Real.sin θ) ^ 2 ≤ (5 / 4) ^ 2 := by
    nlinarith [sq_nonneg (σ * Real.sin θ - t * Real.cos θ), e, hσ2, ht2]
  exact abs_le_of_sq_le_sq hle (by norm_num)

/-! ## 2. Zone 1 bracket bound: `θ ≤ π/2` gives bracket `≥ 1/2` -/

/-- `1 ≤ cos θ + sin θ` for `θ ∈ [0, π/2]`, since
`(cos θ + sin θ)² = 1 + 2·sin θ·cos θ ≥ 1`. -/
theorem one_le_cos_add_sin210 {θ : ℝ} (hcos : 0 ≤ Real.cos θ)
    (hsin : 0 ≤ Real.sin θ) :
    (1 : ℝ) ≤ Real.cos θ + Real.sin θ := by
  have hsq : (1 : ℝ) ^ 2 ≤ (Real.cos θ + Real.sin θ) ^ 2 := by
    have h := Real.cos_sq_add_sin_sq θ
    nlinarith [mul_nonneg hsin hcos, h]
  have hnn : (0 : ℝ) ≤ Real.cos θ + Real.sin θ := by linarith
  have habs := abs_le_of_sq_le_sq hsq hnn
  simp only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)] at habs
  exact habs

/-- **Zone 1 bracket bound (`t ≥ 0`):** for `1/2 ≤ σ ≤ 1`,
`1/2 ≤ t ≤ 3/4` and `1 ≤ x ≤ 8`, `σ·cos(t·log x) + t·sin(t·log x) ≥ 1/2`.
Here `θ = t·log x ≤ (3/4)·(5199/2500) = 15597/10000 < 157/100 ≤ π/2`. -/
theorem bracket_ge210_zone1_nonneg {σ t x : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ)
    (_hσ2 : σ ≤ 1) (ht1 : (1 / 2 : ℝ) ≤ t) (ht2 : t ≤ 3 / 4) (hx1 : (1 : ℝ) ≤ x)
    (hx2 : x ≤ 8) :
    (1 / 2 : ℝ) ≤ σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hL0 : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx1
  have hL : Real.log x ≤ 5199 / 2500 := log_le_eight210 hx0 hx2
  have hθ0 : (0 : ℝ) ≤ t * Real.log x := by
    apply mul_nonneg (by linarith) hL0
  have hθhalf : t * Real.log x ≤ Real.pi / 2 := by
    have hmul : t * Real.log x ≤ (3 / 4) * (5199 / 2500) := by
      apply mul_le_mul ht2 hL hL0 (by norm_num)
    have hπ := pi_gt209
    norm_num at hmul ⊢
    linarith [hmul, hπ]
  have hcos : (0 : ℝ) ≤ Real.cos (t * Real.log x) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · have hπ := Real.pi_pos
      linarith [hθ0, hπ]
    · exact hθhalf
  have hsin : (0 : ℝ) ≤ Real.sin (t * Real.log x) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi hθ0
    have hπ := pi_gt209
    linarith [hθhalf, hπ]
  have hσcos : (1 / 2 : ℝ) * Real.cos (t * Real.log x) ≤ σ * Real.cos (t * Real.log x) :=
    mul_le_mul_of_nonneg_right hσ1 hcos
  have htsin : (1 / 2 : ℝ) * Real.sin (t * Real.log x) ≤ t * Real.sin (t * Real.log x) :=
    mul_le_mul_of_nonneg_right ht1 hsin
  have hsum := one_le_cos_add_sin210 hcos hsin
  linarith [hσcos, htsin, hsum]

/-- **Zone 1 bracket bound (`1/2 ≤ |t| ≤ 3/4`):** bracket `≥ 1/2` for
`1 ≤ x ≤ 8`, by evenness in `t`. -/
theorem bracket_ge210_zone1 {σ t x : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ)
    (hσ2 : σ ≤ 1) (ht1 : (1 / 2 : ℝ) ≤ |t|) (ht2 : |t| ≤ 3 / 4)
    (hx1 : (1 : ℝ) ≤ x) (hx2 : x ≤ 8) :
    (1 / 2 : ℝ) ≤ σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x) := by
  rcases le_total 0 t with ht0 | ht0
  · have ht1' : (1 / 2 : ℝ) ≤ t := by rwa [abs_of_nonneg ht0] at ht1
    exact bracket_ge210_zone1_nonneg hσ1 hσ2 ht1' (abs_le.mp ht2).2 hx1 hx2
  · rw [← bracket_even209 (σ := σ) (t := t) (L := Real.log x)]
    have h1 : (1 / 2 : ℝ) ≤ -t := by rwa [abs_of_nonpos ht0] at ht1
    have h2 : -t ≤ 3 / 4 := by
      have h := abs_le.mp ht2
      linarith [h.1]
    exact bracket_ge210_zone1_nonneg hσ1 hσ2 h1 h2 hx1 hx2

/-! ## 3. Endpoint sin/cos values by Phase 205 Taylor bounds

At each rational endpoint `r` the Phase 205 bound
`|cos r - cosTaylor r 7| ≤ |r|^14/14!` (resp. sin) is evaluated by
`norm_num`; the remainder is `< 10⁻⁶` at these points, so the stated
rational bounds have room. -/

/-- `cos (3/2) ≥ 1/20` (true value `0.0707`). -/
theorem cos210_32 : (1 / 20 : ℝ) ≤ Real.cos (3 / 2) := by
  have h := RatInterval.abs_cos_sub_cosTaylor_le (3 / 2 : ℝ) 7
  rw [abs_sub_le_iff] at h
  norm_num [RatInterval.cosTaylor, Finset.sum_range_succ] at h
  linarith [h.2]

/-- `cos (9/5) ≥ -1/4` (true value `-0.2272`). -/
theorem cos210_95 : (-1 / 4 : ℝ) ≤ Real.cos (9 / 5) := by
  have h := RatInterval.abs_cos_sub_cosTaylor_le (9 / 5 : ℝ) 7
  rw [abs_sub_le_iff] at h
  norm_num [RatInterval.cosTaylor, Finset.sum_range_succ] at h
  linarith [h.2]

/-- `cos (21/10) ≥ -13/25` (true value `-0.5048`). -/
theorem cos210_2110 : (-13 / 25 : ℝ) ≤ Real.cos (21 / 10) := by
  have h := RatInterval.abs_cos_sub_cosTaylor_le (21 / 10 : ℝ) 7
  rw [abs_sub_le_iff] at h
  norm_num [RatInterval.cosTaylor, Finset.sum_range_succ] at h
  linarith [h.2]

/-- `cos (12/5) ≥ -3/4` (true value `-0.7374`). -/
theorem cos210_125 : (-3 / 4 : ℝ) ≤ Real.cos (12 / 5) := by
  have h := RatInterval.abs_cos_sub_cosTaylor_le (12 / 5 : ℝ) 7
  rw [abs_sub_le_iff] at h
  norm_num [RatInterval.cosTaylor, Finset.sum_range_succ] at h
  linarith [h.2]

/-- `cos (21/8) ≥ -7/8` (true value `-0.8695`). -/
theorem cos210_218 : (-7 / 8 : ℝ) ≤ Real.cos (21 / 8) := by
  have h := RatInterval.abs_cos_sub_cosTaylor_le (21 / 8 : ℝ) 7
  rw [abs_sub_le_iff] at h
  norm_num [RatInterval.cosTaylor, Finset.sum_range_succ] at h
  linarith [h.2]

/-- `cos (14/5) ≥ -19/20` (true value `-0.9422`). -/
theorem cos210_145 : (-19 / 20 : ℝ) ≤ Real.cos (14 / 5) := by
  have h := RatInterval.abs_cos_sub_cosTaylor_le (14 / 5 : ℝ) 7
  rw [abs_sub_le_iff] at h
  norm_num [RatInterval.cosTaylor, Finset.sum_range_succ] at h
  linarith [h.2]

/-- `sin 1 ≥ 4/5` (true value `0.8415`). -/
theorem sin210_1 : (4 / 5 : ℝ) ≤ Real.sin 1 := by
  have h := RatInterval.abs_sin_sub_sinTaylor_le (1 : ℝ) 7
  rw [abs_sub_le_iff] at h
  norm_num [RatInterval.sinTaylor, Finset.sum_range_succ] at h
  linarith [h.2]

/-- `sin (3/2) ≥ 9/10` (true value `0.9975`). -/
theorem sin210_32 : (9 / 10 : ℝ) ≤ Real.sin (3 / 2) := by
  have h := RatInterval.abs_sin_sub_sinTaylor_le (3 / 2 : ℝ) 7
  rw [abs_sub_le_iff] at h
  norm_num [RatInterval.sinTaylor, Finset.sum_range_succ] at h
  linarith [h.2]

/-- `sin (69/50) ≥ 9/10` (true value `0.9819`). -/
theorem sin210_6950 : (9 / 10 : ℝ) ≤ Real.sin (69 / 50) := by
  have h := RatInterval.abs_sin_sub_sinTaylor_le (69 / 50 : ℝ) 7
  rw [abs_sub_le_iff] at h
  norm_num [RatInterval.sinTaylor, Finset.sum_range_succ] at h
  linarith [h.2]

/-- `sin (17/10) ≥ 9/10` (true value `0.9917`). -/
theorem sin210_1710 : (9 / 10 : ℝ) ≤ Real.sin (17 / 10) := by
  have h := RatInterval.abs_sin_sub_sinTaylor_le (17 / 10 : ℝ) 7
  rw [abs_sub_le_iff] at h
  norm_num [RatInterval.sinTaylor, Finset.sum_range_succ] at h
  linarith [h.2]

/-- `sin (9/5) ≥ 9/10` (true value `0.9738`). -/
theorem sin210_95 : (9 / 10 : ℝ) ≤ Real.sin (9 / 5) := by
  have h := RatInterval.abs_sin_sub_sinTaylor_le (9 / 5 : ℝ) 7
  rw [abs_sub_le_iff] at h
  norm_num [RatInterval.sinTaylor, Finset.sum_range_succ] at h
  linarith [h.2]

/-- `sin (21/10) ≥ 21/25` (true value `0.8632`). -/
theorem sin210_2110 : (21 / 25 : ℝ) ≤ Real.sin (21 / 10) := by
  have h := RatInterval.abs_sin_sub_sinTaylor_le (21 / 10 : ℝ) 7
  rw [abs_sub_le_iff] at h
  norm_num [RatInterval.sinTaylor, Finset.sum_range_succ] at h
  linarith [h.2]

/-- `sin (12/5) ≥ 2/3` (true value `0.6755`). -/
theorem sin210_125 : (2 / 3 : ℝ) ≤ Real.sin (12 / 5) := by
  have h := RatInterval.abs_sin_sub_sinTaylor_le (12 / 5 : ℝ) 7
  rw [abs_sub_le_iff] at h
  norm_num [RatInterval.sinTaylor, Finset.sum_range_succ] at h
  linarith [h.2]

/-- `sin (21/8) ≥ 12/25` (true value `0.4939`). -/
theorem sin210_218 : (12 / 25 : ℝ) ≤ Real.sin (21 / 8) := by
  have h := RatInterval.abs_sin_sub_sinTaylor_le (21 / 8 : ℝ) 7
  rw [abs_sub_le_iff] at h
  norm_num [RatInterval.sinTaylor, Finset.sum_range_succ] at h
  linarith [h.2]

/-- `sin (14/5) ≥ 8/25` (true value `0.3350`). -/
theorem sin210_145 : (8 / 25 : ℝ) ≤ Real.sin (14 / 5) := by
  have h := RatInterval.abs_sin_sub_sinTaylor_le (14 / 5 : ℝ) 7
  rw [abs_sub_le_iff] at h
  norm_num [RatInterval.sinTaylor, Finset.sum_range_succ] at h
  linarith [h.2]

/-! ## 4. Bracket bounds on θ-intervals in `[0, π]` -/

/-- `cos` is antitone on `[0, π]`: `θ ≤ b ≤ π` gives `cos b ≤ cos θ`. -/
theorem cos_ge210_of_le {θ b : ℝ} (hθ0 : 0 ≤ θ) (hb : b ≤ Real.pi)
    (hθb : θ ≤ b) : Real.cos b ≤ Real.cos θ :=
  Real.cos_le_cos_of_nonneg_of_le_pi hθ0 hb hθb

/-- `sin θ ≥ min (sin a) (sin b)` for `θ ∈ [a, b] ⊆ [0, π]`: `sin` increases
on `[0, π/2]` and `sin θ = sin (π - θ)` decreases arguments past `π/2`. -/
theorem sin_ge210_of_mem {θ a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ Real.pi)
    (h1 : a ≤ θ) (h2 : θ ≤ b) :
    min (Real.sin a) (Real.sin b) ≤ Real.sin θ := by
  rcases le_or_gt θ (Real.pi / 2) with hhalf | hhalf
  · have hle : Real.sin a ≤ Real.sin θ := by
      apply Real.sin_le_sin_of_le_of_le_pi_div_two _ _ h1
      · have hπ := Real.pi_pos
        linarith [ha, hπ]
      · exact hhalf
    exact (min_le_left _ _).trans hle
  · have hle : Real.sin (Real.pi - b) ≤ Real.sin (Real.pi - θ) := by
      apply Real.sin_le_sin_of_le_of_le_pi_div_two _ _ (by linarith [h2])
      · have hπ := Real.pi_pos
        linarith [hb, hπ]
      · linarith [hhalf.le]
    have e1 : Real.sin (Real.pi - b) = Real.sin b := Real.sin_pi_sub b
    have e2 : Real.sin (Real.pi - θ) = Real.sin θ := Real.sin_pi_sub θ
    rw [e1, e2] at hle
    exact (min_le_right _ _).trans hle

/-- **Bracket from sin/cos lower bounds:** for `σ ∈ [1/2, 1]`,
`t ∈ [1/2, 3/4]`, if `cos θ ≥ c` and `sin θ ≥ s` then the bracket is at
least `c' + s'` where `c' = c/2` if `c ≥ 0` else `c`, and
`s' = s/2` if `s ≥ 0` else `3s/4`. -/
theorem bracket_ge210_aux {σ t θ c s : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ) (hσ2 : σ ≤ 1)
    (ht1 : (1 / 2 : ℝ) ≤ t) (ht2 : t ≤ 3 / 4)
    (hc : c ≤ Real.cos θ) (hs : s ≤ Real.sin θ) :
    (if 0 ≤ c then c / 2 else c) + (if 0 ≤ s then s / 2 else 3 * s / 4) ≤
      σ * Real.cos θ + t * Real.sin θ := by
  have hσc : (if 0 ≤ c then c / 2 else c) ≤ σ * Real.cos θ := by
    by_cases hc0 : 0 ≤ c
    · rw [ite_eq_left hc0]
      have hcosnn : (0 : ℝ) ≤ Real.cos θ := by linarith [hc, hc0]
      have e1 : (1 / 2 : ℝ) * Real.cos θ ≤ σ * Real.cos θ :=
        mul_le_mul_of_nonneg_right hσ1 hcosnn
      have e2 : c / 2 ≤ (1 / 2 : ℝ) * Real.cos θ := by linarith [hc]
      linarith [e1, e2]
    · rw [ite_eq_right hc0]
      have h1 : σ * c ≤ σ * Real.cos θ :=
        mul_le_mul_of_nonneg_left hc (by linarith)
      have h2 : (0 : ℝ) ≤ (1 - σ) * (-c) :=
        mul_nonneg (by linarith) (by linarith [hc0])
      linarith [h1, h2]
  have hts : (if 0 ≤ s then s / 2 else 3 * s / 4) ≤ t * Real.sin θ := by
    by_cases hs0 : 0 ≤ s
    · rw [ite_eq_left hs0]
      have hsinnn : (0 : ℝ) ≤ Real.sin θ := by linarith [hs, hs0]
      have e1 : (1 / 2 : ℝ) * Real.sin θ ≤ t * Real.sin θ :=
        mul_le_mul_of_nonneg_right ht1 hsinnn
      have e2 : s / 2 ≤ (1 / 2 : ℝ) * Real.sin θ := by linarith [hs]
      linarith [e1, e2]
    · rw [ite_eq_right hs0]
      have h1 : t * s ≤ t * Real.sin θ :=
        mul_le_mul_of_nonneg_left hs (by linarith)
      have h2 : (0 : ℝ) ≤ (3 / 4 - t) * (-s) :=
        mul_nonneg (by linarith) (by linarith [hs0])
      linarith [h1, h2]
  linarith [hσc, hts]

/-- **θ-interval bracket bound (zone 2 range):** for `θ ∈ [1, 21/10]`,
`σ ∈ [1/2, 1]`, `t ∈ [1/2, 3/4]`: bracket `≥ -1/10`. -/
theorem bracket_ge210_mid1 {σ t θ : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ) (hσ2 : σ ≤ 1)
    (ht1 : (1 / 2 : ℝ) ≤ t) (ht2 : t ≤ 3 / 4)
    (h1 : (1 : ℝ) ≤ θ) (h2 : θ ≤ 21 / 10) :
    (-1 / 10 : ℝ) ≤ σ * Real.cos θ + t * Real.sin θ := by
  have hθ0 : (0 : ℝ) ≤ θ := by linarith
  have hπ := pi_gt209
  rcases le_or_gt θ (3 / 2) with hθ | hθ
  · have hc : (1 / 20 : ℝ) ≤ Real.cos θ :=
      cos210_32.trans (cos_ge210_of_le hθ0 (by linarith [hπ]) hθ)
    have hs : (4 / 5 : ℝ) ≤ Real.sin θ := by
      have h := sin_ge210_of_mem (a := 1) (b := 3 / 2) (by norm_num)
        (by linarith [hπ]) h1 hθ
      exact (le_min sin210_1 (by linarith [sin210_32])).trans h
    have hb := bracket_ge210_aux hσ1 hσ2 ht1 ht2 hc hs
    rw [ite_eq_left (by norm_num), ite_eq_left (by norm_num)] at hb
    linarith [hb]
  · rcases le_or_gt θ (9 / 5) with hθ2 | hθ2
    · have hc : (-1 / 4 : ℝ) ≤ Real.cos θ :=
        cos210_95.trans (cos_ge210_of_le hθ0 (by linarith [hπ]) hθ2)
      have hs : (9 / 10 : ℝ) ≤ Real.sin θ := by
        have h := sin_ge210_of_mem (a := 3 / 2) (b := 9 / 5) (by norm_num)
          (by linarith [hπ]) hθ.le hθ2
        exact (le_min sin210_32 sin210_95).trans h
      have hb := bracket_ge210_aux hσ1 hσ2 ht1 ht2 hc hs
      rw [ite_eq_right (by norm_num), ite_eq_left (by norm_num)] at hb
      linarith [hb]
    · have hc : (-13 / 25 : ℝ) ≤ Real.cos θ :=
        cos210_2110.trans (cos_ge210_of_le hθ0 (by linarith [hπ]) h2)
      have hs : (21 / 25 : ℝ) ≤ Real.sin θ := by
        have h := sin_ge210_of_mem (a := 9 / 5) (b := 21 / 10) (by norm_num)
          (by linarith [hπ]) hθ2.le h2
        exact (le_min (by linarith [sin210_95]) sin210_2110).trans h
      have hb := bracket_ge210_aux hσ1 hσ2 ht1 ht2 hc hs
      rw [ite_eq_right (by norm_num), ite_eq_left (by norm_num)] at hb
      linarith [hb]

/-- **θ-interval bracket bound (zone 3 range):** for `θ ∈ [69/50, 21/8]`:
bracket `≥ -127/200`. -/
theorem bracket_ge210_mid2 {σ t θ : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ) (hσ2 : σ ≤ 1)
    (ht1 : (1 / 2 : ℝ) ≤ t) (ht2 : t ≤ 3 / 4)
    (h1 : (69 / 50 : ℝ) ≤ θ) (h2 : θ ≤ 21 / 8) :
    (-127 / 200 : ℝ) ≤ σ * Real.cos θ + t * Real.sin θ := by
  have hθ0 : (0 : ℝ) ≤ θ := by linarith
  have hπ := pi_gt209
  rcases le_or_gt θ (3 / 2) with hθ | hθ
  · have hc : (1 / 20 : ℝ) ≤ Real.cos θ :=
      cos210_32.trans (cos_ge210_of_le hθ0 (by linarith [hπ]) hθ)
    have hs : (9 / 10 : ℝ) ≤ Real.sin θ := by
      have h := sin_ge210_of_mem (a := 69 / 50) (b := 3 / 2) (by norm_num)
        (by linarith [hπ]) h1 hθ
      exact (le_min sin210_6950 sin210_32).trans h
    have hb := bracket_ge210_aux hσ1 hσ2 ht1 ht2 hc hs
    rw [ite_eq_left (by norm_num), ite_eq_left (by norm_num)] at hb
    linarith [hb]
  · rcases le_or_gt θ (9 / 5) with hθ2 | hθ2
    · have hc : (-1 / 4 : ℝ) ≤ Real.cos θ :=
        cos210_95.trans (cos_ge210_of_le hθ0 (by linarith [hπ]) hθ2)
      have hs : (9 / 10 : ℝ) ≤ Real.sin θ := by
        have h := sin_ge210_of_mem (a := 3 / 2) (b := 9 / 5) (by norm_num)
          (by linarith [hπ]) hθ.le hθ2
        exact (le_min sin210_32 sin210_95).trans h
      have hb := bracket_ge210_aux hσ1 hσ2 ht1 ht2 hc hs
      rw [ite_eq_right (by norm_num), ite_eq_left (by norm_num)] at hb
      linarith [hb]
    · rcases le_or_gt θ (21 / 10) with hθ3 | hθ3
      · have hc : (-13 / 25 : ℝ) ≤ Real.cos θ :=
          cos210_2110.trans (cos_ge210_of_le hθ0 (by linarith [hπ]) hθ3)
        have hs : (21 / 25 : ℝ) ≤ Real.sin θ := by
          have h := sin_ge210_of_mem (a := 9 / 5) (b := 21 / 10) (by norm_num)
            (by linarith [hπ]) hθ2.le hθ3
          exact (le_min (by linarith [sin210_95]) sin210_2110).trans h
        have hb := bracket_ge210_aux hσ1 hσ2 ht1 ht2 hc hs
        rw [ite_eq_right (by norm_num), ite_eq_left (by norm_num)] at hb
        linarith [hb]
      · rcases le_or_gt θ (12 / 5) with hθ4 | hθ4
        · have hc : (-3 / 4 : ℝ) ≤ Real.cos θ :=
            cos210_125.trans (cos_ge210_of_le hθ0 (by linarith [hπ]) hθ4)
          have hs : (2 / 3 : ℝ) ≤ Real.sin θ := by
            have h := sin_ge210_of_mem (a := 21 / 10) (b := 12 / 5) (by norm_num)
              (by linarith [hπ]) hθ3.le hθ4
            exact (le_min (by linarith [sin210_2110]) sin210_125).trans h
          have hb := bracket_ge210_aux hσ1 hσ2 ht1 ht2 hc hs
          rw [ite_eq_right (by norm_num), ite_eq_left (by norm_num)] at hb
          linarith [hb]
        · have hc : (-7 / 8 : ℝ) ≤ Real.cos θ :=
            cos210_218.trans (cos_ge210_of_le hθ0 (by linarith [hπ]) h2)
          have hs : (12 / 25 : ℝ) ≤ Real.sin θ := by
            have h := sin_ge210_of_mem (a := 12 / 5) (b := 21 / 8) (by norm_num)
              (by linarith [hπ]) hθ4.le h2
            exact (le_min (by linarith [sin210_125]) sin210_218).trans h
          have hb := bracket_ge210_aux hσ1 hσ2 ht1 ht2 hc hs
          rw [ite_eq_right (by norm_num), ite_eq_left (by norm_num)] at hb
          linarith [hb]

/-- **θ-interval bracket bound (zone 4 range):** for `θ ∈ [17/10, 63/20]`:
bracket `≥ -403/400`. The last piece `θ ∈ [π, 63/20]` uses
`sin θ = -sin (θ - π) ≥ -(θ - π) ≥ -1/100`. -/
theorem bracket_ge210_mid3 {σ t θ : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ) (hσ2 : σ ≤ 1)
    (ht1 : (1 / 2 : ℝ) ≤ t) (ht2 : t ≤ 3 / 4)
    (h1 : (17 / 10 : ℝ) ≤ θ) (h2 : θ ≤ 63 / 20) :
    (-403 / 400 : ℝ) ≤ σ * Real.cos θ + t * Real.sin θ := by
  have hθ0 : (0 : ℝ) ≤ θ := by linarith
  have hπ := pi_gt209
  have hπ' := pi_lt209
  rcases le_or_gt θ (9 / 5) with hθ | hθ
  · have hc : (-1 / 4 : ℝ) ≤ Real.cos θ :=
      cos210_95.trans (cos_ge210_of_le hθ0 (by linarith [hπ]) hθ)
    have hs : (9 / 10 : ℝ) ≤ Real.sin θ := by
      have h := sin_ge210_of_mem (a := 17 / 10) (b := 9 / 5) (by norm_num)
        (by linarith [hπ]) h1 hθ
      exact (le_min sin210_1710 sin210_95).trans h
    have hb := bracket_ge210_aux hσ1 hσ2 ht1 ht2 hc hs
    rw [ite_eq_right (by norm_num), ite_eq_left (by norm_num)] at hb
    linarith [hb]
  · rcases le_or_gt θ (21 / 10) with hθ2 | hθ2
    · have hc : (-13 / 25 : ℝ) ≤ Real.cos θ :=
        cos210_2110.trans (cos_ge210_of_le hθ0 (by linarith [hπ]) hθ2)
      have hs : (21 / 25 : ℝ) ≤ Real.sin θ := by
        have h := sin_ge210_of_mem (a := 9 / 5) (b := 21 / 10) (by norm_num)
          (by linarith [hπ]) hθ.le hθ2
        exact (le_min (by linarith [sin210_95]) sin210_2110).trans h
      have hb := bracket_ge210_aux hσ1 hσ2 ht1 ht2 hc hs
      rw [ite_eq_right (by norm_num), ite_eq_left (by norm_num)] at hb
      linarith [hb]
    · rcases le_or_gt θ (12 / 5) with hθ3 | hθ3
      · have hc : (-3 / 4 : ℝ) ≤ Real.cos θ :=
          cos210_125.trans (cos_ge210_of_le hθ0 (by linarith [hπ]) hθ3)
        have hs : (2 / 3 : ℝ) ≤ Real.sin θ := by
          have h := sin_ge210_of_mem (a := 21 / 10) (b := 12 / 5) (by norm_num)
            (by linarith [hπ]) hθ2.le hθ3
          exact (le_min (by linarith [sin210_2110]) sin210_125).trans h
        have hb := bracket_ge210_aux hσ1 hσ2 ht1 ht2 hc hs
        rw [ite_eq_right (by norm_num), ite_eq_left (by norm_num)] at hb
        linarith [hb]
      · rcases le_or_gt θ (14 / 5) with hθ4 | hθ4
        · have hc : (-19 / 20 : ℝ) ≤ Real.cos θ :=
            cos210_145.trans (cos_ge210_of_le hθ0 (by linarith [hπ]) hθ4)
          have hs : (8 / 25 : ℝ) ≤ Real.sin θ := by
            have h := sin_ge210_of_mem (a := 12 / 5) (b := 14 / 5) (by norm_num)
              (by linarith [hπ]) hθ3.le hθ4
            exact (le_min (by linarith [sin210_125]) sin210_145).trans h
          have hb := bracket_ge210_aux hσ1 hσ2 ht1 ht2 hc hs
          rw [ite_eq_right (by norm_num), ite_eq_left (by norm_num)] at hb
          linarith [hb]
        · rcases le_or_gt θ Real.pi with hθ5 | hθ5
          · have hc : (-1 : ℝ) ≤ Real.cos θ := Real.neg_one_le_cos θ
            have hs : (0 : ℝ) ≤ Real.sin θ :=
              Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθ5
            have hb := bracket_ge210_aux hσ1 hσ2 ht1 ht2 hc hs
            rw [ite_eq_right (by norm_num), ite_eq_left (by norm_num)] at hb
            linarith [hb]
          · have hc : (-1 : ℝ) ≤ Real.cos θ := Real.neg_one_le_cos θ
            have hs : (-1 / 100 : ℝ) ≤ Real.sin θ := by
              have hsin : Real.sin θ = -Real.sin (θ - Real.pi) := by
                rw [Real.sin_sub, Real.sin_pi, Real.cos_pi]
                simp
              have hle : Real.sin (θ - Real.pi) ≤ 1 / 100 := by
                have h1 : Real.sin (θ - Real.pi) ≤ θ - Real.pi :=
                  Real.sin_le (by linarith [hθ5.le])
                linarith [h1, h2, hπ]
              linarith [hsin, hle]
            have hb := bracket_ge210_aux hσ1 hσ2 ht1 ht2 hc hs
            rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)] at hb
            linarith [hb]

/-! ## 5. Zone bracket lemmas in `x` -/

/-- **Zone 2 bracket bound (`t ≥ 0`):** `9 ≤ x ≤ 16` gives
`θ = t·log x ∈ [1, 21/10]`, hence bracket `≥ -1/10`. -/
theorem bracket_ge210_zone2_nonneg {σ t x : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ)
    (hσ2 : σ ≤ 1) (ht1 : (1 / 2 : ℝ) ≤ t) (ht2 : t ≤ 3 / 4)
    (hx1 : (9 : ℝ) ≤ x) (hx2 : x ≤ 16) :
    (-1 / 10 : ℝ) ≤ σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hlog_lo : (207 / 100 : ℝ) ≤ Real.log x := log_ge_eight210 (by linarith)
  have hlog_hi : Real.log x ≤ 14 / 5 := log_le_sixteen210 hx0 hx2
  have hθ1 : (1 : ℝ) ≤ t * Real.log x := by
    have h := mul_le_mul ht1 hlog_lo (by norm_num) (by linarith)
    norm_num at h ⊢
    linarith [h]
  have hθ2 : t * Real.log x ≤ 21 / 10 := by
    have h := mul_le_mul ht2 hlog_hi (Real.log_nonneg (by linarith)) (by norm_num)
    norm_num at h ⊢
    linarith [h]
  exact bracket_ge210_mid1 hσ1 hσ2 ht1 ht2 hθ1 hθ2

/-- **Zone 3 bracket bound (`t ≥ 0`):** `17 ≤ x ≤ 32` gives
`θ ∈ [69/50, 21/8]`, hence bracket `≥ -127/200`. -/
theorem bracket_ge210_zone3_nonneg {σ t x : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ)
    (hσ2 : σ ≤ 1) (ht1 : (1 / 2 : ℝ) ≤ t) (ht2 : t ≤ 3 / 4)
    (hx1 : (17 : ℝ) ≤ x) (hx2 : x ≤ 32) :
    (-127 / 200 : ℝ) ≤ σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hlog_lo : (69 / 25 : ℝ) ≤ Real.log x := log_ge_sixteen210 (by linarith)
  have hlog_hi : Real.log x ≤ 7 / 2 := log_le_thirtytwo210 hx0 hx2
  have hθ1 : (69 / 50 : ℝ) ≤ t * Real.log x := by
    have h := mul_le_mul ht1 hlog_lo (by norm_num) (by linarith)
    norm_num at h ⊢
    linarith [h]
  have hθ2 : t * Real.log x ≤ 21 / 8 := by
    have h := mul_le_mul ht2 hlog_hi (Real.log_nonneg (by linarith)) (by norm_num)
    norm_num at h ⊢
    linarith [h]
  exact bracket_ge210_mid2 hσ1 hσ2 ht1 ht2 hθ1 hθ2

/-- **Zone 4 bracket bound (`t ≥ 0`):** `33 ≤ x ≤ 64` gives
`θ ∈ [17/10, 63/20]`, hence bracket `≥ -403/400`. -/
theorem bracket_ge210_zone4_nonneg {σ t x : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ)
    (hσ2 : σ ≤ 1) (ht1 : (1 / 2 : ℝ) ≤ t) (ht2 : t ≤ 3 / 4)
    (hx1 : (33 : ℝ) ≤ x) (hx2 : x ≤ 64) :
    (-403 / 400 : ℝ) ≤ σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hlog_lo : (69 / 20 : ℝ) ≤ Real.log x := log_ge_thirtytwo210 (by linarith)
  have hlog_hi : Real.log x ≤ 21 / 5 := log_le_sixtyfour209 hx0 hx2
  have hθ1 : (17 / 10 : ℝ) ≤ t * Real.log x := by
    have h := mul_le_mul ht1 hlog_lo (by norm_num) (by linarith)
    norm_num at h ⊢
    linarith [h]
  have hθ2 : t * Real.log x ≤ 63 / 20 := by
    have h := mul_le_mul ht2 hlog_hi (Real.log_nonneg (by linarith)) (by norm_num)
    norm_num at h ⊢
    linarith [h]
  exact bracket_ge210_mid3 hσ1 hσ2 ht1 ht2 hθ1 hθ2

/-- **Zone 2 bracket bound (`1/2 ≤ |t| ≤ 3/4`):** bracket `≥ -1/10` on
`9 ≤ x ≤ 16`, by evenness in `t`. -/
theorem bracket_ge210_zone2 {σ t x : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ)
    (hσ2 : σ ≤ 1) (ht1 : (1 / 2 : ℝ) ≤ |t|) (ht2 : |t| ≤ 3 / 4)
    (hx1 : (9 : ℝ) ≤ x) (hx2 : x ≤ 16) :
    (-1 / 10 : ℝ) ≤ σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x) := by
  rcases le_total 0 t with ht0 | ht0
  · have ht1' : (1 / 2 : ℝ) ≤ t := by rwa [abs_of_nonneg ht0] at ht1
    exact bracket_ge210_zone2_nonneg hσ1 hσ2 ht1' (abs_le.mp ht2).2 hx1 hx2
  · rw [← bracket_even209 (σ := σ) (t := t) (L := Real.log x)]
    have h1 : (1 / 2 : ℝ) ≤ -t := by rwa [abs_of_nonpos ht0] at ht1
    have h2 : -t ≤ 3 / 4 := by
      have h := abs_le.mp ht2
      linarith [h.1]
    exact bracket_ge210_zone2_nonneg hσ1 hσ2 h1 h2 hx1 hx2

/-- **Zone 3 bracket bound (`1/2 ≤ |t| ≤ 3/4`):** bracket `≥ -127/200` on
`17 ≤ x ≤ 32`, by evenness in `t`. -/
theorem bracket_ge210_zone3 {σ t x : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ)
    (hσ2 : σ ≤ 1) (ht1 : (1 / 2 : ℝ) ≤ |t|) (ht2 : |t| ≤ 3 / 4)
    (hx1 : (17 : ℝ) ≤ x) (hx2 : x ≤ 32) :
    (-127 / 200 : ℝ) ≤ σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x) := by
  rcases le_total 0 t with ht0 | ht0
  · have ht1' : (1 / 2 : ℝ) ≤ t := by rwa [abs_of_nonneg ht0] at ht1
    exact bracket_ge210_zone3_nonneg hσ1 hσ2 ht1' (abs_le.mp ht2).2 hx1 hx2
  · rw [← bracket_even209 (σ := σ) (t := t) (L := Real.log x)]
    have h1 : (1 / 2 : ℝ) ≤ -t := by rwa [abs_of_nonpos ht0] at ht1
    have h2 : -t ≤ 3 / 4 := by
      have h := abs_le.mp ht2
      linarith [h.1]
    exact bracket_ge210_zone3_nonneg hσ1 hσ2 h1 h2 hx1 hx2

/-- **Zone 4 bracket bound (`1/2 ≤ |t| ≤ 3/4`):** bracket `≥ -403/400` on
`33 ≤ x ≤ 64`, by evenness in `t`. -/
theorem bracket_ge210_zone4 {σ t x : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ)
    (hσ2 : σ ≤ 1) (ht1 : (1 / 2 : ℝ) ≤ |t|) (ht2 : |t| ≤ 3 / 4)
    (hx1 : (33 : ℝ) ≤ x) (hx2 : x ≤ 64) :
    (-403 / 400 : ℝ) ≤ σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x) := by
  rcases le_total 0 t with ht0 | ht0
  · have ht1' : (1 / 2 : ℝ) ≤ t := by rwa [abs_of_nonneg ht0] at ht1
    exact bracket_ge210_zone4_nonneg hσ1 hσ2 ht1' (abs_le.mp ht2).2 hx1 hx2
  · rw [← bracket_even209 (σ := σ) (t := t) (L := Real.log x)]
    have h1 : (1 / 2 : ℝ) ≤ -t := by rwa [abs_of_nonpos ht0] at ht1
    have h2 : -t ≤ 3 / 4 := by
      have h := abs_le.mp ht2
      linarith [h.1]
    exact bracket_ge210_zone4_nonneg hσ1 hσ2 h1 h2 hx1 hx2

/-- **Far-zone bracket bound:** for `|σ| ≤ 1`, `|t| ≤ 3/4` and any `x`,
the bracket is `≥ -5/4` by Cauchy–Schwarz. Used on zones `x ≥ 65`. -/
theorem bracket_ge210_far {σ t x : ℝ} (hσ : |σ| ≤ 1) (ht : |t| ≤ 3 / 4) :
    (-5 / 4 : ℝ) ≤ σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x) := by
  have h := bracket_abs_le210 (σ := σ) (t := t) (θ := t * Real.log x) hσ ht
  have h' := (abs_le.mp h).1
  linarith [h']

/-! ## 6. Pair weights: zone-1 lower bound and telescoping upper bounds -/

/-- **Zone-1 weight lower bound:** for `0 < σ ≤ 1`,
`1/a - 1/(a+1) ≤ w_k` where `a = 2k+1`, since
`w_k = ∫_a^{a+1} x^{-σ-1} dx ≥ ∫_a^{a+1} x^{-2} dx`. -/
theorem pairWeight210_ge {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (k : ℕ) :
    1 / (((2 * k + 1 : ℕ)) : ℝ) - 1 / ((((2 * k + 1 : ℕ)) : ℝ) + 1) ≤
      pairWeight209 σ k := by
  set a : ℝ := (((2 * k + 1 : ℕ)) : ℝ) with ha_def
  have ha1 : (1 : ℝ) ≤ a := by
    rw [ha_def]
    exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
  have ha0 : (0 : ℝ) < a := by linarith
  have hmem : (0 : ℝ) ∉ Set.uIcc a (a + 1) := by
    rw [Set.uIcc_of_le (by linarith)]
    intro h
    linarith [h.1, ha1]
  have hint1 : IntervalIntegrable (fun x : ℝ => x ^ (-(2 : ℝ))) volume a (a + 1) := by
    have h2 : IntervalIntegrable (fun x : ℝ => x ^ (-(1 : ℝ) - 1)) volume a (a + 1) :=
      intervalIntegral.intervalIntegrable_rpow (Or.inr hmem)
    have e : (-(1 : ℝ) - 1) = -(2 : ℝ) := by norm_num
    rw [e] at h2
    exact h2
  have hint2 : IntervalIntegrable (fun x : ℝ => x ^ (-σ - 1)) volume a (a + 1) :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr hmem)
  have hmono : (∫ x in a..(a + 1), x ^ (-(2 : ℝ))) ≤
      ∫ x in a..(a + 1), x ^ (-σ - 1) := by
    apply intervalIntegral.integral_mono_on (by linarith) hint1 hint2
    intro x hx
    have hx1 : (1 : ℝ) ≤ x := by linarith [hx.1, ha1]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hIntVal : (∫ x in a..(a + 1), x ^ (-(2 : ℝ))) =
      1 / a - 1 / (a + 1) := by
    have h := integral_rpow_eq208 (σ := (1 : ℝ)) (a := a) (by norm_num) ha0
    have e : (-(1 : ℝ) - 1) = -(2 : ℝ) := by norm_num
    rw [e] at h
    rw [h]
    simp only [Real.rpow_neg_one, one_div]
    norm_num
  have hw : pairWeight209 σ k = ∫ x in a..(a + 1), x ^ (-σ - 1) := by
    rw [pairWeight209_eq_integral hσ0 k, ← ha_def]
  rw [hw]
  exact hIntVal.ge.trans hmono

/-- **Zone-1 weight sum:** for `0 < σ ≤ 1`,
`533/840 ≤ Σ_{k<4} w_k` (the bound is exact at `σ = 1`). -/
theorem sum_pairWeight210_zone1_ge {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    (533 / 840 : ℝ) ≤ ∑ k ∈ Finset.range 4, pairWeight209 σ k := by
  have hsum : ∑ k ∈ Finset.range 4,
        (1 / (((2 * k + 1 : ℕ)) : ℝ) - 1 / ((((2 * k + 1 : ℕ)) : ℝ) + 1)) =
      533 / 840 := by
    norm_num [Finset.sum_range_succ]
  rw [← hsum]
  apply Finset.sum_le_sum
  intro k _
  exact pairWeight210_ge hσ0 hσ1 k

/-! Sharp rational comparisons for `x^{-1/2}` at telescope endpoints, via
Phase 209's `inv_sqrt_le209` (`r² ≤ x → x^{-1/2} ≤ 1/r`) and
`sqrt_inv_ge209` (`x ≤ r² → 1/r ≤ x^{-1/2}`). -/

theorem rpow_neg_half_7_le210 : (7 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 5 / 13 := by
  have h := inv_sqrt_le209 (x := 7) (r := 13 / 5) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  linarith [h]

theorem rpow_neg_half_15_le210 : (15 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 7 / 27 := by
  have h := inv_sqrt_le209 (x := 15) (r := 27 / 7) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  linarith [h]

theorem rpow_neg_half_15_ge210 : (10 / 39 : ℝ) ≤ (15 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have h := sqrt_inv_ge209 (x := 15) (r := 39 / 10) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  linarith [h]

theorem rpow_neg_half_31_le210 : (31 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 15 / 83 := by
  have h := inv_sqrt_le209 (x := 31) (r := 83 / 15) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  linarith [h]

theorem rpow_neg_half_31_ge210 : (5 / 28 : ℝ) ≤ (31 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have h := sqrt_inv_ge209 (x := 31) (r := 28 / 5) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  linarith [h]

theorem rpow_neg_half_63_le210 : (63 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 10 / 79 := by
  have h := inv_sqrt_le209 (x := 63) (r := 79 / 10) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  linarith [h]

theorem rpow_neg_half_63_ge210 : (20 / 159 : ℝ) ≤ (63 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have h := sqrt_inv_ge209 (x := 63) (r := 159 / 20) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  linarith [h]

theorem rpow_neg_half_127_le210 : (127 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 15 / 169 := by
  have h := inv_sqrt_le209 (x := 127) (r := 169 / 15) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  linarith [h]

theorem rpow_neg_half_127_ge210 : (3 / 34 : ℝ) ≤ (127 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have h := sqrt_inv_ge209 (x := 127) (r := 34 / 3) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  linarith [h]

theorem rpow_neg_half_255_le210 : (255 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 20 / 319 := by
  have h := inv_sqrt_le209 (x := 255) (r := 319 / 20) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  linarith [h]

theorem rpow_neg_half_511_le210 : (511 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 5 / 113 := by
  have h := inv_sqrt_le209 (x := 511) (r := 113 / 5) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  linarith [h]

theorem rpow_neg_half_511_ge210 : (3 / 68 : ℝ) ≤ (511 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have h := sqrt_inv_ge209 (x := 511) (r := 68 / 3) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  linarith [h]

theorem rpow_neg_half_1023_le210 : (1023 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 10 / 319 := by
  have h := inv_sqrt_le209 (x := 1023) (r := 319 / 10) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  linarith [h]

theorem rpow_neg_half_2047_le210 : (2047 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 5 / 226 := by
  have h := inv_sqrt_le209 (x := 2047) (r := 226 / 5) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  linarith [h]

theorem rpow_neg_half_2047_ge210 : (4 / 181 : ℝ) ≤ (2047 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have h := sqrt_inv_ge209 (x := 2047) (r := 181 / 4) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  linarith [h]

theorem rpow_neg_half_4095_ge210 : (1 / 64 : ℝ) ≤ (4095 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have h := sqrt_inv_ge209 (x := 4095) (r := 64) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  linarith [h]

/-- Zone 2 weight sum (`k = 4..7`): `≤ 5/39`. -/
theorem sum_pairWeight210_zone2_le {σ : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ) :
    ∑ j ∈ Finset.range 4, pairWeight209 σ (4 + j) ≤ 5 / 39 := by
  have h := sum_pairWeight_zone_le209 hσ1 4 4 (by norm_num)
  norm_num at h
  linarith [h, rpow_neg_half_7_le210, rpow_neg_half_15_ge210]

/-- Zone 3 weight sum (`k = 8..15`): `≤ 61/756`. -/
theorem sum_pairWeight210_zone3_le {σ : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ) :
    ∑ j ∈ Finset.range 8, pairWeight209 σ (8 + j) ≤ 61 / 756 := by
  have h := sum_pairWeight_zone_le209 hσ1 8 8 (by norm_num)
  norm_num at h
  linarith [h, rpow_neg_half_15_le210, rpow_neg_half_31_ge210]

/-- Zone 4 weight sum (`k = 16..31`): `≤ 725/13197`. -/
theorem sum_pairWeight210_zone4_le {σ : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ) :
    ∑ j ∈ Finset.range 16, pairWeight209 σ (16 + j) ≤ 725 / 13197 := by
  have h := sum_pairWeight_zone_le209 hσ1 16 16 (by norm_num)
  norm_num at h
  linarith [h, rpow_neg_half_31_le210, rpow_neg_half_63_ge210]

/-- Zone 5 weight sum (`k = 32..63`): `≤ 103/2686`. -/
theorem sum_pairWeight210_zone5_le {σ : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ) :
    ∑ j ∈ Finset.range 32, pairWeight209 σ (32 + j) ≤ 103 / 2686 := by
  have h := sum_pairWeight_zone_le209 hσ1 32 32 (by norm_num)
  norm_num at h
  linarith [h, rpow_neg_half_63_le210, rpow_neg_half_127_ge210]

/-- Zone 6 weight sum (`k = 64..127`): `≤ 71/2704`. -/
theorem sum_pairWeight210_zone6_le {σ : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ) :
    ∑ j ∈ Finset.range 64, pairWeight209 σ (64 + j) ≤ 71 / 2704 := by
  have h := sum_pairWeight_zone_le209 hσ1 64 64 (by norm_num)
  norm_num at h
  linarith [h, rpow_neg_half_127_le210, rpow_neg_half_255_ge209]

/-- Zone 7 weight sum (`k = 128..255`): `≤ 403/21692`. -/
theorem sum_pairWeight210_zone7_le {σ : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ) :
    ∑ j ∈ Finset.range 128, pairWeight209 σ (128 + j) ≤ 403 / 21692 := by
  have h := sum_pairWeight_zone_le209 hσ1 128 128 (by norm_num)
  norm_num at h
  linarith [h, rpow_neg_half_255_le210, rpow_neg_half_511_ge210]

/-- Zone 8 weight sum (`k = 256..511`): `≤ 47/3616`. -/
theorem sum_pairWeight210_zone8_le {σ : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ) :
    ∑ j ∈ Finset.range 256, pairWeight209 σ (256 + j) ≤ 47 / 3616 := by
  have h := sum_pairWeight_zone_le209 hσ1 256 256 (by norm_num)
  norm_num at h
  linarith [h, rpow_neg_half_511_le210, rpow_neg_half_1023_ge209]

/-- Zone 9 weight sum (`k = 512..1023`): `≤ 534/57739`. -/
theorem sum_pairWeight210_zone9_le {σ : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ) :
    ∑ j ∈ Finset.range 512, pairWeight209 σ (512 + j) ≤ 534 / 57739 := by
  have h := sum_pairWeight_zone_le209 hσ1 512 512 (by norm_num)
  norm_num at h
  linarith [h, rpow_neg_half_1023_le210, rpow_neg_half_2047_ge210]

/-- Zone 10 weight sum (`k = 1024..2047`): `≤ 47/7232`. -/
theorem sum_pairWeight210_zone10_le {σ : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ) :
    ∑ j ∈ Finset.range 1024, pairWeight209 σ (1024 + j) ≤ 47 / 7232 := by
  have h := sum_pairWeight_zone_le209 hσ1 1024 1024 (by norm_num)
  norm_num at h
  linarith [h, rpow_neg_half_2047_le210, rpow_neg_half_4095_ge210]

/-- Tail at `K = 2048` on `[1/2, 1] × [-3/4, 3/4]`: at most `5/128`. -/
theorem tail_le210_2048 {s : ℂ} (hσ1 : (1 / 2 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 1)
    (ht : |s.im| ≤ 3 / 4) :
    ‖dirichletEta s - ∑ k ∈ Finset.range 2048, etaPair203 s k‖ ≤ (5 / 128 : ℝ) := by
  have hspos : (0 : ℝ) < s.re := by linarith
  have htail := norm_dirichletEta_tail_le205 s hσ1 (K := 2048) (by norm_num)
  rw [show (2 * (2048 : ℕ) : ℝ) = 4096 by norm_num] at htail
  refine htail.trans ?_
  have hpow : (4096 : ℝ) ^ (-s.re) ≤ 1 / 64 := by
    have h1 : (4096 : ℝ) ^ (-s.re) ≤ (4096 : ℝ) ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (4096 : ℝ) ^ (-(1 / 2) : ℝ) = 1 / 64 := by
      rw [show (-(1 / 2) : ℝ) = -(1 / 2) by ring, Real.rpow_neg (by norm_num),
        ← Real.sqrt_eq_rpow, show (4096 : ℝ) = 64 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num
    exact h1.trans_eq h2
  have hinv : 1 / s.re ≤ 2 := by
    rw [div_le_iff₀ hspos]
    linarith
  have hnorm := norm_le210 hspos.le hσ2 ht
  calc ‖s‖ * (4096 : ℝ) ^ (-s.re) / s.re
      = ‖s‖ * ((4096 : ℝ) ^ (-s.re) * (1 / s.re)) := by ring
    _ ≤ (5 / 4) * ((1 / 64) * 2) :=
        mul_le_mul hnorm
          (mul_le_mul hpow hinv (by positivity) (by norm_num))
          (by positivity) (by norm_num)
    _ = 5 / 128 := by norm_num

/-! ## 7. Assembly: `‖η(s)‖ ≥ 1/100` on `[1/2, 1] × {1/2 ≤ |t| ≤ 3/4}`

The partial sum at `K = 2048` is split into ten zones
`k < 4`, `4 ≤ k < 8`, `8 ≤ k < 16`, `16 ≤ k < 32`, `32 ≤ k < 64`,
`64 ≤ k < 128`, `128 ≤ k < 256`, `256 ≤ k < 512`, `512 ≤ k < 1024`,
`1024 ≤ k < 2048`, with bracket bounds
`1/2, -1/10, -127/200, -403/400, -5/4, -5/4, -5/4, -5/4, -5/4, -5/4`
and weight sums from Section 6. The certified arithmetic (exact rationals)
is `533/1680 - 1/78 - 7747/151200 - 11687/211152 - 515/10744 - 355/10816
- 2015/86768 - 235/14464 - 1335/115478 - 235/28928 - 5/128 ≈ 0.01888 ≥ 1/100`.

**Tier B only.** The strips `|t| ∈ [3/4, 1]`, `[1, 3/2]`, `[3/2, 2]` are not
covered: there the `θ`-rectangle of a power-of-two `x`-zone (width
`log 2 · (t_hi - t_lo)` in `θ`, growing with `t`) contains a full
negativity dip of `σ·cos θ + t·sin θ`, whose depth is the Cauchy amplitude
`√(σ² + t²)`; the resulting negative contributions, even with sharp
telescoping weights and the `K = 2048` tail, exceed the zone-1 positive
contribution `(1/2)·(533/840) ≈ 0.317` once `|t| ≥ 3/4` (the dip is first
met inside zone `33 ≤ x ≤ 64` at `θ ≈ π + π/4`, where the bracket reaches
`≈ -1.2` with weight mass `≈ 0.055`, and deeper dips follow at every
period). A proof there needs zones in `x` adapted to the period
`e^{2π/t}` — i.e. `t`-dependent boundaries — which is outside the
power-of-two zone scheme used here. -/

/-- **Tier B certified strip:** for every complex `s` with
`1/2 ≤ Re s ≤ 1` and `1/2 ≤ |Im s| ≤ 3/4`, `‖η(s)‖ ≥ 1/100`. -/
theorem eta_lower_half_strip210 :
    ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 1 → (1 / 2 : ℝ) ≤ |s.im| →
      |s.im| ≤ (3 / 4 : ℝ) → (1 / 100 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht1 ht2
  have hspos : (0 : ℝ) < s.re := by linarith
  have hσabs : |s.re| ≤ 1 := abs_le.mpr ⟨by linarith, hσ2⟩
  -- Zone 1: k < 4, bracket ≥ 1/2.
  have hZ1 : (1 / 2 : ℝ) * (∑ k ∈ Finset.range 4, pairWeight209 s.re k) ≤
      ∑ k ∈ Finset.range 4, (etaPair203 s k).re := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hk4 : k < 4 := Finset.mem_range.mp hk
    apply re_etaPair_ge209_of_bracket hspos
    intro x hx1 hx2
    apply bracket_ge210_zone1 hσ1 hσ2 ht1 ht2 _ _
    · exact (by exact_mod_cast (by omega : 1 ≤ 2 * k + 1) :
        (1 : ℝ) ≤ (((2 * k + 1 : ℕ)) : ℝ)).trans hx1
    · refine hx2.trans ?_
      exact_mod_cast (by omega : 2 * k + 2 ≤ 8)
  -- Zone 2: k = 4 + j, j < 4, bracket ≥ -1/10.
  have hZ2 : (-1 / 10 : ℝ) * (∑ j ∈ Finset.range 4, pairWeight209 s.re (4 + j)) ≤
      ∑ j ∈ Finset.range 4, (etaPair203 s (4 + j)).re := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hj4 : j < 4 := Finset.mem_range.mp hj
    apply re_etaPair_ge209_of_bracket hspos
    intro x hx1 hx2
    apply bracket_ge210_zone2 hσ1 hσ2 ht1 ht2 _ _
    · exact (by exact_mod_cast (by omega : 9 ≤ 2 * (4 + j) + 1) :
        (9 : ℝ) ≤ (((2 * (4 + j) + 1 : ℕ)) : ℝ)).trans hx1
    · refine hx2.trans ?_
      exact_mod_cast (by omega : 2 * (4 + j) + 2 ≤ 16)
  -- Zone 3: k = 8 + j, j < 8, bracket ≥ -127/200.
  have hZ3 : (-127 / 200 : ℝ) * (∑ j ∈ Finset.range 8, pairWeight209 s.re (8 + j)) ≤
      ∑ j ∈ Finset.range 8, (etaPair203 s (8 + j)).re := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hj8 : j < 8 := Finset.mem_range.mp hj
    apply re_etaPair_ge209_of_bracket hspos
    intro x hx1 hx2
    apply bracket_ge210_zone3 hσ1 hσ2 ht1 ht2 _ _
    · exact (by exact_mod_cast (by omega : 17 ≤ 2 * (8 + j) + 1) :
        (17 : ℝ) ≤ (((2 * (8 + j) + 1 : ℕ)) : ℝ)).trans hx1
    · refine hx2.trans ?_
      exact_mod_cast (by omega : 2 * (8 + j) + 2 ≤ 32)
  -- Zone 4: k = 16 + j, j < 16, bracket ≥ -403/400.
  have hZ4 : (-403 / 400 : ℝ) * (∑ j ∈ Finset.range 16, pairWeight209 s.re (16 + j)) ≤
      ∑ j ∈ Finset.range 16, (etaPair203 s (16 + j)).re := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hj16 : j < 16 := Finset.mem_range.mp hj
    apply re_etaPair_ge209_of_bracket hspos
    intro x hx1 hx2
    apply bracket_ge210_zone4 hσ1 hσ2 ht1 ht2 _ _
    · exact (by exact_mod_cast (by omega : 33 ≤ 2 * (16 + j) + 1) :
        (33 : ℝ) ≤ (((2 * (16 + j) + 1 : ℕ)) : ℝ)).trans hx1
    · refine hx2.trans ?_
      exact_mod_cast (by omega : 2 * (16 + j) + 2 ≤ 64)
  -- Zones 5–10: Cauchy bracket ≥ -5/4.
  have hZ5 : (-5 / 4 : ℝ) * (∑ j ∈ Finset.range 32, pairWeight209 s.re (32 + j)) ≤
      ∑ j ∈ Finset.range 32, (etaPair203 s (32 + j)).re := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    apply re_etaPair_ge209_of_bracket hspos
    intro x _ _
    have h := bracket_abs_le210 (σ := s.re) (t := s.im) (θ := s.im * Real.log x)
      hσabs ht2
    have h' := (abs_le.mp h).1
    linarith [h']
  have hZ6 : (-5 / 4 : ℝ) * (∑ j ∈ Finset.range 64, pairWeight209 s.re (64 + j)) ≤
      ∑ j ∈ Finset.range 64, (etaPair203 s (64 + j)).re := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    apply re_etaPair_ge209_of_bracket hspos
    intro x _ _
    have h := bracket_abs_le210 (σ := s.re) (t := s.im) (θ := s.im * Real.log x)
      hσabs ht2
    have h' := (abs_le.mp h).1
    linarith [h']
  have hZ7 : (-5 / 4 : ℝ) * (∑ j ∈ Finset.range 128, pairWeight209 s.re (128 + j)) ≤
      ∑ j ∈ Finset.range 128, (etaPair203 s (128 + j)).re := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    apply re_etaPair_ge209_of_bracket hspos
    intro x _ _
    have h := bracket_abs_le210 (σ := s.re) (t := s.im) (θ := s.im * Real.log x)
      hσabs ht2
    have h' := (abs_le.mp h).1
    linarith [h']
  have hZ8 : (-5 / 4 : ℝ) * (∑ j ∈ Finset.range 256, pairWeight209 s.re (256 + j)) ≤
      ∑ j ∈ Finset.range 256, (etaPair203 s (256 + j)).re := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    apply re_etaPair_ge209_of_bracket hspos
    intro x _ _
    have h := bracket_abs_le210 (σ := s.re) (t := s.im) (θ := s.im * Real.log x)
      hσabs ht2
    have h' := (abs_le.mp h).1
    linarith [h']
  have hZ9 : (-5 / 4 : ℝ) * (∑ j ∈ Finset.range 512, pairWeight209 s.re (512 + j)) ≤
      ∑ j ∈ Finset.range 512, (etaPair203 s (512 + j)).re := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    apply re_etaPair_ge209_of_bracket hspos
    intro x _ _
    have h := bracket_abs_le210 (σ := s.re) (t := s.im) (θ := s.im * Real.log x)
      hσabs ht2
    have h' := (abs_le.mp h).1
    linarith [h']
  have hZ10 : (-5 / 4 : ℝ) * (∑ j ∈ Finset.range 1024, pairWeight209 s.re (1024 + j)) ≤
      ∑ j ∈ Finset.range 1024, (etaPair203 s (1024 + j)).re := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    apply re_etaPair_ge209_of_bracket hspos
    intro x _ _
    have h := bracket_abs_le210 (σ := s.re) (t := s.im) (θ := s.im * Real.log x)
      hσabs ht2
    have h' := (abs_le.mp h).1
    linarith [h']
  -- Numeric zone bounds.
  have hZ1num : (1 / 2 : ℝ) * (533 / 840) ≤
      ∑ k ∈ Finset.range 4, (etaPair203 s k).re :=
    (mul_le_mul_of_nonneg_left (sum_pairWeight210_zone1_ge hspos hσ2)
      (by norm_num)).trans hZ1
  have hZ2num : (-1 / 10 : ℝ) * (5 / 39) ≤
      ∑ j ∈ Finset.range 4, (etaPair203 s (4 + j)).re :=
    (mul_le_mul_of_nonpos_left (sum_pairWeight210_zone2_le hσ1)
      (by norm_num)).trans hZ2
  have hZ3num : (-127 / 200 : ℝ) * (61 / 756) ≤
      ∑ j ∈ Finset.range 8, (etaPair203 s (8 + j)).re :=
    (mul_le_mul_of_nonpos_left (sum_pairWeight210_zone3_le hσ1)
      (by norm_num)).trans hZ3
  have hZ4num : (-403 / 400 : ℝ) * (725 / 13197) ≤
      ∑ j ∈ Finset.range 16, (etaPair203 s (16 + j)).re :=
    (mul_le_mul_of_nonpos_left (sum_pairWeight210_zone4_le hσ1)
      (by norm_num)).trans hZ4
  have hZ5num : (-5 / 4 : ℝ) * (103 / 2686) ≤
      ∑ j ∈ Finset.range 32, (etaPair203 s (32 + j)).re :=
    (mul_le_mul_of_nonpos_left (sum_pairWeight210_zone5_le hσ1)
      (by norm_num)).trans hZ5
  have hZ6num : (-5 / 4 : ℝ) * (71 / 2704) ≤
      ∑ j ∈ Finset.range 64, (etaPair203 s (64 + j)).re :=
    (mul_le_mul_of_nonpos_left (sum_pairWeight210_zone6_le hσ1)
      (by norm_num)).trans hZ6
  have hZ7num : (-5 / 4 : ℝ) * (403 / 21692) ≤
      ∑ j ∈ Finset.range 128, (etaPair203 s (128 + j)).re :=
    (mul_le_mul_of_nonpos_left (sum_pairWeight210_zone7_le hσ1)
      (by norm_num)).trans hZ7
  have hZ8num : (-5 / 4 : ℝ) * (47 / 3616) ≤
      ∑ j ∈ Finset.range 256, (etaPair203 s (256 + j)).re :=
    (mul_le_mul_of_nonpos_left (sum_pairWeight210_zone8_le hσ1)
      (by norm_num)).trans hZ8
  have hZ9num : (-5 / 4 : ℝ) * (534 / 57739) ≤
      ∑ j ∈ Finset.range 512, (etaPair203 s (512 + j)).re :=
    (mul_le_mul_of_nonpos_left (sum_pairWeight210_zone9_le hσ1)
      (by norm_num)).trans hZ9
  have hZ10num : (-5 / 4 : ℝ) * (47 / 7232) ≤
      ∑ j ∈ Finset.range 1024, (etaPair203 s (1024 + j)).re :=
    (mul_le_mul_of_nonpos_left (sum_pairWeight210_zone10_le hσ1)
      (by norm_num)).trans hZ10
  -- Split the 2048-term partial sum into zones (binary splitting).
  have e2048 : (∑ k ∈ Finset.range 2048, (etaPair203 s k).re) =
      (∑ k ∈ Finset.range 1024, (etaPair203 s k).re) +
        ∑ j ∈ Finset.range 1024, (etaPair203 s (1024 + j)).re := by
    have h := Finset.sum_range_add (fun k => (etaPair203 s k).re) 1024 1024
    norm_num at h
    exact h
  have e1024 : (∑ k ∈ Finset.range 1024, (etaPair203 s k).re) =
      (∑ k ∈ Finset.range 512, (etaPair203 s k).re) +
        ∑ j ∈ Finset.range 512, (etaPair203 s (512 + j)).re := by
    have h := Finset.sum_range_add (fun k => (etaPair203 s k).re) 512 512
    norm_num at h
    exact h
  have e512 : (∑ k ∈ Finset.range 512, (etaPair203 s k).re) =
      (∑ k ∈ Finset.range 256, (etaPair203 s k).re) +
        ∑ j ∈ Finset.range 256, (etaPair203 s (256 + j)).re := by
    have h := Finset.sum_range_add (fun k => (etaPair203 s k).re) 256 256
    norm_num at h
    exact h
  have e256 : (∑ k ∈ Finset.range 256, (etaPair203 s k).re) =
      (∑ k ∈ Finset.range 128, (etaPair203 s k).re) +
        ∑ j ∈ Finset.range 128, (etaPair203 s (128 + j)).re := by
    have h := Finset.sum_range_add (fun k => (etaPair203 s k).re) 128 128
    norm_num at h
    exact h
  have e128 : (∑ k ∈ Finset.range 128, (etaPair203 s k).re) =
      (∑ k ∈ Finset.range 64, (etaPair203 s k).re) +
        ∑ j ∈ Finset.range 64, (etaPair203 s (64 + j)).re := by
    have h := Finset.sum_range_add (fun k => (etaPair203 s k).re) 64 64
    norm_num at h
    exact h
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
      (∑ k ∈ Finset.range 8, (etaPair203 s k).re) +
        ∑ j ∈ Finset.range 8, (etaPair203 s (8 + j)).re := by
    have h := Finset.sum_range_add (fun k => (etaPair203 s k).re) 8 8
    norm_num at h
    exact h
  have e8 : (∑ k ∈ Finset.range 8, (etaPair203 s k).re) =
      (∑ k ∈ Finset.range 4, (etaPair203 s k).re) +
        ∑ j ∈ Finset.range 4, (etaPair203 s (4 + j)).re := by
    have h := Finset.sum_range_add (fun k => (etaPair203 s k).re) 4 4
    norm_num at h
    exact h
  have hpart : (1 / 2 : ℝ) * (533 / 840) + (-1 / 10) * (5 / 39) +
        (-127 / 200) * (61 / 756) + (-403 / 400) * (725 / 13197) +
        (-5 / 4) * (103 / 2686) + (-5 / 4) * (71 / 2704) +
        (-5 / 4) * (403 / 21692) + (-5 / 4) * (47 / 3616) +
        (-5 / 4) * (534 / 57739) + (-5 / 4) * (47 / 7232) ≤
      ∑ k ∈ Finset.range 2048, (etaPair203 s k).re := by
    rw [e2048, e1024, e512, e256, e128, e64, e32, e16, e8]
    linarith [hZ1num, hZ2num, hZ3num, hZ4num, hZ5num, hZ6num, hZ7num, hZ8num,
      hZ9num, hZ10num]
  -- Add the tail.
  have htail := tail_le210_2048 hσ1 hσ2 ht2
  have hre : (dirichletEta s).re =
      (∑ k ∈ Finset.range 2048, etaPair203 s k).re +
        (dirichletEta s - ∑ k ∈ Finset.range 2048, etaPair203 s k).re := by
    have hadd : (∑ k ∈ Finset.range 2048, etaPair203 s k) +
        (dirichletEta s - ∑ k ∈ Finset.range 2048, etaPair203 s k) =
        dirichletEta s := by abel
    rw [← Complex.add_re, hadd]
  have htail_re : -(5 / 128 : ℝ) ≤
      (dirichletEta s - ∑ k ∈ Finset.range 2048, etaPair203 s k).re := by
    have h := Complex.abs_re_le_norm (dirichletEta s - ∑ k ∈ Finset.range 2048, etaPair203 s k)
    have h2 := abs_le.mp (h.trans htail)
    exact h2.1
  have hnorm_re : (1 / 100 : ℝ) ≤ (dirichletEta s).re := by
    rw [hre, re_sum206]
    linarith [hpart, htail_re]
  calc (1 / 100 : ℝ) ≤ (dirichletEta s).re := hnorm_re
    _ ≤ |(dirichletEta s).re| := le_abs_self _
    _ ≤ ‖dirichletEta s‖ := Complex.abs_re_le_norm _

/-- **Headline alias (Tier B):** `eta_lower_half_wide210` is the strip
`1/2 ≤ σ ≤ 1`, `1/2 ≤ |t| ≤ 3/4` bound `‖η(s)‖ ≥ 1/100`. The full range
`|t| ≤ 2` is not claimed (see the Section 7 header for the obstruction);
the companion strip `|t| ≤ 1/2` on `[1/2, 9/16]` is Phase 209's
`eta_lower_half_box209`. -/
theorem eta_lower_half_wide210 :
    ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 1 → (1 / 2 : ℝ) ≤ |s.im| →
      |s.im| ≤ (3 / 4 : ℝ) → (1 / 100 : ℝ) ≤ ‖dirichletEta s‖ :=
  eta_lower_half_strip210

end

end ProofGen.Erdos479
