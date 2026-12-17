module

public import ProofGen.Erdos479.Phase203EtaLower

/-!
# Erdős 479: Phase 204E — rational-arithmetic lower bounds for the real eta function

## Target and outcome (tier A on the real segment)

The target is a rigorous, machine-checked lower bound for the real Dirichlet eta
function `η(x) = ∑ (-1)^i (i+1)^{-x}` at `x = 1/2` and `x = 1`, obtained by summing
positive paired terms and bounding each term by rational arithmetic only (no
interval arithmetic).

What is proved:

* `etaPairReal204`: the real paired term `(2k+1)^{-x} - (2k+2)^{-x}`.
* `strictAntiOn_rpow_neg204`: for `x > 0`, `t ↦ t^{-x}` is strictly decreasing on
  `(0, ∞)`; hence `etaPairReal_pos204`: every paired term is positive. This is the
  "sum of positive pairs" half of the real case.
* `dirichletEta_ofReal_eq_tsum_etaPairReal204`:
  `η(x) = ∑'_k [(2k+1)^{-x} - (2k+2)^{-x}]` for real `x > 0` (Phase 203's pair
  decomposition plus `Complex.summable_ofReal`/`Complex.ofReal_tsum`).
* `etaPair_partial_sum_le204`: every finite partial sum of the pairs is a lower
  bound for `η(x)` (`Summable.sum_le_tsum`, all terms positive).
* `etaPairReal_half_ge204`: the rational per-term bound
  `(2k+1)^{-1/2} - (2k+2)^{-1/2} ≥ 2/((4k+3)(2k+3))` at `x = 1/2`.
  Proof: with `a = √(2k+1)`, `b = √(2k+2)` the difference equals `1/(ab(a+b))`
  because `b² - a² = 1`, while `ab ≤ (4k+3)/2` and `a + b ≤ 2k+3` by AM-GM
  (`√t ≤ (t+1)/2`, `√(uv) ≤ (u+v)/2`).
* Numerics, all discharged by `norm_num` on rationals:
  - `eta_half_ge_029_204`: `0.29 ≤ η(1/2)` (first `K = 4` pairs),
  - `eta_half_ge_one_third204`: `1/3 ≤ η(1/2)` (first `K = 8` pairs),
  - `eta_one_ge_half204`: `1/2 ≤ η(1)` (first pair, which is exactly `1/2`),
  - `norm_dirichletEta_half_ge_029_204`: the same `0.29` bound for `‖η(1/2)‖`.

## Why this does not extend to complex s

For complex `s` the paired terms are no longer positive, so `Summable.sum_le_tsum`
cannot be applied to them; the monotone argument is genuinely real-variable. The
only soft replacement is the triangle-inequality tail estimate
`‖η(s)‖ ≥ ‖η_{2K}(s)‖ - ∑_{k≥K} ‖P_k(s)‖` with
`‖P_k(s)‖ ≤ ‖s‖ (2k+1)^{-σ-1}` (Phase 203, `norm_eta_term_sub_le`), whose tail is of
order `‖s‖ K^{-σ}/σ`. This does not work:
* at `σ ≤ 1/2` the tail `K^{-σ} ≥ K^{-1/2}` decays too slowly to keep the bound
  positive unless `‖η_{2K}(s)‖` is enormous, which is exactly what is unknown;
* even at `σ = 1` it leaves `O(1) - O(‖s‖/K)`, a weak bound that gives nothing
  near the zeros of `η`.

More fundamentally, on the strip `1/2 ≤ σ` a positive lower bound for `η` away
from `s = 1` is *equivalent* to zero-freeness of `ζ` there, a numerical fact.
Certifying it needs validated interval arithmetic over two-dimensional boxes
(real and imaginary parts), which is the separate Phase 204 interval route; this
file claims nothing on the complex strip.

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Finset

noncomputable section

/-! ## 1. The real paired eta term -/

/-- The `k`-th paired term of the eta series at a real exponent,
`(2k+1)^{-x} - (2k+2)^{-x}`. For `x > 0` it is positive (`etaPairReal_pos204`). -/
def etaPairReal204 (x : ℝ) (k : ℕ) : ℝ :=
  (((2 * k + 1 : ℕ)) : ℝ) ^ (-x) - (((2 * k + 2 : ℕ)) : ℝ) ^ (-x)

/-- The complex paired term of Phase 203 at a real argument is the real paired
term, embedded into `ℂ`. -/
theorem etaPair203_ofReal_eq204 (x : ℝ) (k : ℕ) :
    etaPair203 (x : ℂ) k = ((etaPairReal204 x k : ℝ) : ℂ) := by
  rw [etaPair203, etaPairReal204, Complex.ofReal_sub]
  congr 2
  · rw [Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast]
    push_cast
    rfl
  · rw [Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast]
    push_cast
    rfl

/-! ## 2. Pair positivity for a real exponent -/

/-- For real `x > 0`, `t ↦ t^{-x}` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_rpow_neg204 {x : ℝ} (hx : 0 < x) :
    StrictAntiOn (fun t : ℝ => t ^ (-x)) (Set.Ioi 0) := by
  intro a ha b hb hab
  rw [Set.mem_Ioi] at ha hb
  change b ^ (-x) < a ^ (-x)
  rw [Real.rpow_neg ha.le, Real.rpow_neg hb.le, ← Real.inv_rpow ha.le x,
    ← Real.inv_rpow hb.le x]
  exact Real.rpow_lt_rpow (inv_nonneg.mpr hb.le) ((inv_lt_inv₀ hb ha).mpr hab) hx

/-- Every paired term is positive for a real exponent `x > 0`. -/
theorem etaPairReal_pos204 {x : ℝ} (hx : 0 < x) (k : ℕ) : 0 < etaPairReal204 x k := by
  have h1 : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  have h2 : (0 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by positivity
  have hlt : ((2 * k + 1 : ℕ) : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact sub_pos.mpr (strictAntiOn_rpow_neg204 hx h1 h2 hlt)

/-- The real paired series is summable for `x > 0` (transported from the complex
paired series of Phase 203 via `Complex.summable_ofReal`). -/
theorem summable_etaPairReal204 {x : ℝ} (hx : 0 < x) : Summable (etaPairReal204 x) := by
  have h : Summable (fun k : ℕ => etaPair203 (x : ℂ) k) := by
    apply summable_etaPair203
    simpa using hx
  have h' : Summable (fun k : ℕ => ((etaPairReal204 x k : ℝ) : ℂ)) := by
    simpa only [etaPair203_ofReal_eq204] using h
  exact Complex.summable_ofReal.mp h'

/-- **η as a sum of positive pairs (real case):**
`η(x) = ∑'_k [(2k+1)^{-x} - (2k+2)^{-x}]` for real `x > 0`. -/
theorem dirichletEta_ofReal_eq_tsum_etaPairReal204 {x : ℝ} (hx : 0 < x) :
    dirichletEta (x : ℂ) = ((∑' k : ℕ, etaPairReal204 x k : ℝ) : ℂ) := by
  rw [dirichletEta_eq_tsum_etaPair203 (by simpa using hx)]
  rw [Complex.ofReal_tsum]
  exact tsum_congr fun k => etaPair203_ofReal_eq204 x k

/-- **Partial sums of the positive pairs are lower bounds:** for real `x > 0`
and every `K`, `∑_{k<K} (2k+1)^{-x} - (2k+2)^{-x} ≤ η(x)`. -/
theorem etaPair_partial_sum_le204 {x : ℝ} (hx : 0 < x) (K : ℕ) :
    ∑ k ∈ Finset.range K, etaPairReal204 x k ≤ (dirichletEta (x : ℂ)).re := by
  have hsumm := summable_etaPairReal204 hx
  have h := Summable.sum_le_tsum (f := etaPairReal204 x) (Finset.range K)
    (fun i _ => (etaPairReal_pos204 hx i).le) hsumm
  rw [dirichletEta_ofReal_eq_tsum_etaPairReal204 hx, Complex.ofReal_re]
  exact h

/-! ## 3. Rational per-term bounds at `x = 1/2` -/

/-- AM-GM in the form `√t ≤ (t+1)/2` for `t ≥ 0`. -/
theorem sqrt_le_half_add_one204 {t : ℝ} (ht : 0 ≤ t) : Real.sqrt t ≤ (t + 1) / 2 := by
  rw [Real.sqrt_le_iff]
  constructor
  · linarith
  · nlinarith [sq_nonneg (t - 1)]

/-- AM-GM in the form `√(uv) ≤ (u+v)/2` for `u, v ≥ 0`. -/
theorem sqrt_mul_le_half_add204 {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.sqrt (u * v) ≤ (u + v) / 2 := by
  rw [Real.sqrt_le_iff]
  constructor
  · linarith
  · nlinarith [sq_nonneg (u - v)]

/-- `n^{-1/2} = (√n)^{-1}` for `n ≥ 0`. -/
theorem rpow_neg_half_eq_inv_sqrt204 {n : ℝ} (hn : 0 ≤ n) :
    n ^ (-(1 / 2 : ℝ)) = (Real.sqrt n)⁻¹ := by
  rw [Real.rpow_neg hn, Real.sqrt_eq_rpow]

/-- **Rational lower bound for the `k`-th pair at `x = 1/2`:**
`(2k+1)^{-1/2} - (2k+2)^{-1/2} ≥ 2/((4k+3)(2k+3))`.

With `a = √(2k+1)`, `b = √(2k+2)` the difference is `1/(ab(a+b))` (since
`b² - a² = 1`), and the denominator is at most `((4k+3)/2)(2k+3)` by AM-GM. -/
theorem etaPairReal_half_ge204 (k : ℕ) :
    (2 : ℝ) / (((4 * k + 3 : ℕ) : ℝ) * ((2 * k + 3 : ℕ) : ℝ))
      ≤ etaPairReal204 (1 / 2) k := by
  have h1 : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  have h2 : (0 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by positivity
  set a : ℝ := Real.sqrt ((2 * k + 1 : ℕ) : ℝ) with ha_def
  set b : ℝ := Real.sqrt ((2 * k + 2 : ℕ) : ℝ) with hb_def
  have ha : 0 < a := by rw [ha_def]; exact Real.sqrt_pos.mpr h1
  have hb : 0 < b := by rw [hb_def]; exact Real.sqrt_pos.mpr h2
  have ha2 : a ^ 2 = ((2 * k + 1 : ℕ) : ℝ) := by rw [ha_def]; exact Real.sq_sqrt h1.le
  have hb2 : b ^ 2 = ((2 * k + 2 : ℕ) : ℝ) := by rw [hb_def]; exact Real.sq_sqrt h2.le
  have hdiff : b ^ 2 - a ^ 2 = 1 := by
    rw [hb2, ha2]
    norm_num
  have hterm : etaPairReal204 (1 / 2) k = a⁻¹ - b⁻¹ := by
    rw [etaPairReal204, rpow_neg_half_eq_inv_sqrt204 h1.le,
      rpow_neg_half_eq_inv_sqrt204 h2.le, ← ha_def, ← hb_def]
  have hkey : a⁻¹ - b⁻¹ = 1 / (a * b * (a + b)) := by
    have hane : a ≠ 0 := ne_of_gt ha
    have hbne : b ≠ 0 := ne_of_gt hb
    have habne : a + b ≠ 0 := by positivity
    field_simp
    nlinarith [hdiff]
  have hab_le : a * b ≤ ((4 * k + 3 : ℕ) : ℝ) / 2 := by
    have hmul : a * b = Real.sqrt (((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 2 : ℕ) : ℝ)) := by
      rw [ha_def, hb_def, Real.sqrt_mul h1.le]
    rw [hmul]
    calc Real.sqrt (((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 2 : ℕ) : ℝ))
        ≤ (((2 * k + 1 : ℕ) : ℝ) + ((2 * k + 2 : ℕ) : ℝ)) / 2 :=
          sqrt_mul_le_half_add204 h1.le h2.le
      _ = ((4 * k + 3 : ℕ) : ℝ) / 2 := by push_cast; ring
  have hsum_le : a + b ≤ ((2 * k + 3 : ℕ) : ℝ) := by
    have hb_le : b ≤ ((2 * k + 3 : ℕ) : ℝ) / 2 := by
      rw [hb_def]
      calc Real.sqrt ((2 * k + 2 : ℕ) : ℝ)
          ≤ (((2 * k + 2 : ℕ) : ℝ) + 1) / 2 := sqrt_le_half_add_one204 h2.le
        _ = ((2 * k + 3 : ℕ) : ℝ) / 2 := by push_cast; ring
    have ha_le_b : a ≤ b := by
      rw [ha_def, hb_def]
      exact Real.sqrt_le_sqrt (by push_cast; linarith)
    linarith
  have hden_le : a * b * (a + b) ≤ (((4 * k + 3 : ℕ) : ℝ) / 2) * ((2 * k + 3 : ℕ) : ℝ) :=
    mul_le_mul hab_le hsum_le (by positivity) (by positivity)
  have hpos : 0 < a * b * (a + b) := by positivity
  calc (2 : ℝ) / (((4 * k + 3 : ℕ) : ℝ) * ((2 * k + 3 : ℕ) : ℝ))
      = 1 / ((((4 * k + 3 : ℕ) : ℝ) / 2) * ((2 * k + 3 : ℕ) : ℝ)) := by
        have h1' : ((4 * k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2' : ((2 * k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
    _ ≤ 1 / (a * b * (a + b)) := by
        exact div_le_div_of_nonneg_left zero_le_one hpos hden_le
    _ = a⁻¹ - b⁻¹ := hkey.symm
    _ = etaPairReal204 (1 / 2) k := hterm.symm

/-! ## 4. Numeric lower bounds -/

/-- `0.29 ≤ η(1/2)` from the first four rational pair bounds. -/
theorem eta_half_ge_029_204 : (0.29 : ℝ) ≤ (dirichletEta ((1 / 2 : ℝ) : ℂ)).re := by
  have h := etaPair_partial_sum_le204 (x := 1 / 2) (by norm_num) 4
  have hsum : (0.29 : ℝ) ≤ ∑ k ∈ Finset.range 4, etaPairReal204 (1 / 2) k := by
    have h1 : ∑ k ∈ Finset.range 4,
        (2 : ℝ) / (((4 * k + 3 : ℕ) : ℝ) * ((2 * k + 3 : ℕ) : ℝ))
        ≤ ∑ k ∈ Finset.range 4, etaPairReal204 (1 / 2) k :=
      Finset.sum_le_sum fun k _ => etaPairReal_half_ge204 k
    have h2 : (0.29 : ℝ) ≤ ∑ k ∈ Finset.range 4,
        (2 : ℝ) / (((4 * k + 3 : ℕ) : ℝ) * ((2 * k + 3 : ℕ) : ℝ)) := by
      norm_num [Finset.sum_range_succ]
    linarith
  linarith

/-- Sharper: `1/3 ≤ η(1/2)` from the first eight rational pair bounds. -/
theorem eta_half_ge_one_third204 : (1 / 3 : ℝ) ≤ (dirichletEta ((1 / 2 : ℝ) : ℂ)).re := by
  have h := etaPair_partial_sum_le204 (x := 1 / 2) (by norm_num) 8
  have hsum : (1 / 3 : ℝ) ≤ ∑ k ∈ Finset.range 8, etaPairReal204 (1 / 2) k := by
    have h1 : ∑ k ∈ Finset.range 8,
        (2 : ℝ) / (((4 * k + 3 : ℕ) : ℝ) * ((2 * k + 3 : ℕ) : ℝ))
        ≤ ∑ k ∈ Finset.range 8, etaPairReal204 (1 / 2) k :=
      Finset.sum_le_sum fun k _ => etaPairReal_half_ge204 k
    have h2 : (1 / 3 : ℝ) ≤ ∑ k ∈ Finset.range 8,
        (2 : ℝ) / (((4 * k + 3 : ℕ) : ℝ) * ((2 * k + 3 : ℕ) : ℝ)) := by
      norm_num [Finset.sum_range_succ]
    linarith
  linarith

/-- At `x = 1` the paired term is exactly `((2k+1)(2k+2))^{-1}`. -/
theorem etaPairReal_one204 (k : ℕ) :
    etaPairReal204 1 k = (((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 2 : ℕ) : ℝ))⁻¹ := by
  rw [etaPairReal204, Real.rpow_neg_one, Real.rpow_neg_one]
  have h1 : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  have h2 : (0 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by positivity
  field_simp
  norm_num

/-- `1/2 ≤ η(1)`: the first pair alone is `1 - 1/2 = 1/2`. -/
theorem eta_one_ge_half204 : (1 / 2 : ℝ) ≤ (dirichletEta ((1 : ℝ) : ℂ)).re := by
  have h := etaPair_partial_sum_le204 (x := 1) (by norm_num) 1
  have h1 : ∑ k ∈ Finset.range 1, etaPairReal204 1 k = 1 / 2 := by
    rw [Finset.sum_range_one, etaPairReal_one204]
    norm_num
  linarith

/-- Norm form of `eta_half_ge_029_204`: `0.29 ≤ ‖η(1/2)‖`. -/
theorem norm_dirichletEta_half_ge_029_204 :
    (0.29 : ℝ) ≤ ‖dirichletEta ((1 / 2 : ℝ) : ℂ)‖ := by
  have hnonneg : (0 : ℝ) ≤ ∑' k : ℕ, etaPairReal204 (1 / 2) k :=
    tsum_nonneg fun k => (etaPairReal_pos204 (by norm_num) k).le
  have h : (0.29 : ℝ) ≤ ∑' k : ℕ, etaPairReal204 (1 / 2) k := by
    have h' := eta_half_ge_029_204
    rwa [dirichletEta_ofReal_eq_tsum_etaPairReal204 (by norm_num), Complex.ofReal_re] at h'
  rw [dirichletEta_ofReal_eq_tsum_etaPairReal204 (by norm_num), Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact h

end

end ProofGen.Erdos479
