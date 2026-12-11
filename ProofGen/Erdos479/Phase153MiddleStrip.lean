module

public import ProofGen.Erdos479.Phase152GammaDecay
public import Mathlib.Analysis.PSeriesComplex
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Algebra.BigOperators.Module

/-!
# Erdős Problem 479: Phase 153 — Middle-strip ζ bound via Dirichlet eta

**Gate outcome (read first).** Mathlib has **no** Dirichlet eta:
greps for `dirichletEta`/`DirichletEta` over
`.lake/packages/mathlib/Mathlib` and for `eta` in
`Mathlib/NumberTheory/LSeries` return no matches. This file therefore
defines η itself, as the limit (via `Filter.limUnder`) of the
alternating partial sums `∑_{i<N} (-1)^i (i+1)^{-s}`.

Route (tier A target): a *uniform* bound `‖η(s)‖ ≤ K(1+‖s‖²)` for
`0 < Re s ≤ 1/2`, by double summation by parts (the second difference
of `x^{-s}` is `O(|s|²x^{-σ-2})`, summable uniformly in `σ ≥ 0` after
splitting at `N ≈ ‖s‖²`). Since
`|1 - 2^{1-s}| ≥ 2^{1/2} - 1 > 0` for `Re s ≤ 1/2`, this bounds `ζ` on
`0 < Re s ≤ 1/2` via `η(s) = (1 - 2^{1-s})ζ(s)` (identity theorem from
`Re s > 1`, where both sides are given by absolutely convergent
series). The functional equation at `w = 1-s` with Phase 152's
`Γ(w)cos(πw/2)` bound (extended to `0 ≤ Re w ≤ 1/4` by
`Γ(w) = Γ(w+1)/w`) then bounds `ζ` on `3/4 ≤ Re s ≤ 1`, and
`Re s ∈ [1/2, 3/4]` is bounded directly by η (denominator
`≥ 2^{1/4} - 1`). Together with Phase 151's log bound on
`1 ≤ Re s ≤ 3/2` this discharges the *usable* form of
`StripBoundHyp` — quantified over `1/2 ≤ Re s ≤ 3/2` **and**
`1 ≤ |Im s|` (Phase 151's `StripBoundHyp` as stated quantifies over
all `Im s`, including points arbitrarily close to the pole `s = 1`,
where it cannot hold; see Phase 152 header). The `|Im s| ≥ 1`
restriction is compatible with Phase 151's Cauchy-estimate sphere of
radius `1/4` around points with `|Im w| ≥ 2`. Feeding the discharged
bound into Phase 151's chain (derivative bound, MVBoundHyp,
3-4-1 assembly) gives an unconditional zero-free region.

**Tier achieved: (A).** The usable strip bound is discharged
unconditionally (`stripBoundHyp'_proved`, `C = 480e³ + 60`, `θ = 6`),
and Phase 151's chain is replayed with the primed hypothesis
(`norm_deriv_riemannZeta_le_of_strip'`, `mvBoundHyp_of_stripBoundHyp'`,
`riemannZeta_ne_zero_of_stripBoundHyp'`) to give the unconditional
zero-free region `riemannZeta_ne_zero_of_im_ge_two`: for `|Im s| ≥ 2`,
`ζ(s) ≠ 0` when
`Re s ≥ 1 - 1/(1536·log(|Im s|+2)·(4·(480e³+60)·(|Im s|+3)⁶)⁴)`.
The η bound is in fact uniform for all `Re s > 0`
(`norm_etaPartial_le` needs no upper bound on `Re s`), and the
identity `η(s) = (1-2^{1-s})ζ(s)` is proved on `Re s > 0`, `s ≠ 1`
(`dirichletEta_eq`) by the identity theorem on the upper/lower
half-planes plus continuity to the real axis. The sharp classical
`1/log|t|` width is *not* obtained (that would need
`‖ζ'‖ ≪ log|t|` near `Re s = 1`, as Phase 151 explains); the width
here is `≍ 1/(log|t|·|t|²⁴)`.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics
open scoped Topology

/-- **First difference of `x^{-s}` (general `Re s ≥ 0`):** for
`1 ≤ x ≤ y ≤ x+1` and `s ≠ 0` with `0 ≤ Re s`,
`‖(y:ℂ)^{-s} - (x:ℂ)^{-s}‖ ≤ ‖s‖·x^{-(Re s)-1}`, by the segment
mean-value bound (Phase 150's proof of
`norm_cpow_neg_sub_integral_le` with the hypothesis `1 < Re s`
relaxed to `0 ≤ Re s`, which is all the derivative estimate uses). -/
theorem norm_cpow_neg_sub_le {s : ℂ} (hs0 : s ≠ 0) (hσ : 0 ≤ s.re)
    {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ x + 1) :
    ‖(y : ℂ) ^ (-s) - (x : ℂ) ^ (-s)‖ ≤ ‖s‖ * x ^ (-s.re - 1) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hf : ∀ ξ ∈ Set.Icc x y,
      HasDerivWithinAt (fun z : ℝ => (z : ℂ) ^ (-s)) ((-s) * (ξ : ℂ) ^ (-s - 1))
        (Set.Icc x y) ξ := by
    intro ξ hξ
    exact (hasDerivAt_cpow_neg_ofReal hs0
      (ne_of_gt (by linarith [hξ.1, hx0]))).hasDerivWithinAt
  have hb : ∀ ξ ∈ Set.Ico x y,
      ‖(-s) * (ξ : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * x ^ (-s.re - 1) := by
    intro ξ hξ
    rw [Set.mem_Ico] at hξ
    have hξpos : (0 : ℝ) < ξ := by linarith [hξ.1, hx0]
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hξpos]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hx0 hξ.1 (by linarith [hσ] : -s.re - 1 ≤ 0))
      (norm_nonneg s)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hf hb y
    (Set.mem_Icc.mpr ⟨hxy, le_refl y⟩)
  refine h.trans ?_
  have hCnn : (0 : ℝ) ≤ ‖s‖ * x ^ (-s.re - 1) := by positivity
  calc ‖s‖ * x ^ (-s.re - 1) * (y - x) ≤ ‖s‖ * x ^ (-s.re - 1) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith [hy]) hCnn
    _ = ‖s‖ * x ^ (-s.re - 1) := mul_one _

/-- **Difference of `G'`:** for `1 ≤ x ≤ y ≤ x+1`, `0 ≤ Re s`,
`‖(-s)(y:ℂ)^{-s-1} - (-s)(x:ℂ)^{-s-1}‖ ≤ ‖s‖(‖s‖+1)·x^{-(Re s)-2}`,
by the segment bound applied to `ξ ↦ (-s)ξ^{-s-1}` whose derivative
is `(-s)(-(s+1))ξ^{-s-2}`. -/
theorem norm_cpow_neg_deriv_sub_le {s : ℂ} (hs0 : s ≠ 0) (hσ : 0 ≤ s.re)
    {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ x + 1) :
    ‖(-s) * (y : ℂ) ^ (-s - 1) - (-s) * (x : ℂ) ^ (-s - 1)‖
      ≤ ‖s‖ * (‖s‖ + 1) * x ^ (-s.re - 2) := by
  have hs1 : s + 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith [hσ, hre]
  have hx0 : (0 : ℝ) < x := by linarith
  have hderiv : ∀ ξ : ℝ, ξ ≠ 0 →
      HasDerivAt (fun z : ℝ => (-s) * (z : ℂ) ^ (-s - 1))
        ((-s) * ((-s - 1) * (ξ : ℂ) ^ (-s - 1 - 1))) ξ := by
    intro ξ hξ
    have h := (hasDerivAt_cpow_neg_ofReal hs1 hξ).const_mul (-s)
    simpa only [show (-(s + 1) : ℂ) = -s - 1 by ring] using h
  have hf : ∀ ξ ∈ Set.Icc x y,
      HasDerivWithinAt (fun z : ℝ => (-s) * (z : ℂ) ^ (-s - 1))
        ((-s) * ((-s - 1) * (ξ : ℂ) ^ (-s - 1 - 1))) (Set.Icc x y) ξ := by
    intro ξ hξ
    exact (hderiv ξ (ne_of_gt (by linarith [hξ.1, hx0]))).hasDerivWithinAt
  have hb : ∀ ξ ∈ Set.Ico x y,
      ‖(-s) * ((-s - 1) * (ξ : ℂ) ^ (-s - 1 - 1))‖
        ≤ ‖s‖ * (‖s‖ + 1) * x ^ (-s.re - 2) := by
    intro ξ hξ
    rw [Set.mem_Ico] at hξ
    have hξpos : (0 : ℝ) < ξ := by linarith [hξ.1, hx0]
    have hre : (-s - 1 - 1).re = -s.re - 2 := by simp; ring
    have hnorms1 : ‖-s - 1‖ ≤ ‖s‖ + 1 := by
      have he : (-s - 1 : ℂ) = -(s + 1) := by ring
      rw [he, norm_neg]
      calc ‖s + 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = ‖s‖ + 1 := by simp
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hξpos, hre]
    calc ‖s‖ * (‖-s - 1‖ * ξ ^ (-s.re - 2))
        ≤ ‖s‖ * ((‖s‖ + 1) * ξ ^ (-s.re - 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hnorms1 (Real.rpow_nonneg hξpos.le _))
            (norm_nonneg s)
      _ = (‖s‖ * (‖s‖ + 1)) * ξ ^ (-s.re - 2) := by ring
      _ ≤ (‖s‖ * (‖s‖ + 1)) * x ^ (-s.re - 2) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hx0 hξ.1 (by linarith [hσ] : -s.re - 2 ≤ 0))
            (by positivity)
      _ = ‖s‖ * (‖s‖ + 1) * x ^ (-s.re - 2) := by ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hf hb y
    (Set.mem_Icc.mpr ⟨hxy, le_refl y⟩)
  refine h.trans ?_
  have hCnn : (0 : ℝ) ≤ ‖s‖ * (‖s‖ + 1) * x ^ (-s.re - 2) := by positivity
  calc ‖s‖ * (‖s‖ + 1) * x ^ (-s.re - 2) * (y - x)
      ≤ ‖s‖ * (‖s‖ + 1) * x ^ (-s.re - 2) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith [hy]) hCnn
    _ = ‖s‖ * (‖s‖ + 1) * x ^ (-s.re - 2) := mul_one _

/-- **Key telescoping inequality:** for `α > 0` and `x ≥ 1`,
`(x+1)^{-α-1} ≤ (x^{-α} - (x+1)^{-α})/α`, by the mean value theorem
applied to `t ↦ t^{-α}` (some `ξ ∈ (x, x+1)` has
`x^{-α} - (x+1)^{-α} = αξ^{-α-1} ≥ α(x+1)^{-α-1}`). -/
theorem rpow_neg_add_one_le {α x : ℝ} (hα : 0 < α) (hx : 1 ≤ x) :
    (x + 1) ^ (-α - 1) ≤ (x ^ (-α) - (x + 1) ^ (-α)) / α := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hderiv : ∀ t ∈ Set.Ioo x (x + 1),
      HasDerivAt (fun t : ℝ => t ^ (-α)) ((-α) * t ^ (-α - 1)) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (by linarith [ht.1, hx0])
    have h := Real.hasDerivAt_rpow_const (p := -α) (Or.inl ht0)
    simpa using h
  have hcont : ContinuousOn (fun t : ℝ => t ^ (-α)) (Set.Icc x (x + 1)) := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (by linarith [ht.1, hx0])
    exact (Real.hasDerivAt_rpow_const (p := -α) (Or.inl ht0)).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (-α))
    (fun t : ℝ => (-α) * t ^ (-α - 1)) (by linarith : x < x + 1) hcont
    (fun t ht => hderiv t ht)
  have hξpos : (0 : ℝ) < ξ := by linarith [hξ.1, hx0]
  have hξle : ξ ≤ x + 1 := hξ.2.le
  have hmono : (x + 1) ^ (-α - 1) ≤ ξ ^ (-α - 1) :=
    Real.rpow_le_rpow_of_nonpos hξpos hξle (by linarith [hα] : -α - 1 ≤ 0)
  have hlen : x + 1 - x = (1 : ℝ) := by ring
  rw [hlen, div_one] at hξeq
  have hdiff : x ^ (-α) - (x + 1) ^ (-α) = α * ξ ^ (-α - 1) := by
    linarith [hξeq]
  rw [le_div_iff₀ hα, hdiff]
  calc (x + 1) ^ (-α - 1) * α ≤ ξ ^ (-α - 1) * α :=
        mul_le_mul_of_nonneg_right hmono hα.le
    _ = α * ξ ^ (-α - 1) := mul_comm _ _

/-- **Telescoping sum over `Ico`:** `∑_{i∈Ico N M} (f(i+1) - f i)
= f M - f N`, by induction (`Nat.le_induction`). -/
theorem sum_Ico_succ_sub {β : Type*} [AddCommGroup β] (f : ℕ → β) {N M : ℕ}
    (hNM : N ≤ M) :
    (∑ i ∈ Finset.Ico N M, (f (i + 1) - f i)) = f M - f N := by
  induction M, hNM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    abel

/-- **Telescoping tail bound:** for `α > 0`, `1 ≤ N ≤ M`,
`∑_{i∈Ico N M} (i+1)^{-α-1} ≤ N^{-α}/α`, termwise by
`rpow_neg_add_one_le` at `x = i` and telescoping. -/
theorem sum_Ico_rpow_neg_add_one_le {α : ℝ} (hα : 0 < α) {N M : ℕ}
    (hN : 1 ≤ N) (hNM : N ≤ M) :
    (∑ i ∈ Finset.Ico N M, (((i + 1 : ℕ)) : ℝ) ^ (-α - 1))
      ≤ (((N : ℕ)) : ℝ) ^ (-α) / α := by
  have hterm : ∀ i ∈ Finset.Ico N M,
      (((i + 1 : ℕ)) : ℝ) ^ (-α - 1)
        ≤ ((((i : ℕ)) : ℝ) ^ (-α) - (((i + 1 : ℕ)) : ℝ) ^ (-α)) / α := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hxi : (1 : ℝ) ≤ (((i : ℕ)) : ℝ) := by exact_mod_cast (hN.trans hi.1)
    have h := rpow_neg_add_one_le hα hxi
    have hcast : (((i : ℕ)) : ℝ) + 1 = (((i + 1 : ℕ)) : ℝ) := by push_cast; ring
    rwa [hcast] at h
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_div]
  have htel : (∑ i ∈ Finset.Ico N M,
        ((((i : ℕ)) : ℝ) ^ (-α) - (((i + 1 : ℕ)) : ℝ) ^ (-α)))
      = (((N : ℕ)) : ℝ) ^ (-α) - (((M : ℕ)) : ℝ) ^ (-α) := by
    calc (∑ i ∈ Finset.Ico N M,
          ((((i : ℕ)) : ℝ) ^ (-α) - (((i + 1 : ℕ)) : ℝ) ^ (-α)))
        = ∑ i ∈ Finset.Ico N M,
          (-(((i + 1 : ℕ)) : ℝ) ^ (-α) - (-(((i : ℕ)) : ℝ) ^ (-α))) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = -(((M : ℕ)) : ℝ) ^ (-α) - (-(((N : ℕ)) : ℝ) ^ (-α)) :=
          sum_Ico_succ_sub (fun j : ℕ => -(((j : ℕ)) : ℝ) ^ (-α)) hNM
      _ = (((N : ℕ)) : ℝ) ^ (-α) - (((M : ℕ)) : ℝ) ^ (-α) := by ring
  rw [htel]
  refine div_le_div_of_nonneg_right ?_ hα.le
  have hnn : (0 : ℝ) ≤ (((M : ℕ)) : ℝ) ^ (-α) := by positivity
  linarith

/-- **Alternating partial sums are tiny:** `‖∑_{i<k} (-1)^i‖ ≤ 1` in
`ℂ`, from the geometric series formula. -/
theorem norm_sum_range_neg_one_pow_le (k : ℕ) :
    ‖∑ i ∈ Finset.range k, (-1 : ℂ) ^ i‖ ≤ 1 := by
  have h : (∑ i ∈ Finset.range k, (-1 : ℂ) ^ i)
      = (((-1 : ℂ) ^ k - 1) / (-1 - 1)) :=
    geom_sum_eq (by norm_num : (-1 : ℂ) ≠ 1) k
  rw [h, norm_div]
  have h1 : ‖(-1 : ℂ) ^ k - 1‖ ≤ 2 := by
    calc ‖(-1 : ℂ) ^ k - 1‖ ≤ ‖(-1 : ℂ) ^ k‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [norm_pow]
  have h2 : ‖(-1 : ℂ) - 1‖ = 2 := by
    rw [show ((-1 : ℂ) - 1) = -(2 : ℂ) by norm_num, norm_neg, Complex.norm_two]
  rw [h2, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith [h1]

/-- **Norm of `2^{1-s}`:** `‖(2:ℂ)^{1-s}‖ = 2^{1 - Re s}` (real rpow). -/
theorem norm_two_cpow_one_sub (s : ℂ) :
    ‖(2 : ℂ) ^ (1 - s)‖ = (2 : ℝ) ^ (1 - s.re) := by
  have hcast : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_cast
  rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2)]
  simp

/-- **Denominator bound for `Re s ≤ 1/2`:** `‖1 - 2^{1-s}‖ ≥ 1/3`,
since `‖2^{1-s}‖ = 2^{1-Re s} ≥ 2^{1/2} = √2 ≥ 4/3` and the reverse
triangle inequality. -/
theorem one_third_le_norm_one_sub_two_cpow {s : ℂ} (hσ2 : s.re ≤ 1 / 2) :
    (1 : ℝ) / 3 ≤ ‖(1 : ℂ) - (2 : ℂ) ^ (1 - s)‖ := by
  have hnorm : (4 : ℝ) / 3 ≤ ‖(2 : ℂ) ^ (1 - s)‖ := by
    rw [norm_two_cpow_one_sub]
    have h1 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 - s.re) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hσ2])
    have h2 : (4 : ℝ) / 3 ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    linarith [h1, h2]
  have h := norm_sub_norm_le ((2 : ℂ) ^ (1 - s)) (1 : ℂ)
  rw [norm_one, norm_sub_rev] at h
  linarith [hnorm, h]

/-- **Denominator bound for `1/2 ≤ Re s ≤ 3/4`:** `‖1 - 2^{1-s}‖ ≥ 1/6`,
since `‖2^{1-s}‖ = 2^{1-Re s} ≥ 2^{1/4} ≥ 7/6`. -/
theorem one_sixth_le_norm_one_sub_two_cpow {s : ℂ} (hσ2 : s.re ≤ 3 / 4) :
    (1 : ℝ) / 6 ≤ ‖(1 : ℂ) - (2 : ℂ) ^ (1 - s)‖ := by
  have hnorm : (7 : ℝ) / 6 ≤ ‖(2 : ℂ) ^ (1 - s)‖ := by
    rw [norm_two_cpow_one_sub]
    have h1 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 - s.re) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hσ2])
    have h2 : (7 : ℝ) / 6 ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := by
      have he : ((4 : ℕ)⁻¹ : ℝ) = 1 / 4 := by norm_num
      have hpow := Real.pow_rpow_inv_natCast (x := (7 : ℝ) / 6) (n := 4)
        (by norm_num) (by norm_num)
      rw [he] at hpow
      rw [← hpow]
      exact Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
    linarith [h1, h2]
  have h := norm_sub_norm_le ((2 : ℂ) ^ (1 - s)) (1 : ℂ)
  rw [norm_one, norm_sub_rev] at h
  linarith [hnorm, h]

/-- **Second difference of `x^{-s}`:** for `1 ≤ x` and `0 ≤ Re s`,
`‖(G(x) - G(x+1)) - (G(x+1) - G(x+2))‖ ≤ ‖s‖(‖s‖+1)·x^{-(Re s)-2}`
where `G(t) = (t:ℂ)^{-s}`, by the segment bound applied to
`h(ξ) = G(ξ) - G(ξ+1)` with `h'(ξ) = G'(ξ) - G'(ξ+1)` bounded by
`norm_cpow_neg_deriv_sub_le`. This is the input that makes the
second summation by parts for η uniform in `Re s ≥ 0`. -/
theorem norm_cpow_neg_second_sub_le {s : ℂ} (hs0 : s ≠ 0) (hσ : 0 ≤ s.re)
    {x : ℝ} (hx : 1 ≤ x) :
    ‖((x : ℂ) ^ (-s) - ((x + 1 : ℝ) : ℂ) ^ (-s))
        - (((x + 1 : ℝ) : ℂ) ^ (-s) - ((x + 2 : ℝ) : ℂ) ^ (-s))‖
      ≤ ‖s‖ * (‖s‖ + 1) * x ^ (-s.re - 2) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hhderiv : ∀ ξ : ℝ, 1 ≤ ξ →
      HasDerivAt (fun z : ℝ => (z : ℂ) ^ (-s) - ((z + 1 : ℝ) : ℂ) ^ (-s))
        ((-s) * (ξ : ℂ) ^ (-s - 1) - (-s) * ((ξ + 1 : ℝ) : ℂ) ^ (-s - 1)) ξ := by
    intro ξ hξ
    have hξ0 : ξ ≠ 0 := by linarith
    have hξ1 : ξ + 1 ≠ 0 := by linarith
    have h1 := hasDerivAt_cpow_neg_ofReal hs0 hξ0
    have h2raw := hasDerivAt_cpow_neg_ofReal hs0 hξ1
    have hadd : HasDerivAt (fun z : ℝ => z + 1) 1 ξ := by
      simpa using (hasDerivAt_id ξ).add_const 1
    have h2 := h2raw.scomp ξ hadd
    simp only [Function.comp_def, one_smul] at h2
    exact h1.sub h2
  have hf : ∀ ξ ∈ Set.Icc x (x + 1),
      HasDerivWithinAt (fun z : ℝ => (z : ℂ) ^ (-s) - ((z + 1 : ℝ) : ℂ) ^ (-s))
        ((-s) * (ξ : ℂ) ^ (-s - 1) - (-s) * ((ξ + 1 : ℝ) : ℂ) ^ (-s - 1))
        (Set.Icc x (x + 1)) ξ := by
    intro ξ hξ
    exact (hhderiv ξ (by linarith [hξ.1, hx])).hasDerivWithinAt
  have hb : ∀ ξ ∈ Set.Ico x (x + 1),
      ‖(-s) * (ξ : ℂ) ^ (-s - 1) - (-s) * ((ξ + 1 : ℝ) : ℂ) ^ (-s - 1)‖
        ≤ ‖s‖ * (‖s‖ + 1) * x ^ (-s.re - 2) := by
    intro ξ hξ
    rw [Set.mem_Ico] at hξ
    have hξ1 : (1 : ℝ) ≤ ξ := by linarith [hξ.1, hx]
    have h := norm_cpow_neg_deriv_sub_le hs0 hσ hξ1 (le_add_of_nonneg_right zero_le_one)
      (by linarith : ξ + 1 ≤ ξ + 1)
    rw [norm_sub_rev]
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hx0 hξ.1 (by linarith [hσ] : -s.re - 2 ≤ 0))
      (by positivity)
  have hseg := norm_image_sub_le_of_norm_deriv_le_segment' hf hb (x + 1)
    (Set.mem_Icc.mpr ⟨by linarith, le_refl _⟩)
  have htarget : ((x : ℂ) ^ (-s) - ((x + 1 : ℝ) : ℂ) ^ (-s))
        - (((x + 1 : ℝ) : ℂ) ^ (-s) - ((x + 2 : ℝ) : ℂ) ^ (-s))
      = -((fun z : ℝ => (z : ℂ) ^ (-s) - ((z + 1 : ℝ) : ℂ) ^ (-s)) (x + 1)
          - (fun z : ℝ => (z : ℂ) ^ (-s) - ((z + 1 : ℝ) : ℂ) ^ (-s)) x) := by
    show ((x : ℂ) ^ (-s) - ((x + 1 : ℝ) : ℂ) ^ (-s))
        - (((x + 1 : ℝ) : ℂ) ^ (-s) - ((x + 2 : ℝ) : ℂ) ^ (-s))
      = -(((x + 1 : ℝ) : ℂ) ^ (-s) - ((x + 1 + 1 : ℝ) : ℂ) ^ (-s)
          - ((x : ℂ) ^ (-s) - ((x + 1 : ℝ) : ℂ) ^ (-s)))
    have e1 : x + 1 + 1 = x + 2 := by ring
    rw [e1]
    ring
  rw [htarget, norm_neg]
  refine hseg.trans ?_
  have hlen : (x + 1) - x = 1 := by ring
  rw [hlen, mul_one]

/-- **Dirichlet eta partial sums:** `η_N(s) = ∑_{i<N} (-1)^i (i+1)^{-s}`.
Mathlib has no Dirichlet eta (greps for `dirichletEta` over Mathlib
return nothing), so η is defined here as the limit of these partial
sums (`dirichletEta` below). -/
noncomputable def etaPartial (s : ℂ) (N : ℕ) : ℂ :=
  ∑ i ∈ Finset.range N, (-1 : ℂ) ^ i * (((i + 1 : ℕ)) : ℂ) ^ (-s)

/-- **Dirichlet eta function:** the limit of the alternating partial
sums `etaPartial s N` as `N → ∞` (junk value via `limUnder` where
the series diverges, e.g. `Re s ≤ 0`). For `Re s > 0` the series
converges conditionally by the first summation-by-parts bound
`norm_sum_Ico_eta_le` below. -/
noncomputable def dirichletEta (s : ℂ) : ℂ :=
  Filter.limUnder atTop (etaPartial s)

/-- Norm of an eta term: `‖((i+1:ℂ))^{-s}‖ = (i+1)^{-(Re s)}`. -/
theorem norm_eta_term (s : ℂ) (i : ℕ) :
    ‖(((i + 1 : ℕ)) : ℂ) ^ (-s)‖ = (((i + 1 : ℕ)) : ℝ) ^ (-s.re) := by
  rw [show (((i + 1 : ℕ)) : ℂ) = ((((i + 1 : ℕ)) : ℝ) : ℂ) by norm_cast,
    Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast Nat.succ_pos i)]
  simp

/-- **First difference of eta terms (ℕ-indexed):** specialized form
of `norm_cpow_neg_sub_le` at consecutive integers. -/
theorem norm_eta_term_sub_le {s : ℂ} (hs0 : s ≠ 0) (hσ : 0 ≤ s.re) (i : ℕ) :
    ‖(((i + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 : ℕ)) : ℂ) ^ (-s)‖
      ≤ ‖s‖ * (((i + 1 : ℕ)) : ℝ) ^ (-s.re - 1) := by
  have hx : (1 : ℝ) ≤ (((i + 1 : ℕ)) : ℝ) := by exact_mod_cast Nat.le_add_left 1 i
  have h := norm_cpow_neg_sub_le hs0 hσ (x := (((i + 1 : ℕ)) : ℝ))
    (y := (((i + 1 : ℕ)) : ℝ) + 1) hx (le_add_of_nonneg_right zero_le_one) le_rfl
  have e1 : ((((((i + 1 : ℕ)) : ℝ) + 1 : ℝ)) : ℂ) = (((i + 1 + 1 : ℕ)) : ℂ) := by
    push_cast; ring
  have e2 : ((((i + 1 : ℕ)) : ℝ) : ℂ) = (((i + 1 : ℕ)) : ℂ) := by norm_cast
  rwa [e1, e2] at h

/-- **Second difference of eta terms (ℕ-indexed):** specialized form
of `norm_cpow_neg_second_sub_le` at consecutive integers. -/
theorem norm_eta_term_second_sub_le {s : ℂ} (hs0 : s ≠ 0) (hσ : 0 ≤ s.re) (i : ℕ) :
    ‖((((i + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 + 1 : ℕ)) : ℂ) ^ (-s))
        - ((((i + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 + 1 + 1 : ℕ)) : ℂ) ^ (-s))‖
      ≤ ‖s‖ * (‖s‖ + 1) * (((i + 1 : ℕ)) : ℝ) ^ (-s.re - 2) := by
  have hx : (1 : ℝ) ≤ (((i + 1 : ℕ)) : ℝ) := by exact_mod_cast Nat.le_add_left 1 i
  have h := norm_cpow_neg_second_sub_le hs0 hσ (x := (((i + 1 : ℕ)) : ℝ)) hx
  have e1 : ((((((i + 1 : ℕ)) : ℝ) + 1 : ℝ)) : ℂ) = (((i + 1 + 1 : ℕ)) : ℂ) := by
    push_cast; ring
  have e2 : ((((i + 1 : ℕ)) : ℝ) : ℂ) = (((i + 1 : ℕ)) : ℂ) := by norm_cast
  have e3 : ((((((i + 1 : ℕ)) : ℝ) + 2 : ℝ)) : ℂ) = (((i + 1 + 1 + 1 : ℕ)) : ℂ) := by
    push_cast; ring
  rwa [e1, e2, e3] at h

/-- **Alternating partial sum formula:** `∑_{j<i+1} (-1)^j = (1+(-1)^i)/2`
in `ℂ` (geometric series). This decomposition drives the second
summation by parts in the uniform eta bound. -/
theorem sum_range_neg_one_pow_succ (i : ℕ) :
    (∑ j ∈ Finset.range (i + 1), (-1 : ℂ) ^ j) = (1 + (-1 : ℂ) ^ i) / 2 := by
  rw [geom_sum_eq (by norm_num : (-1 : ℂ) ≠ 1) (i + 1), pow_succ]
  field_simp
  ring

/-- **First summation-by-parts tail bound:** for `0 < Re s`, `1 ≤ N < M`,
`‖∑_{i∈Ico N M} (-1)^i (i+1)^{-s}‖ ≤ (N:ℝ)^{-(Re s)}·(2 + ‖s‖/(Re s))`,
via `Finset.sum_Ico_by_parts` with the alternating partial sums
bounded by `1`, the first-difference bound `norm_eta_term_sub_le`,
and the telescoping bound `sum_Ico_rpow_neg_add_one_le`. For fixed
`s` this tends to `0` as `N → ∞`, giving conditional convergence of
the eta series for `Re s > 0`. -/
theorem norm_sum_Ico_eta_le {s : ℂ} (hs0 : s ≠ 0) (hσ : 0 < s.re) {N M : ℕ}
    (hN : 1 ≤ N) (hNM : N < M) :
    ‖∑ i ∈ Finset.Ico N M, (-1 : ℂ) ^ i * (((i + 1 : ℕ)) : ℂ) ^ (-s)‖
      ≤ ((N : ℝ)) ^ (-s.re) * (2 + ‖s‖ / s.re) := by
  have hNM' : N ≤ M - 1 := by omega
  have hbp := Finset.sum_Ico_by_parts (fun i : ℕ => (((i + 1 : ℕ)) : ℂ) ^ (-s))
    (fun i : ℕ => (-1 : ℂ) ^ i) hNM
  have hsum_eq : (∑ i ∈ Finset.Ico N M, (-1 : ℂ) ^ i * (((i + 1 : ℕ)) : ℂ) ^ (-s))
      = ∑ i ∈ Finset.Ico N M, (((i + 1 : ℕ)) : ℂ) ^ (-s) • (-1 : ℂ) ^ i :=
    Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  have hM1 : M - 1 + 1 = M := by omega
  have hσ0 : s.re ≠ 0 := ne_of_gt hσ
  have hfM : ‖(((M - 1 + 1 : ℕ)) : ℂ) ^ (-s)‖ = ((M : ℕ) : ℝ) ^ (-s.re) := by
    have h := norm_eta_term s (M - 1)
    rw [hM1] at h
    rw [hM1]
    exact h
  have hNrpow : (0 : ℝ) < ((N : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hA : ‖(((M - 1 + 1 : ℕ)) : ℂ) ^ (-s)
        * (∑ j ∈ Finset.range M, (-1 : ℂ) ^ j)‖ ≤ ((N : ℝ)) ^ (-s.re) := by
    calc ‖(((M - 1 + 1 : ℕ)) : ℂ) ^ (-s) * (∑ j ∈ Finset.range M, (-1 : ℂ) ^ j)‖
        = ‖(((M - 1 + 1 : ℕ)) : ℂ) ^ (-s)‖ * ‖∑ j ∈ Finset.range M, (-1 : ℂ) ^ j‖ :=
          norm_mul _ _
      _ ≤ ‖(((M - 1 + 1 : ℕ)) : ℂ) ^ (-s)‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_sum_range_neg_one_pow_le M) (norm_nonneg _)
      _ = ((M : ℕ) : ℝ) ^ (-s.re) := by rw [mul_one, hfM]
      _ ≤ ((N : ℝ)) ^ (-s.re) :=
          Real.rpow_le_rpow_of_nonpos hNrpow (by exact_mod_cast hNM.le)
            (by linarith [hσ.le] : -s.re ≤ 0)
  have hB : ‖(((N + 1 : ℕ)) : ℂ) ^ (-s)
        * (∑ j ∈ Finset.range N, (-1 : ℂ) ^ j)‖ ≤ ((N : ℝ)) ^ (-s.re) := by
    calc ‖(((N + 1 : ℕ)) : ℂ) ^ (-s) * (∑ j ∈ Finset.range N, (-1 : ℂ) ^ j)‖
        = ‖(((N + 1 : ℕ)) : ℂ) ^ (-s)‖ * ‖∑ j ∈ Finset.range N, (-1 : ℂ) ^ j‖ :=
          norm_mul _ _
      _ ≤ ‖(((N + 1 : ℕ)) : ℂ) ^ (-s)‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_sum_range_neg_one_pow_le N) (norm_nonneg _)
      _ = (((N + 1 : ℕ)) : ℝ) ^ (-s.re) := by rw [mul_one, norm_eta_term]
      _ ≤ ((N : ℝ)) ^ (-s.re) :=
          Real.rpow_le_rpow_of_nonpos hNrpow (by exact_mod_cast Nat.le_succ N)
            (by linarith [hσ.le] : -s.re ≤ 0)
  have hC : ‖∑ i ∈ Finset.Ico N (M - 1),
        ((((i + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 : ℕ)) : ℂ) ^ (-s))
          * (∑ j ∈ Finset.range (i + 1), (-1 : ℂ) ^ j)‖
      ≤ ‖s‖ * (((N : ℝ)) ^ (-s.re) / s.re) := by
    calc ‖∑ i ∈ Finset.Ico N (M - 1),
          ((((i + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 : ℕ)) : ℂ) ^ (-s))
            * (∑ j ∈ Finset.range (i + 1), (-1 : ℂ) ^ j)‖
        ≤ ∑ i ∈ Finset.Ico N (M - 1),
            ‖((((i + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 : ℕ)) : ℂ) ^ (-s))
              * (∑ j ∈ Finset.range (i + 1), (-1 : ℂ) ^ j)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.Ico N (M - 1), ‖s‖ * (((i + 1 : ℕ)) : ℝ) ^ (-s.re - 1) :=
          Finset.sum_le_sum fun i _ => by
            rw [norm_mul]
            refine (mul_le_mul_of_nonneg_left (norm_sum_range_neg_one_pow_le (i + 1))
              (norm_nonneg _)).trans ?_
            rw [mul_one]
            exact norm_eta_term_sub_le hs0 hσ.le i
      _ = ‖s‖ * (∑ i ∈ Finset.Ico N (M - 1), (((i + 1 : ℕ)) : ℝ) ^ (-s.re - 1)) := by
          rw [Finset.mul_sum]
      _ ≤ ‖s‖ * (((N : ℝ)) ^ (-s.re) / s.re) :=
          mul_le_mul_of_nonneg_left (sum_Ico_rpow_neg_add_one_le hσ hN hNM')
            (norm_nonneg s)
  rw [hsum_eq, hbp]
  simp only [smul_eq_mul]
  calc ‖(((M - 1 + 1 : ℕ)) : ℂ) ^ (-s) * (∑ j ∈ Finset.range M, (-1 : ℂ) ^ j)
          - (((N + 1 : ℕ)) : ℂ) ^ (-s) * (∑ j ∈ Finset.range N, (-1 : ℂ) ^ j)
          - ∑ i ∈ Finset.Ico N (M - 1),
            ((((i + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 : ℕ)) : ℂ) ^ (-s))
              * (∑ j ∈ Finset.range (i + 1), (-1 : ℂ) ^ j)‖
        ≤ ‖(((M - 1 + 1 : ℕ)) : ℂ) ^ (-s) * (∑ j ∈ Finset.range M, (-1 : ℂ) ^ j)‖
          + ‖(((N + 1 : ℕ)) : ℂ) ^ (-s) * (∑ j ∈ Finset.range N, (-1 : ℂ) ^ j)‖
          + ‖∑ i ∈ Finset.Ico N (M - 1),
            ((((i + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 : ℕ)) : ℂ) ^ (-s))
              * (∑ j ∈ Finset.range (i + 1), (-1 : ℂ) ^ j)‖ := by
          have h2 := norm_sub_le
            ((((M - 1 + 1 : ℕ)) : ℂ) ^ (-s) * (∑ j ∈ Finset.range M, (-1 : ℂ) ^ j))
            ((((N + 1 : ℕ)) : ℂ) ^ (-s) * (∑ j ∈ Finset.range N, (-1 : ℂ) ^ j))
          have h3 := norm_sub_le
            ((((M - 1 + 1 : ℕ)) : ℂ) ^ (-s) * (∑ j ∈ Finset.range M, (-1 : ℂ) ^ j)
              - (((N + 1 : ℕ)) : ℂ) ^ (-s) * (∑ j ∈ Finset.range N, (-1 : ℂ) ^ j))
            (∑ i ∈ Finset.Ico N (M - 1),
              ((((i + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 : ℕ)) : ℂ) ^ (-s))
                * (∑ j ∈ Finset.range (i + 1), (-1 : ℂ) ^ j))
          linarith [h2, h3]
    _ ≤ ((N : ℝ)) ^ (-s.re) + ((N : ℝ)) ^ (-s.re)
          + ‖s‖ * (((N : ℝ)) ^ (-s.re) / s.re) := add_le_add (add_le_add hA hB) hC
    _ = ((N : ℝ)) ^ (-s.re) * (2 + ‖s‖ / s.re) := by field_simp; ring

/-- **Uniform eta bound (finite partial sums):** for `0 < Re s` and
every `M`, `‖η_M(s)‖ ≤ 10·(1 + ‖s‖²)`, uniformly in `Re s > 0`.
Proof: split at `N = ⌈(‖s‖+1)²⌉₊ + 2`. The head has `N` terms of
norm `≤ 1`. The tail is bounded by two summations by parts: the
first (alternating partial sums `∈ {0,1}`) plus the decomposition
`G(i+1) = (1+(-1)^i)/2` reduces it to a telescoping sum of first
differences (norm `≤ 2`) and a second by-parts sum whose boundary
terms are `O(‖s‖/N)` and whose second-difference sum is
`O(‖s‖(‖s‖+1)/N)` — all `≤ 1` at this `N`. The uniformity in
`Re s ≥ 0` comes from the telescoping bound at exponent
`Re s + 1 ≥ 1` for the second differences. -/
theorem norm_etaPartial_le {s : ℂ} (hs0 : s ≠ 0) (hσ : 0 < s.re) (M : ℕ) :
    ‖etaPartial s M‖ ≤ 10 * (1 + ‖s‖ ^ 2) := by
  set N : ℕ := ⌈(‖s‖ + 1) ^ 2⌉₊ + 2 with hNdef
  have hN1 : 1 ≤ N := by omega
  have hNge : (‖s‖ + 1) ^ 2 ≤ (N : ℝ) := by
    have h1 : (‖s‖ + 1) ^ 2 ≤ ((⌈(‖s‖ + 1) ^ 2⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h2 : ((⌈(‖s‖ + 1) ^ 2⌉₊ : ℕ) : ℝ) ≤ (N : ℝ) := by
      rw [hNdef]; exact_mod_cast Nat.le_add_right _ _
    linarith [h1, h2]
  have hNle : (N : ℝ) ≤ (‖s‖ + 1) ^ 2 + 3 := by
    have h1 : ((⌈(‖s‖ + 1) ^ 2⌉₊ : ℕ) : ℝ) < (‖s‖ + 1) ^ 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : (N : ℝ) = ((⌈(‖s‖ + 1) ^ 2⌉₊ : ℕ) : ℝ) + 2 := by
      rw [hNdef]; push_cast; ring
    linarith [h1, h2]
  have hsq : (‖s‖ + 1) ^ 2 ≤ 2 * (1 + ‖s‖ ^ 2) := by
    nlinarith [sq_nonneg (‖s‖ - 1)]
  have hhead : ∀ M' : ℕ, M' ≤ N → ‖etaPartial s M'‖ ≤ (N : ℝ) := by
    intro M' hM'
    calc ‖etaPartial s M'‖
        ≤ ∑ i ∈ Finset.range M', ‖(-1 : ℂ) ^ i * (((i + 1 : ℕ)) : ℂ) ^ (-s)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range M', (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hterm : ‖(-1 : ℂ) ^ i * (((i + 1 : ℕ)) : ℂ) ^ (-s)‖
              = (((i + 1 : ℕ)) : ℝ) ^ (-s.re) := by
            rw [norm_mul, norm_eta_term]
            simp [norm_pow]
          rw [hterm]
          exact Real.rpow_le_one_of_one_le_of_nonpos
            (by exact_mod_cast Nat.le_add_left 1 i) (by linarith [hσ.le])
      _ = (M' : ℝ) := by simp
      _ ≤ (N : ℝ) := by exact_mod_cast hM'
  by_cases hMN : M ≤ N
  · refine (hhead M hMN).trans ?_
    have hK : (0 : ℝ) ≤ ‖s‖ ^ 2 := by positivity
    nlinarith [hNle, hsq, hK]
  · -- M > N: split head/tail at N
    have hsplit : etaPartial s M = etaPartial s N
        + ∑ i ∈ Finset.Ico N M, (-1 : ℂ) ^ i * (((i + 1 : ℕ)) : ℂ) ^ (-s) := by
      unfold etaPartial
      rw [← Finset.sum_range_add_sum_Ico _ (show N ≤ M by omega)]
    have htail5 : ‖∑ i ∈ Finset.Ico N M, (-1 : ℂ) ^ i * (((i + 1 : ℕ)) : ℂ) ^ (-s)‖
        ≤ 5 := by
      rcases eq_or_ne M (N + 1) with rfl | hMne
      · have hsum1 : (∑ i ∈ Finset.Ico N (N + 1),
            (-1 : ℂ) ^ i * (((i + 1 : ℕ)) : ℂ) ^ (-s))
            = (-1 : ℂ) ^ N * (((N + 1 : ℕ)) : ℂ) ^ (-s) := by
          rw [Finset.sum_Ico_succ_top le_rfl]
          simp
        rw [hsum1]
        have hterm : ‖(-1 : ℂ) ^ N * (((N + 1 : ℕ)) : ℂ) ^ (-s)‖
            = (((N + 1 : ℕ)) : ℝ) ^ (-s.re) := by
          rw [norm_mul, norm_eta_term]
          simp [norm_pow]
        rw [hterm]
        refine (Real.rpow_le_one_of_one_le_of_nonpos
          (by exact_mod_cast Nat.le_add_left 1 N) (by linarith [hσ.le])).trans (by norm_num)
      · have hM2 : N + 1 < M := by omega
        have hnorm1 : ∀ i : ℕ, ‖(((i + 1 : ℕ)) : ℂ) ^ (-s)‖ ≤ 1 := fun i => by
          rw [norm_eta_term]
          exact Real.rpow_le_one_of_one_le_of_nonpos
            (by exact_mod_cast Nat.le_add_left 1 i) (by linarith [hσ.le])
        have hfM : ‖(((M - 1 + 1 : ℕ)) : ℂ) ^ (-s)‖ = ((M : ℕ) : ℝ) ^ (-s.re) := by
          have h := norm_eta_term s (M - 1)
          rw [show M - 1 + 1 = M by omega] at h
          rw [show M - 1 + 1 = M by omega]
          exact h
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        have hsle : ‖s‖ ≤ (N : ℝ) + 1 := by
          nlinarith [hNge, sq_nonneg ‖s‖, norm_nonneg s]
        -- First differences at the boundary points N and M-2, both ≤ 1.
        have hΔN : ‖(((N + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((N + 1 : ℕ)) : ℂ) ^ (-s)‖ ≤ 1 := by
          refine (norm_eta_term_sub_le hs0 hσ.le N).trans ?_
          calc ‖s‖ * (((N + 1 : ℕ)) : ℝ) ^ (-s.re - 1)
              ≤ ‖s‖ * (((N + 1 : ℕ)) : ℝ) ^ (-1 : ℝ) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le
                    (by exact_mod_cast Nat.le_add_left 1 N) (by linarith [hσ.le]))
                  (norm_nonneg s)
            _ = ‖s‖ / ((N : ℝ) + 1) := by
                rw [Real.rpow_neg_one, div_eq_mul_inv, Nat.cast_add, Nat.cast_one]
            _ ≤ 1 := (div_le_one (by positivity)).mpr hsle
        have hΔM : ‖(((M - 1 - 1 + 1 + 1 : ℕ)) : ℂ) ^ (-s)
            - (((M - 1 - 1 + 1 : ℕ)) : ℂ) ^ (-s)‖ ≤ 1 := by
          have h := norm_cpow_neg_sub_le hs0 hσ.le (x := (((M - 1 : ℕ)) : ℝ))
            (y := (M : ℝ)) (by exact_mod_cast (by omega : 1 ≤ M - 1))
            (by rw [Nat.cast_sub (by omega : 1 ≤ M)]; push_cast; linarith)
            (by rw [Nat.cast_sub (by omega : 1 ≤ M)]; push_cast; linarith)
          have e1 : (((M : ℝ)) : ℂ) = (((M - 1 - 1 + 1 + 1 : ℕ)) : ℂ) := by
            rw [show M - 1 - 1 + 1 + 1 = M by omega]; norm_cast
          have e2 : ((((M - 1 : ℕ)) : ℝ) : ℂ) = (((M - 1 - 1 + 1 : ℕ)) : ℂ) := by
            rw [show M - 1 - 1 + 1 = M - 1 by omega]; norm_cast
          rw [e1, e2] at h
          refine h.trans ?_
          calc ‖s‖ * (((M - 1 : ℕ)) : ℝ) ^ (-s.re - 1)
              ≤ ‖s‖ * (((M - 1 : ℕ)) : ℝ) ^ (-1 : ℝ) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le
                    (by exact_mod_cast (by omega : 1 ≤ M - 1)) (by linarith [hσ.le]))
                  (norm_nonneg s)
            _ = ‖s‖ / (((M - 1 : ℕ)) : ℝ) := by
                rw [Real.rpow_neg_one, div_eq_mul_inv]
            _ ≤ ‖s‖ / ((N : ℝ) + 1) := by
                refine div_le_div_of_nonneg_left (norm_nonneg s) (by positivity) ?_
                have hcast : (((N + 1 : ℕ)) : ℝ) ≤ (((M - 1 : ℕ)) : ℝ) := by
                  exact_mod_cast (by omega : N + 1 ≤ M - 1)
                push_cast at hcast
                exact hcast
            _ ≤ 1 := (div_le_one (by positivity)).mpr hsle
        -- Second differences of the eta terms.
        have hΔΔ : ∀ i : ℕ,
            ‖((((i + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 + 1 + 1 : ℕ)) : ℂ) ^ (-s))
              - ((((i + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 + 1 : ℕ)) : ℂ) ^ (-s))‖
              ≤ ‖s‖ * (‖s‖ + 1) * (((i + 1 : ℕ)) : ℝ) ^ (-s.re - 2) := by
          intro i
          have h := norm_eta_term_second_sub_le hs0 hσ.le i
          have e : ((((i + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 + 1 + 1 : ℕ)) : ℂ) ^ (-s))
                - ((((i + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 + 1 : ℕ)) : ℂ) ^ (-s))
              = -((((i + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 + 1 : ℕ)) : ℂ) ^ (-s)
                  - ((((i + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 + 1 + 1 : ℕ)) : ℂ) ^ (-s))) := by ring
          rw [e, norm_neg]
          exact h
        -- The second-difference sum is ≤ 1.
        have hSigDD : ‖∑ i ∈ Finset.Ico N (M - 2),
            (((((i + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 + 1 + 1 : ℕ)) : ℂ) ^ (-s))
              - ((((i + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 + 1 : ℕ)) : ℂ) ^ (-s)))
              * (∑ j ∈ Finset.range (i + 1), (-1 : ℂ) ^ j)‖ ≤ 1 := by
          have hsumexp : (∑ i ∈ Finset.Ico N (M - 2), (((i + 1 : ℕ)) : ℝ) ^ (-s.re - 2))
              = ∑ i ∈ Finset.Ico N (M - 2), (((i + 1 : ℕ)) : ℝ) ^ (-(s.re + 1) - 1) :=
            Finset.sum_congr rfl fun i _ => by
              rw [show -(s.re + 1) - 1 = -s.re - 2 by ring]
          calc ‖∑ i ∈ Finset.Ico N (M - 2),
                (((((i + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 + 1 + 1 : ℕ)) : ℂ) ^ (-s))
                  - ((((i + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 + 1 : ℕ)) : ℂ) ^ (-s)))
                  * (∑ j ∈ Finset.range (i + 1), (-1 : ℂ) ^ j)‖
              ≤ ∑ i ∈ Finset.Ico N (M - 2),
                  ‖(((((i + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 + 1 + 1 : ℕ)) : ℂ) ^ (-s))
                    - ((((i + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 + 1 : ℕ)) : ℂ) ^ (-s)))
                    * (∑ j ∈ Finset.range (i + 1), (-1 : ℂ) ^ j)‖ := norm_sum_le _ _
            _ ≤ ∑ i ∈ Finset.Ico N (M - 2),
                  ‖s‖ * (‖s‖ + 1) * (((i + 1 : ℕ)) : ℝ) ^ (-s.re - 2) :=
                Finset.sum_le_sum fun i _ => by
                  rw [norm_mul]
                  refine (mul_le_mul_of_nonneg_left (norm_sum_range_neg_one_pow_le (i + 1))
                    (norm_nonneg _)).trans ?_
                  rw [mul_one]
                  exact hΔΔ i
            _ = (‖s‖ * (‖s‖ + 1))
                  * (∑ i ∈ Finset.Ico N (M - 2), (((i + 1 : ℕ)) : ℝ) ^ (-s.re - 2)) := by
                rw [Finset.mul_sum]
            _ ≤ (‖s‖ * (‖s‖ + 1)) * (((N : ℝ)) ^ (-(s.re + 1)) / (s.re + 1)) := by
                rw [hsumexp]
                exact mul_le_mul_of_nonneg_left
                  (sum_Ico_rpow_neg_add_one_le (by linarith [hσ] : (0:ℝ) < s.re + 1) hN1
                    (by omega)) (by positivity)
            _ ≤ (‖s‖ * (‖s‖ + 1)) * ((N : ℝ))⁻¹ := by
                have h1 : (((N : ℝ)) ^ (-(s.re + 1)) / (s.re + 1)) ≤ ((N : ℝ)) ^ (-(s.re + 1)) :=
                  div_le_self (Real.rpow_nonneg hNpos.le _) (by linarith [hσ.le])
                have h2 : ((N : ℝ)) ^ (-(s.re + 1)) ≤ ((N : ℝ))⁻¹ := by
                  rw [← Real.rpow_neg_one]
                  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith)
                exact mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
            _ ≤ 1 := by
                have hle : ‖s‖ * (‖s‖ + 1) ≤ (N : ℝ) :=
                  calc ‖s‖ * (‖s‖ + 1) ≤ (‖s‖ + 1) * (‖s‖ + 1) :=
                        mul_le_mul_of_nonneg_right (by linarith [norm_nonneg s]) (by positivity)
                    _ = (‖s‖ + 1) ^ 2 := by ring
                    _ ≤ (N : ℝ) := hNge
                have he : ‖s‖ * (‖s‖ + 1) * ((N : ℝ))⁻¹ = (‖s‖ * (‖s‖ + 1)) / (N : ℝ) := by
                  rw [div_eq_mul_inv]
                rw [he]
                exact (div_le_one hNpos).mpr hle
        -- The sum ∑ (-1)^i Δf(i) over Ico N (M-1) is ≤ 3, by the second by-parts.
        have hSig2 : ‖∑ i ∈ Finset.Ico N (M - 1),
            (-1 : ℂ) ^ i * ((((i + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 : ℕ)) : ℂ) ^ (-s))‖
            ≤ 3 := by
          have hbp2 := Finset.sum_Ico_by_parts
            (fun i : ℕ => (((i + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 : ℕ)) : ℂ) ^ (-s))
            (fun i : ℕ => (-1 : ℂ) ^ i) (show N < M - 1 by omega)
          have hsum_eq2 : (∑ i ∈ Finset.Ico N (M - 1),
                (-1 : ℂ) ^ i * ((((i + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 : ℕ)) : ℂ) ^ (-s)))
              = ∑ i ∈ Finset.Ico N (M - 1),
                ((((i + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 : ℕ)) : ℂ) ^ (-s))
                  • (-1 : ℂ) ^ i :=
            Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
          rw [hsum_eq2, hbp2]
          simp only [smul_eq_mul]
          have hΔM' : ‖((((M - 1 - 1 + 1 + 1 : ℕ)) : ℂ) ^ (-s)
                - (((M - 1 - 1 + 1 : ℕ)) : ℂ) ^ (-s))
              * (∑ j ∈ Finset.range (M - 1), (-1 : ℂ) ^ j)‖ ≤ 1 := by
            rw [norm_mul]
            refine (mul_le_mul_of_nonneg_left (norm_sum_range_neg_one_pow_le (M - 1))
              (norm_nonneg _)).trans ?_
            rw [mul_one]
            exact hΔM
          have hΔN' : ‖((((N + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((N + 1 : ℕ)) : ℂ) ^ (-s))
              * (∑ j ∈ Finset.range N, (-1 : ℂ) ^ j)‖ ≤ 1 := by
            rw [norm_mul]
            refine (mul_le_mul_of_nonneg_left (norm_sum_range_neg_one_pow_le N)
              (norm_nonneg _)).trans ?_
            rw [mul_one]
            exact hΔN
          have h2 := norm_sub_le
            (((((M - 1 - 1 + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((M - 1 - 1 + 1 : ℕ)) : ℂ) ^ (-s))
              * (∑ j ∈ Finset.range (M - 1), (-1 : ℂ) ^ j))
            (((((N + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((N + 1 : ℕ)) : ℂ) ^ (-s))
              * (∑ j ∈ Finset.range N, (-1 : ℂ) ^ j))
          have h3 := norm_sub_le
            (((((M - 1 - 1 + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((M - 1 - 1 + 1 : ℕ)) : ℂ) ^ (-s))
                * (∑ j ∈ Finset.range (M - 1), (-1 : ℂ) ^ j)
              - ((((N + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((N + 1 : ℕ)) : ℂ) ^ (-s))
                * (∑ j ∈ Finset.range N, (-1 : ℂ) ^ j))
            (∑ i ∈ Finset.Ico N (M - 1 - 1),
              (((((i + 1 + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 + 1 : ℕ)) : ℂ) ^ (-s))
                - ((((i + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 : ℕ)) : ℂ) ^ (-s)))
                * (∑ j ∈ Finset.range (i + 1), (-1 : ℂ) ^ j))
          have hSigDD' : ‖∑ i ∈ Finset.Ico N (M - 1 - 1),
              (((((i + 1 + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 + 1 : ℕ)) : ℂ) ^ (-s))
                - ((((i + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 : ℕ)) : ℂ) ^ (-s)))
                * (∑ j ∈ Finset.range (i + 1), (-1 : ℂ) ^ j)‖ ≤ 1 := by
            rw [show M - 1 - 1 = M - 2 by omega]
            have hneg : (∑ i ∈ Finset.Ico N (M - 2),
                  (((((i + 1 + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 + 1 : ℕ)) : ℂ) ^ (-s))
                    - ((((i + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 : ℕ)) : ℂ) ^ (-s)))
                    * (∑ j ∈ Finset.range (i + 1), (-1 : ℂ) ^ j))
                = -(∑ i ∈ Finset.Ico N (M - 2),
                  (((((i + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 + 1 + 1 : ℕ)) : ℂ) ^ (-s))
                    - ((((i + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 + 1 : ℕ)) : ℂ) ^ (-s)))
                    * (∑ j ∈ Finset.range (i + 1), (-1 : ℂ) ^ j)) := by
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun i _ => by ring
            rw [hneg, norm_neg]
            exact hSigDD
          linarith [h2, h3, hΔM', hΔN', hSigDD']
        -- The first by-parts sum: ∑ Δf(i) G(i+1) = ((∑Δf) + (∑(-1)^i Δf))/2 ≤ 5/2.
        have hSig1 : ‖∑ i ∈ Finset.Ico N (M - 1),
            ((((i + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 : ℕ)) : ℂ) ^ (-s))
              * (∑ j ∈ Finset.range (i + 1), (-1 : ℂ) ^ j)‖ ≤ 5 / 2 := by
          have hsum2 : (∑ i ∈ Finset.Ico N (M - 1),
                ((((i + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 : ℕ)) : ℂ) ^ (-s))
                  * (∑ j ∈ Finset.range (i + 1), (-1 : ℂ) ^ j))
              = ((∑ i ∈ Finset.Ico N (M - 1),
                  ((((i + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 : ℕ)) : ℂ) ^ (-s)))
                + (∑ i ∈ Finset.Ico N (M - 1),
                  (-1 : ℂ) ^ i
                    * ((((i + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 : ℕ)) : ℂ) ^ (-s)))) / 2 := by
            rw [add_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [sum_range_neg_one_pow_succ]
            ring
          have htele : ‖∑ i ∈ Finset.Ico N (M - 1),
              ((((i + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 : ℕ)) : ℂ) ^ (-s))‖ ≤ 2 := by
            have h := sum_Ico_succ_sub (fun i : ℕ => (((i + 1 : ℕ)) : ℂ) ^ (-s))
              (show N ≤ M - 1 by omega)
            rw [h]
            refine (norm_sub_le _ _).trans ?_
            have hf1 : ‖(((M - 1 + 1 : ℕ)) : ℂ) ^ (-s)‖ ≤ 1 := by
              rw [hfM]
              exact Real.rpow_le_one_of_one_le_of_nonpos
                (by exact_mod_cast (by omega : 1 ≤ M)) (by linarith [hσ.le])
            have hf2 : ‖(((N + 1 : ℕ)) : ℂ) ^ (-s)‖ ≤ 1 := hnorm1 N
            linarith [hf1, hf2]
          rw [hsum2, norm_div, Complex.norm_two]
          have h2 := norm_add_le
            (∑ i ∈ Finset.Ico N (M - 1),
              ((((i + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 : ℕ)) : ℂ) ^ (-s)))
            (∑ i ∈ Finset.Ico N (M - 1),
              (-1 : ℂ) ^ i
                * ((((i + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 : ℕ)) : ℂ) ^ (-s)))
          linarith [htele, hSig2, h2]
        -- Assemble: first by-parts for the tail.
        have hbp1 := Finset.sum_Ico_by_parts (fun i : ℕ => (((i + 1 : ℕ)) : ℂ) ^ (-s))
          (fun i : ℕ => (-1 : ℂ) ^ i) (show N < M by omega)
        have hsum_eq : (∑ i ∈ Finset.Ico N M, (-1 : ℂ) ^ i * (((i + 1 : ℕ)) : ℂ) ^ (-s))
            = ∑ i ∈ Finset.Ico N M, (((i + 1 : ℕ)) : ℂ) ^ (-s) • (-1 : ℂ) ^ i :=
          Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
        rw [hsum_eq, hbp1]
        simp only [smul_eq_mul]
        have hA1 : ‖(((M - 1 + 1 : ℕ)) : ℂ) ^ (-s)
              * (∑ j ∈ Finset.range M, (-1 : ℂ) ^ j)‖ ≤ 1 := by
          rw [norm_mul]
          refine (mul_le_mul_of_nonneg_left (norm_sum_range_neg_one_pow_le M)
            (norm_nonneg _)).trans ?_
          rw [mul_one, hfM]
          exact Real.rpow_le_one_of_one_le_of_nonpos
            (by exact_mod_cast (by omega : 1 ≤ M)) (by linarith [hσ.le])
        have hB1 : ‖(((N + 1 : ℕ)) : ℂ) ^ (-s)
              * (∑ j ∈ Finset.range N, (-1 : ℂ) ^ j)‖ ≤ 1 := by
          rw [norm_mul]
          refine (mul_le_mul_of_nonneg_left (norm_sum_range_neg_one_pow_le N)
            (norm_nonneg _)).trans ?_
          rw [mul_one]
          exact hnorm1 N
        have h2 := norm_sub_le
          ((((M - 1 + 1 : ℕ)) : ℂ) ^ (-s) * (∑ j ∈ Finset.range M, (-1 : ℂ) ^ j))
          ((((N + 1 : ℕ)) : ℂ) ^ (-s) * (∑ j ∈ Finset.range N, (-1 : ℂ) ^ j))
        have h3 := norm_sub_le
          (((((M - 1 + 1 : ℕ)) : ℂ) ^ (-s) * (∑ j ∈ Finset.range M, (-1 : ℂ) ^ j))
            - ((((N + 1 : ℕ)) : ℂ) ^ (-s) * (∑ j ∈ Finset.range N, (-1 : ℂ) ^ j)))
          (∑ i ∈ Finset.Ico N (M - 1),
            ((((i + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((i + 1 : ℕ)) : ℂ) ^ (-s))
              * (∑ j ∈ Finset.range (i + 1), (-1 : ℂ) ^ j))
        linarith [h2, h3, hA1, hB1, hSig1]
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have hheadN := hhead N le_rfl
    nlinarith [hheadN, htail5, hNle, hsq, sq_nonneg ‖s‖]

/-- **Convergence of the eta series for `Re s > 0`:** the partial sums
are Cauchy by `norm_sum_Ico_eta_le`, hence tend to `dirichletEta s`
(the `limUnder` definition). -/
theorem tendsto_etaPartial {s : ℂ} (hs : 0 < s.re) :
    Tendsto (etaPartial s) atTop (𝓝 (dirichletEta s)) := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    simp at hs
  have hcau : CauchySeq (etaPartial s) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have htend : Tendsto (fun N : ℕ => ((N : ℝ)) ^ (-s.re) * (2 + ‖s‖ / s.re))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => ((N : ℝ)) ^ (-s.re)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop
      have h2 := h1.mul_const (2 + ‖s‖ / s.re)
      simpa using h2
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp (htend (Iio_mem_nhds hε))
    refine ⟨max N0 1, fun M hM => ?_⟩
    set N : ℕ := max N0 1 with hNdef
    have hN1 : 1 ≤ N := le_max_right _ _
    have hboundN : ((N : ℝ)) ^ (-s.re) * (2 + ‖s‖ / s.re) < ε :=
      hN0 N (le_max_left _ _)
    rcases eq_or_lt_of_le hM with h_eq | hlt
    · rw [← h_eq, dist_self]
      exact hε
    · have hsplit : etaPartial s M = etaPartial s N
          + ∑ i ∈ Finset.Ico N M, (-1 : ℂ) ^ i * (((i + 1 : ℕ)) : ℂ) ^ (-s) := by
        unfold etaPartial
        rw [← Finset.sum_range_add_sum_Ico _ hlt.le]
      rw [dist_eq_norm, hsplit, add_sub_cancel_left]
      exact (norm_sum_Ico_eta_le hs0 hs hN1 hlt).trans_lt hboundN
  exact hcau.tendsto_limUnder

/-- **Uniform eta bound:** for `0 < Re s`,
`‖η(s)‖ ≤ 10·(1 + ‖s‖²)`, by passing the finite bound
`norm_etaPartial_le` to the limit. -/
theorem norm_dirichletEta_le {s : ℂ} (hs : 0 < s.re) :
    ‖dirichletEta s‖ ≤ 10 * (1 + ‖s‖ ^ 2) := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    simp at hs
  have htend : Tendsto (fun M => ‖etaPartial s M‖) atTop (𝓝 ‖dirichletEta s‖) :=
    (continuous_norm.tendsto _).comp (tendsto_etaPartial hs)
  refine le_of_tendsto_of_tendsto htend tendsto_const_nhds
    (Eventually.of_forall fun M => norm_etaPartial_le hs0 hs M)

/-- **η is holomorphic on the right half-plane:** the partial sums
converge locally uniformly (tail bound uniform on compacta, where
`Re s ≥ δ > 0` and `‖s‖ ≤ B`), and a locally uniform limit of
holomorphic functions is holomorphic
(`TendstoLocallyUniformlyOn.differentiableOn`, LocallyUniformLimit.lean:136). -/
theorem differentiableOn_dirichletEta :
    DifferentiableOn ℂ dirichletEta {s : ℂ | 0 < s.re} := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hloc : TendstoLocallyUniformlyOn (fun N s => etaPartial s N) dirichletEta
      atTop {s : ℂ | 0 < s.re} := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
    intro K hKU hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε _
      exact Eventually.of_forall fun N s hs => absurd hs (Set.notMem_empty s)
    · obtain ⟨s0, hs0K, hs0min⟩ := hK.exists_isMinOn hKne Complex.continuous_re.continuousOn
      obtain ⟨s1, hs1K, hs1max⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
      have hδ : (0 : ℝ) < s0.re := hKU hs0K
      have htend : Tendsto (fun N : ℕ => ((N : ℝ)) ^ (-s0.re) * (2 + ‖s1‖ / s0.re))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ => ((N : ℝ)) ^ (-s0.re)) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop
        have h2 := h1.mul_const (2 + ‖s1‖ / s0.re)
        simpa using h2
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N0, hN0⟩ := eventually_atTop.mp (htend (Iio_mem_nhds hε))
      refine (eventually_atTop.mpr ⟨max N0 1, fun N hN s hsK => ?_⟩)
      have hsσ : 0 < s.re := hKU hsK
      have hδle : s0.re ≤ s.re := hs0min hsK
      have hsB : ‖s‖ ≤ ‖s1‖ := hs1max hsK
      have hs0' : s ≠ 0 := by
        intro h
        rw [h] at hsσ
        simp at hsσ
      have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hdist_le : dist (etaPartial s N) (dirichletEta s)
          ≤ ((N : ℝ)) ^ (-s.re) * (2 + ‖s‖ / s.re) := by
        rw [dist_eq_norm, norm_sub_rev]
        have htend2 : Tendsto (fun M => ‖etaPartial s M - etaPartial s N‖)
            atTop (𝓝 ‖dirichletEta s - etaPartial s N‖) :=
          (continuous_norm.tendsto _).comp ((tendsto_etaPartial hsσ).sub tendsto_const_nhds)
        refine le_of_tendsto_of_tendsto htend2 tendsto_const_nhds ?_
        refine (eventually_atTop.mpr ⟨N, fun M hM => ?_⟩)
        show ‖etaPartial s M - etaPartial s N‖ ≤ ((N : ℝ)) ^ (-s.re) * (2 + ‖s‖ / s.re)
        rcases eq_or_lt_of_le hM with h_eq | hlt
        · rw [← h_eq, sub_self, norm_zero]
          positivity
        · have hsplit : etaPartial s M = etaPartial s N
              + ∑ i ∈ Finset.Ico N M, (-1 : ℂ) ^ i * (((i + 1 : ℕ)) : ℂ) ^ (-s) := by
            unfold etaPartial
            rw [← Finset.sum_range_add_sum_Ico _ hlt.le]
          rw [hsplit, add_sub_cancel_left]
          exact norm_sum_Ico_eta_le hs0' hsσ hN1 hlt
      have hdist_le' : dist (dirichletEta s) (etaPartial s N)
          ≤ ((N : ℝ)) ^ (-s.re) * (2 + ‖s‖ / s.re) := by
        rw [dist_comm]
        exact hdist_le
      refine hdist_le'.trans_lt ?_
      calc ((N : ℝ)) ^ (-s.re) * (2 + ‖s‖ / s.re)
          ≤ ((N : ℝ)) ^ (-s0.re) * (2 + ‖s1‖ / s0.re) := by
            apply mul_le_mul _ _ (by positivity) (Real.rpow_nonneg hNpos.le _)
            · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1)
                (by linarith [hδle] : -s.re ≤ -s0.re)
            · have hdiv : ‖s‖ / s.re ≤ ‖s1‖ / s0.re := by
                rw [div_le_div_iff₀ hsσ hδ]
                exact mul_le_mul hsB hδle hδ.le (norm_nonneg _)
              linarith [hdiv]
        _ < ε := hN0 N (le_trans (le_max_left _ _) hN)
  refine hloc.differentiableOn (Eventually.of_forall fun N => ?_) hU
  show DifferentiableOn ℂ
    (fun s => ∑ i ∈ Finset.range N, (-1 : ℂ) ^ i * (((i + 1 : ℕ)) : ℂ) ^ (-s))
    {s : ℂ | 0 < s.re}
  apply DifferentiableOn.fun_sum
  intro i _
  apply Differentiable.differentiableOn
  apply Differentiable.const_mul
  intro s
  have hc : (((i + 1 : ℕ)) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  exact ((Complex.hasStrictDerivAt_const_cpow (Or.inl hc)).hasDerivAt.differentiableAt).comp s
    (differentiableAt_id.neg)

/-- **η = (1 - 2^{1-s})ζ for `Re s > 1`:** both series are absolutely
convergent there; splitting into even/odd indices,
`∑'(-1)^n a_n = ∑'a_{2k} - 2^{-s}∑'a_k` and
`ζ(s) = ∑'a_{2k} + 2^{-s}ζ(s)` give the identity. -/
theorem dirichletEta_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    dirichletEta s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  have hsumm1 : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ)) : ℂ) ^ s) := by
    have h := (Complex.summable_one_div_nat_cpow).mpr hs
    exact (summable_nat_add_iff 1).mpr h
  have hterm : ∀ n : ℕ, (1 : ℂ) / (((n + 1 : ℕ)) : ℂ) ^ s
      = (((n + 1 : ℕ)) : ℂ) ^ (-s) := by
    intro n
    rw [one_div, Complex.cpow_neg]
  have hsumm_a : Summable (fun n : ℕ => (((n + 1 : ℕ)) : ℂ) ^ (-s)) :=
    (summable_congr hterm).mp hsumm1
  have hζtsum : riemannZeta s = ∑' n : ℕ, (((n + 1 : ℕ)) : ℂ) ^ (-s) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    refine tsum_congr fun n => ?_
    rw [show ((n : ℂ) + 1) = (((n + 1 : ℕ)) : ℂ) by push_cast; ring, one_div, Complex.cpow_neg]
  have hsumm_b : Summable (fun n : ℕ => (-1 : ℂ) ^ n * (((n + 1 : ℕ)) : ℂ) ^ (-s)) :=
    hsumm_a.alternating
  have htend : Tendsto (etaPartial s) atTop
      (𝓝 (∑' n : ℕ, (-1 : ℂ) ^ n * (((n + 1 : ℕ)) : ℂ) ^ (-s))) :=
    hsumm_b.hasSum.tendsto_sum_nat
  have hη : dirichletEta s
      = ∑' n : ℕ, (-1 : ℂ) ^ n * (((n + 1 : ℕ)) : ℂ) ^ (-s) := htend.limUnder_eq
  have hinj_even : Function.Injective (fun k : ℕ => 2 * k) :=
    fun a b h => by change 2 * a = 2 * b at h; omega
  have hinj_odd : Function.Injective (fun k : ℕ => 2 * k + 1) :=
    fun a b h => by change 2 * a + 1 = 2 * b + 1 at h; omega
  have hsumm_a_even : Summable (fun k : ℕ => (((2 * k + 1 : ℕ)) : ℂ) ^ (-s)) :=
    hsumm_a.comp_injective hinj_even
  have hsumm_a_odd : Summable (fun k : ℕ => (((2 * k + 1 + 1 : ℕ)) : ℂ) ^ (-s)) :=
    hsumm_a.comp_injective hinj_odd
  have hsumm_b_even : Summable (fun k : ℕ => (-1 : ℂ) ^ (2 * k) * (((2 * k + 1 : ℕ)) : ℂ) ^ (-s)) :=
    hsumm_b.comp_injective hinj_even
  have hsumm_b_odd : Summable (fun k : ℕ => (-1 : ℂ) ^ (2 * k + 1)
      * (((2 * k + 1 + 1 : ℕ)) : ℂ) ^ (-s)) :=
    hsumm_b.comp_injective hinj_odd
  have hsign_even : ∀ k : ℕ, (-1 : ℂ) ^ (2 * k) = 1 := by
    intro k
    rw [pow_mul]
    norm_num
  have hsign_odd : ∀ k : ℕ, (-1 : ℂ) ^ (2 * k + 1) = -1 := by
    intro k
    rw [pow_succ, hsign_even]
    norm_num
  have hodd_term : ∀ k : ℕ, (((2 * k + 1 + 1 : ℕ)) : ℂ) ^ (-s)
      = (2 : ℂ) ^ (-s) * (((k + 1 : ℕ)) : ℂ) ^ (-s) := by
    intro k
    have e : (((2 * k + 1 + 1 : ℕ)) : ℂ)
        = ((2 : ℝ) : ℂ) * ((((k + 1 : ℕ)) : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.mul_cpow_ofReal_nonneg (by norm_num) (by positivity) (-s)]
    norm_cast
  have hζsplit : riemannZeta s
      = (∑' k : ℕ, (((2 * k + 1 : ℕ)) : ℂ) ^ (-s)) + (2 : ℂ) ^ (-s) * riemannZeta s := by
    have hodd_eq : (∑' k : ℕ, (((2 * k + 1 + 1 : ℕ)) : ℂ) ^ (-s))
        = (2 : ℂ) ^ (-s) * riemannZeta s := by
      rw [tsum_congr hodd_term, tsum_mul_left, ← hζtsum]
    have h := tsum_even_add_odd (f := fun n : ℕ => (((n + 1 : ℕ)) : ℂ) ^ (-s))
      hsumm_a_even hsumm_a_odd
    rw [hodd_eq, ← hζtsum] at h
    exact h.symm
  have hηsplit : dirichletEta s
      = (∑' k : ℕ, (((2 * k + 1 : ℕ)) : ℂ) ^ (-s)) - (2 : ℂ) ^ (-s) * riemannZeta s := by
    rw [hη, ← tsum_even_add_odd (f := fun n : ℕ => (-1 : ℂ) ^ n * (((n + 1 : ℕ)) : ℂ) ^ (-s))
      hsumm_b_even hsumm_b_odd]
    have heven : (∑' k : ℕ, (-1 : ℂ) ^ (2 * k) * (((2 * k + 1 : ℕ)) : ℂ) ^ (-s))
        = ∑' k : ℕ, (((2 * k + 1 : ℕ)) : ℂ) ^ (-s) :=
      tsum_congr fun k => by rw [hsign_even]; ring
    have hodd : (∑' k : ℕ, (-1 : ℂ) ^ (2 * k + 1) * (((2 * k + 1 + 1 : ℕ)) : ℂ) ^ (-s))
        = -((2 : ℂ) ^ (-s) * riemannZeta s) := by
      rw [hζtsum, ← tsum_mul_left, ← tsum_neg]
      exact tsum_congr fun k => by rw [hsign_odd, hodd_term]; ring
    rw [heven, hodd, sub_eq_add_neg]
  have hO : (∑' k : ℕ, (((2 * k + 1 : ℕ)) : ℂ) ^ (-s))
      = riemannZeta s - (2 : ℂ) ^ (-s) * riemannZeta s :=
    eq_sub_of_add_eq hζsplit.symm
  have h2pow : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
    rw [show (1 - s) = 1 + (-s) by ring,
      Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one]
  rw [hηsplit, hO, h2pow]
  ring

/-- **η = (1 - 2^{1-s})ζ on `Re s > 0`, `s ≠ 1`:** η is analytic on
the right half-plane (`differentiableOn_dirichletEta`) and agrees
with `(1-2^{1-s})ζ(s)` for `Re s > 1`
(`dirichletEta_eq_of_one_lt_re`); the identity theorem
(`AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`,
IsolatedZeros.lean:234) on the upper and lower half-planes, plus
continuity to the real axis, extends the identity to all of
`Re s > 0`, `s ≠ 1`. -/
theorem dirichletEta_eq {s : ℂ} (hσ : 0 < s.re) (hs1 : s ≠ 1) :
    dirichletEta s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  have hcpow_diff : Differentiable ℂ (fun z : ℂ => (2 : ℂ) ^ (1 - z)) := by
    intro z
    exact ((Complex.hasStrictDerivAt_const_cpow
      (Or.inl (by norm_num : (2 : ℂ) ≠ 0))).hasDerivAt.differentiableAt).comp z
      ((differentiableAt_const 1).sub differentiableAt_id)
  have hball_gen : ∀ c : ℂ, c.re = 2 → ∀ z ∈ Metric.ball c (1 / 2), 1 < z.re := by
    intro c hc z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h1 := Complex.abs_re_le_norm (z - c)
    have h2 : |(z - c).re| ≤ 1 / 2 := h1.trans hz.le
    have h3 : (z - c).re = z.re - c.re := by simp
    rw [h3, hc] at h2
    linarith [(abs_le.mp h2).1]
  have hη_an_gen : ∀ U : Set ℂ, U ⊆ {z : ℂ | 0 < z.re} → IsOpen U →
      AnalyticOnNhd ℂ dirichletEta U :=
    fun U hsub hopen => (differentiableOn_dirichletEta.mono hsub).analyticOnNhd hopen
  have hRHS_an_gen : ∀ U : Set ℂ, U ⊆ {1}ᶜ → IsOpen U →
      AnalyticOnNhd ℂ (fun z => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z) U := by
    intro U hsub hopen
    apply AnalyticOnNhd.mul
    · exact analyticOnNhd_const.sub
        ((Differentiable.differentiableOn hcpow_diff).analyticOnNhd hopen)
    · exact analyticOn_riemannZeta.mono hsub
  have hEqOn_gen : ∀ U : Set ℂ, U ⊆ {z : ℂ | 0 < z.re} → U ⊆ {1}ᶜ → IsOpen U →
      IsPreconnected U → ∀ z0 ∈ U, z0.re = 2 →
      Set.EqOn dirichletEta (fun z => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z) U := by
    intro U hsub hsub1 hopen hconn z0 hz0U hz0re
    refine (hη_an_gen U hsub hopen).eqOn_of_preconnected_of_frequently_eq
      (hRHS_an_gen U hsub1 hopen) hconn hz0U ?_
    have hev : ∀ᶠ z in 𝓝 z0, dirichletEta z
        = (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z := by
      filter_upwards [Metric.ball_mem_nhds z0 (show (0 : ℝ) < 1 / 2 by norm_num)]
        with z hz
      exact dirichletEta_eq_of_one_lt_re (hball_gen z0 hz0re z hz)
    exact (hev.filter_mono nhdsWithin_le_nhds).frequently
  have hopenU : IsOpen {z : ℂ | 0 < z.re ∧ 0 < z.im} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hconnU : IsPreconnected {z : ℂ | 0 < z.re ∧ 0 < z.im} :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hsub1U : {z : ℂ | 0 < z.re ∧ 0 < z.im} ⊆ {1}ᶜ := by
    intro z hz hzi
    have him := congrArg Complex.im hzi
    simp at him
    linarith [hz.2, him]
  have heqU := hEqOn_gen {z : ℂ | 0 < z.re ∧ 0 < z.im} (fun z hz => hz.1) hsub1U hopenU
    hconnU (2 + Complex.I) (by simp) (by simp)
  have hopenL : IsOpen {z : ℂ | 0 < z.re ∧ z.im < 0} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hconnL : IsPreconnected {z : ℂ | 0 < z.re ∧ z.im < 0} :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hsub1L : {z : ℂ | 0 < z.re ∧ z.im < 0} ⊆ {1}ᶜ := by
    intro z hz hzi
    have him := congrArg Complex.im hzi
    simp at him
    linarith [hz.2, him]
  have heqL := hEqOn_gen {z : ℂ | 0 < z.re ∧ z.im < 0} (fun z hz => hz.1) hsub1L hopenL
    hconnL (2 - Complex.I) (by simp) (by simp)
  rcases lt_trichotomy s.im 0 with hneg | hzero | hpos
  · exact heqL ⟨hσ, hneg⟩
  · have hs_eq : s = ((s.re : ℝ) : ℂ) := by
      rw [← Complex.re_add_im s, hzero]
      simp
    set x : ℕ → ℂ := fun n => ((s.re : ℝ) : ℂ)
      + Complex.I * (((((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) with hxdef
    have hxU : ∀ n, x n ∈ {z : ℂ | 0 < z.re ∧ 0 < z.im} := by
      intro n
      have hre : (x n).re = s.re := by
        simp only [hxdef, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      have him : (x n).im = (((n : ℝ) + 1))⁻¹ := by
        simp only [hxdef, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      exact ⟨by rw [hre]; exact hσ, by rw [him]; positivity⟩
    have htend : Tendsto x atTop (𝓝 s) := by
      have h1 : Tendsto (fun n : ℕ => (((n : ℝ) + 1))⁻¹) atTop (𝓝 0) := by
        simpa [one_div] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h2 : Tendsto (fun n : ℕ => (((((n : ℝ) + 1))⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Complex.ofReal_zero] using
          (Complex.continuous_ofReal.tendsto 0).comp h1
      have h3 : Tendsto (fun n : ℕ => Complex.I * (((((n : ℝ) + 1))⁻¹ : ℝ) : ℂ))
          atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul h2
      have h4 : Tendsto (fun n : ℕ => ((s.re : ℝ) : ℂ)
            + Complex.I * (((((n : ℝ) + 1))⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((s.re : ℝ) : ℂ)) := by
        simpa using (tendsto_const_nhds (x := ((s.re : ℝ) : ℂ))).add h3
      rw [hs_eq]
      simpa [hxdef] using h4
    have hcontη : ContinuousAt dirichletEta s :=
      (differentiableOn_dirichletEta.differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hσ)).continuousAt
    have hcontR : ContinuousAt (fun z => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z) s :=
      (continuousAt_const.sub (hcpow_diff s).continuousAt).mul
        (differentiableAt_riemannZeta hs1).continuousAt
    have hlim1 := hcontη.tendsto.comp htend
    have hlim2 := hcontR.tendsto.comp htend
    refine tendsto_nhds_unique hlim1 (hlim2.congr (fun n => ?_))
    exact (heqU (hxU n)).symm
  · exact heqU ⟨hσ, hpos⟩

/-- **ζ bound for `0 < Re s ≤ 1/2`:** `‖ζ(s)‖ ≤ 30·(1 + ‖s‖²)`, from
`dirichletEta_eq`, the uniform eta bound, and
`|1 - 2^{1-s}| ≥ 1/3` (`one_third_le_norm_one_sub_two_cpow`). -/
theorem norm_riemannZeta_le_of_eta {s : ℂ} (hσ : 0 < s.re) (hσ2 : s.re ≤ 1 / 2) :
    ‖riemannZeta s‖ ≤ 30 * (1 + ‖s‖ ^ 2) := by
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at hσ2
    norm_num at hσ2
  have hId := dirichletEta_eq hσ hs1
  have hden := one_third_le_norm_one_sub_two_cpow hσ2
  have hmul : ‖(1 : ℂ) - (2 : ℂ) ^ (1 - s)‖ * ‖riemannZeta s‖ = ‖dirichletEta s‖ := by
    rw [← norm_mul, ← hId]
  have hle : ‖riemannZeta s‖ ≤ 3 * ‖dirichletEta s‖ := by
    have h1 : (1 / 3 : ℝ) * ‖riemannZeta s‖ ≤ ‖dirichletEta s‖ := by
      rw [← hmul]
      exact mul_le_mul_of_nonneg_right hden (norm_nonneg _)
    linarith [h1]
  refine hle.trans ?_
  have hη := norm_dirichletEta_le hσ
  nlinarith [hη]

/-- **ζ bound for `1/2 ≤ Re s ≤ 3/4`:** `‖ζ(s)‖ ≤ 60·(1 + ‖s‖²)`,
directly from η (denominator `|1 - 2^{1-s}| ≥ 1/6`). -/
theorem norm_riemannZeta_le_of_eta_mem {s : ℂ} (h1 : (1 : ℝ) / 2 ≤ s.re)
    (h2 : s.re ≤ 3 / 4) :
    ‖riemannZeta s‖ ≤ 60 * (1 + ‖s‖ ^ 2) := by
  have hσ : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at h2
    norm_num at h2
  have hId := dirichletEta_eq hσ hs1
  have hden := one_sixth_le_norm_one_sub_two_cpow h2
  have hmul : ‖(1 : ℂ) - (2 : ℂ) ^ (1 - s)‖ * ‖riemannZeta s‖ = ‖dirichletEta s‖ := by
    rw [← norm_mul, ← hId]
  have hle : ‖riemannZeta s‖ ≤ 6 * ‖dirichletEta s‖ := by
    have h1 : (1 / 6 : ℝ) * ‖riemannZeta s‖ ≤ ‖dirichletEta s‖ := by
      rw [← hmul]
      exact mul_le_mul_of_nonneg_right hden (norm_nonneg _)
    linarith [h1]
  refine hle.trans ?_
  have hη := norm_dirichletEta_le hσ
  nlinarith [hη]

/-- **Bound on the line `Re s = 1` for `|t| ≥ 1`:** variant of
Phase 150's `norm_riemannZeta_one_add_I_le` (which assumes `|t| ≥ 2`)
with constant `8` instead of `4`: the terms `2/‖s-1‖ ≤ 2` and
`‖s‖/(N-1) ≤ 3` now use `‖s-1‖ ≥ |t| ≥ 1`. Needed so that the
`StripBoundHyp'` bound below is available on Cauchy spheres around
points with `|Im w| ≥ 2` (sphere points have `|Im| ≥ 7/4 ≥ 1`). -/
theorem norm_riemannZeta_one_add_I_le_one_le {t : ℝ} (ht : 1 ≤ |t|) :
    ‖riemannZeta (1 + Complex.I * (t : ℂ))‖ ≤ 8 + Real.log (|t| + 2) := by
  set N : ℕ := ⌈|t|⌉₊ + 1 with hNdef
  have htpos : (0 : ℝ) < |t| := by linarith [ht]
  have hceil_ge : |t| ≤ ((⌈|t|⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hN2 : 2 ≤ N := by
    have h2 : (1 : ℝ) ≤ ((⌈|t|⌉₊ : ℕ) : ℝ) := le_trans ht hceil_ge
    have h3 : 1 ≤ ⌈|t|⌉₊ := by exact_mod_cast h2
    omega
  have hNlog : Real.log (N : ℝ) ≤ Real.log (|t| + 2) := by
    refine Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) ?_
    have hlt : ((⌈|t|⌉₊ : ℕ) : ℝ) < |t| + 1 := Nat.ceil_lt_add_one (abs_nonneg t)
    have hNcast : (N : ℝ) = ((⌈|t|⌉₊ : ℕ) : ℝ) + 1 := by
      rw [hNdef]; push_cast; ring
    rw [hNcast]; linarith
  have hNm1 : N - 1 = ⌈|t|⌉₊ := by simp [hNdef]
  have hev : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
      ‖riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤ 8 + Real.log (|t| + 2) := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds
        (eventually_lt_nhds (show (1 : ℝ) < 2 by norm_num))] with σ hσ1 hσ2
    have hσ1' : (1 : ℝ) < σ := hσ1
    have hσpos : (0 : ℝ) < σ := by linarith
    have hre : ((σ : ℂ) + Complex.I * (t : ℂ)).re = σ := by simp
    have hs1 : 1 < ((σ : ℂ) + Complex.I * (t : ℂ)).re := by rw [hre]; exact hσ1'
    have hs2 : ((σ : ℂ) + Complex.I * (t : ℂ)).re ≤ 2 := by
      rw [hre]; linarith [hσ2.le]
    have hbound := norm_riemannZeta_le_log_of_one_lt_re_le_two hs1 hs2 hN2
    have hsne : ((σ : ℂ) + Complex.I * (t : ℂ)) - 1 ≠ 0 := by
      intro h
      have him := congrArg Complex.im h
      simp at him
      rw [him] at ht
      norm_num at ht
    have hint_le : 2 / ‖((σ : ℂ) + Complex.I * (t : ℂ)) - 1‖ ≤ 2 := by
      have hnorm : |t| ≤ ‖((σ : ℂ) + Complex.I * (t : ℂ)) - 1‖ := by
        have h := Complex.abs_im_le_norm (((σ : ℂ) + Complex.I * (t : ℂ)) - 1)
        have him : (((σ : ℂ) + Complex.I * (t : ℂ)) - 1).im = t := by simp
        rwa [him] at h
      rw [div_le_iff₀ (norm_pos_iff.mpr hsne)]
      linarith [hnorm, ht]
    have hsle : ‖((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤ 2 + |t| := by
      calc ‖((σ : ℂ) + Complex.I * (t : ℂ))‖
          ≤ ‖((σ : ℝ) : ℂ)‖ + ‖Complex.I * (t : ℂ)‖ := norm_add_le _ _
        _ = σ + |t| := by
            rw [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hσpos, one_mul]
        _ ≤ 2 + |t| := by linarith [hσ2.le]
    have hrem_le : ‖((σ : ℂ) + Complex.I * (t : ℂ))‖ * (((N - 1 : ℕ)) : ℝ)⁻¹ ≤ 3 := by
      rw [hNm1, ← div_eq_mul_inv]
      have hceilpos : (0 : ℝ) < ((⌈|t|⌉₊ : ℕ) : ℝ) := lt_of_lt_of_le htpos hceil_ge
      calc ‖((σ : ℂ) + Complex.I * (t : ℂ))‖ / ((⌈|t|⌉₊ : ℕ) : ℝ)
          ≤ (2 + |t|) / |t| := by
            rw [div_le_div_iff₀ hceilpos htpos]
            exact mul_le_mul hsle hceil_ge (abs_nonneg t) (by linarith [ht])
        _ ≤ 3 := by
            rw [div_le_iff₀ htpos]; linarith [ht]
    linarith [hbound, hNlog, hint_le, hrem_le]
  have hne : (1 : ℂ) + Complex.I * (t : ℂ) ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    rw [him] at ht
    norm_num at ht
  have hcont : ContinuousAt (fun σ : ℝ => ((σ : ℂ) + Complex.I * (t : ℂ))) 1 :=
    (Complex.continuous_ofReal.add_const _).continuousAt
  have htend1 : Tendsto (fun σ : ℝ => ((σ : ℂ) + Complex.I * (t : ℂ)))
      (𝓝[>] (1 : ℝ)) (𝓝 (1 + Complex.I * (t : ℂ))) := by
    have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    rwa [Complex.ofReal_one] at h
  have htend : Tendsto (fun σ : ℝ => riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ)))
      (𝓝[>] (1 : ℝ)) (𝓝 (riemannZeta (1 + Complex.I * (t : ℂ)))) :=
    ((differentiableAt_riemannZeta hne).continuousAt.tendsto).comp htend1
  have htendnorm : Tendsto
      (fun σ : ℝ => ‖riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))‖)
      (𝓝[>] (1 : ℝ)) (𝓝 ‖riemannZeta (1 + Complex.I * (t : ℂ))‖) :=
    (continuous_norm.tendsto _).comp htend
  exact le_of_tendsto_of_tendsto htendnorm tendsto_const_nhds hev

/-- **Uniform bound on `1 ≤ Re s ≤ 2` for `|Im s| ≥ 1`:** variant of
Phase 151's `norm_riemannZeta_le_log_of_mem` with constant `8`. -/
theorem norm_riemannZeta_le_of_mem_one_le {s : ℂ} (h1 : 1 ≤ s.re) (h2 : s.re ≤ 2)
    (ht : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 8 + Real.log (|s.im| + 2) := by
  rcases eq_or_lt_of_le h1 with hreq | hrgt
  · have hs : s = 1 + Complex.I * ((s.im : ℝ) : ℂ) := by
      rw [← Complex.re_add_im s, ← hreq, mul_comm (((s.im : ℝ)) : ℂ) Complex.I]
      simp
    have him : (1 + Complex.I * ((s.im : ℝ) : ℂ)).im = s.im := by simp
    rw [hs, him]
    exact norm_riemannZeta_one_add_I_le_one_le ht
  · set N : ℕ := ⌈|s.im|⌉₊ + 1 with hNdef
    have htpos : (0 : ℝ) < |s.im| := by linarith [ht]
    have hceil_ge : |s.im| ≤ ((⌈|s.im|⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have hN2 : 2 ≤ N := by
      have h2' : (1 : ℝ) ≤ ((⌈|s.im|⌉₊ : ℕ) : ℝ) := le_trans ht hceil_ge
      have h3 : 1 ≤ ⌈|s.im|⌉₊ := by exact_mod_cast h2'
      omega
    have hNlog : Real.log (N : ℝ) ≤ Real.log (|s.im| + 2) := by
      refine Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) ?_
      have hlt : ((⌈|s.im|⌉₊ : ℕ) : ℝ) < |s.im| + 1 := Nat.ceil_lt_add_one (abs_nonneg s.im)
      have hNcast : (N : ℝ) = ((⌈|s.im|⌉₊ : ℕ) : ℝ) + 1 := by
        rw [hNdef]; push_cast; ring
      rw [hNcast]; linarith
    have hNm1 : N - 1 = ⌈|s.im|⌉₊ := by simp [hNdef]
    have hbound := norm_riemannZeta_le_log_of_one_lt_re_le_two hrgt h2 hN2
    have hsne : s - 1 ≠ 0 := by
      intro h
      have him := congrArg Complex.im h
      simp at him
      rw [him] at ht; norm_num at ht
    have hint_le : 2 / ‖s - 1‖ ≤ 2 := by
      have hnorm : |s.im| ≤ ‖s - 1‖ := by
        have h := Complex.abs_im_le_norm (s - 1)
        have him : (s - 1).im = s.im := by simp
        rwa [him] at h
      rw [div_le_iff₀ (norm_pos_iff.mpr hsne)]
      linarith [hnorm, ht]
    have hsle : ‖s‖ ≤ 2 + |s.im| := by
      calc ‖s‖ = ‖((s.re : ℂ)) + Complex.I * ((s.im : ℝ) : ℂ)‖ := by
            rw [mul_comm Complex.I (((s.im : ℝ)) : ℂ), Complex.re_add_im]
        _ ≤ ‖((s.re : ℝ) : ℂ)‖ + ‖Complex.I * ((s.im : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = |s.re| + |s.im| := by
            rw [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
        _ ≤ 2 + |s.im| := by
            have : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith, h2⟩
            linarith
    have hrem_le : ‖s‖ * (((N - 1 : ℕ)) : ℝ)⁻¹ ≤ 3 := by
      rw [hNm1, ← div_eq_mul_inv]
      have hceilpos : (0 : ℝ) < ((⌈|s.im|⌉₊ : ℕ) : ℝ) := lt_of_lt_of_le htpos hceil_ge
      calc ‖s‖ / ((⌈|s.im|⌉₊ : ℕ) : ℝ)
          ≤ (2 + |s.im|) / |s.im| := by
            rw [div_le_div_iff₀ hceilpos htpos]
            exact mul_le_mul hsle hceil_ge (abs_nonneg s.im) (by linarith [ht])
        _ ≤ 3 := by
            rw [div_le_iff₀ htpos]; linarith [ht]
    linarith [hbound, hNlog, hint_le, hrem_le]

/-- **ζ on the imaginary axis for `|t| ≥ 1`:** variant of Phase 151's
`norm_riemannZeta_I_mul_le` with constant `8` (using the line bound
above), for use in the reflection step at `Re w = 0`. -/
theorem norm_riemannZeta_I_mul_le_one_le {t : ℝ} (ht : 1 ≤ |t|) :
    ‖riemannZeta ((t : ℂ) * Complex.I)‖
      ≤ Real.sqrt |t| * (8 + Real.log (|t| + 2)) := by
  have ht0 : t ≠ 0 := by
    intro h; rw [h] at ht; norm_num at ht
  set s : ℂ := (t : ℂ) * Complex.I with hsdef
  have hsne1 : s ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    simp [hsdef] at him
    rw [him] at ht; norm_num at ht
  have hsns : ∀ n : ℕ, s ≠ -n := by
    intro n h
    by_cases hn : n = 0
    · subst hn; simp at h; exact ht0 (by simpa [hsdef] using congrArg Complex.im h)
    · have him := congrArg Complex.im h
      simp [hsdef] at him
      rw [him] at ht; norm_num at ht
  have hFE := riemannZeta_norm_one_sub (s := s) hsns hsne1
  have hre : s.re = 0 := by simp [hsdef]
  rw [hre] at hFE
  simp only [neg_zero, Real.rpow_zero, mul_one] at hFE
  have h1s : (1 - s) = 1 + Complex.I * ((-t : ℝ) : ℂ) := by
    rw [hsdef]; push_cast; ring
  have hline : ‖riemannZeta (1 - s)‖ ≤ 8 + Real.log (|t| + 2) := by
    rw [h1s]
    have h := norm_riemannZeta_one_add_I_le_one_le (t := -t) (by simpa using ht)
    simpa using h
  have hΓcos := le_norm_Gamma_mul_cos_I_sq ht0
  have hsqrt : ‖riemannZeta s‖ ^ 2 ≤ |t| * (8 + Real.log (|t| + 2)) ^ 2 / 4 := by
    have hpos1 : (0 : ℝ) < ‖riemannZeta s‖ := by
      rw [norm_pos_iff]
      intro hz
      rw [hz] at hFE
      simp only [norm_zero, mul_zero] at hFE
      have : ‖riemannZeta (1 - s)‖ = 0 := by rw [hFE]
      rw [norm_eq_zero] at this
      have hne := riemannZeta_ne_zero_of_one_le_re (s := 1 - s) (by simp [hsdef])
      exact hne this
    have hΓpos : (0 : ℝ) < ‖Complex.Gamma s
        * Complex.cos (Real.pi * s / 2)‖ ^ 2 := by
      refine lt_of_lt_of_le ?_ hΓcos
      positivity
    have hprod : ‖riemannZeta (1 - s)‖
        = 2 * ‖Complex.Gamma s * Complex.cos (Real.pi * s / 2)‖ * ‖riemannZeta s‖ := by
      rw [hFE, norm_mul]
      ring
    have hsq : ‖riemannZeta (1 - s)‖ ^ 2
        = 4 * ‖Complex.Gamma s * Complex.cos (Real.pi * s / 2)‖ ^ 2 * ‖riemannZeta s‖ ^ 2 := by
      rw [hprod]; ring
    have hπ2 : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hmain : Real.pi / (2 * |t|) * (4 * ‖riemannZeta s‖ ^ 2)
        ≤ ‖riemannZeta (1 - s)‖ ^ 2 := by
      rw [hsq]
      have h1 := mul_le_mul_of_nonneg_right hΓcos (by positivity : (0 : ℝ) ≤ 4 * ‖riemannZeta s‖ ^ 2)
      nlinarith [h1]
    have hmain2 : ‖riemannZeta s‖ ^ 2
        ≤ (2 * |t| / Real.pi) * ‖riemannZeta (1 - s)‖ ^ 2 / 4 := by
      have ht0' : (0 : ℝ) < |t| := abs_pos.mpr ht0
      field_simp at hmain ⊢
      nlinarith [hmain, Real.pi_pos]
    refine hmain2.trans ?_
    have hline2 : ‖riemannZeta (1 - s)‖ ^ 2 ≤ (8 + Real.log (|t| + 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hline 2
    have hlognn : (0 : ℝ) ≤ 8 + Real.log (|t| + 2) := by
      have : (0 : ℝ) ≤ Real.log (|t| + 2) := by
        apply Real.log_nonneg; linarith [ht]
      linarith
    have hfac : (2 * |t| / Real.pi) / 4 ≤ |t| / 4 := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 4),
        div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
      nlinarith [abs_pos.mpr ht0, hπ2]
    calc (2 * |t| / Real.pi) * ‖riemannZeta (1 - s)‖ ^ 2 / 4
        = ((2 * |t| / Real.pi) / 4) * ‖riemannZeta (1 - s)‖ ^ 2 := by ring
      _ ≤ (|t| / 4) * (8 + Real.log (|t| + 2)) ^ 2 :=
          mul_le_mul hfac hline2 (pow_nonneg (norm_nonneg _) 2) (by positivity)
      _ = |t| * (8 + Real.log (|t| + 2)) ^ 2 / 4 := by ring
  have hnn : (0 : ℝ) ≤ Real.sqrt |t| * (8 + Real.log (|t| + 2)) := by
    have hlognn : (0 : ℝ) ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [ht])
    positivity
  have hsq2 : ‖riemannZeta s‖ ^ 2 ≤ (Real.sqrt |t| * (8 + Real.log (|t| + 2))) ^ 2 := by
    have hsqrt_sq : (Real.sqrt |t|) ^ 2 = |t| := Real.sq_sqrt (abs_nonneg t)
    rw [mul_pow, hsqrt_sq]
    refine hsqrt.trans ?_
    have hnn2 : (0 : ℝ) ≤ |t| * (8 + Real.log (|t| + 2)) ^ 2 := by positivity
    linarith [hnn2]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hnn (by norm_num : (2 : ℕ) ≠ 0)).mp hsq2

/-- **Γcos bound extended to `0 ≤ Re w ≤ 1/2`, `|Im w| ≥ 1`:**
`‖Γ(w)cos(πw/2)‖ ≤ (4e³)·(|Im w|+2)⁴`, by `Γ(w) = Γ(w+1)/w`,
Phase 152's sharp decay at `w+1` (whose real part lies in `[1,2]`),
and `norm_cos_pi_div_two_le`; division by `‖w‖ ≥ |Im w| ≥ 1` is free.
Phase 152's `norm_Gamma_mul_cos_le` covers only `Re w ≥ 1/4`; the
reflection step below needs `Re w ∈ [0, 1/4]`. -/
theorem norm_Gamma_mul_cos_le_of_re_mem {w : ℂ} (h1 : 0 ≤ w.re) (h2 : w.re ≤ 1 / 2)
    (ht : 1 ≤ |w.im|) :
    ‖Complex.Gamma w * Complex.cos (Real.pi * w / 2)‖
      ≤ (4 * Real.exp 3) * (|w.im| + 2) ^ 4 := by
  have hw0 : w ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    rw [him] at ht
    norm_num at ht
  have hΓw1 : ‖Complex.Gamma (w + 1)‖
      ≤ (4 * Real.exp 3) * (|w.im| + 2) ^ 4 * Real.exp (-(Real.pi / 2) * |w.im|) := by
    have h := norm_Gamma_le_sharp_decay (s := w + 1) (by simp; linarith) (by simp; linarith)
    have him1 : (w + 1).im = w.im := by simp
    rwa [him1] at h
  have hcos := norm_cos_pi_div_two_le w
  have hprod : ‖Complex.Gamma (w + 1) * Complex.cos (Real.pi * w / 2)‖
      ≤ (4 * Real.exp 3) * (|w.im| + 2) ^ 4 := by
    rw [norm_mul]
    refine (mul_le_mul hΓw1 hcos (norm_nonneg _) (by positivity)).trans_eq ?_
    calc (4 * Real.exp 3) * (|w.im| + 2) ^ 4 * Real.exp (-(Real.pi / 2) * |w.im|)
          * Real.exp (Real.pi * |w.im| / 2)
        = ((4 * Real.exp 3) * (|w.im| + 2) ^ 4)
          * (Real.exp (-(Real.pi / 2) * |w.im|) * Real.exp (Real.pi * |w.im| / 2)) := by ring
      _ = (4 * Real.exp 3) * (|w.im| + 2) ^ 4 := by
          rw [← Real.exp_add, show -(Real.pi / 2) * |w.im| + Real.pi * |w.im| / 2 = 0 by ring,
            Real.exp_zero, mul_one]
  have hnormw : (1 : ℝ) ≤ ‖w‖ := le_trans ht (Complex.abs_im_le_norm w)
  have heq : Complex.Gamma w * Complex.cos (Real.pi * w / 2)
      = (Complex.Gamma (w + 1) * Complex.cos (Real.pi * w / 2)) / w := by
    rw [Complex.Gamma_add_one w hw0]
    field_simp
  rw [heq, norm_div]
  refine ((div_le_iff₀ (lt_of_lt_of_le zero_lt_one hnormw)).mpr ?_)
  refine hprod.trans ?_
  exact le_mul_of_one_le_right (by positivity) hnormw

/-- **ζ bound on `3/4 ≤ Re s ≤ 1`, `|Im s| ≥ 1`:**
`‖ζ(s)‖ ≤ (480·e³)·(|Im s|+2)⁶`, by the functional equation at
`w = 1-s` (`Re w ∈ [0, 1/4]`): the Γcos factor is
`norm_Gamma_mul_cos_le_of_re_mem`, and `ζ(w)` is bounded by η
(`norm_riemannZeta_le_of_eta`, `Re w > 0`) or by the imaginary-axis
bound (`norm_riemannZeta_I_mul_le_one_le`, `Re w = 0`). -/
theorem norm_riemannZeta_le_of_mem_three_quarter {s : ℂ}
    (h1 : (3 : ℝ) / 4 ≤ s.re) (h2 : s.re ≤ 1) (ht : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ (480 * Real.exp 3) * (|s.im| + 2) ^ 6 := by
  set w : ℂ := 1 - s with hwdef
  have hwr : w.re = 1 - s.re := by simp [hwdef]
  have hwi : w.im = -s.im := by simp [hwdef]
  have hwre0 : (0 : ℝ) ≤ w.re := by rw [hwr]; linarith
  have hwre14 : w.re ≤ (1 : ℝ) / 4 := by rw [hwr]; linarith
  have hwne : ∀ n : ℕ, w ≠ -n := by
    intro n hn
    have him : w.im = 0 := by rw [hn]; simp
    rw [hwi] at him
    have hs0 : s.im = 0 := by linarith [him]
    rw [hs0] at ht
    norm_num at ht
  have hwne1 : w ≠ 1 := by
    intro h
    have him : w.im = 0 := by rw [h]; simp
    rw [hwi] at him
    have hs0 : s.im = 0 := by linarith [him]
    rw [hs0] at ht
    norm_num at ht
  have hFE := riemannZeta_norm_one_sub (s := w) hwne hwne1
  have h1w : (1 - w) = s := by rw [hwdef]; ring
  rw [h1w] at hFE
  have hfactor : (2 * Real.pi) ^ (-w.re) ≤ 1 := by
    have hbase : (1 : ℝ) ≤ 2 * Real.pi := by
      have h := Real.pi_gt_three
      linarith
    exact Real.rpow_le_one_of_one_le_of_nonpos hbase (by linarith [hwre0])
  have hΓcos : ‖Complex.Gamma w‖ * ‖Complex.cos (Real.pi * w / 2)‖
      ≤ (4 * Real.exp 3) * (|s.im| + 2) ^ 4 := by
    have h := norm_Gamma_mul_cos_le_of_re_mem hwre0 (by linarith [hwre14])
      (by rw [hwi, abs_neg]; exact ht)
    rw [hwi, abs_neg] at h
    rwa [norm_mul] at h
  have hx3 : (3 : ℝ) ≤ |s.im| + 2 := by linarith [ht]
  have hlogx : Real.log (|s.im| + 2) ≤ |s.im| + 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < |s.im| + 2 by linarith [ht])
    linarith [h]
  have hζw : ‖riemannZeta w‖ ≤ 60 * (|s.im| + 2) ^ 2 := by
    rcases eq_or_ne w.re 0 with hw0 | hw0pos
    · have hw_eq : w = ((w.im : ℝ) : ℂ) * Complex.I := by
        rw [← Complex.re_add_im w, hw0]
        simp
      have hI : ‖riemannZeta w‖ ≤ Real.sqrt |s.im| * (8 + Real.log (|s.im| + 2)) := by
        rw [hw_eq]
        have h := norm_riemannZeta_I_mul_le_one_le (t := w.im)
          (by rw [hwi, abs_neg]; exact ht)
        have e1 : |w.im| = |s.im| := by rw [hwi, abs_neg]
        rw [← e1]
        exact h
      refine hI.trans ?_
      have hsqrt : Real.sqrt |s.im| ≤ |s.im| + 2 := by
        calc Real.sqrt |s.im| ≤ Real.sqrt ((|s.im| + 2) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith [abs_nonneg s.im])
          _ = |s.im| + 2 := Real.sqrt_sq (by positivity)
      have h8log : (0 : ℝ) ≤ 8 + Real.log (|s.im| + 2) := by
        have hlnn : (0 : ℝ) ≤ Real.log (|s.im| + 2) :=
          Real.log_nonneg (by linarith [ht])
        linarith
      have h9 : 8 + Real.log (|s.im| + 2) ≤ 9 * (|s.im| + 2) := by linarith [hlogx, hx3]
      calc Real.sqrt |s.im| * (8 + Real.log (|s.im| + 2))
          ≤ (|s.im| + 2) * (9 * (|s.im| + 2)) :=
            mul_le_mul hsqrt h9 h8log (by positivity)
        _ ≤ 60 * (|s.im| + 2) ^ 2 := by nlinarith [sq_nonneg (|s.im| + 2)]
    · have hw_eta : ‖riemannZeta w‖ ≤ 30 * (1 + ‖w‖ ^ 2) :=
        norm_riemannZeta_le_of_eta (lt_of_le_of_ne hwre0 (Ne.symm hw0pos))
          (by linarith [hwre14])
      have hnormw : ‖w‖ ≤ |s.im| + 2 := by
        calc ‖w‖ = ‖((w.re : ℂ)) + Complex.I * ((w.im : ℝ) : ℂ)‖ := by
              rw [mul_comm Complex.I (((w.im : ℝ)) : ℂ), Complex.re_add_im]
          _ ≤ ‖((w.re : ℝ) : ℂ)‖ + ‖Complex.I * ((w.im : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = |w.re| + |w.im| := by
              rw [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
          _ ≤ |s.im| + 2 := by
              rw [hwi, abs_neg]
              have hre1 : |w.re| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hwre0], hwre14⟩
              linarith [hre1]
      have hsq1 : (1 : ℝ) ≤ (|s.im| + 2) ^ 2 := one_le_pow₀ (by linarith [hx3])
      have hsq2 : ‖w‖ ^ 2 ≤ (|s.im| + 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnormw 2
      refine hw_eta.trans ?_
      nlinarith [hsq1, hsq2]
  rw [hFE]
  have hstep : 2 * (2 * Real.pi) ^ (-w.re) * ‖Complex.Gamma w‖
        * ‖Complex.cos (Real.pi * w / 2)‖ * ‖riemannZeta w‖
      ≤ 2 * (((4 * Real.exp 3) * (|s.im| + 2) ^ 4) * (60 * (|s.im| + 2) ^ 2)) := by
    have hB : (2 * (2 * Real.pi) ^ (-w.re)) ≤ 2 := by linarith [hfactor]
    calc 2 * (2 * Real.pi) ^ (-w.re) * ‖Complex.Gamma w‖
          * ‖Complex.cos (Real.pi * w / 2)‖ * ‖riemannZeta w‖
        = (2 * (2 * Real.pi) ^ (-w.re))
          * ((‖Complex.Gamma w‖ * ‖Complex.cos (Real.pi * w / 2)‖) * ‖riemannZeta w‖) := by ring
      _ ≤ 2 * (((4 * Real.exp 3) * (|s.im| + 2) ^ 4) * (60 * (|s.im| + 2) ^ 2)) := by
          apply mul_le_mul hB _ (by positivity) (by norm_num)
          exact mul_le_mul hΓcos hζw (norm_nonneg _) (by positivity)
  refine hstep.trans_eq ?_
  ring

/-- **Usable strip-bound hypothesis:** a polynomial bound
`‖ζ(s)‖ ≤ C·(|Im s|+2)^θ` on `1/2 ≤ Re s ≤ 3/2` **and** `1 ≤ |Im s|`.
Phase 151's `StripBoundHyp` omits the `|Im s|` restriction and is
therefore false near the pole `s = 1` (Phase 152 header); the
`|Im s| ≥ 1` form is what Phase 151's applications consume (Cauchy
sphere of radius `1/4` around points with `|Im| ≥ 2` stays in
`|Im| ≥ 7/4 ≥ 1`). -/
def StripBoundHyp' (C θ : ℝ) : Prop :=
  ∀ s : ℂ, (1 : ℝ) / 2 ≤ s.re → s.re ≤ (3 : ℝ) / 2 → 1 ≤ |s.im| →
    ‖riemannZeta s‖ ≤ C * (|s.im| + 2) ^ θ

/-- **`StripBoundHyp'` discharged:** with `C = 480·e³ + 60`, `θ = 6`:
`‖ζ(s)‖ ≤ C·(|Im s|+2)⁶` for `1/2 ≤ Re s ≤ 3/2`, `|Im s| ≥ 1`, by
the eta bound on `[1/2, 3/4]`, the reflection bound on `[3/4, 1]`,
and the log bound on `[1, 3/2]`. -/
theorem stripBoundHyp'_proved : StripBoundHyp' (480 * Real.exp 3 + 60) 6 := by
  intro s h1 h2 ht
  have hx3 : (3 : ℝ) ≤ |s.im| + 2 := by linarith [ht]
  have hx1 : (1 : ℝ) ≤ |s.im| + 2 := by linarith [hx3]
  have hexp1 : (1 : ℝ) ≤ Real.exp 3 := Real.one_le_exp_iff.mpr (by norm_num)
  have hrpow6 : (|s.im| + 2) ^ (6 : ℝ) = (|s.im| + 2) ^ 6 := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hrpow6]
  have hx6nn : (0 : ℝ) ≤ (|s.im| + 2) ^ 6 := by positivity
  by_cases hσ1 : s.re ≤ 1
  · by_cases hσ2 : s.re ≤ 3 / 4
    · have hη := norm_riemannZeta_le_of_eta_mem h1 hσ2
      have hnorms : ‖s‖ ≤ |s.im| + 2 := by
        calc ‖s‖ = ‖((s.re : ℂ)) + Complex.I * ((s.im : ℝ) : ℂ)‖ := by
              rw [mul_comm Complex.I (((s.im : ℝ)) : ℂ), Complex.re_add_im]
          _ ≤ ‖((s.re : ℝ) : ℂ)‖ + ‖Complex.I * ((s.im : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = |s.re| + |s.im| := by
              rw [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
          _ ≤ |s.im| + 2 := by
              have hre1 : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
              linarith [hre1]
      have hsq1 : (1 : ℝ) ≤ (|s.im| + 2) ^ 2 := one_le_pow₀ hx1
      have hsq2 : ‖s‖ ^ 2 ≤ (|s.im| + 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorms 2
      have h26 : (|s.im| + 2) ^ 2 ≤ (|s.im| + 2) ^ 6 :=
        pow_le_pow_right₀ hx1 (by norm_num)
      have hC120 : (120 : ℝ) ≤ 480 * Real.exp 3 + 60 := by nlinarith [hexp1]
      refine hη.trans ?_
      calc 60 * (1 + ‖s‖ ^ 2) ≤ 60 * (2 * (|s.im| + 2) ^ 2) := by nlinarith [hsq1, hsq2]
        _ ≤ (480 * Real.exp 3 + 60) * (|s.im| + 2) ^ 6 := by
            have hnn : (0 : ℝ) ≤ (|s.im| + 2) ^ 2 := by positivity
            nlinarith [h26, hC120, hnn, hx6nn]
    · have hFE := norm_riemannZeta_le_of_mem_three_quarter (by linarith [hσ2]) hσ1 ht
      refine hFE.trans ?_
      have hCle : (480 : ℝ) * Real.exp 3 ≤ 480 * Real.exp 3 + 60 := by linarith
      exact mul_le_mul_of_nonneg_right hCle hx6nn
  · have hlog := norm_riemannZeta_le_of_mem_one_le (by linarith [hσ1]) (by linarith [h2]) ht
    have hlogx : Real.log (|s.im| + 2) ≤ |s.im| + 2 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < |s.im| + 2 by linarith [ht])
      linarith [h]
    have hx16 : |s.im| + 2 ≤ (|s.im| + 2) ^ 6 := by
      have h := pow_le_pow_right₀ hx1 (show 1 ≤ 6 by norm_num) (a := |s.im| + 2)
      simpa using h
    have hC9 : (9 : ℝ) ≤ 480 * Real.exp 3 + 60 := by nlinarith [hexp1]
    refine hlog.trans ?_
    calc 8 + Real.log (|s.im| + 2) ≤ 9 * (|s.im| + 2) := by linarith [hlogx, hx3]
      _ ≤ (480 * Real.exp 3 + 60) * (|s.im| + 2) ^ 6 := by
          nlinarith [hx16, hC9, hx6nn, hx3]

/-- **Derivative bound from `StripBoundHyp'` (Cauchy estimate):**
primed variant of Phase 151's `norm_deriv_riemannZeta_le_of_strip`;
sphere points satisfy `|Im z| ≥ 7/4 ≥ 1`, so `StripBoundHyp'`
applies. -/
theorem norm_deriv_riemannZeta_le_of_strip' {C θ : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (hstrip : StripBoundHyp' C θ) {w : ℂ} (h1 : (3 : ℝ) / 4 ≤ w.re) (h2 : w.re ≤ (5 : ℝ) / 4)
    (h3 : 2 ≤ |w.im|) :
    ‖deriv riemannZeta w‖ ≤ 4 * C * (|w.im| + 3) ^ θ := by
  have hCbound : ∀ z ∈ Metric.sphere w ((1 : ℝ) / 4), ‖riemannZeta z‖
      ≤ C * (|w.im| + 3) ^ θ := by
    intro z hz
    rw [Metric.mem_sphere] at hz
    have hdist : ‖z - w‖ = 1 / 4 := by rw [dist_eq_norm] at hz; exact hz
    have hre : (1 : ℝ) / 2 ≤ z.re ∧ z.re ≤ (3 : ℝ) / 2 := by
      have h := Complex.abs_re_le_norm (z - w)
      have hre2 : |(z - w).re| ≤ 1 / 4 := by rw [hdist] at h; exact h
      have hzi : (z - w).re = z.re - w.re := by simp
      rw [hzi] at hre2
      constructor <;> linarith [abs_le.mp hre2, h1, h2]
    have him : |z.im| + 2 ≤ |w.im| + 3 := by
      have h := Complex.abs_im_le_norm (z - w)
      rw [hdist] at h
      have hzi : (z - w).im = z.im - w.im := by simp
      rw [hzi] at h
      have hle : z.im ≤ |w.im| + 1 / 4 := by linarith [abs_le.mp h |>.2, le_abs_self w.im]
      have hge : -z.im ≤ |w.im| + 1 / 4 := by linarith [(abs_le.mp h).1, neg_le_abs w.im]
      linarith [abs_le.mpr ⟨by linarith, hle⟩]
    have him1 : (1 : ℝ) ≤ |z.im| := by
      have h := Complex.abs_im_le_norm (z - w)
      rw [hdist] at h
      have hzi : (z - w).im = z.im - w.im := by simp
      rw [hzi] at h
      have htri : |w.im| ≤ |z.im| + |(z.im - w.im)| := by
        calc |w.im| = |z.im + (w.im - z.im)| := by congr 1; ring
          _ ≤ |z.im| + |w.im - z.im| := abs_add_le _ _
          _ = |z.im| + |(z.im - w.im)| := by rw [abs_sub_comm]
      linarith [htri, h, h3]
    refine (hstrip z hre.1 hre.2 him1).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith [abs_nonneg z.im]) him hθ) hC
  have hne1 : ∀ z ∈ Metric.closedBall w ((1 : ℝ) / 4), z ≠ 1 := by
    intro z hz hzi
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have him := Complex.abs_im_le_norm (z - w)
    have hzi2 : (z - w).im = -w.im := by rw [hzi]; simp
    rw [hzi2, abs_neg] at him
    have hle : |w.im| ≤ 1 / 4 := him.trans hz
    linarith [h3, hle]
  have hdiff : DiffContOnCl ℂ riemannZeta (Metric.ball w ((1 : ℝ) / 4)) := by
    have h1' : DifferentiableOn ℂ riemannZeta (Metric.ball w ((1 : ℝ) / 4)) := by
      intro z hz
      exact (differentiableAt_riemannZeta (hne1 z (Metric.ball_subset_closedBall hz))).differentiableWithinAt
    have h2' : ContinuousOn riemannZeta (closure (Metric.ball w ((1 : ℝ) / 4))) := by
      have hcont : ContinuousOn riemannZeta (Metric.closedBall w ((1 : ℝ) / 4)) :=
        fun z hz => (differentiableAt_riemannZeta (hne1 z hz)).continuousAt.continuousWithinAt
      exact hcont.mono Metric.closure_ball_subset_closedBall
    exact ⟨h1', h2'⟩
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := riemannZeta)
    (c := w) (R := 1 / 4) (C := C * (|w.im| + 3) ^ θ) (by norm_num) hdiff hCbound
  refine h.trans_eq ?_
  field_simp

/-- **Mean-value bound from `StripBoundHyp'`:** primed variant of
Phase 151's `mvBoundHyp_of_stripBoundHyp`. -/
theorem mvBoundHyp_of_stripBoundHyp' {C θ : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (hstrip : StripBoundHyp' C θ) :
    MVBoundHyp (fun t => 4 * C * (|t| + 3) ^ θ) := by
  intro β t σ ht hβ34 hβσ hσ54 hz
  have hf : ∀ u ∈ Set.Icc β σ,
      HasDerivWithinAt (fun u : ℝ => riemannZeta ((u : ℂ) + Complex.I * (t : ℂ)))
        (deriv riemannZeta ((u : ℂ) + Complex.I * (t : ℂ))) (Set.Icc β σ) u := by
    intro u hu
    have hwne : ((u : ℂ) + Complex.I * (t : ℂ)) ≠ 1 := by
      intro hcon
      have him := congrArg Complex.im hcon
      simp at him
      rw [him] at ht; norm_num at ht
    have h1 : HasDerivAt (fun u : ℝ => ((u : ℂ) + Complex.I * (t : ℂ))) 1 u := by
      have h := ((hasDerivAt_id u).ofReal_comp).add_const (Complex.I * (t : ℂ))
      simpa using h
    have h2 := (differentiableAt_riemannZeta hwne).hasDerivAt
    have h3 := h2.comp u h1
    rw [mul_one] at h3
    exact h3.hasDerivWithinAt
  have hbound : ∀ u ∈ Set.Ico β σ,
      ‖deriv riemannZeta ((u : ℂ) + Complex.I * (t : ℂ))‖
        ≤ 4 * C * (|t| + 3) ^ θ := by
    intro u hu
    rw [Set.mem_Ico] at hu
    have h := norm_deriv_riemannZeta_le_of_strip' hC hθ hstrip
      (w := ((u : ℂ) + Complex.I * (t : ℂ))) (by simp; linarith [hu.1, hβ34])
      (by simp; linarith [hu.2.le, hβσ, hσ54]) (by simp; linarith [ht])
    simpa using h
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hf hbound σ
    (Set.right_mem_Icc.mpr hβσ)
  simp only [hz, sub_zero] at h
  exact h.trans_eq (mul_comm _ _)

/-- **Unconditional zero-free region (tier A):** with
`StripBoundHyp'` discharged (`stripBoundHyp'_proved`), ζ has no
zeros for `|Im s| ≥ 2` and
`Re s ≥ 1 - 1/(1536·log(|Im s|+2)·(4·C·(|Im s|+3)⁶)⁴)` with
`C = 480·e³ + 60`, via Phase 151's 3-4-1 assembly
(`riemannZeta_ne_zero_of_MVBoundHyp`) fed by
`mvBoundHyp_of_stripBoundHyp'`. -/
theorem riemannZeta_ne_zero_of_stripBoundHyp' {C θ : ℝ} (hC : 1 ≤ C) (hθ : 0 ≤ θ)
    (hstrip : StripBoundHyp' C θ)
    {s : ℂ} (ht : 2 ≤ |s.im|)
    (hreg : 1 - 1 / (1536 * Real.log (|s.im| + 2)
      * (4 * C * (|s.im| + 3) ^ θ) ^ 4) ≤ s.re) :
    riemannZeta s ≠ 0 := by
  refine riemannZeta_ne_zero_of_MVBoundHyp
    (mvBoundHyp_of_stripBoundHyp' (le_trans zero_le_one hC) hθ hstrip) ?_ ht hreg
  intro t ht'
  have hbase : (1 : ℝ) ≤ (|t| + 3) ^ θ :=
    Real.one_le_rpow (by linarith [abs_nonneg t]) hθ
  have hC1 : (0 : ℝ) ≤ (|t| + 3) ^ θ := by positivity
  nlinarith [hC, hbase, hC1, Real.rpow_nonneg (by linarith [abs_nonneg t] : (0 : ℝ) ≤ |t| + 3) θ]

/-- **Unconditional zero-free region, explicit constants:** for
`|Im s| ≥ 2`, `ζ(s) ≠ 0` when
`Re s ≥ 1 - 1/(1536·log(|Im s|+2)·(4·(480e³+60)·(|Im s|+3)⁶)⁴)`. -/
theorem riemannZeta_ne_zero_of_im_ge_two {s : ℂ} (ht : 2 ≤ |s.im|)
    (hreg : 1 - 1 / (1536 * Real.log (|s.im| + 2)
      * (4 * (480 * Real.exp 3 + 60) * (|s.im| + 3) ^ (6 : ℝ)) ^ 4) ≤ s.re) :
    riemannZeta s ≠ 0 := by
  have hexp1 : (1 : ℝ) ≤ Real.exp 3 := Real.one_le_exp_iff.mpr (by norm_num)
  have hC : (1 : ℝ) ≤ 480 * Real.exp 3 + 60 := by nlinarith [hexp1]
  exact riemannZeta_ne_zero_of_stripBoundHyp' hC (by norm_num) stripBoundHyp'_proved ht hreg

end ProofGen.Erdos479


