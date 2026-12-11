module

public import ProofGen.Erdos479.Phase132SharpSieve
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Complex.Basic

/-!
# Erdős Problem 479: Phase 133 — Signed Montgomery–Vaughan Hilbert inequality

**What is proved here (read first).** Phase 132 proved the additive large
sieve with a logarithmic loss, because its bucket bound
`sum_hilbertWeight_le` estimates the off-diagonal geometric sums by
absolute values: for `δ`-spaced points the row sum
`∑_{s≠r} 1/(2·dist(λ_r,λ_s))` really is `≍ δ⁻¹ log(1/δ)`. This file removes
the logarithm at the Hilbert-matrix step by keeping the signs/phases.

The Montgomery–Vaughan form proved here is the **circular cotangent form**:
for `δ`-spaced points `λ_r ∈ [0,1)` (circular distance `≥ δ`, in the sense
of Phase 132's `circDist`/`circDisp`),

  `‖∑_{r≠s} a_r · conj(a_s) · cot(π·circDisp(λ_r,λ_s))‖ ≤ (5/δ) ∑_r ‖a_r‖²`

(`hilbert_cot_le`; the sharp Montgomery–Vaughan constant is `1/δ` for the
csc form / `π/δ` on the line — we prove an explicit non-sharp constant).
Since `cot(πθ) = 1/(πθ) + E(θ)` with `|E(θ)| ≤ 1` for `0<|θ|≤1/2`
(`abs_errCot_le_one`), this gives the signed circular-displacement form

  `‖∑_{r≠s} a_r · conj(a_s) / circDisp(λ_r,λ_s)‖ ≤ (7π/δ) ∑_r ‖a_r‖²`

(`hilbert_circDisp_le`), and transporting to the line (points
`λ_r ∈ ℝ` with `|λ_r-λ_s| ≥ δ`) gives

  `‖∑_{r≠s} a_r · conj(a_s) / (λ_r-λ_s)‖ ≤ (6π/δ) ∑_r ‖a_r‖²`

(`hilbert_signed_le_line`).

**Proof route (Abel regularisation at scale `ρ = 1/(1+δ)`).** Write,
for `0<|θ|≤1/2` and `z = e^{2πiθ}`, `ρ ∈ (0,1)`,

  `(1/2)cot(πθ) = S_ρ(θ) + D_ρ(θ)`,
  `S_ρ(θ) = Im(ρz/(1-ρz)) = ∑_{n≥1} ρⁿ sin(2πnθ)`,
  `D_ρ(θ) = (i/2)·A(θ)`,  `A(θ) = -z(1-ρ)²(z+1)/((z-ρ)(z-1)(ρz-1))`

(the last is a rational identity, `field_simp; ring`). Two estimates:

1. *Regularised part.* `∑_{r≠s} a_r conj(a_s) · 2S_ρ(λ_r-λ_s)`
   `= ∑_{n≥1} ρⁿ (-i)(|F_n|²-|F_{-n}|²)` with
   `F_n = ∑_r a_r e^{2πinλ_r}` (the diagonal cancels in the sine).
   Hence its norm is at most `∑_{n≥1} ρⁿ(|F_n|²+|F_{-n}|²)`, which is
   `∑_{n∈ℤ} ρ^{|n|}|F_n|² - |F_0|² ≤ ∑_{r,s} |a_r||a_s| P_ρ(λ_r-λ_s)`
   where `P_ρ(θ) = (1-ρ²)/((1-ρ)²+4ρ sin²πθ)` is the Poisson kernel.
   At scale `1-ρ ≈ δ`, `P_ρ(θ) ≲ δ/θ²` off the diagonal and
   `P_ρ(0) ≲ 1/δ`, so Schur's test (Phase 132 `schur_bound`) with the
   bucket count gives row sums `≤ 4/δ`. The `δ/θ²` decay — absent for
   the unregularised kernel — is exactly what the regularisation buys.
2. *Remainder.* `|D_ρ(θ)| ≤ (1-ρ)²/(ρ|1-z|³) ≲ δ²/|θ|³`, again
   bucket-summable: row sums `≲ 1/δ`.

**Corollary.** Feeding `hilbert_cot_le` into the Phase 132 duality
argument, with the exact geometric-sum identity
`∑_{n≤N} zⁿ = (z-z^{N+1})/2 + (i/2)(z-z^{N+1})cot(πθ)`
(the `z^k·cot` forms are absorbed by twisting `b_r ↦ b_r e^{-2πikλ_r}`,
which preserves `∑|b_r|²`), gives the sharp additive Farey bound and

  `largeSieve_prim_sharp`:
  `∑_{q≤Q} ∑^*_χ ‖∑_{n≤N} a_nχ(n)‖² ≤ 8 (N+Q²) ∑_{n≤N}‖a_n‖²`,

with **no logarithm** (explicit constant `8`).
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- Jordan's inequality `2|θ| ≤ |sin(πτ)|` for `|θ| ≤ 1/2` (Phase 132 form). -/
theorem two_mul_abs_le_abs_sin_pi_mul {θ : ℝ} (hhalf : |θ| ≤ 1 / 2) :
    2 * |θ| ≤ |Real.sin (Real.pi * θ)| := by
  have h := Real.le_sin_mul (x := 2 * |θ|) (by positivity) (by linarith)
  have e1 : Real.pi / 2 * (2 * |θ|) = Real.pi * |θ| := by ring
  have e2 : Real.sin (Real.pi * |θ|) = |Real.sin (Real.pi * θ)| := by
    have hpi : |Real.pi * θ| ≤ Real.pi := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      have hpi2 : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
      nlinarith [hhalf, Real.pi_pos, abs_nonneg θ]
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi hpi, abs_mul, abs_of_pos Real.pi_pos, mul_comm]
  rw [e1, e2] at h
  exact h

/-- `‖1 - e^{2πiθ}‖ = 2|sin(πθ)|`. -/
theorem norm_one_sub_exp2pi (θ : ℝ) :
    ‖(1 : ℂ) - exp2pi θ‖ = 2 * |Real.sin (Real.pi * θ)| := by
  have hsq : ‖exp2pi θ - 1‖ ^ 2 = 4 * (Real.sin (Real.pi * θ)) ^ 2 := by
    have hre : (exp2pi θ).re = Real.cos (2 * Real.pi * θ) := by
      rw [exp2pi, Complex.exp_ofReal_mul_I_re]
    have him : (exp2pi θ).im = Real.sin (2 * Real.pi * θ) := by
      rw [exp2pi, Complex.exp_ofReal_mul_I_im]
    have hns : Complex.normSq (exp2pi θ - 1) =
        (Real.cos (2 * Real.pi * θ) - 1) ^ 2 + (Real.sin (2 * Real.pi * θ)) ^ 2 := by
      simp [Complex.normSq, hre, him]
      ring
    rw [← Complex.normSq_eq_norm_sq, hns]
    have hcos : Real.cos (2 * Real.pi * θ) = 1 - 2 * (Real.sin (Real.pi * θ)) ^ 2 := by
      have h2 : (2 * Real.pi * θ) = 2 * (Real.pi * θ) := by ring
      rw [h2, Real.cos_two_mul']
      have hsc0 := Real.sin_sq_add_cos_sq (Real.pi * θ)
      linarith [hsc0]
    rw [hcos]
    have hsin : (Real.sin (2 * Real.pi * θ)) ^ 2 =
        4 * (Real.sin (Real.pi * θ)) ^ 2 * (Real.cos (Real.pi * θ)) ^ 2 := by
      have h2 : (2 * Real.pi * θ) = 2 * (Real.pi * θ) := by ring
      rw [h2, Real.sin_two_mul]
      ring
    rw [hsin]
    have hsc : (Real.sin (Real.pi * θ)) ^ 2 + (Real.cos (Real.pi * θ)) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq _
    nlinarith [hsc]
  have hnorm : ‖(1 : ℂ) - exp2pi θ‖ = ‖exp2pi θ - 1‖ := by rw [norm_sub_rev]
  rw [hnorm]
  have hsq2 : ‖exp2pi θ - 1‖ ^ 2 = (2 * |Real.sin (Real.pi * θ)|) ^ 2 := by
    have habs : (2 * |Real.sin (Real.pi * θ)|) ^ 2 =
        4 * (Real.sin (Real.pi * θ)) ^ 2 := by
      rw [mul_pow, sq_abs]; ring
    rw [hsq, habs]
  have hsqrt := congrArg Real.sqrt hsq2
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt
  exact hsqrt

/-- `‖1 - ρe^{2πiθ}‖² = (1-ρ)² + ρ‖1-e^{2πiθ}‖²` for real `ρ`. -/
theorem normSq_one_sub_mul_exp2pi (ρ θ : ℝ) :
    ‖(1 : ℂ) - (ρ : ℂ) * exp2pi θ‖ ^ 2 =
      (1 - ρ) ^ 2 + ρ * ‖(1 : ℂ) - exp2pi θ‖ ^ 2 := by
  set z := exp2pi θ with hzdef
  have hz1 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := norm_exp2pi θ
    rw [← hzdef] at h
    have h2 : Complex.normSq z = 1 := by
      rw [Complex.normSq_eq_norm_sq, h]; norm_num
    simp [Complex.normSq] at h2 ⊢
    linarith [h2]
  have e1 : Complex.normSq (1 - (ρ : ℂ) * z) = (1 - ρ * z.re) ^ 2 + (ρ * z.im) ^ 2 := by
    simp [Complex.normSq]
    ring
  have e2 : ‖(1 : ℂ) - z‖ ^ 2 = (1 - z.re) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq]
    ring
  rw [← Complex.normSq_eq_norm_sq, e1, e2]
  linear_combination (ρ ^ 2 - ρ) * hz1

/-- `∑_{j≤M} 1/j² ≤ 2` (telescoping `1/j² ≤ 1/j - 1/(j+1)`). -/
theorem sum_inv_sq_Icc_le_two (M : ℕ) :
    ∑ j ∈ Finset.Icc 1 M, ((j : ℝ)⁻¹) ^ 2 ≤ 2 := by
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · subst hM0
    simp
  · have key : ∀ k : ℕ, 1 ≤ k →
        ∑ j ∈ Finset.Icc 1 k, ((j : ℝ)⁻¹) ^ 2 ≤ 2 - (k : ℝ)⁻¹ := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        norm_num
      | succ k hk ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
        have hstep : (((k + 1 : ℕ) : ℝ)⁻¹) ^ 2 ≤ (k : ℝ)⁻¹ - ((k : ℝ) + 1)⁻¹ := by
          have hcast : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
          rw [hcast, inv_pow]
          have hle : (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
            apply one_div_le_one_div_of_le (by positivity)
            nlinarith [hkpos]
          have heq : (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) =
              (k : ℝ)⁻¹ - ((k : ℝ) + 1)⁻¹ := by
            field_simp
            ring
          rw [← one_div]
          exact heq ▸ hle
        have hcast2 : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
        have htarget : (((k + 1 : ℕ) : ℝ)⁻¹) = ((k : ℝ) + 1)⁻¹ := by rw [hcast2]
        rw [htarget] at hstep ⊢
        linarith [ih, hstep]
    have h := key M hMpos
    have hnn : (0 : ℝ) ≤ (M : ℝ)⁻¹ := by positivity
    linarith [h, hnn]

/-- Cotangent kernel `cot(πθ)` (junk value `0` at poles). -/
noncomputable def cotPi (θ : ℝ) : ℝ :=
  Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ)

/-- Error in `cot(πθ) ≈ 1/(πθ)`: `E(θ) = cot(πθ) - 1/(πθ)`. -/
noncomputable def errCot (θ : ℝ) : ℝ :=
  cotPi θ - 1 / (Real.pi * θ)

theorem errCot_neg (θ : ℝ) : errCot (-θ) = -errCot θ := by
  unfold errCot cotPi
  rw [mul_neg, Real.cos_neg, Real.sin_neg]
  simp
  ring

/-- **Bounded error:** `|cot(πθ) - 1/(πθ)| ≤ 1` for `0 < |θ| ≤ 1/2`.
Elementary: with `x = πθ ∈ (0,π/2]`, `x ≤ tan x` gives `cot x ≤ 1/x`,
and `sin x ≤ x`, `cos x ≥ 1-x²/2 ≥ 1-x` give `cot x ≥ 1/x - 1`. -/
theorem abs_errCot_le_one_of_pos {θ : ℝ} (hpos : 0 < θ) (hθle : θ ≤ 1 / 2) :
    |errCot θ| ≤ 1 := by
  have hhalf : |θ| ≤ 1 / 2 := by rw [abs_of_pos hpos]; exact hθle
  -- positive case, `0 < θ ≤ 1/2`; set `x = πθ`
  set x : ℝ := Real.pi * θ with hxdef
  have hxpos : 0 < x := by positivity
  have hxle : x ≤ Real.pi / 2 := by
    rw [hxdef]
    have h := Real.pi_pos
    nlinarith [hθle, h]
  have hsinpos : 0 < Real.sin x := by
    apply Real.sin_pos_of_pos_of_lt_pi hxpos
    linarith [hxle, Real.pi_pos]
  have herr : errCot θ = Real.cos x / Real.sin x - 1 / x := by
    unfold errCot cotPi
    rw [← hxdef]
  rw [herr, abs_le]
  constructor
  · -- `-1 ≤ cot x - 1/x`, i.e. `cot x ≥ 1/x - 1`
    have hcosnn : 0 ≤ Real.cos x := by
      apply Real.cos_nonneg_of_mem_Icc
      constructor <;> linarith [hxpos, hxle, Real.pi_pos]
    by_cases hx1 : 1 ≤ x
    · have h1 : (1 : ℝ) / x - 1 ≤ 0 := by
        have hle1 : (1 : ℝ) / x ≤ 1 := by rwa [div_le_one hxpos]
        linarith [hle1]
      have h2 : (0 : ℝ) ≤ Real.cos x / Real.sin x := by positivity
      linarith [h1, h2]
    · have hx1' : x < 1 := lt_of_not_ge hx1
      have hsinle : Real.sin x ≤ x := Real.sin_le hxpos.le
      have hcosge : 1 - x ≤ Real.cos x := by
        have h := Real.one_sub_sq_div_two_le_cos (x := x)
        nlinarith [h, hxpos, hx1', sq_nonneg x]
      have hkey : (1 - x) * Real.sin x ≤ x * Real.cos x := by
        calc (1 - x) * Real.sin x ≤ (1 - x) * x := by
              apply mul_le_mul_of_nonneg_left hsinle (by linarith)
          _ = x * (1 - x) := by ring
          _ ≤ x * Real.cos x :=
              mul_le_mul_of_nonneg_left hcosge hxpos.le
      have hge : (1 - x) / x ≤ Real.cos x / Real.sin x := by
        rw [div_le_div_iff₀ hxpos hsinpos]
        calc (1 - x) * Real.sin x ≤ x * Real.cos x := hkey
          _ = Real.cos x * x := by ring
      have hId : (1 - x) / x = 1 / x - 1 := by field_simp
      linarith [hge, hId ▸ hge]
  · -- `cot x - 1/x ≤ 1`, in fact `≤ 0` for `x < π/2`; endpoint separately
    have hcosnn : 0 ≤ Real.cos x := by
      apply Real.cos_nonneg_of_mem_Icc
      constructor <;> linarith [hxpos, hxle, Real.pi_pos]
    have hcotnn : (0 : ℝ) ≤ Real.cos x / Real.sin x := by positivity
    rcases eq_or_lt_of_le hxle with hxeq | hxlt
    · -- `x = π/2`: `cot x = 0`, so `errCot = -1/x`, `|1/x| = 2/π ≤ 1`
      have hcos0 : Real.cos x = 0 := by
        rw [hxeq]; exact Real.cos_pi_div_two
      rw [hcos0]
      simp only [zero_div, zero_sub]
      have hxnn : (0 : ℝ) ≤ 1 / x := by positivity
      linarith [hxnn]
    · -- `x < π/2`: `x ≤ tan x` gives `cot x ≤ 1/x`
      have htan : x ≤ Real.tan x := Real.le_tan hxpos.le hxlt
      have hcospos : 0 < Real.cos x := by
        apply Real.cos_pos_of_mem_Ioo
        constructor <;> linarith [hxpos, hxlt, Real.pi_pos]
      have hkey : x * Real.cos x ≤ Real.sin x := by
        have h := mul_le_mul_of_nonneg_right htan hcospos.le
        rwa [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcospos.ne'] at h
      have hle : Real.cos x / Real.sin x ≤ 1 / x := by
        rw [div_le_div_iff₀ hsinpos hxpos]
        calc Real.cos x * x = x * Real.cos x := by ring
          _ ≤ Real.sin x := hkey
          _ = 1 * Real.sin x := by ring
      have hnn : (0 : ℝ) ≤ 1 / x := by positivity
      linarith [hle, hnn]

/-- **Bounded error:** `|cot(πθ) - 1/(πθ)| ≤ 1` for `0 < |θ| ≤ 1/2`. -/
theorem abs_errCot_le_one {θ : ℝ} (hθ0 : θ ≠ 0) (hhalf : |θ| ≤ 1 / 2) :
    |errCot θ| ≤ 1 := by
  rcases lt_or_gt_of_ne hθ0 with hneg | hpos
  · have h1 : errCot θ = -errCot (-θ) := by rw [errCot_neg, neg_neg]
    rw [h1, abs_neg]
    have hpos' : 0 < -θ := by linarith
    have hle' : -θ ≤ 1 / 2 := by
      have h := abs_le.mp hhalf; linarith [h.1]
    exact abs_errCot_le_one_of_pos hpos' hle'
  · have hle : θ ≤ 1 / 2 := by
      have h := abs_le.mp hhalf; linarith [h.2]
    exact abs_errCot_le_one_of_pos hpos hle

/-- **Circle cardinality:** `δ`-spaced points in `[0,1)` number at most
`3/(2δ)` (for `δ ≤ 1/2`), by injecting `r ↦ ⌊λ_r/δ⌋`. -/
theorem card_le_of_spaced_circle {ι : Type*} (P : Finset ι) (lam : ι → ℝ) {δ : ℝ}
    (hδpos : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (hlam : ∀ r ∈ P, 0 ≤ lam r ∧ lam r < 1)
    (hsp : ∀ r ∈ P, ∀ s ∈ P, r ≠ s → δ ≤ circDist (lam r) (lam s)) :
    (P.card : ℝ) ≤ 3 / (2 * δ) := by
  set f : ι → ℕ := fun r => ⌊lam r / δ⌋₊ with hfdef
  set N : ℕ := ⌊1 / δ⌋₊ with hNdef
  have hmaps : ∀ r ∈ P, f r ∈ Finset.range (N + 1) := by
    intro r hr
    have hrlam := hlam r hr
    simp only [Finset.mem_range]
    have h1 : lam r / δ ≤ 1 / δ := by
      apply div_le_div_of_nonneg_right hrlam.2.le hδpos.le
    have h2 : f r ≤ N := Nat.floor_mono h1
    omega
  have hinj : Set.InjOn f P := by
    intro r hr s hs hfs
    by_contra hne
    have hrP : r ∈ P := hr
    have hsP : s ∈ P := hs
    have hrlam := hlam r hrP
    have hslam := hlam s hsP
    set j := f r with hjdef
    have hrge : (j : ℝ) ≤ lam r / δ :=
      Nat.floor_le (div_nonneg hrlam.1 hδpos.le)
    have hrlt : lam r / δ < (j : ℝ) + 1 :=
      Nat.lt_floor_add_one (lam r / δ)
    have hsge : (j : ℝ) ≤ lam s / δ := by
      have h : (f s : ℝ) ≤ lam s / δ :=
        Nat.floor_le (div_nonneg hslam.1 hδpos.le)
      rw [← hfs] at h
      exact h
    have hslt : lam s / δ < (j : ℝ) + 1 := by
      have h : lam s / δ < ((⌊lam s / δ⌋₊ : ℕ) : ℝ) + 1 :=
        Nat.lt_floor_add_one (lam s / δ)
      have hfs' : ⌊lam s / δ⌋₊ = j := hfs.symm
      rw [hfs'] at h
      exact h
    have hlt : |lam r - lam s| < δ := by
      have hdiff : |(lam r / δ) - (lam s / δ)| < 1 := by
        rw [abs_lt]; constructor <;> linarith [hrge, hrlt, hsge, hslt]
      have heq : (lam r / δ) - (lam s / δ) = (lam r - lam s) / δ := by ring
      rw [heq, abs_div, abs_of_pos hδpos, div_lt_iff₀ hδpos] at hdiff
      simpa using hdiff
    have hsp' : δ ≤ circDist (lam r) (lam s) := hsp r hrP s hsP hne
    have hcdle : circDist (lam r) (lam s) ≤ |lam r - lam s| := by
      unfold circDist; exact min_le_left _ _
    linarith [hlt, hsp', hcdle]
  have hcard : P.card ≤ N + 1 := by
    have h := Finset.card_le_card_of_injOn f hmaps hinj
    simpa using h
  have hNle : (N : ℝ) ≤ 1 / δ := by
    rw [hNdef]
    exact Nat.floor_le (by positivity)
  have hδhalf' : (1 : ℝ) ≤ 1 / (2 * δ) := by
    rw [one_le_div (by positivity : (0 : ℝ) < 2 * δ)]
    linarith [hδhalf]
  have hcardℝ : (P.card : ℝ) ≤ 1 / δ + 1 := by
    have h1 : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    have h2 : (P.card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    linarith [h2, h1 ▸ h2, hNle]
  have heq : 3 / (2 * δ) = 1 / δ + 1 / (2 * δ) := by
    field_simp
    ring
  rw [heq]
  linarith [hcardℝ, hδhalf']

/-- **Generic bucket bound.** For `δ`-spaced points in `[0,1)`, a radially
antitone weight `φ` (on `(0,1/2]`, nonnegative on `(0,∞)`) row-sums to at
most `2∑_{j≤M} φ(jδ)`: at most one point per side in each shell
`[jδ,(j+1)δ)`. This generalises Phase 132's `sum_hilbertWeight_le`. -/
theorem sum_bucket_le {ι : Type*} (P : Finset ι) (lam : ι → ℝ) {δ : ℝ}
    (hδpos : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (hlam : ∀ r ∈ P, 0 ≤ lam r ∧ lam r < 1)
    (hsp : ∀ r ∈ P, ∀ s ∈ P, r ≠ s → δ ≤ circDist (lam r) (lam s))
    {φ : ℝ → ℝ}
    (hφanti : ∀ {x y : ℝ}, 0 < x → x ≤ y → y ≤ 1 / 2 → φ y ≤ φ x)
    (hφnn : ∀ t : ℝ, 0 < t → 0 ≤ φ t)
    {M : ℕ} (hM : 1 / (2 * δ) ≤ (M : ℝ)) {r : ι} (hr : r ∈ P) :
    ∑ s ∈ P.erase r, φ (|circDisp (lam s) (lam r)|) ≤
      2 * ∑ j ∈ Finset.Icc 1 M, φ ((j : ℝ) * δ) := by
  have hrlam := hlam r hr
  set bucket : ι → Bool × ℕ := fun s =>
    (decide (0 ≤ circDisp (lam s) (lam r)), ⌊|circDisp (lam s) (lam r)| / δ⌋₊) with hbucket
  set g : Bool × ℕ → ℝ := fun p => φ ((p.2 : ℝ) * δ) with hg
  have hterm : ∀ s ∈ P.erase r, φ (|circDisp (lam s) (lam r)|) ≤ g (bucket s) := by
    intro s hs
    obtain ⟨hsr, hsP⟩ := Finset.mem_erase.mp hs
    have hslam := hlam s hsP
    set u := circDisp (lam s) (lam r) with hu
    have hsp' : δ ≤ circDist (lam s) (lam r) := hsp s hsP r hr hsr
    have habs_eq : |u| = circDist (lam s) (lam r) :=
      abs_circDisp_eq_circDist hslam.1 hslam.2 hrlam.1 hrlam.2
    have hge : δ ≤ |u| := by rw [habs_eq]; exact hsp'
    set j := ⌊|u| / δ⌋₊ with hj
    have hjle : (j : ℝ) * δ ≤ |u| := by
      have h1 : (j : ℝ) ≤ |u| / δ := Nat.floor_le (div_nonneg (abs_nonneg u) hδpos.le)
      have h2 := (le_div_iff₀ hδpos).mp h1
      linarith [h2]
    have hj1 : 1 ≤ j := by
      rw [hj, Nat.le_floor_iff (div_nonneg (abs_nonneg u) hδpos.le)]
      have h1 : (1 : ℝ) ≤ |u| / δ := (le_div_iff₀ hδpos).mpr (by linarith [hge])
      exact_mod_cast h1
    have hjpos : (0 : ℝ) < (j : ℝ) * δ := by
      have : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
      positivity
    have hhalf : |u| ≤ 1 / 2 :=
      abs_circDisp_le_half hslam.1 hslam.2 hrlam.1 hrlam.2
    have hle := hφanti hjpos hjle hhalf
    simpa [hg, hbucket, hj, hu] using hle
  have hinj : ∀ s ∈ P.erase r, ∀ t ∈ P.erase r, bucket s = bucket t → s = t := by
    intro s hs t ht hEq
    obtain ⟨hsr, hsP⟩ := Finset.mem_erase.mp hs
    obtain ⟨htr, htP⟩ := Finset.mem_erase.mp ht
    by_contra hst
    have hslam := hlam s hsP
    have htlam := hlam t htP
    set u := circDisp (lam s) (lam r) with hu
    set v := circDisp (lam t) (lam r) with hv
    have hsign : (decide (0 ≤ u) = decide (0 ≤ v)) := by
      have h := congrArg Prod.fst hEq
      simpa [hbucket, hu, hv] using h
    have hj : ⌊|u| / δ⌋₊ = ⌊|v| / δ⌋₊ := by
      have h := congrArg Prod.snd hEq
      simpa [hbucket, hu, hv] using h
    set j := ⌊|u| / δ⌋₊ with hjdef
    have hub : (j : ℝ) * δ ≤ |u| ∧ |u| < ((j : ℝ) + 1) * δ := by
      constructor
      · have h1 : (j : ℝ) ≤ |u| / δ := Nat.floor_le (div_nonneg (abs_nonneg u) hδpos.le)
        have h2 := (le_div_iff₀ hδpos).mp h1
        linarith [h2]
      · have h1 : |u| / δ < (j : ℝ) + 1 := by
          have h := Nat.lt_floor_add_one (|u| / δ)
          rw [← hjdef] at h
          exact_mod_cast h
        have h2 := (div_lt_iff₀ hδpos).mp h1
        linarith [h2]
    have hvb : (j : ℝ) * δ ≤ |v| ∧ |v| < ((j : ℝ) + 1) * δ := by
      have hjv : ⌊|v| / δ⌋₊ = j := hj.symm
      constructor
      · have h1 : (j : ℝ) ≤ |v| / δ := by
          rw [← hjv]
          exact Nat.floor_le (div_nonneg (abs_nonneg v) hδpos.le)
        have h2 := (le_div_iff₀ hδpos).mp h1
        linarith [h2]
      · have h1 : |v| / δ < (j : ℝ) + 1 := by
          have hh := Nat.lt_floor_add_one (|v| / δ)
          rw [hjv] at hh
          exact_mod_cast hh
        have h2 := (div_lt_iff₀ hδpos).mp h1
        linarith [h2]
    have hsign_iff : (0 ≤ u) ↔ (0 ≤ v) := by
      simpa [decide_eq_decide] using hsign
    have habs_sub : |u - v| = |(|u| - |v|)| := by
      by_cases hu0 : 0 ≤ u
      · have hv0 : 0 ≤ v := hsign_iff.mp hu0
        rw [abs_of_nonneg hu0, abs_of_nonneg hv0]
      · have hu0' : u < 0 := lt_of_not_ge hu0
        have hv0 : v < 0 := by
          by_contra hv'
          have hv0nn : 0 ≤ v := le_of_not_gt hv'
          exact hu0 (hsign_iff.mpr hv0nn)
        have hau : |u| = -u := abs_of_neg hu0'
        have hav : |v| = -v := abs_of_neg hv0
        have e : u - v = -(|u| - |v|) := by rw [hau, hav]; ring
        rw [e, abs_neg]
    have hlt : |u - v| < δ := by
      rw [habs_sub, abs_lt]
      constructor <;> linarith [hub.1, hub.2, hvb.1, hvb.2]
    have hlt2 : |u - v| < 1 / 2 := lt_of_lt_of_le hlt hδhalf
    have hcd := circDisp_sub_eq hslam.1 hslam.2 htlam.1 htlam.2 hlt2
    rw [← hu, ← hv] at hcd
    have hcirc : circDist (lam s) (lam t) = |u - v| := by
      rw [← abs_circDisp_eq_circDist hslam.1 hslam.2 htlam.1 htlam.2, hcd]
    have hsp' : δ ≤ circDist (lam s) (lam t) := hsp s hsP t htP hst
    linarith [hlt, hcirc ▸ hsp']
  have himage_sub : (P.erase r).image bucket ⊆ Finset.univ ×ˢ Finset.Icc 1 M := by
    intro y hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hsr, hsP⟩ := Finset.mem_erase.mp hs
    have hslam := hlam s hsP
    set u := circDisp (lam s) (lam r) with hu
    have hsp' : δ ≤ circDist (lam s) (lam r) := hsp s hsP r hr hsr
    have habs_eq : |u| = circDist (lam s) (lam r) :=
      abs_circDisp_eq_circDist hslam.1 hslam.2 hrlam.1 hrlam.2
    have hge : δ ≤ |u| := by rw [habs_eq]; exact hsp'
    have hj1 : 1 ≤ ⌊|u| / δ⌋₊ := by
      rw [Nat.le_floor_iff (div_nonneg (abs_nonneg u) hδpos.le)]
      have h1 : (1 : ℝ) ≤ |u| / δ := (le_div_iff₀ hδpos).mpr (by linarith [hge])
      exact_mod_cast h1
    have hjM : ⌊|u| / δ⌋₊ ≤ M := by
      have h1 : (⌊|u| / δ⌋₊ : ℝ) ≤ |u| / δ :=
        Nat.floor_le (div_nonneg (abs_nonneg u) hδpos.le)
      have h2 : |u| / δ ≤ (1 / 2 : ℝ) / δ :=
        div_le_div_of_nonneg_right
          (abs_circDisp_le_half hslam.1 hslam.2 hrlam.1 hrlam.2) hδpos.le
      have h3 : (1 / 2 : ℝ) / δ = 1 / (2 * δ) := by rw [div_div]
      have h4 : (⌊|u| / δ⌋₊ : ℝ) ≤ (M : ℝ) := by linarith [h1, h2, hM]
      exact_mod_cast h4
    simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
    exact ⟨hj1, hjM⟩
  have htarget : (∑ y ∈ Finset.univ ×ˢ Finset.Icc 1 M, g y) =
      2 * ∑ j ∈ Finset.Icc 1 M, φ ((j : ℝ) * δ) := by
    calc (∑ y ∈ Finset.univ ×ˢ Finset.Icc 1 M, g y)
        = ∑ j ∈ Finset.Icc 1 M, ∑ _b : Bool, φ ((j : ℝ) * δ) := by
          rw [Finset.sum_product, Finset.sum_comm]
      _ = ∑ j ∈ Finset.Icc 1 M, 2 * φ ((j : ℝ) * δ) := by
          apply Finset.sum_congr rfl
          intro j _
          simp [Finset.sum_const]
      _ = 2 * ∑ j ∈ Finset.Icc 1 M, φ ((j : ℝ) * δ) := by
          rw [Finset.mul_sum]
  calc ∑ s ∈ P.erase r, φ (|circDisp (lam s) (lam r)|)
      ≤ ∑ s ∈ P.erase r, g (bucket s) := Finset.sum_le_sum hterm
    _ = ∑ y ∈ (P.erase r).image bucket, g y := (Finset.sum_image hinj).symm
    _ ≤ ∑ y ∈ Finset.univ ×ˢ Finset.Icc 1 M, g y := by
        apply Finset.sum_le_sum_of_subset_of_nonneg himage_sub
        intro y hy _
        obtain ⟨-, hy2⟩ := Finset.mem_product.mp hy
        obtain ⟨hj1, -⟩ := Finset.mem_Icc.mp hy2
        have hjpos : (0 : ℝ) < (y.2 : ℝ) * δ := by
          have hpos : (0 : ℝ) < (y.2 : ℝ) := by exact_mod_cast hj1
          positivity
        simp only [hg]
        exact hφnn _ hjpos
    _ = 2 * ∑ j ∈ Finset.Icc 1 M, φ ((j : ℝ) * δ) := htarget

/-- **Schur bilinear bound.** If the (real) weight `‖K r s‖` is symmetric
with row sums `≤ RB`, then `‖∑_{r,s} a_r conj(a_s) K_{rs}‖ ≤ RB ∑‖a_r‖²`,
via AM–GM and Phase 132's `schur_bound`. -/
theorem norm_bilin_le {ι : Type*} (P : Finset ι) (K : ι → ι → ℂ)
    (hKsym : ∀ r ∈ P, ∀ s ∈ P, ‖K r s‖ = ‖K s r‖) {RB : ℝ}
    (hrow : ∀ r ∈ P, ∑ s ∈ P, ‖K r s‖ ≤ RB) (a : ι → ℂ) :
    ‖∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) * K r s‖ ≤
      RB * ∑ r ∈ P, ‖a r‖ ^ 2 := by
  have htri : ‖∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) * K r s‖ ≤
      ∑ r ∈ P, ∑ s ∈ P, ‖a r‖ * ‖a s‖ * ‖K r s‖ := by
    calc ‖∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) * K r s‖
        ≤ ∑ r ∈ P, ‖∑ s ∈ P, a r * (starRingEnd ℂ) (a s) * K r s‖ :=
          norm_sum_le _ _
      _ ≤ ∑ r ∈ P, ∑ s ∈ P, ‖a r * (starRingEnd ℂ) (a s) * K r s‖ :=
          Finset.sum_le_sum fun r _ => norm_sum_le _ _
      _ = ∑ r ∈ P, ∑ s ∈ P, ‖a r‖ * ‖a s‖ * ‖K r s‖ := by
          apply Finset.sum_congr rfl
          intro r _
          apply Finset.sum_congr rfl
          intro s _
          simp only [norm_mul, Complex.norm_conj]
  have hamgm : ∀ r ∈ P, ∀ s ∈ P, ‖a r‖ * ‖a s‖ * ‖K r s‖ ≤
      ((‖a r‖ ^ 2 + ‖a s‖ ^ 2) / 2) * ‖K r s‖ := by
    intro r _ s _
    have h2 : ‖a r‖ * ‖a s‖ ≤ (‖a r‖ ^ 2 + ‖a s‖ ^ 2) / 2 := by
      have h := two_mul_le_add_sq ‖a r‖ ‖a s‖
      linarith [h]
    have hnn : (0 : ℝ) ≤ ‖K r s‖ := norm_nonneg _
    calc ‖a r‖ * ‖a s‖ * ‖K r s‖ = (‖a r‖ * ‖a s‖) * ‖K r s‖ := by ring
      _ ≤ ((‖a r‖ ^ 2 + ‖a s‖ ^ 2) / 2) * ‖K r s‖ :=
          mul_le_mul_of_nonneg_right h2 hnn
  have hschur := schur_bound P (fun r s => ‖K r s‖) hKsym hrow a
  calc ‖∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) * K r s‖
      ≤ ∑ r ∈ P, ∑ s ∈ P, ‖a r‖ * ‖a s‖ * ‖K r s‖ := htri
    _ ≤ ∑ r ∈ P, ∑ s ∈ P, ((‖a r‖ ^ 2 + ‖a s‖ ^ 2) / 2) * ‖K r s‖ :=
        Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun s hs => hamgm r hr s hs
    _ ≤ RB * ∑ r ∈ P, ‖a r‖ ^ 2 := hschur

/-- Abel parameter `ρ = 1/(1+δ)` at spacing scale `δ`. -/
noncomputable def rhoOf (δ : ℝ) : ℝ := 1 / (1 + δ)

theorem rhoOf_pos {δ : ℝ} (hδ : 0 < δ) : 0 < rhoOf δ := by
  unfold rhoOf; positivity

theorem rhoOf_lt_one {δ : ℝ} (hδ : 0 < δ) : rhoOf δ < 1 := by
  unfold rhoOf
  rw [div_lt_one (by linarith)]
  linarith

theorem one_sub_rhoOf {δ : ℝ} (hδ : 0 < δ) : 1 - rhoOf δ = δ / (1 + δ) := by
  unfold rhoOf
  field_simp
  ring

theorem rhoOf_ge_half {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    (1 : ℝ) / 2 ≤ rhoOf δ := by
  unfold rhoOf
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 + δ)]
  linarith [hδhalf]

theorem one_sub_rhoOf_le {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    1 - rhoOf δ ≤ δ := by
  rw [one_sub_rhoOf hδ]
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + δ)]
  nlinarith [hδ]

theorem two_thirds_le_one_sub_rhoOf {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    2 * δ / 3 ≤ 1 - rhoOf δ := by
  rw [one_sub_rhoOf hδ]
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) (by linarith : (0 : ℝ) < 1 + δ)]
  nlinarith [hδ, hδhalf]

theorem one_sub_rhoOf_sq_le {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    1 - (rhoOf δ) ^ 2 ≤ 2 * δ := by
  have h1 : 1 - (rhoOf δ) ^ 2 = (1 - rhoOf δ) * (1 + rhoOf δ) := by ring
  have hle := one_sub_rhoOf_le hδ hδhalf
  have hρ1 : rhoOf δ ≤ 1 := (rhoOf_lt_one hδ).le
  have hnn : (0 : ℝ) ≤ 1 - rhoOf δ := by
    have := rhoOf_lt_one hδ; linarith
  rw [h1]
  calc (1 - rhoOf δ) * (1 + rhoOf δ) ≤ δ * 2 := by
        apply mul_le_mul hle (by linarith [hρ1]) (by linarith [hnn]) hδ.le
    _ = 2 * δ := by ring

/-- Real part of `e^{2πiθ}`. -/
theorem exp2pi_re (θ : ℝ) : (exp2pi θ).re = Real.cos (2 * Real.pi * θ) := by
  rw [exp2pi, Complex.exp_ofReal_mul_I_re]

/-- Imaginary part of `e^{2πiθ}`. -/
theorem exp2pi_im (θ : ℝ) : (exp2pi θ).im = Real.sin (2 * Real.pi * θ) := by
  rw [exp2pi, Complex.exp_ofReal_mul_I_im]

/-- `e^{-2πiθ} = (e^{2πiθ})⁻¹`. -/
theorem exp2pi_neg_eq_inv (θ : ℝ) : exp2pi (-θ) = (exp2pi θ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← exp2pi_add]
  simp [exp2pi]

/-- Regularised sine kernel `S_ρ(θ) = Im(ρz/(1-ρz))`, `z = e^{2πiθ}`. -/
noncomputable def sRho (ρ θ : ℝ) : ℝ :=
  (((ρ : ℂ) * exp2pi θ) / (1 - (ρ : ℂ) * exp2pi θ)).im

/-- Remainder kernel `D_ρ(θ) = (1/2)cot(πθ) - S_ρ(θ)`. -/
noncomputable def dRho (ρ θ : ℝ) : ℝ :=
  cotPi θ / 2 - sRho ρ θ

theorem cotPi_zero : cotPi 0 = 0 := by
  simp [cotPi]

theorem sRho_zero (ρ : ℝ) : sRho ρ 0 = 0 := by
  unfold sRho
  have e : exp2pi 0 = 1 := by simp [exp2pi]
  rw [e, mul_one]
  simp only [← Complex.ofReal_sub, ← Complex.ofReal_one, ← Complex.ofReal_div,
    Complex.ofReal_im]

theorem dRho_zero (ρ : ℝ) : dRho ρ 0 = 0 := by
  unfold dRho
  rw [cotPi_zero, sRho_zero]
  norm_num

theorem cotPi_neg (θ : ℝ) : cotPi (-θ) = -cotPi θ := by
  unfold cotPi
  rw [mul_neg, Real.cos_neg, Real.sin_neg]
  ring

theorem sRho_neg (ρ θ : ℝ) : sRho ρ (-θ) = -sRho ρ θ := by
  unfold sRho
  have hconj : exp2pi (-θ) = (starRingEnd ℂ) (exp2pi θ) := (conj_exp2pi θ).symm
  rw [hconj]
  have hst : ∀ w : ℂ, ((starRingEnd ℂ) w).im = -w.im := fun w => Complex.conj_im w
  have heq : ((ρ : ℂ) * (starRingEnd ℂ) (exp2pi θ)) /
        (1 - (ρ : ℂ) * (starRingEnd ℂ) (exp2pi θ)) =
      (starRingEnd ℂ) (((ρ : ℂ) * exp2pi θ) / (1 - (ρ : ℂ) * exp2pi θ)) := by
    simp only [map_div₀, map_mul, map_sub, map_one, Complex.conj_ofReal]
  rw [heq, hst]

theorem dRho_neg (ρ θ : ℝ) : dRho ρ (-θ) = -dRho ρ θ := by
  unfold dRho
  rw [cotPi_neg, sRho_neg]
  ring

/-- `circDisp` is antisymmetric. -/
theorem circDisp_comm_neg (x y : ℝ) : circDisp y x = -circDisp x y := by
  unfold circDisp
  split_ifs with h1 h2 h3 h4 <;> linarith

/-- Complex form of `cot(πθ)`: `(cotPi θ : ℂ) = i(z+1)/(z-1)`, `z=e^{2πiθ}`. -/
theorem cotPi_cast {θ : ℝ} (hz1 : exp2pi θ ≠ 1) :
    ((cotPi θ : ℝ) : ℂ) =
      Complex.I * (exp2pi θ + 1) / (exp2pi θ - 1) := by
  set z := exp2pi θ with hzdef
  have hcot : ((cotPi θ : ℝ) : ℂ) = (z + 1) / (Complex.I * (1 - z)) := by
    have h := Complex.cot_pi_eq_exp_ratio (θ : ℂ)
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) = z := by
      rw [hzdef, exp2pi]
      congr 1
      push_cast
      ring
    rw [hexp] at h
    have hcast : ((cotPi θ : ℝ) : ℂ) =
        Complex.cot (Real.pi * (θ : ℂ)) := by
      have e : (((Real.pi * θ : ℝ)) : ℂ) = Real.pi * (θ : ℂ) := by
        push_cast
        ring
      unfold cotPi Complex.cot
      rw [Complex.ofReal_div, Complex.ofReal_cos, Complex.ofReal_sin, e]
    rw [hcast, h]
  rw [hcot]
  have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (fun h => hz1 h.symm)
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  field_simp
  simp only [pow_two, Complex.I_mul_I]
  ring

/-- Complex form of `2·S_ρ(θ)`. -/
theorem two_sRho_cast (ρ θ : ℝ) :
    ((2 * sRho ρ θ : ℝ) : ℂ) =
      -Complex.I * (((ρ : ℂ) * exp2pi θ) / (1 - (ρ : ℂ) * exp2pi θ) -
        (ρ : ℂ) / (exp2pi θ - (ρ : ℂ))) := by
  set z := exp2pi θ with hzdef
  set w : ℂ := ((ρ : ℂ) * z) / (1 - (ρ : ℂ) * z) with hwdef
  have hz0 : z ≠ 0 := by
    have h := norm_exp2pi θ
    rw [← hzdef] at h
    exact fun hz => by rw [hz] at h; simp at h
  have hconjz : (starRingEnd ℂ) z = z⁻¹ := by
    rw [hzdef, ← exp2pi_neg_eq_inv, conj_exp2pi]
  have hconjw : (starRingEnd ℂ) w = (ρ : ℂ) / (z - (ρ : ℂ)) := by
    rw [hwdef]
    simp only [map_div₀, map_mul, map_sub, map_one, Complex.conj_ofReal, hconjz]
    field_simp
  have him : ((sRho ρ θ : ℝ) : ℂ) = (w - (starRingEnd ℂ) w) / (2 * Complex.I) := by
    unfold sRho
    exact Complex.im_eq_sub_conj (z := w)
  calc ((2 * sRho ρ θ : ℝ) : ℂ) = 2 * ((sRho ρ θ : ℝ) : ℂ) := by push_cast; ring
    _ = -Complex.I * (w - (ρ : ℂ) / (z - (ρ : ℂ))) := by
        rw [him, hconjw, ← mul_div_assoc,
          mul_div_mul_left _ _ (two_ne_zero : (2 : ℂ) ≠ 0), Complex.div_I]
        ring

/-- Rational identity for the remainder: `2·D_ρ(θ)` in closed form. -/
theorem two_dRho_cast {ρ θ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hz1 : exp2pi θ ≠ 1) :
    ((2 * dRho ρ θ : ℝ) : ℂ) =
      Complex.I * (exp2pi θ * ((1 - (ρ : ℂ)) ^ 2) * (exp2pi θ + 1) /
        ((exp2pi θ - (ρ : ℂ)) * (exp2pi θ - 1) * (1 - (ρ : ℂ) * exp2pi θ))) := by
  set z := exp2pi θ with hzdef
  have hnormz : ‖z‖ = 1 := by rw [hzdef]; exact norm_exp2pi θ
  have hρz_norm : ‖(ρ : ℂ) * z‖ = ρ := by
    rw [norm_mul, hnormz, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hρ0]
  have h1ρz : (1 : ℂ) - (ρ : ℂ) * z ≠ 0 := by
    intro h
    have h2 : ‖(1 : ℂ) - (ρ : ℂ) * z‖ = 0 := by rw [h]; simp
    have h3 : (1 : ℂ) = (ρ : ℂ) * z := sub_eq_zero.mp h
    have h4 : ‖(1 : ℂ)‖ = ‖(ρ : ℂ) * z‖ := by rw [h3]
    rw [hρz_norm] at h4
    simp at h4
    linarith [hρ1, h4.le]
  have hzρ : z - (ρ : ℂ) ≠ 0 := by
    intro h
    have h3 : z = (ρ : ℂ) := sub_eq_zero.mp h
    have h4 : ‖z‖ = ‖(ρ : ℂ)‖ := by rw [h3]
    rw [hnormz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0] at h4
    linarith [hρ1, h4.le]
  have hρz1 : (ρ : ℂ) * z - 1 ≠ 0 := sub_ne_zero.mpr (fun h => h1ρz (by
    have : (1 : ℂ) - (ρ : ℂ) * z = 0 := by rw [← h]; ring
    exact this))
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hcast : ((2 * dRho ρ θ : ℝ) : ℂ) =
      ((cotPi θ : ℝ) : ℂ) - ((2 * sRho ρ θ : ℝ) : ℂ) := by
    unfold dRho
    push_cast
    ring
  rw [hcast, cotPi_cast hz1, two_sRho_cast, ← hzdef]
  have h1ρz' : (1 : ℂ) - z * (ρ : ℂ) ≠ 0 := by
    rw [mul_comm]; exact h1ρz
  field

/-- **Remainder bound:** `|D_ρ(θ)| ≤ (1-ρ)²/(ρ·(2|sin πθ|)³)`. -/
theorem abs_dRho_le {ρ θ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hθ0 : θ ≠ 0) (hhalf : |θ| ≤ 1 / 2) :
    |dRho ρ θ| ≤ (1 - ρ) ^ 2 / (ρ * (2 * |Real.sin (Real.pi * θ)|) ^ 3) := by
  set z := exp2pi θ with hzdef
  have hnormz : ‖z‖ = 1 := by rw [hzdef]; exact norm_exp2pi θ
  have hz1 : z ≠ 1 := by
    have h := four_mul_abs_le_norm_exp2pi_sub_one hhalf
    rw [← hzdef] at h
    have hpos : (0 : ℝ) < 4 * |θ| := by
      have : 0 < |θ| := abs_pos.mpr hθ0
      positivity
    intro hz
    rw [hz] at h
    simp at h
    linarith
  have hzre : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h2 : Complex.normSq z = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnormz]; norm_num
    simp [Complex.normSq] at h2 ⊢
    linarith [h2]
  have hnorm1z : ‖(1 : ℂ) - z‖ = 2 * |Real.sin (Real.pi * θ)| := by
    rw [hzdef]; exact norm_one_sub_exp2pi θ
  have hnorm1zpos : 0 < ‖(1 : ℂ) - z‖ := by
    rw [hnorm1z]
    have hsin := two_mul_abs_le_abs_sin_pi_mul hhalf
    have hθp : 0 < |θ| := abs_pos.mpr hθ0
    linarith [hsin, hθp]
  -- `‖z-ρ‖² = ‖1-ρz‖²`
  have hsub_eq : ‖z - (ρ : ℂ)‖ ^ 2 = ‖(1 : ℂ) - (ρ : ℂ) * z‖ ^ 2 := by
    have e1 : ‖z - (ρ : ℂ)‖ ^ 2 = (z.re - ρ) ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq]
      ring
    have e2 : ‖(1 : ℂ) - (ρ : ℂ) * z‖ ^ 2 =
        (1 - ρ * z.re) ^ 2 + (ρ * z.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq]
      ring
    rw [e1, e2]
    linear_combination (1 - ρ ^ 2) * hzre
  have hden_eq : ‖(1 : ℂ) - (ρ : ℂ) * z‖ ^ 2 =
      (1 - ρ) ^ 2 + ρ * ‖(1 : ℂ) - z‖ ^ 2 := by
    rw [hzdef]
    exact normSq_one_sub_mul_exp2pi ρ θ
  have hDge : ρ * ‖(1 : ℂ) - z‖ ^ 3 ≤
      ‖z - (ρ : ℂ)‖ * ‖z - 1‖ * ‖(ρ : ℂ) * z - 1‖ := by
    have h1 : ‖z - 1‖ = ‖(1 : ℂ) - z‖ := by rw [norm_sub_rev]
    have h2 : ‖(ρ : ℂ) * z - 1‖ = ‖(1 : ℂ) - (ρ : ℂ) * z‖ := by rw [norm_sub_rev]
    have h3 : ‖z - (ρ : ℂ)‖ * ‖(ρ : ℂ) * z - 1‖ =
        (1 - ρ) ^ 2 + ρ * ‖(1 : ℂ) - z‖ ^ 2 := by
      have hsq : ‖z - (ρ : ℂ)‖ ^ 2 = (1 - ρ) ^ 2 + ρ * ‖(1 : ℂ) - z‖ ^ 2 := by
        rw [hsub_eq, hden_eq]
      have hnn1 : 0 ≤ ‖z - (ρ : ℂ)‖ := norm_nonneg _
      have hnn2 : 0 ≤ ‖(1 : ℂ) - (ρ : ℂ) * z‖ := norm_nonneg _
      have heqnorm : ‖z - (ρ : ℂ)‖ = ‖(1 : ℂ) - (ρ : ℂ) * z‖ := by
        have habs2 : |‖z - (ρ : ℂ)‖| = |‖(1 : ℂ) - (ρ : ℂ) * z‖| :=
          (sq_eq_sq_iff_abs_eq_abs _ _).mp hsub_eq
        rwa [abs_of_nonneg hnn1, abs_of_nonneg hnn2] at habs2
      rw [heqnorm, h2]
      have : ‖(1 : ℂ) - (ρ : ℂ) * z‖ * ‖(1 : ℂ) - (ρ : ℂ) * z‖ =
          ‖(1 : ℂ) - (ρ : ℂ) * z‖ ^ 2 := by ring
      rw [this, hden_eq]
    calc ρ * ‖(1 : ℂ) - z‖ ^ 3 = ‖(1 : ℂ) - z‖ * (ρ * ‖(1 : ℂ) - z‖ ^ 2) := by ring
      _ ≤ ‖(1 : ℂ) - z‖ * ((1 - ρ) ^ 2 + ρ * ‖(1 : ℂ) - z‖ ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hnorm1zpos.le
          have : (0 : ℝ) ≤ (1 - ρ) ^ 2 := by positivity
          linarith [this]
      _ = ‖z - (ρ : ℂ)‖ * ‖z - 1‖ * ‖(ρ : ℂ) * z - 1‖ := by
          rw [← h3, h1]; ring
  have hDpos : 0 < ‖z - (ρ : ℂ)‖ * ‖z - 1‖ * ‖(ρ : ℂ) * z - 1‖ := by
    have h1 : (0 : ℝ) < ρ * ‖(1 : ℂ) - z‖ ^ 3 := by positivity
    linarith [hDge, h1]
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hcast := two_dRho_cast hρ0.le hρ1 hz1
  rw [← hzdef] at hcast
  have habs2 : |dRho ρ θ| = (1 / 2) * ‖((2 * dRho ρ θ : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have : |(2 : ℝ) * dRho ρ θ| = 2 * |dRho ρ θ| := by
      rw [abs_mul]; norm_num
    linarith [this]
  rw [habs2, hcast]
  have hnormX : ‖Complex.I * (z * ((1 - (ρ : ℂ)) ^ 2) * (z + 1) /
        ((z - (ρ : ℂ)) * (z - 1) * (1 - (ρ : ℂ) * z)))‖ ≤
      (1 - ρ) ^ 2 * 2 / (ρ * ‖(1 : ℂ) - z‖ ^ 3) := by
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_I, one_mul,
      hnormz]
    rw [show ‖(1 : ℂ) - (ρ : ℂ) * z‖ = ‖(ρ : ℂ) * z - 1‖ from norm_sub_rev _ _]
    have h1ρ : ‖(1 : ℂ) - (ρ : ℂ)‖ = 1 - ρ := by
      have e : (1 : ℂ) - (ρ : ℂ) = ((1 - ρ : ℝ) : ℂ) := by push_cast; ring
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hρ1])]
    rw [h1ρ]
    have hz1le : ‖z + 1‖ ≤ 2 := by
      calc ‖z + 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = 2 := by rw [hnormz]; norm_num
    have hnumpos : (0 : ℝ) ≤ (1 - ρ) ^ 2 * ‖z + 1‖ := by positivity
    have hnumle : (1 - ρ) ^ 2 * ‖z + 1‖ ≤ (1 - ρ) ^ 2 * 2 :=
      mul_le_mul_of_nonneg_left hz1le (by positivity)
    rw [div_le_iff₀ hDpos]
    have hne : ρ * ‖(1 : ℂ) - z‖ ^ 3 ≠ 0 :=
      (mul_pos hρ0 (pow_pos hnorm1zpos 3)).ne'
    have hnn : (0 : ℝ) ≤ (1 - ρ) ^ 2 * 2 / (ρ * ‖(1 : ℂ) - z‖ ^ 3) :=
      div_nonneg (by positivity) (mul_pos hρ0 (pow_pos hnorm1zpos 3)).le
    calc (1 - ρ) ^ 2 * ‖z + 1‖ ≤ (1 - ρ) ^ 2 * 2 := hnumle
      _ = ((1 - ρ) ^ 2 * 2 / (ρ * ‖(1 : ℂ) - z‖ ^ 3)) *
            (ρ * ‖(1 : ℂ) - z‖ ^ 3) :=
          (div_mul_cancel₀ _ hne).symm
      _ ≤ ((1 - ρ) ^ 2 * 2 / (ρ * ‖(1 : ℂ) - z‖ ^ 3)) *
            (‖z - (ρ : ℂ)‖ * ‖z - 1‖ * ‖(ρ : ℂ) * z - 1‖) :=
          mul_le_mul_of_nonneg_left hDge hnn
  have hfin : (1 / 2) * ‖Complex.I * (z * ((1 - (ρ : ℂ)) ^ 2) * (z + 1) /
        ((z - (ρ : ℂ)) * (z - 1) * (1 - (ρ : ℂ) * z)))‖ ≤
      (1 - ρ) ^ 2 / (ρ * (2 * |Real.sin (Real.pi * θ)|) ^ 3) := by
    have hle := mul_le_mul_of_nonneg_left hnormX (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have heq : (1 / 2 : ℝ) * ((1 - ρ) ^ 2 * 2 / (ρ * ‖(1 : ℂ) - z‖ ^ 3)) =
        (1 - ρ) ^ 2 / (ρ * (2 * |Real.sin (Real.pi * θ)|) ^ 3) := by
      rw [hnorm1z]
      field_simp
    linarith [hle, heq ▸ hle]
  exact hfin

/-- Poisson kernel `P_ρ(θ) = (1-ρ²)/((1-ρ)² + ρ(2|sin πθ|)²)`. -/
noncomputable def poissonK (ρ θ : ℝ) : ℝ :=
  (1 - ρ ^ 2) / ((1 - ρ) ^ 2 + ρ * (2 * |Real.sin (Real.pi * θ)|) ^ 2)

theorem poissonK_zero {ρ : ℝ} (hρ1 : ρ ≠ 1) :
    poissonK ρ 0 = (1 + ρ) / (1 - ρ) := by
  unfold poissonK
  simp
  field_simp
  ring

theorem poissonK_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (θ : ℝ) :
    0 ≤ poissonK ρ θ := by
  unfold poissonK
  apply div_nonneg (by nlinarith [hρ0, hρ1, sq_nonneg ρ])
  positivity

theorem poissonK_neg (ρ θ : ℝ) : poissonK ρ (-θ) = poissonK ρ θ := by
  unfold poissonK
  simp [mul_neg, Real.sin_neg]

/-- Poisson kernel bound by the radial majorant `(1-ρ²)/((1-ρ)²+16ρ θ²)`. -/
theorem poissonK_le {ρ θ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hhalf : |θ| ≤ 1 / 2)
    (hρ2 : 0 ≤ 1 - ρ ^ 2) :
    poissonK ρ θ ≤ (1 - ρ ^ 2) / ((1 - ρ) ^ 2 + 16 * ρ * θ ^ 2) := by
  have hj := two_mul_abs_le_abs_sin_pi_mul hhalf
  have hsqle : (4 * |θ|) ^ 2 ≤ (2 * |Real.sin (Real.pi * θ)|) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith [hj]
  unfold poissonK
  have hdenpos : (0 : ℝ) < (1 - ρ) ^ 2 + 16 * ρ * θ ^ 2 :=
    add_pos_of_pos_of_nonneg (pow_pos (by linarith [hρ1] : (0 : ℝ) < 1 - ρ) 2)
      (by positivity)
  apply div_le_div_of_nonneg_left hρ2 hdenpos
  have hθ2 : θ ^ 2 = |θ| ^ 2 := by rw [sq_abs]
  rw [hθ2]
  have hle : 16 * ρ * |θ| ^ 2 ≤ ρ * (2 * |Real.sin (Real.pi * θ)|) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hsqle hρ0.le
    have heq : ρ * (4 * |θ|) ^ 2 = 16 * ρ * |θ| ^ 2 := by ring
    linarith [h, heq ▸ h]
  linarith [hle]

/-- Exponential sum `F(t) = ∑_r a_r e^{2πi t λ_r}`. -/
noncomputable def expSum {ι : Type*} (P : Finset ι) (lam : ι → ℝ) (a : ι → ℂ)
    (t : ℝ) : ℂ :=
  ∑ r ∈ P, a r * exp2pi (t * lam r)

/-- Expansion of `‖F(t)‖²` as a double sum. -/
theorem expSum_norm_sq_cast {ι : Type*} (P : Finset ι) (lam : ι → ℝ) (a : ι → ℂ)
    (t : ℝ) :
    ((‖expSum P lam a t‖ ^ 2 : ℝ) : ℂ) =
      ∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
        exp2pi (t * (lam r - lam s)) := by
  have hns : ((‖expSum P lam a t‖ ^ 2 : ℝ) : ℂ) =
      expSum P lam a t * (starRingEnd ℂ) (expSum P lam a t) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hns]
  unfold expSum
  rw [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_mul, conj_exp2pi]
  have eF : exp2pi (t * lam r) * exp2pi (-(t * lam s)) =
      exp2pi (t * (lam r - lam s)) := by
    rw [← exp2pi_add]
    congr 1
    ring
  calc a r * exp2pi (t * lam r) * ((starRingEnd ℂ) (a s) * exp2pi (-(t * lam s)))
      = a r * (starRingEnd ℂ) (a s) *
          (exp2pi (t * lam r) * exp2pi (-(t * lam s))) := by ring
    _ = a r * (starRingEnd ℂ) (a s) * exp2pi (t * (lam r - lam s)) := by rw [eF]

/-- `conj (e^{2πiθ}) = (e^{2πiθ})⁻¹`. -/
theorem conj_exp2pi_eq_inv (θ : ℝ) :
    (starRingEnd ℂ) (exp2pi θ) = (exp2pi θ)⁻¹ := by
  rw [conj_exp2pi, exp2pi_neg_eq_inv]

theorem one_sub_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) :
    (1 : ℂ) - w ≠ 0 := by
  intro h
  have h2 : w = 1 := by
    have := sub_eq_zero.mp h
    exact this.symm
  rw [h2, norm_one] at hw
  exact (lt_irrefl (1 : ℝ)) hw

theorem summable_pow_succ {w : ℂ} (hw : ‖w‖ < 1) :
    Summable fun k : ℕ => w ^ (k + 1) :=
  (summable_nat_add_iff 1).mpr (summable_geometric_of_norm_lt_one hw)

theorem tsum_pow_succ {w : ℂ} (hw : ‖w‖ < 1) :
    ∑' k : ℕ, w ^ (k + 1) = w / (1 - w) := by
  have hs := summable_geometric_of_norm_lt_one hw
  have h := hs.tsum_eq_zero_add
  rw [tsum_geometric_of_norm_lt_one hw] at h
  have hw1 : w ≠ 1 := by
    intro h1
    rw [h1, norm_one] at hw
    exact (lt_irrefl (1 : ℝ)) hw
  have hne : (1 : ℂ) - w ≠ 0 := sub_ne_zero_of_ne (Ne.symm hw1)
  have hshift : ∑' k : ℕ, w ^ (k + 1) = (1 - w)⁻¹ - 1 := by
    have h2 : ((1 : ℂ) - w)⁻¹ = 1 + ∑' k : ℕ, w ^ (k + 1) := by
      simpa using h
    rw [h2]
    simp
  rw [hshift]
  field

/-- Series form of `2·S_ρ(θ)`. -/
theorem two_sRho_eq_tsum {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (θ : ℝ) :
    ((2 * sRho ρ θ : ℝ) : ℂ) =
      ∑' k : ℕ, ((-Complex.I) * ((ρ : ℂ) * exp2pi θ) ^ (k + 1) +
        Complex.I * ((ρ : ℂ) * (exp2pi θ)⁻¹) ^ (k + 1)) := by
  set z := exp2pi θ with hzdef
  have hnormz : ‖z‖ = 1 := by rw [hzdef]; exact norm_exp2pi θ
  have hz0 : z ≠ 0 := by
    intro hz
    rw [hz] at hnormz
    simp at hnormz
  have hρnorm : ‖(ρ : ℂ) * z‖ < 1 := by
    rw [norm_mul, hnormz, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hρ0]
    exact hρ1
  have hρnorm' : ‖(ρ : ℂ) * z⁻¹‖ < 1 := by
    rw [norm_mul, norm_inv, hnormz, inv_one, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hρ0]
    exact hρ1
  have hs1 : Summable fun k : ℕ => ((ρ : ℂ) * z) ^ (k + 1) :=
    summable_pow_succ hρnorm
  have hs2 : Summable fun k : ℕ => ((ρ : ℂ) * z⁻¹) ^ (k + 1) :=
    summable_pow_succ hρnorm'
  have e2 : (∑' k : ℕ, ((ρ : ℂ) * z⁻¹) ^ (k + 1)) = (ρ : ℂ) / (z - (ρ : ℂ)) := by
    rw [tsum_pow_succ hρnorm']
    have hzρ : z - (ρ : ℂ) ≠ 0 := by
      intro h
      have h3 : z = (ρ : ℂ) := sub_eq_zero.mp h
      have h4 : ‖z‖ = ‖(ρ : ℂ)‖ := by rw [h3]
      rw [hnormz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0] at h4
      linarith [hρ1, h4.le]
    have h1ρzinv : (1 : ℂ) - (ρ : ℂ) * z⁻¹ ≠ 0 :=
      one_sub_ne_zero_of_norm_lt_one hρnorm'
    have hcomm : (1 : ℂ) - z * (ρ : ℂ) ≠ 0 := by
      rw [mul_comm]
      exact one_sub_ne_zero_of_norm_lt_one hρnorm
    field
  calc ((2 * sRho ρ θ : ℝ) : ℂ) =
        -Complex.I * (((ρ : ℂ) * z) / (1 - (ρ : ℂ) * z) - (ρ : ℂ) / (z - (ρ : ℂ))) :=
      two_sRho_cast ρ θ
    _ = (-Complex.I) * (∑' k : ℕ, ((ρ : ℂ) * z) ^ (k + 1)) +
          Complex.I * (∑' k : ℕ, ((ρ : ℂ) * z⁻¹) ^ (k + 1)) := by
        rw [tsum_pow_succ hρnorm, e2]
        ring
    _ = ∑' k : ℕ, ((-Complex.I) * ((ρ : ℂ) * z) ^ (k + 1) +
          Complex.I * ((ρ : ℂ) * z⁻¹) ^ (k + 1)) := by
        rw [← Summable.tsum_mul_left _ hs1, ← Summable.tsum_mul_left _ hs2,
          ← (hs1.mul_left (-Complex.I)).tsum_add (hs2.mul_left Complex.I)]

/-- Series form of the Poisson kernel (cast to `ℂ`). -/
theorem poissonK_cast_series {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (θ : ℝ) :
    ((poissonK ρ θ : ℝ) : ℂ) =
      1 + (∑' k : ℕ, ((ρ : ℂ) * exp2pi θ) ^ (k + 1)) +
        (∑' k : ℕ, ((ρ : ℂ) * (exp2pi θ)⁻¹) ^ (k + 1)) := by
  set z := exp2pi θ with hzdef
  have hnormz : ‖z‖ = 1 := by rw [hzdef]; exact norm_exp2pi θ
  have hz0 : z ≠ 0 := by
    intro hz
    rw [hz] at hnormz
    simp at hnormz
  have hρnorm : ‖(ρ : ℂ) * z‖ < 1 := by
    rw [norm_mul, hnormz, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hρ0]
    exact hρ1
  have hρnorm' : ‖(ρ : ℂ) * z⁻¹‖ < 1 := by
    rw [norm_mul, norm_inv, hnormz, inv_one, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hρ0]
    exact hρ1
  have h1ρz : (1 : ℂ) - (ρ : ℂ) * z ≠ 0 := one_sub_ne_zero_of_norm_lt_one hρnorm
  have h1ρzinv : (1 : ℂ) - (ρ : ℂ) * z⁻¹ ≠ 0 :=
    one_sub_ne_zero_of_norm_lt_one hρnorm'
  have h1ρz' : (1 : ℂ) - z * (ρ : ℂ) ≠ 0 := by
    rw [mul_comm]; exact h1ρz
  have hden : (((1 - ρ) ^ 2 + ρ * (2 * |Real.sin (Real.pi * θ)|) ^ 2 : ℝ) : ℂ) =
      (1 - (ρ : ℂ) * z) * (1 - (ρ : ℂ) * z⁻¹) := by
    have hconj1 : (1 : ℂ) - (ρ : ℂ) * z⁻¹ =
        (starRingEnd ℂ) (1 - (ρ : ℂ) * z) := by
      simp only [map_sub, map_one, map_mul, Complex.conj_ofReal]
      rw [hzdef, conj_exp2pi_eq_inv]
    have hprod : (1 - (ρ : ℂ) * z) * (1 - (ρ : ℂ) * z⁻¹) =
        ((‖(1 : ℂ) - (ρ : ℂ) * z‖ ^ 2 : ℝ) : ℂ) := by
      rw [hconj1, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hprod]
    congr 1
    show (1 - ρ) ^ 2 + ρ * (2 * |Real.sin (Real.pi * θ)|) ^ 2 =
      ‖(1 : ℂ) - (ρ : ℂ) * exp2pi θ‖ ^ 2
    rw [normSq_one_sub_mul_exp2pi, norm_one_sub_exp2pi]
  have eLHS : ((poissonK ρ θ : ℝ) : ℂ) =
      (1 - (ρ : ℂ) ^ 2) / ((1 - (ρ : ℂ) * z) * (1 - (ρ : ℂ) * z⁻¹)) := by
    unfold poissonK
    rw [Complex.ofReal_div, hden]
    congr 1
    push_cast
    ring
  rw [eLHS, tsum_pow_succ hρnorm, tsum_pow_succ hρnorm']
  have hcomm' : (1 : ℂ) - z⁻¹ * (ρ : ℂ) ≠ 0 := by
    rw [mul_comm]; exact h1ρzinv
  have hzρ : z - (ρ : ℂ) ≠ 0 := by
    intro h
    have h3 : z = (ρ : ℂ) := sub_eq_zero.mp h
    have h4 : ‖z‖ = ‖(ρ : ℂ)‖ := by rw [h3]
    rw [hnormz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0] at h4
    linarith [hρ1, h4.le]
  have hnegρ : (-(ρ : ℂ)) + z ≠ 0 := by
    intro h
    exact hzρ (by linear_combination h)
  field

/-- `|sin(π(x-y))| = |sin(π·circDisp x y)|` for `x,y ∈ [0,1)`. -/
theorem abs_sin_pi_sub_eq_abs_sin_pi_circDisp {x y : ℝ}
    (_hx0 : 0 ≤ x) (_hx1 : x < 1) (_hy0 : 0 ≤ y) (_hy1 : y < 1) :
    |Real.sin (Real.pi * (x - y))| =
      |Real.sin (Real.pi * circDisp x y)| := by
  unfold circDisp
  split_ifs with h1 h2
  · have e : Real.pi * (x - y - 1) = Real.pi * (x - y) - Real.pi := by ring
    rw [e, Real.sin_sub_pi, abs_neg]
  · have e : Real.pi * (x - y + 1) = Real.pi * (x - y) + Real.pi := by ring
    rw [e, Real.sin_add_pi, abs_neg]
  · rfl

/-- Cauchy–Schwarz bound for exponential sums. -/
theorem expSum_norm_sq_le {ι : Type*} (P : Finset ι) (lam : ι → ℝ) (a : ι → ℂ)
    (t : ℝ) :
    ‖expSum P lam a t‖ ^ 2 ≤ (P.card : ℝ) * ∑ r ∈ P, ‖a r‖ ^ 2 := by
  have h := norm_sum_sq_le_card_mul_sum_norm_sq P (fun r => a r * exp2pi (t * lam r))
  simp only [expSum, norm_mul, norm_exp2pi, mul_one] at h ⊢
  exact h

theorem norm_rho_mul_exp2pi_lt_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (θ : ℝ) :
    ‖(ρ : ℂ) * exp2pi θ‖ < 1 := by
  rw [norm_mul, norm_exp2pi, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hρ0]
  exact hρ1

theorem norm_rho_mul_exp2pi_inv_lt_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (θ : ℝ) :
    ‖(ρ : ℂ) * (exp2pi θ)⁻¹‖ < 1 := by
  rw [norm_mul, norm_inv, norm_exp2pi, inv_one, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hρ0]
  exact hρ1

/-- `(ρ·e^{2πiθ})^{k+1} = ρ^{k+1} e^{2πi(k+1)θ}` over a circular displacement. -/
theorem pow_mul_exp2pi_circDisp (ρ : ℝ) {ι : Type*} (lam : ι → ℝ) (r s : ι)
    (k : ℕ) :
    ((ρ : ℂ) * exp2pi (circDisp (lam r) (lam s))) ^ (k + 1) =
      ((ρ ^ (k + 1) : ℝ) : ℂ) *
        exp2pi ((((k + 1 : ℕ) : ℝ)) * (lam r - lam s)) := by
  rw [mul_pow]
  congr 1
  · rw [← Complex.ofReal_pow]
  · calc (exp2pi (circDisp (lam r) (lam s))) ^ (k + 1)
        = (exp2pi (lam r - lam s)) ^ (k + 1) := by
          rw [exp2pi_sub_eq_exp2pi_circDisp]
      _ = exp2pi ((((k + 1 : ℕ) : ℝ)) * (lam r - lam s)) :=
          (exp2pi_nat_mul _ _).symm

/-- Inverse-frequency version of `pow_mul_exp2pi_circDisp`. -/
theorem pow_mul_exp2pi_circDisp_inv (ρ : ℝ) {ι : Type*} (lam : ι → ℝ) (r s : ι)
    (k : ℕ) :
    ((ρ : ℂ) * (exp2pi (circDisp (lam r) (lam s)))⁻¹) ^ (k + 1) =
      ((ρ ^ (k + 1) : ℝ) : ℂ) *
        exp2pi ((-(((k + 1 : ℕ) : ℝ))) * (lam r - lam s)) := by
  rw [mul_pow]
  congr 1
  · rw [← Complex.ofReal_pow]
  · calc ((exp2pi (circDisp (lam r) (lam s)))⁻¹) ^ (k + 1)
        = ((exp2pi (circDisp (lam r) (lam s))) ^ (k + 1))⁻¹ := by rw [inv_pow]
      _ = ((exp2pi (lam r - lam s)) ^ (k + 1))⁻¹ := by
          rw [exp2pi_sub_eq_exp2pi_circDisp]
      _ = (exp2pi ((((k + 1 : ℕ) : ℝ)) * (lam r - lam s)))⁻¹ := by
          rw [exp2pi_nat_mul]
      _ = exp2pi ((-(((k + 1 : ℕ) : ℝ))) * (lam r - lam s)) := by
          rw [← exp2pi_neg_eq_inv]
          congr 1
          ring

theorem abs_sin_pi_mul_le_of_circDisp {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hy0 : 0 ≤ y) (hy1 : y < 1) :
    2 * |circDisp x y| ≤ |Real.sin (Real.pi * (x - y))| := by
  rw [abs_sin_pi_sub_eq_abs_sin_pi_circDisp hx0 hx1 hy0 hy1]
  exact two_mul_abs_le_abs_sin_pi_mul (abs_circDisp_le_half hx0 hx1 hy0 hy1)

/-- Summability of finite sums of summable functions (induction on the finset). -/
theorem summable_finset_sum_fun {ι : Type*} (s : Finset ι) (g : ι → ℕ → ℂ)
    (hg : ∀ i ∈ s, Summable (g i)) :
    Summable fun k => ∑ i ∈ s, g i k := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact summable_zero
  | insert a s ha ih =>
    have h1 : ∀ i ∈ s, Summable (g i) :=
      fun i hi => hg i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih h1)

/-- **Poisson row bound:** row sums of `P_ρ(λ_r-λ_s)` at `ρ=1/(1+δ)` are
`≤ 4/δ` (diagonal `≤3/δ`, off-diagonal `≤1/δ` by the bucket count). -/
theorem poisson_row_le {ι : Type*} (P : Finset ι) (lam : ι → ℝ) {δ : ℝ}
    (hδpos : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (hlam : ∀ r ∈ P, 0 ≤ lam r ∧ lam r < 1)
    (hsp : ∀ r ∈ P, ∀ s ∈ P, r ≠ s → δ ≤ circDist (lam r) (lam s))
    {r : ι} (hr : r ∈ P) :
    ∑ s ∈ P, poissonK (rhoOf δ) (lam r - lam s) ≤ 4 / δ := by
  set ρ : ℝ := rhoOf δ with hρdef
  have hρ0 : 0 < ρ := rhoOf_pos hδpos
  have hρ1 : ρ < 1 := rhoOf_lt_one hδpos
  have hρhalf : (1 : ℝ) / 2 ≤ ρ := rhoOf_ge_half hδpos hδhalf
  have h1ρ2 : (0 : ℝ) ≤ 1 - ρ ^ 2 := by
    have h := pow_le_one₀ hρ0.le hρ1.le (n := 2)
    linarith [h]
  have h1ρsq : 1 - ρ ^ 2 ≤ 2 * δ := by
    have h := one_sub_rhoOf_sq_le hδpos hδhalf
    rwa [← hρdef] at h
  have h1ρge : 2 * δ / 3 ≤ 1 - ρ := by
    have h := two_thirds_le_one_sub_rhoOf hδpos hδhalf
    rwa [← hρdef] at h
  have hδne : δ ≠ 0 := hδpos.ne'
  set M : ℕ := ⌊1 / (2 * δ)⌋₊ + 1 with hMdef
  have hM : 1 / (2 * δ) ≤ (M : ℝ) := by
    have h := Nat.lt_floor_add_one (1 / (2 * δ))
    rw [hMdef]
    push_cast
    linarith [h]
  set φP : ℝ → ℝ := fun t => (1 - ρ ^ 2) / ((1 - ρ) ^ 2 + 16 * ρ * t ^ 2) with hφPdef
  have hφPanti : ∀ {x y : ℝ}, 0 < x → x ≤ y → y ≤ 1 / 2 → φP y ≤ φP x := by
    intro x y hxpos hxley _
    unfold φP
    have hdenpos : (0 : ℝ) < (1 - ρ) ^ 2 + 16 * ρ * x ^ 2 := by
      apply add_pos_of_pos_of_nonneg
        (pow_pos (by linarith [hρ1] : (0 : ℝ) < 1 - ρ) 2)
      positivity
    apply div_le_div_of_nonneg_left h1ρ2 hdenpos
    have hsq : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hxpos.le hxley 2
    have hmul := mul_le_mul_of_nonneg_left hsq
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hρ0.le)
    nlinarith [hmul]
  have hφPnn : ∀ t : ℝ, 0 < t → 0 ≤ φP t := by
    intro t _
    unfold φP
    apply div_nonneg h1ρ2
    positivity
  have hpoisson_le : ∀ s ∈ P, s ≠ r →
      poissonK ρ (lam r - lam s) ≤ φP (|circDisp (lam s) (lam r)|) := by
    intro s hs hsne
    have hrlam := hlam r hr
    have hslam := hlam s hs
    have hsin : 2 * |circDisp (lam r) (lam s)| ≤
        2 * |Real.sin (Real.pi * (lam r - lam s))| := by
      have h := abs_sin_pi_mul_le_of_circDisp hrlam.1 hrlam.2 hslam.1 hslam.2
      have hnn := abs_nonneg (Real.sin (Real.pi * (lam r - lam s)))
      linarith [h, hnn]
    have habs_eq : |circDisp (lam r) (lam s)| = |circDisp (lam s) (lam r)| := by
      rw [abs_circDisp_eq_circDist hrlam.1 hrlam.2 hslam.1 hslam.2,
        abs_circDisp_eq_circDist hslam.1 hslam.2 hrlam.1 hrlam.2, circDist_comm]
    have hsqle : (4 * |circDisp (lam s) (lam r)|) ^ 2 ≤
        (2 * |Real.sin (Real.pi * (lam r - lam s))|) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      rw [← habs_eq]
      have hstrong := abs_sin_pi_mul_le_of_circDisp hrlam.1 hrlam.2 hslam.1 hslam.2
      linarith [hstrong]
    unfold poissonK φP
    have hdenpos : (0 : ℝ) < (1 - ρ) ^ 2 + 16 * ρ * |circDisp (lam s) (lam r)| ^ 2 := by
      apply add_pos_of_pos_of_nonneg
        (pow_pos (by linarith [hρ1] : (0 : ℝ) < 1 - ρ) 2)
      positivity
    apply div_le_div_of_nonneg_left h1ρ2 hdenpos
    have hmul := mul_le_mul_of_nonneg_left hsqle hρ0.le
    have heq : ρ * (4 * |circDisp (lam s) (lam r)|) ^ 2 =
        16 * ρ * |circDisp (lam s) (lam r)| ^ 2 := by ring
    linarith [hmul, heq ▸ hmul]
  have hsumφ : ∑ j ∈ Finset.Icc 1 M, φP ((j : ℝ) * δ) ≤ 1 / (2 * δ) := by
    have hterm : ∀ j ∈ Finset.Icc 1 M,
        φP ((j : ℝ) * δ) ≤ (1 / (4 * δ)) * ((j : ℝ)⁻¹) ^ 2 := by
      intro j hj
      obtain ⟨hj1, -⟩ := Finset.mem_Icc.mp hj
      have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
      have hjne : (j : ℝ) ≠ 0 := hjpos.ne'
      have hdenpos : (0 : ℝ) < 16 * ρ * ((j : ℝ) * δ) ^ 2 := by positivity
      calc φP ((j : ℝ) * δ) = (1 - ρ ^ 2) / ((1 - ρ) ^ 2 + 16 * ρ * ((j : ℝ) * δ) ^ 2) :=
            rfl
        _ ≤ (1 - ρ ^ 2) / (16 * ρ * ((j : ℝ) * δ) ^ 2) := by
            apply div_le_div_of_nonneg_left h1ρ2 hdenpos
            have hnn : (0 : ℝ) ≤ (1 - ρ) ^ 2 := by positivity
            linarith [hnn]
        _ ≤ (1 / (4 * δ)) * ((j : ℝ)⁻¹) ^ 2 := by
            rw [div_le_iff₀ hdenpos]
            have heq : ((j : ℝ)⁻¹) ^ 2 * (16 * ρ * ((j : ℝ) * δ) ^ 2) =
                16 * ρ * δ ^ 2 := by
              field_simp
            have heq2 : (1 : ℝ) / (4 * δ) * (16 * ρ * δ ^ 2) = 4 * ρ * δ := by
              field_simp
              ring
            rw [mul_assoc, heq, heq2]
            have hprod : (0 : ℝ) ≤ 2 * δ * (2 * ρ - 1) := by
              apply mul_nonneg (by linarith [hδpos])
              linarith [hρhalf]
            nlinarith [h1ρsq, hprod]
    calc ∑ j ∈ Finset.Icc 1 M, φP ((j : ℝ) * δ)
        ≤ ∑ j ∈ Finset.Icc 1 M, (1 / (4 * δ)) * ((j : ℝ)⁻¹) ^ 2 :=
          Finset.sum_le_sum hterm
      _ = (1 / (4 * δ)) * ∑ j ∈ Finset.Icc 1 M, ((j : ℝ)⁻¹) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ (1 / (4 * δ)) * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two M) (by positivity)
      _ = 1 / (2 * δ) := by field_simp; ring
  have hoffdiag : ∑ s ∈ P.erase r, poissonK ρ (lam r - lam s) ≤ 1 / δ := by
    calc ∑ s ∈ P.erase r, poissonK ρ (lam r - lam s)
        ≤ ∑ s ∈ P.erase r, φP (|circDisp (lam s) (lam r)|) := by
          apply Finset.sum_le_sum
          intro s hs
          obtain ⟨hsr, hsP⟩ := Finset.mem_erase.mp hs
          exact hpoisson_le s hsP hsr
      _ ≤ 2 * ∑ j ∈ Finset.Icc 1 M, φP ((j : ℝ) * δ) :=
          sum_bucket_le P lam hδpos hδhalf hlam hsp hφPanti hφPnn hM hr
      _ ≤ 2 * (1 / (2 * δ)) :=
          mul_le_mul_of_nonneg_left hsumφ (by norm_num)
      _ = 1 / δ := by field_simp
  have hdiag : poissonK ρ (lam r - lam r) ≤ 3 / δ := by
    have e0 : lam r - lam r = 0 := by ring
    rw [e0, poissonK_zero hρ1.ne]
    have hdenpos : (0 : ℝ) < 1 - ρ := by linarith [hρ1]
    calc (1 + ρ) / (1 - ρ) ≤ 2 / (1 - ρ) := by
          apply div_le_div_of_nonneg_right _ hdenpos.le
          linarith [hρ1.le]
      _ ≤ 2 / (2 * δ / 3) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity) h1ρge
      _ = 3 / δ := by field_simp
  have hsplit : (∑ s ∈ P, poissonK ρ (lam r - lam s)) =
      poissonK ρ (lam r - lam r) + ∑ s ∈ P.erase r, poissonK ρ (lam r - lam s) := by
    rw [← Finset.add_sum_erase P (fun s => poissonK ρ (lam r - lam s)) hr]
  have heq43 : (3 : ℝ) / δ + 1 / δ = 4 / δ := by ring
  rw [hsplit]
  linarith [hdiag, hoffdiag, heq43 ▸ (add_le_add hdiag hoffdiag)]

/-- **Term 1 bound:** `∑_{n≥1} ρⁿ(|F_n|²+|F_{-n}|²) ≤ (4/δ)∑|a_r|²` at
`ρ = 1/(1+δ)`, by expanding into the Poisson kernel double sum. -/
theorem tsum_expSum_le {ι : Type*} (P : Finset ι) (lam : ι → ℝ) {δ : ℝ}
    (hδpos : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (hlam : ∀ r ∈ P, 0 ≤ lam r ∧ lam r < 1)
    (hsp : ∀ r ∈ P, ∀ s ∈ P, r ≠ s → δ ≤ circDist (lam r) (lam s)) (a : ι → ℂ) :
    (∑' k : ℕ, (rhoOf δ) ^ (k + 1) *
      (‖expSum P lam a (((k + 1 : ℕ) : ℝ))‖ ^ 2 +
        ‖expSum P lam a (-(((k + 1 : ℕ) : ℝ)))‖ ^ 2)) ≤
      (4 / δ) * ∑ r ∈ P, ‖a r‖ ^ 2 := by
  set ρ : ℝ := rhoOf δ with hρdef
  have hρ0 : 0 < ρ := rhoOf_pos hδpos
  have hρ1 : ρ < 1 := rhoOf_lt_one hδpos
  set S : ℝ := ∑ r ∈ P, ‖a r‖ ^ 2 with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun r _ => by positivity
  have hgeomR : Summable fun k : ℕ => ρ ^ (k + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hρ0.le hρ1)
  -- summability of the real terms
  have hsummT1 : Summable fun k : ℕ => ρ ^ (k + 1) *
      (‖expSum P lam a (((k + 1 : ℕ) : ℝ))‖ ^ 2 +
        ‖expSum P lam a (-(((k + 1 : ℕ) : ℝ)))‖ ^ 2) := by
    apply Summable.of_norm_bounded (hgeomR.mul_left (2 * (P.card : ℝ) * S))
    intro k
    have h1 := expSum_norm_sq_le P lam a (((k + 1 : ℕ) : ℝ))
    have h2 := expSum_norm_sq_le P lam a (-(((k + 1 : ℕ) : ℝ)))
    have hnn1 : (0 : ℝ) ≤ ρ ^ (k + 1) := pow_nonneg hρ0.le _
    have hnn : (0 : ℝ) ≤ ρ ^ (k + 1) *
        (‖expSum P lam a (((k + 1 : ℕ) : ℝ))‖ ^ 2 +
          ‖expSum P lam a (-(((k + 1 : ℕ) : ℝ)))‖ ^ 2) :=
      mul_nonneg hnn1 (add_nonneg (by positivity) (by positivity))
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc ρ ^ (k + 1) * (‖expSum P lam a (((k + 1 : ℕ) : ℝ))‖ ^ 2 +
          ‖expSum P lam a (-(((k + 1 : ℕ) : ℝ)))‖ ^ 2)
        ≤ ρ ^ (k + 1) * ((P.card : ℝ) * S + (P.card : ℝ) * S) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hnn1
      _ = (2 * (P.card : ℝ) * S) * ρ ^ (k + 1) := by ring
  -- per-pair summability
  have hsumm_pair : ∀ r ∈ P, ∀ s ∈ P, Summable fun k : ℕ =>
      a r * (starRingEnd ℂ) (a s) * (((ρ ^ (k + 1) : ℝ) : ℂ) *
        (exp2pi ((((k + 1 : ℕ) : ℝ)) * (lam r - lam s)) +
          exp2pi ((-(((k + 1 : ℕ) : ℝ))) * (lam r - lam s)))) := by
    intro r hr s hs
    apply Summable.of_norm_bounded (hgeomR.mul_left (2 * ‖a r‖ * ‖a s‖))
    intro k
    have hexple : ‖exp2pi ((((k + 1 : ℕ) : ℝ)) * (lam r - lam s)) +
        exp2pi ((-(((k + 1 : ℕ) : ℝ))) * (lam r - lam s))‖ ≤ 2 := by
      calc ‖exp2pi ((((k + 1 : ℕ) : ℝ)) * (lam r - lam s)) +
            exp2pi ((-(((k + 1 : ℕ) : ℝ))) * (lam r - lam s))‖
          ≤ ‖exp2pi ((((k + 1 : ℕ) : ℝ)) * (lam r - lam s))‖ +
            ‖exp2pi ((-(((k + 1 : ℕ) : ℝ))) * (lam r - lam s))‖ :=
            norm_add_le _ _
        _ = 2 := by rw [norm_exp2pi, norm_exp2pi]; norm_num
    calc ‖a r * (starRingEnd ℂ) (a s) * (((ρ ^ (k + 1) : ℝ) : ℂ) *
          (exp2pi ((((k + 1 : ℕ) : ℝ)) * (lam r - lam s)) +
            exp2pi ((-(((k + 1 : ℕ) : ℝ))) * (lam r - lam s))))‖
        = ‖a r‖ * ‖a s‖ * ρ ^ (k + 1) *
            ‖exp2pi ((((k + 1 : ℕ) : ℝ)) * (lam r - lam s)) +
              exp2pi ((-(((k + 1 : ℕ) : ℝ))) * (lam r - lam s))‖ := by
          simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (pow_nonneg hρ0.le _)]
          ring
      _ ≤ ‖a r‖ * ‖a s‖ * ρ ^ (k + 1) * 2 := by
          apply mul_le_mul_of_nonneg_left hexple (by positivity)
      _ = (2 * ‖a r‖ * ‖a s‖) * ρ ^ (k + 1) := by ring
  have hU_summable : ∀ r ∈ P, ∀ s ∈ P, Summable fun k : ℕ =>
      ((ρ ^ (k + 1) : ℝ) : ℂ) *
        (exp2pi ((((k + 1 : ℕ) : ℝ)) * (lam r - lam s)) +
          exp2pi ((-(((k + 1 : ℕ) : ℝ))) * (lam r - lam s))) := by
    intro r hr s hs
    apply Summable.of_norm_bounded (hgeomR.mul_left 2)
    intro k
    have hexple : ‖exp2pi ((((k + 1 : ℕ) : ℝ)) * (lam r - lam s)) +
        exp2pi ((-(((k + 1 : ℕ) : ℝ))) * (lam r - lam s))‖ ≤ 2 := by
      calc ‖exp2pi ((((k + 1 : ℕ) : ℝ)) * (lam r - lam s)) +
            exp2pi ((-(((k + 1 : ℕ) : ℝ))) * (lam r - lam s))‖
          ≤ ‖exp2pi ((((k + 1 : ℕ) : ℝ)) * (lam r - lam s))‖ +
            ‖exp2pi ((-(((k + 1 : ℕ) : ℝ))) * (lam r - lam s))‖ :=
            norm_add_le _ _
        _ = 2 := by rw [norm_exp2pi, norm_exp2pi]; norm_num
    calc ‖((ρ ^ (k + 1) : ℝ) : ℂ) *
          (exp2pi ((((k + 1 : ℕ) : ℝ)) * (lam r - lam s)) +
            exp2pi ((-(((k + 1 : ℕ) : ℝ))) * (lam r - lam s)))‖
        = ρ ^ (k + 1) * ‖exp2pi ((((k + 1 : ℕ) : ℝ)) * (lam r - lam s)) +
            exp2pi ((-(((k + 1 : ℕ) : ℝ))) * (lam r - lam s))‖ := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (pow_nonneg hρ0.le _)]
      _ ≤ ρ ^ (k + 1) * 2 :=
          mul_le_mul_of_nonneg_left hexple (pow_nonneg hρ0.le _)
      _ = 2 * ρ ^ (k + 1) := by ring
  -- per-pair Poisson identity
  have hpoisson_pair : ∀ θ : ℝ,
      ((poissonK ρ θ : ℝ) : ℂ) = 1 + ∑' k : ℕ, (((ρ ^ (k + 1) : ℝ) : ℂ) *
        (exp2pi ((((k + 1 : ℕ) : ℝ)) * θ) +
          exp2pi ((-(((k + 1 : ℕ) : ℝ))) * θ))) := by
    intro θ
    have hs1 : Summable fun k : ℕ => ((ρ : ℂ) * exp2pi θ) ^ (k + 1) :=
      summable_pow_succ (norm_rho_mul_exp2pi_lt_one hρ0.le hρ1 θ)
    have hs2 : Summable fun k : ℕ => ((ρ : ℂ) * (exp2pi θ)⁻¹) ^ (k + 1) :=
      summable_pow_succ (norm_rho_mul_exp2pi_inv_lt_one hρ0.le hρ1 θ)
    have e1 : ∀ k : ℕ, ((ρ : ℂ) * exp2pi θ) ^ (k + 1) =
        ((ρ ^ (k + 1) : ℝ) : ℂ) * exp2pi ((((k + 1 : ℕ) : ℝ)) * θ) := by
      intro k
      rw [mul_pow, ← Complex.ofReal_pow, exp2pi_nat_mul]
    have e2 : ∀ k : ℕ, ((ρ : ℂ) * (exp2pi θ)⁻¹) ^ (k + 1) =
        ((ρ ^ (k + 1) : ℝ) : ℂ) * exp2pi ((-(((k + 1 : ℕ) : ℝ))) * θ) := by
      intro k
      rw [mul_pow, ← Complex.ofReal_pow, inv_pow, ← exp2pi_nat_mul,
        ← exp2pi_neg_eq_inv]
      congr 2
      ring
    rw [poissonK_cast_series hρ0.le hρ1 θ, add_assoc, ← hs1.tsum_add hs2]
    congr 1
    apply tsum_congr
    intro k
    rw [e1 k, e2 k]
    ring
  -- cast identity
  have hcast_id : ((∑' k : ℕ, ρ ^ (k + 1) *
        (‖expSum P lam a (((k + 1 : ℕ) : ℝ))‖ ^ 2 +
          ‖expSum P lam a (-(((k + 1 : ℕ) : ℝ)))‖ ^ 2) : ℝ) : ℂ) +
      ((‖expSum P lam a 0‖ ^ 2 : ℝ) : ℂ) =
      ∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
        ((poissonK ρ (lam r - lam s) : ℝ) : ℂ) := by
    calc ((∑' k : ℕ, ρ ^ (k + 1) *
          (‖expSum P lam a (((k + 1 : ℕ) : ℝ))‖ ^ 2 +
            ‖expSum P lam a (-(((k + 1 : ℕ) : ℝ)))‖ ^ 2) : ℝ) : ℂ) +
        ((‖expSum P lam a 0‖ ^ 2 : ℝ) : ℂ)
        = (∑' k : ℕ, ∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
            (((ρ ^ (k + 1) : ℝ) : ℂ) *
              (exp2pi ((((k + 1 : ℕ) : ℝ)) * (lam r - lam s)) +
                exp2pi ((-(((k + 1 : ℕ) : ℝ))) * (lam r - lam s))))) +
          ((‖expSum P lam a 0‖ ^ 2 : ℝ) : ℂ) := by
          congr 1
          rw [Complex.ofReal_tsum]
          apply tsum_congr
          intro k
          have hcastk : ((ρ ^ (k + 1) *
              (‖expSum P lam a (((k + 1 : ℕ) : ℝ))‖ ^ 2 +
                ‖expSum P lam a (-(((k + 1 : ℕ) : ℝ)))‖ ^ 2) : ℝ) : ℂ) =
              ((ρ ^ (k + 1) : ℝ) : ℂ) *
                (((‖expSum P lam a (((k + 1 : ℕ) : ℝ))‖ ^ 2 : ℝ) : ℂ) +
                  ((‖expSum P lam a (-(((k + 1 : ℕ) : ℝ)))‖ ^ 2 : ℝ) : ℂ)) := by
            push_cast
            ring
          rw [hcastk, expSum_norm_sq_cast, expSum_norm_sq_cast]
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro r _
          apply Finset.sum_congr rfl
          intro s _
          ring
      _ = ∑ r ∈ P, ∑ s ∈ P, ((∑' k : ℕ, a r * (starRingEnd ℂ) (a s) *
            (((ρ ^ (k + 1) : ℝ) : ℂ) *
              (exp2pi ((((k + 1 : ℕ) : ℝ)) * (lam r - lam s)) +
                exp2pi ((-(((k + 1 : ℕ) : ℝ))) * (lam r - lam s))))) +
          a r * (starRingEnd ℂ) (a s) * 1) := by
          have hF0 : ((‖expSum P lam a 0‖ ^ 2 : ℝ) : ℂ) =
              ∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) * 1 := by
            rw [expSum_norm_sq_cast]
            apply Finset.sum_congr rfl
            intro r _
            apply Finset.sum_congr rfl
            intro s _
            simp [exp2pi]
          rw [hF0]
          rw [Summable.tsum_finsetSum (fun r hr =>
            summable_finset_sum_fun P (fun s k => a r * (starRingEnd ℂ) (a s) *
              (((ρ ^ (k + 1) : ℝ) : ℂ) *
                (exp2pi ((((k + 1 : ℕ) : ℝ)) * (lam r - lam s)) +
                  exp2pi ((-(((k + 1 : ℕ) : ℝ))) * (lam r - lam s)))))
              (fun s hs => hsumm_pair r hr s hs))]
          simp only [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro r hr
          rw [Summable.tsum_finsetSum (fun s hs => hsumm_pair r hr s hs)]
          simp only [← Finset.sum_add_distrib]
      _ = ∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
            ((poissonK ρ (lam r - lam s) : ℝ) : ℂ) := by
          apply Finset.sum_congr rfl
          intro r hr
          apply Finset.sum_congr rfl
          intro s hs
          rw [hpoisson_pair (lam r - lam s), mul_add,
            ← Summable.tsum_mul_left _ (hU_summable r hr s hs), add_comm]
  -- norm bound
  have hT1nn : (0 : ℝ) ≤ ∑' k : ℕ, ρ ^ (k + 1) *
      (‖expSum P lam a (((k + 1 : ℕ) : ℝ))‖ ^ 2 +
        ‖expSum P lam a (-(((k + 1 : ℕ) : ℝ)))‖ ^ 2) :=
    tsum_nonneg fun k => mul_nonneg (pow_nonneg hρ0.le _)
      (add_nonneg (by positivity) (by positivity))
  have hnormeq : (∑' k : ℕ, ρ ^ (k + 1) *
        (‖expSum P lam a (((k + 1 : ℕ) : ℝ))‖ ^ 2 +
          ‖expSum P lam a (-(((k + 1 : ℕ) : ℝ)))‖ ^ 2)) +
      ‖expSum P lam a 0‖ ^ 2 =
      ‖∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
        ((poissonK ρ (lam r - lam s) : ℝ) : ℂ)‖ := by
    have h1 : (((∑' k : ℕ, ρ ^ (k + 1) *
        (‖expSum P lam a (((k + 1 : ℕ) : ℝ))‖ ^ 2 +
          ‖expSum P lam a (-(((k + 1 : ℕ) : ℝ)))‖ ^ 2)) +
      ‖expSum P lam a 0‖ ^ 2 : ℝ) : ℂ) =
      ∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
        ((poissonK ρ (lam r - lam s) : ℝ) : ℂ) := by
      rw [Complex.ofReal_add]
      exact hcast_id
    rw [← h1, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg hT1nn (by positivity))]
  have hbound : ‖∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
        ((poissonK ρ (lam r - lam s) : ℝ) : ℂ)‖ ≤ (4 / δ) * S := by
    apply norm_bilin_le P (fun r s => ((poissonK ρ (lam r - lam s) : ℝ) : ℂ))
    · intro r hr s hs
      have hnn1 : (0 : ℝ) ≤ poissonK ρ (lam r - lam s) :=
        poissonK_nonneg hρ0.le hρ1.le _
      have hnn2 : (0 : ℝ) ≤ poissonK ρ (lam s - lam r) :=
        poissonK_nonneg hρ0.le hρ1.le _
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn1,
        abs_of_nonneg hnn2]
      rw [show lam s - lam r = -(lam r - lam s) by ring, poissonK_neg]
    · intro r hr
      have hrow := poisson_row_le P lam hδpos hδhalf hlam hsp hr
      have heq : (∑ s ∈ P, ‖((poissonK ρ (lam r - lam s) : ℝ) : ℂ)‖) =
          ∑ s ∈ P, poissonK ρ (lam r - lam s) := by
        apply Finset.sum_congr rfl
        intro s _
        rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (poissonK_nonneg hρ0.le hρ1.le _)]
      rw [heq]
      exact hrow
  rw [← hnormeq] at hbound
  have hnn0 : (0 : ℝ) ≤ ‖expSum P lam a 0‖ ^ 2 := by positivity
  linarith [hbound, hnn0]

/-- **Regularised bilinear bound:** the `S_ρ` part of the cotangent form
is `≤ (4/δ)∑|a_r|²`, by the sine series and `tsum_expSum_le`. -/
theorem norm_sRho_bilin_le {ι : Type*} (P : Finset ι) (lam : ι → ℝ) {δ : ℝ}
    (hδpos : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (hlam : ∀ r ∈ P, 0 ≤ lam r ∧ lam r < 1)
    (hsp : ∀ r ∈ P, ∀ s ∈ P, r ≠ s → δ ≤ circDist (lam r) (lam s)) (a : ι → ℂ) :
    ‖∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
      ((2 * sRho (rhoOf δ) (circDisp (lam r) (lam s)) : ℝ) : ℂ)‖ ≤
      (4 / δ) * ∑ r ∈ P, ‖a r‖ ^ 2 := by
  set ρ : ℝ := rhoOf δ with hρdef
  have hρ0 : 0 < ρ := rhoOf_pos hδpos
  have hρ1 : ρ < 1 := rhoOf_lt_one hδpos
  set S : ℝ := ∑ r ∈ P, ‖a r‖ ^ 2 with hSdef
  have hgeomR : Summable fun k : ℕ => ρ ^ (k + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hρ0.le hρ1)
  have hsummT1 : Summable fun k : ℕ => ρ ^ (k + 1) *
      (‖expSum P lam a (((k + 1 : ℕ) : ℝ))‖ ^ 2 +
        ‖expSum P lam a (-(((k + 1 : ℕ) : ℝ)))‖ ^ 2) := by
    apply Summable.of_norm_bounded (hgeomR.mul_left (2 * (P.card : ℝ) * S))
    intro k
    have h1 := expSum_norm_sq_le P lam a (((k + 1 : ℕ) : ℝ))
    have h2 := expSum_norm_sq_le P lam a (-(((k + 1 : ℕ) : ℝ)))
    have hnn1 : (0 : ℝ) ≤ ρ ^ (k + 1) := pow_nonneg hρ0.le _
    have hnn : (0 : ℝ) ≤ ρ ^ (k + 1) *
        (‖expSum P lam a (((k + 1 : ℕ) : ℝ))‖ ^ 2 +
          ‖expSum P lam a (-(((k + 1 : ℕ) : ℝ)))‖ ^ 2) :=
      mul_nonneg hnn1 (add_nonneg (by positivity) (by positivity))
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc ρ ^ (k + 1) * (‖expSum P lam a (((k + 1 : ℕ) : ℝ))‖ ^ 2 +
          ‖expSum P lam a (-(((k + 1 : ℕ) : ℝ)))‖ ^ 2)
        ≤ ρ ^ (k + 1) * ((P.card : ℝ) * S + (P.card : ℝ) * S) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hnn1
      _ = (2 * (P.card : ℝ) * S) * ρ ^ (k + 1) := by ring
  have hsumm_term : ∀ r ∈ P, ∀ s ∈ P, Summable fun k : ℕ =>
      ((-Complex.I) * ((ρ : ℂ) * exp2pi (circDisp (lam r) (lam s))) ^ (k + 1) +
        Complex.I * ((ρ : ℂ) * (exp2pi (circDisp (lam r) (lam s)))⁻¹) ^ (k + 1)) := by
    intro r hr s hs
    exact ((summable_pow_succ (norm_rho_mul_exp2pi_lt_one hρ0.le hρ1 _)).mul_left _).add
      ((summable_pow_succ (norm_rho_mul_exp2pi_inv_lt_one hρ0.le hρ1 _)).mul_left _)
  -- inner frequency sums
  have hinner_norm : ∀ k : ℕ,
      ‖∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
        ((-Complex.I) * ((ρ : ℂ) * exp2pi (circDisp (lam r) (lam s))) ^ (k + 1) +
          Complex.I * ((ρ : ℂ) * (exp2pi (circDisp (lam r) (lam s)))⁻¹) ^ (k + 1))‖ ≤
      ρ ^ (k + 1) * (‖expSum P lam a (((k + 1 : ℕ) : ℝ))‖ ^ 2 +
        ‖expSum P lam a (-(((k + 1 : ℕ) : ℝ)))‖ ^ 2) := by
    intro k
    have hinner_eq : (∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
        ((-Complex.I) * ((ρ : ℂ) * exp2pi (circDisp (lam r) (lam s))) ^ (k + 1) +
          Complex.I * ((ρ : ℂ) * (exp2pi (circDisp (lam r) (lam s)))⁻¹) ^ (k + 1))) =
        (-Complex.I) * (((ρ ^ (k + 1) : ℝ) : ℂ) *
          ((‖expSum P lam a (((k + 1 : ℕ) : ℝ))‖ ^ 2 : ℝ) : ℂ)) +
        Complex.I * (((ρ ^ (k + 1) : ℝ) : ℂ) *
          ((‖expSum P lam a (-(((k + 1 : ℕ) : ℝ)))‖ ^ 2 : ℝ) : ℂ)) := by
      rw [expSum_norm_sq_cast, expSum_norm_sq_cast]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      rw [pow_mul_exp2pi_circDisp, pow_mul_exp2pi_circDisp_inv]
      ring
    rw [hinner_eq]
    calc ‖(-Complex.I) * (((ρ ^ (k + 1) : ℝ) : ℂ) *
          ((‖expSum P lam a (((k + 1 : ℕ) : ℝ))‖ ^ 2 : ℝ) : ℂ)) +
        Complex.I * (((ρ ^ (k + 1) : ℝ) : ℂ) *
          ((‖expSum P lam a (-(((k + 1 : ℕ) : ℝ)))‖ ^ 2 : ℝ) : ℂ))‖
        ≤ ‖(-Complex.I) * (((ρ ^ (k + 1) : ℝ) : ℂ) *
            ((‖expSum P lam a (((k + 1 : ℕ) : ℝ))‖ ^ 2 : ℝ) : ℂ))‖ +
          ‖Complex.I * (((ρ ^ (k + 1) : ℝ) : ℂ) *
            ((‖expSum P lam a (-(((k + 1 : ℕ) : ℝ)))‖ ^ 2 : ℝ) : ℂ))‖ :=
          norm_add_le _ _
      _ = ρ ^ (k + 1) * (‖expSum P lam a (((k + 1 : ℕ) : ℝ))‖ ^ 2 +
            ‖expSum P lam a (-(((k + 1 : ℕ) : ℝ)))‖ ^ 2) := by
          simp only [norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
            Real.norm_eq_abs]
          rw [abs_of_nonneg (pow_nonneg hρ0.le _),
            abs_of_nonneg (show (0 : ℝ) ≤
              ‖expSum P lam a (((k + 1 : ℕ) : ℝ))‖ ^ 2 by positivity),
            abs_of_nonneg (show (0 : ℝ) ≤
              ‖expSum P lam a (-(((k + 1 : ℕ) : ℝ)))‖ ^ 2 by positivity)]
          ring
  have hsumm_norms : Summable fun k : ℕ =>
      ‖∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
        ((-Complex.I) * ((ρ : ℂ) * exp2pi (circDisp (lam r) (lam s))) ^ (k + 1) +
          Complex.I * ((ρ : ℂ) * (exp2pi (circDisp (lam r) (lam s)))⁻¹) ^ (k + 1))‖ :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hinner_norm hsummT1
  have hQ1_eq : (∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
      ((2 * sRho ρ (circDisp (lam r) (lam s)) : ℝ) : ℂ)) =
      ∑' k : ℕ, ∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
        ((-Complex.I) * ((ρ : ℂ) * exp2pi (circDisp (lam r) (lam s))) ^ (k + 1) +
          Complex.I * ((ρ : ℂ) * (exp2pi (circDisp (lam r) (lam s)))⁻¹) ^ (k + 1)) := by
    calc (∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
        ((2 * sRho ρ (circDisp (lam r) (lam s)) : ℝ) : ℂ))
        = ∑ r ∈ P, ∑ s ∈ P, ∑' k : ℕ, a r * (starRingEnd ℂ) (a s) *
            ((-Complex.I) * ((ρ : ℂ) * exp2pi (circDisp (lam r) (lam s))) ^ (k + 1) +
              Complex.I * ((ρ : ℂ) * (exp2pi (circDisp (lam r) (lam s)))⁻¹) ^ (k + 1)) := by
          apply Finset.sum_congr rfl
          intro r hr
          apply Finset.sum_congr rfl
          intro s hs
          rw [two_sRho_eq_tsum hρ0.le hρ1]
          exact (Summable.tsum_mul_left _ (hsumm_term r hr s hs)).symm
      _ = ∑' k : ℕ, ∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
            ((-Complex.I) * ((ρ : ℂ) * exp2pi (circDisp (lam r) (lam s))) ^ (k + 1) +
              Complex.I * ((ρ : ℂ) * (exp2pi (circDisp (lam r) (lam s)))⁻¹) ^ (k + 1)) := by
          have step1 : (∑ r ∈ P, ∑ s ∈ P, ∑' k : ℕ, a r * (starRingEnd ℂ) (a s) *
              ((-Complex.I) * ((ρ : ℂ) * exp2pi (circDisp (lam r) (lam s))) ^ (k + 1) +
                Complex.I * ((ρ : ℂ) * (exp2pi (circDisp (lam r) (lam s)))⁻¹) ^ (k + 1))) =
              ∑ r ∈ P, ∑' k : ℕ, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
                ((-Complex.I) * ((ρ : ℂ) * exp2pi (circDisp (lam r) (lam s))) ^ (k + 1) +
                  Complex.I * ((ρ : ℂ) * (exp2pi (circDisp (lam r) (lam s)))⁻¹) ^ (k + 1)) := by
            apply Finset.sum_congr rfl
            intro r hr
            exact (Summable.tsum_finsetSum
              (fun s hs => (hsumm_term r hr s hs).mul_left _)).symm
          rw [step1, ← Summable.tsum_finsetSum (fun r hr =>
            summable_finset_sum_fun P (fun s k => a r * (starRingEnd ℂ) (a s) *
              ((-Complex.I) * ((ρ : ℂ) * exp2pi (circDisp (lam r) (lam s))) ^ (k + 1) +
                Complex.I * ((ρ : ℂ) * (exp2pi (circDisp (lam r) (lam s)))⁻¹) ^ (k + 1)))
              (fun s hs => (hsumm_term r hr s hs).mul_left _))]
  rw [hQ1_eq]
  calc ‖∑' k : ℕ, ∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
        ((-Complex.I) * ((ρ : ℂ) * exp2pi (circDisp (lam r) (lam s))) ^ (k + 1) +
          Complex.I * ((ρ : ℂ) * (exp2pi (circDisp (lam r) (lam s)))⁻¹) ^ (k + 1))‖
      ≤ ∑' k : ℕ, ‖∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
          ((-Complex.I) * ((ρ : ℂ) * exp2pi (circDisp (lam r) (lam s))) ^ (k + 1) +
            Complex.I * ((ρ : ℂ) * (exp2pi (circDisp (lam r) (lam s)))⁻¹) ^ (k + 1))‖ :=
        norm_tsum_le_tsum_norm hsumm_norms
    _ ≤ ∑' k : ℕ, ρ ^ (k + 1) * (‖expSum P lam a (((k + 1 : ℕ) : ℝ))‖ ^ 2 +
          ‖expSum P lam a (-(((k + 1 : ℕ) : ℝ)))‖ ^ 2) :=
        hsumm_norms.tsum_le_tsum hinner_norm hsummT1
    _ ≤ (4 / δ) * ∑ r ∈ P, ‖a r‖ ^ 2 :=
        tsum_expSum_le P lam hδpos hδhalf hlam hsp a

/-- **Remainder bilinear bound:** the `D_ρ` part of the cotangent form
is `≤ (1/(4δ))∑|a_r|²`, since `|D_ρ(θ)| ≲ δ²/|θ|³` is bucket-summable. -/
theorem norm_dRho_bilin_le {ι : Type*} (P : Finset ι) (lam : ι → ℝ) {δ : ℝ}
    (hδpos : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (hlam : ∀ r ∈ P, 0 ≤ lam r ∧ lam r < 1)
    (hsp : ∀ r ∈ P, ∀ s ∈ P, r ≠ s → δ ≤ circDist (lam r) (lam s)) (a : ι → ℂ) :
    ‖∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
      ((2 * dRho (rhoOf δ) (circDisp (lam r) (lam s)) : ℝ) : ℂ)‖ ≤
      (1 / (4 * δ)) * ∑ r ∈ P, ‖a r‖ ^ 2 := by
  set ρ : ℝ := rhoOf δ with hρdef
  have hρ0 : 0 < ρ := rhoOf_pos hδpos
  have hρ1 : ρ < 1 := rhoOf_lt_one hδpos
  have hρhalf : (1 : ℝ) / 2 ≤ ρ := rhoOf_ge_half hδpos hδhalf
  have h1ρle : 1 - ρ ≤ δ := by
    have h := one_sub_rhoOf_le hδpos hδhalf
    rwa [← hρdef] at h
  have hδne : δ ≠ 0 := hδpos.ne'
  set M : ℕ := ⌊1 / (2 * δ)⌋₊ + 1 with hMdef
  have hM : 1 / (2 * δ) ≤ (M : ℝ) := by
    have h := Nat.lt_floor_add_one (1 / (2 * δ))
    rw [hMdef]
    push_cast
    linarith [h]
  set φD : ℝ → ℝ := fun t => (1 - ρ) ^ 2 / (ρ * (4 * t) ^ 3) with hφDdef
  have hφDanti : ∀ {x y : ℝ}, 0 < x → x ≤ y → y ≤ 1 / 2 → φD y ≤ φD x := by
    intro x y hxpos hxley _
    unfold φD
    have hdenpos : (0 : ℝ) < ρ * (4 * x) ^ 3 := by positivity
    apply div_le_div_of_nonneg_left (by positivity) hdenpos
    apply mul_le_mul_of_nonneg_left _ hρ0.le
    apply pow_le_pow_left₀ (by positivity)
    linarith [hxley]
  have hφDnn : ∀ t : ℝ, 0 < t → 0 ≤ φD t := by
    intro t _
    unfold φD
    apply div_nonneg (by positivity)
    positivity
  have hdRho_le : ∀ {r s : ι}, r ∈ P → s ∈ P → s ≠ r →
      |dRho ρ (circDisp (lam r) (lam s))| ≤ φD (|circDisp (lam s) (lam r)|) := by
    intro r s hr hs hsne
    have hrlam := hlam r hr
    have hslam := hlam s hs
    have hθne : circDisp (lam r) (lam s) ≠ 0 := by
      intro hz
      have hsp' : δ ≤ circDist (lam r) (lam s) :=
        hsp r hr s hs (fun h => hsne h.symm)
      rw [← abs_circDisp_eq_circDist hrlam.1 hrlam.2 hslam.1 hslam.2, hz] at hsp'
      simp at hsp'
      linarith [hδpos, hsp']
    have hθpos : 0 < |circDisp (lam r) (lam s)| := abs_pos.mpr hθne
    have hhalf : |circDisp (lam r) (lam s)| ≤ 1 / 2 :=
      abs_circDisp_le_half hrlam.1 hrlam.2 hslam.1 hslam.2
    have habs_eq : |circDisp (lam r) (lam s)| = |circDisp (lam s) (lam r)| := by
      rw [abs_circDisp_eq_circDist hrlam.1 hrlam.2 hslam.1 hslam.2,
        abs_circDisp_eq_circDist hslam.1 hslam.2 hrlam.1 hrlam.2, circDist_comm]
    have hsin : 4 * |circDisp (lam r) (lam s)| ≤
        2 * |Real.sin (Real.pi * circDisp (lam r) (lam s))| := by
      have h := two_mul_abs_le_abs_sin_pi_mul hhalf
      linarith [h]
    have hbound := abs_dRho_le hρ0 hρ1 hθne hhalf
    calc |dRho ρ (circDisp (lam r) (lam s))|
        ≤ (1 - ρ) ^ 2 / (ρ * (2 * |Real.sin (Real.pi * circDisp (lam r) (lam s))|) ^ 3) :=
          hbound
      _ ≤ φD (|circDisp (lam s) (lam r)|) := by
          unfold φD
          rw [← habs_eq]
          apply div_le_div_of_nonneg_left (by positivity)
          · exact mul_pos hρ0 (pow_pos (mul_pos (by norm_num) hθpos) 3)
          · apply mul_le_mul_of_nonneg_left _ hρ0.le
            exact pow_le_pow_left₀ (by positivity) hsin 3
  have hsumφ : ∑ j ∈ Finset.Icc 1 M, φD ((j : ℝ) * δ) ≤ 1 / (16 * δ) := by
    have hterm : ∀ j ∈ Finset.Icc 1 M,
        φD ((j : ℝ) * δ) ≤ (1 / (32 * δ)) * ((j : ℝ)⁻¹) ^ 2 := by
      intro j hj
      obtain ⟨hj1, -⟩ := Finset.mem_Icc.mp hj
      have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
      have hjne : (j : ℝ) ≠ 0 := hjpos.ne'
      have h1ρsq : (1 - ρ) ^ 2 ≤ δ ^ 2 :=
        pow_le_pow_left₀ (by linarith [hρ1.le]) h1ρle 2
      have hdenpos : (0 : ℝ) < ρ * (4 * ((j : ℝ) * δ)) ^ 3 := by positivity
      calc φD ((j : ℝ) * δ) = (1 - ρ) ^ 2 / (ρ * (4 * ((j : ℝ) * δ)) ^ 3) := rfl
        _ ≤ δ ^ 2 / (ρ * (4 * ((j : ℝ) * δ)) ^ 3) := by
            apply div_le_div_of_nonneg_right h1ρsq (by positivity)
        _ ≤ (1 / (32 * δ)) * ((j : ℝ)⁻¹) ^ 2 := by
            rw [div_le_iff₀ hdenpos]
            have heq : ((j : ℝ)⁻¹) ^ 2 * (ρ * (4 * ((j : ℝ) * δ)) ^ 3) =
                64 * ρ * δ ^ 3 * (j : ℝ) := by
              field_simp
              ring
            have heq2 : (1 : ℝ) / (32 * δ) * (64 * ρ * δ ^ 3 * (j : ℝ)) =
                2 * ρ * δ ^ 2 * (j : ℝ) := by
              field_simp
              ring
            rw [mul_assoc, heq, heq2]
            have hge1 : (1 : ℝ) ≤ 2 * ρ * (j : ℝ) := by
              calc (1 : ℝ) = 1 * 1 := by norm_num
                _ ≤ (2 * ρ) * (j : ℝ) :=
                    mul_le_mul (by linarith [hρhalf]) (by exact_mod_cast hj1)
                      (by norm_num) (by linarith [hρhalf])
                _ = 2 * ρ * (j : ℝ) := by ring
            have hprod : (0 : ℝ) ≤ δ ^ 2 * (2 * ρ * (j : ℝ) - 1) :=
              mul_nonneg (by positivity) (by linarith [hge1])
            nlinarith [hprod]
    calc ∑ j ∈ Finset.Icc 1 M, φD ((j : ℝ) * δ)
        ≤ ∑ j ∈ Finset.Icc 1 M, (1 / (32 * δ)) * ((j : ℝ)⁻¹) ^ 2 :=
          Finset.sum_le_sum hterm
      _ = (1 / (32 * δ)) * ∑ j ∈ Finset.Icc 1 M, ((j : ℝ)⁻¹) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ (1 / (32 * δ)) * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two M) (by positivity)
      _ = 1 / (16 * δ) := by field_simp; ring
  apply norm_bilin_le P (fun r s =>
    ((2 * dRho ρ (circDisp (lam r) (lam s)) : ℝ) : ℂ))
  · intro r hr s hs
    simp only [Complex.norm_real, Real.norm_eq_abs]
    rw [circDisp_comm_neg (lam r) (lam s), dRho_neg]
    simp [abs_mul]
  · intro r hr
    have hdiag0 : ‖((2 * dRho ρ (circDisp (lam r) (lam r)) : ℝ) : ℂ)‖ = 0 := by
      simp [circDisp_self, dRho_zero]
    have herase_eq : (∑ s ∈ P, ‖((2 * dRho ρ (circDisp (lam r) (lam s)) : ℝ) : ℂ)‖) =
        ∑ s ∈ P.erase r, ‖((2 * dRho ρ (circDisp (lam r) (lam s)) : ℝ) : ℂ)‖ := by
      rw [← Finset.add_sum_erase P _ hr, hdiag0, zero_add]
    rw [herase_eq]
    calc ∑ s ∈ P.erase r, ‖((2 * dRho ρ (circDisp (lam r) (lam s)) : ℝ) : ℂ)‖
        ≤ ∑ s ∈ P.erase r, 2 * φD (|circDisp (lam s) (lam r)|) := by
          apply Finset.sum_le_sum
          intro s hs
          obtain ⟨hsr, hsP⟩ := Finset.mem_erase.mp hs
          have hnn : ‖((2 * dRho ρ (circDisp (lam r) (lam s)) : ℝ) : ℂ)‖ =
              2 * |dRho ρ (circDisp (lam r) (lam s))| := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
            norm_num
          rw [hnn]
          exact mul_le_mul_of_nonneg_left (hdRho_le hr hsP hsr) (by norm_num)
      _ = 2 * ∑ s ∈ P.erase r, φD (|circDisp (lam s) (lam r)|) := by
          rw [Finset.mul_sum]
      _ ≤ 2 * (2 * ∑ j ∈ Finset.Icc 1 M, φD ((j : ℝ) * δ)) :=
          mul_le_mul_of_nonneg_left
            (sum_bucket_le P lam hδpos hδhalf hlam hsp hφDanti hφDnn hM hr)
            (by norm_num)
      _ ≤ 2 * (2 * (1 / (16 * δ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsumφ (by norm_num)) (by norm_num)
      _ = 1 / (4 * δ) := by field_simp; ring

/-- **Signed Montgomery–Vaughan Hilbert inequality (cotangent form).**
For `δ`-spaced points `λ_r ∈ [0,1)`,
`‖∑_{r≠s} a_r conj(a_s) cot(π·circDisp(λ_r,λ_s))‖ ≤ (5/δ)∑‖a_r‖²`
(the diagonal terms vanish since `cotPi 0 = 0`). Explicit constant `5`
in place of the sharp Montgomery–Vaughan constant. -/
theorem hilbert_cot_le {ι : Type*} (P : Finset ι) (lam : ι → ℝ) {δ : ℝ}
    (hδpos : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (hlam : ∀ r ∈ P, 0 ≤ lam r ∧ lam r < 1)
    (hsp : ∀ r ∈ P, ∀ s ∈ P, r ≠ s → δ ≤ circDist (lam r) (lam s)) (a : ι → ℂ) :
    ‖∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
      ((cotPi (circDisp (lam r) (lam s)) : ℝ) : ℂ)‖ ≤
      (5 / δ) * ∑ r ∈ P, ‖a r‖ ^ 2 := by
  have hρ0 : 0 < rhoOf δ := rhoOf_pos hδpos
  have hρ1 : rhoOf δ < 1 := rhoOf_lt_one hδpos
  have hS0 : (0 : ℝ) ≤ ∑ r ∈ P, ‖a r‖ ^ 2 :=
    Finset.sum_nonneg fun r _ => by positivity
  have hker : ∀ θ : ℝ, ((cotPi θ : ℝ) : ℂ) =
      ((2 * sRho (rhoOf δ) θ : ℝ) : ℂ) + ((2 * dRho (rhoOf δ) θ : ℝ) : ℂ) := by
    intro θ
    unfold dRho
    push_cast
    ring
  have hsum_eq : (∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
      ((cotPi (circDisp (lam r) (lam s)) : ℝ) : ℂ)) =
      (∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
        ((2 * sRho (rhoOf δ) (circDisp (lam r) (lam s)) : ℝ) : ℂ)) +
      (∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
        ((2 * dRho (rhoOf δ) (circDisp (lam r) (lam s)) : ℝ) : ℂ)) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    rw [hker]
    ring
  rw [hsum_eq]
  have hQ1 := norm_sRho_bilin_le P lam hδpos hδhalf hlam hsp a
  have hQ2 := norm_dRho_bilin_le P lam hδpos hδhalf hlam hsp a
  have hle : (4 / δ) * (∑ r ∈ P, ‖a r‖ ^ 2) + (1 / (4 * δ)) * (∑ r ∈ P, ‖a r‖ ^ 2) ≤
      (5 / δ) * ∑ r ∈ P, ‖a r‖ ^ 2 := by
    have heq : (4 / δ) * (∑ r ∈ P, ‖a r‖ ^ 2) + (1 / (4 * δ)) * (∑ r ∈ P, ‖a r‖ ^ 2) =
        (17 / 4) / δ * (∑ r ∈ P, ‖a r‖ ^ 2) := by
      field_simp
      ring
    rw [heq]
    apply mul_le_mul_of_nonneg_right _ hS0
    rw [div_le_div_iff_of_pos_right hδpos]
    norm_num
  calc ‖(∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
        ((2 * sRho (rhoOf δ) (circDisp (lam r) (lam s)) : ℝ) : ℂ)) +
      (∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
        ((2 * dRho (rhoOf δ) (circDisp (lam r) (lam s)) : ℝ) : ℂ))‖
      ≤ ‖∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
          ((2 * sRho (rhoOf δ) (circDisp (lam r) (lam s)) : ℝ) : ℂ)‖ +
        ‖∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
          ((2 * dRho (rhoOf δ) (circDisp (lam r) (lam s)) : ℝ) : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ (4 / δ) * (∑ r ∈ P, ‖a r‖ ^ 2) + (1 / (4 * δ)) * (∑ r ∈ P, ‖a r‖ ^ 2) :=
        add_le_add hQ1 hQ2
    _ ≤ (5 / δ) * ∑ r ∈ P, ‖a r‖ ^ 2 := hle

theorem errCot_zero : errCot 0 = 0 := by
  simp [errCot, cotPi]

/-- **Signed Hilbert inequality (circular displacement form).**
`‖∑_{r≠s} a_r conj(a_s)/circDisp(λ_r,λ_s)‖ ≤ (7π/δ)∑‖a_r‖²`, from
`hilbert_cot_le` via `cot(πθ) = 1/(πθ) + E(θ)`, `|E| ≤ 1`. -/
theorem hilbert_circDisp_le {ι : Type*} (P : Finset ι) (lam : ι → ℝ) {δ : ℝ}
    (hδpos : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (hlam : ∀ r ∈ P, 0 ≤ lam r ∧ lam r < 1)
    (hsp : ∀ r ∈ P, ∀ s ∈ P, r ≠ s → δ ≤ circDist (lam r) (lam s)) (a : ι → ℂ) :
    ‖∑ r ∈ P, ∑ s ∈ P.erase r, a r * (starRingEnd ℂ) (a s) /
      ((circDisp (lam r) (lam s) : ℝ) : ℂ)‖ ≤
      (7 * Real.pi / δ) * ∑ r ∈ P, ‖a r‖ ^ 2 := by
  have hS0 : (0 : ℝ) ≤ ∑ r ∈ P, ‖a r‖ ^ 2 :=
    Finset.sum_nonneg fun r _ => by positivity
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hcot := hilbert_cot_le P lam hδpos hδhalf hlam hsp a
  -- error bilinear bound
  have herr : ‖∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
      ((errCot (circDisp (lam r) (lam s)) : ℝ) : ℂ)‖ ≤
      (3 / (2 * δ)) * ∑ r ∈ P, ‖a r‖ ^ 2 := by
    apply norm_bilin_le P (fun r s => ((errCot (circDisp (lam r) (lam s)) : ℝ) : ℂ))
    · intro r hr s hs
      simp only [Complex.norm_real, Real.norm_eq_abs]
      rw [circDisp_comm_neg (lam r) (lam s), errCot_neg, abs_neg]
    · intro r hr
      have hcard := card_le_of_spaced_circle P lam hδpos hδhalf hlam hsp
      calc ∑ s ∈ P, ‖((errCot (circDisp (lam r) (lam s)) : ℝ) : ℂ)‖
          ≤ ∑ s ∈ P, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro s hs
            rw [Complex.norm_real, Real.norm_eq_abs]
            by_cases hrs : s = r
            · subst hrs
              simp [circDisp_self, errCot_zero]
            · have hrlam := hlam r hr
              have hslam := hlam s hs
              have hθne : circDisp (lam r) (lam s) ≠ 0 := by
                intro hz
                have hsp' : δ ≤ circDist (lam r) (lam s) :=
                  hsp r hr s hs (fun h => hrs h.symm)
                rw [← abs_circDisp_eq_circDist hrlam.1 hrlam.2 hslam.1 hslam.2, hz] at hsp'
                simp at hsp'
                linarith [hδpos, hsp']
              exact abs_errCot_le_one hθne
                (abs_circDisp_le_half hrlam.1 hrlam.2 hslam.1 hslam.2)
        _ = (P.card : ℝ) := by simp
        _ ≤ 3 / (2 * δ) := hcard
  -- per-pair identity
  have hpair : ∀ r ∈ P, ∀ s ∈ P.erase r,
      a r * (starRingEnd ℂ) (a s) / ((circDisp (lam r) (lam s) : ℝ) : ℂ) =
        (Real.pi : ℂ) * (a r * (starRingEnd ℂ) (a s) *
          ((cotPi (circDisp (lam r) (lam s)) : ℝ) : ℂ)) -
        (Real.pi : ℂ) * (a r * (starRingEnd ℂ) (a s) *
          ((errCot (circDisp (lam r) (lam s)) : ℝ) : ℂ)) := by
    intro r hr s hs
    obtain ⟨hsr, hsP⟩ := Finset.mem_erase.mp hs
    have hrlam := hlam r hr
    have hslam := hlam s hsP
    have hθne : circDisp (lam r) (lam s) ≠ 0 := by
      intro hz
      have hsp' : δ ≤ circDist (lam r) (lam s) :=
        hsp r hr s hsP (fun h => hsr h.symm)
      rw [← abs_circDisp_eq_circDist hrlam.1 hrlam.2 hslam.1 hslam.2, hz] at hsp'
      simp at hsp'
      linarith [hδpos, hsp']
    have hreal : (circDisp (lam r) (lam s))⁻¹ =
        Real.pi * cotPi (circDisp (lam r) (lam s)) -
          Real.pi * errCot (circDisp (lam r) (lam s)) := by
      unfold errCot
      have hπne : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp
      ring
    have hcast : (((circDisp (lam r) (lam s))⁻¹ : ℝ) : ℂ) =
        (Real.pi : ℂ) * ((cotPi (circDisp (lam r) (lam s)) : ℝ) : ℂ) -
          (Real.pi : ℂ) * ((errCot (circDisp (lam r) (lam s)) : ℝ) : ℂ) := by
      rw [hreal]
      push_cast
      ring
    rw [div_eq_mul_inv, ← Complex.ofReal_inv] at *
    rw [hcast] at *
    ring
  have hsum_eq : (∑ r ∈ P, ∑ s ∈ P.erase r, a r * (starRingEnd ℂ) (a s) /
      ((circDisp (lam r) (lam s) : ℝ) : ℂ)) =
      (Real.pi : ℂ) * (∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
        ((cotPi (circDisp (lam r) (lam s)) : ℝ) : ℂ)) -
      (Real.pi : ℂ) * (∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
        ((errCot (circDisp (lam r) (lam s)) : ℝ) : ℂ)) := by
    have herase_cot : ∀ r ∈ P, (∑ s ∈ P.erase r, a r * (starRingEnd ℂ) (a s) *
        ((cotPi (circDisp (lam r) (lam s)) : ℝ) : ℂ)) =
        ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
          ((cotPi (circDisp (lam r) (lam s)) : ℝ) : ℂ) := by
      intro r hr
      rw [← Finset.add_sum_erase P _ hr]
      simp [circDisp_self, cotPi_zero]
    have herase_err : ∀ r ∈ P, (∑ s ∈ P.erase r, a r * (starRingEnd ℂ) (a s) *
        ((errCot (circDisp (lam r) (lam s)) : ℝ) : ℂ)) =
        ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
          ((errCot (circDisp (lam r) (lam s)) : ℝ) : ℂ) := by
      intro r hr
      rw [← Finset.add_sum_erase P _ hr]
      simp [circDisp_self, errCot_zero]
    calc (∑ r ∈ P, ∑ s ∈ P.erase r, a r * (starRingEnd ℂ) (a s) /
        ((circDisp (lam r) (lam s) : ℝ) : ℂ))
        = ∑ r ∈ P, ∑ s ∈ P.erase r,
            ((Real.pi : ℂ) * (a r * (starRingEnd ℂ) (a s) *
              ((cotPi (circDisp (lam r) (lam s)) : ℝ) : ℂ)) -
            (Real.pi : ℂ) * (a r * (starRingEnd ℂ) (a s) *
              ((errCot (circDisp (lam r) (lam s)) : ℝ) : ℂ))) := by
          apply Finset.sum_congr rfl
          intro r hr
          apply Finset.sum_congr rfl
          intro s hs
          exact hpair r hr s hs
      _ = (Real.pi : ℂ) * (∑ r ∈ P, ∑ s ∈ P.erase r, a r * (starRingEnd ℂ) (a s) *
            ((cotPi (circDisp (lam r) (lam s)) : ℝ) : ℂ)) -
          (Real.pi : ℂ) * (∑ r ∈ P, ∑ s ∈ P.erase r, a r * (starRingEnd ℂ) (a s) *
            ((errCot (circDisp (lam r) (lam s)) : ℝ) : ℂ)) := by
          simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (Real.pi : ℂ) * (∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
            ((cotPi (circDisp (lam r) (lam s)) : ℝ) : ℂ)) -
          (Real.pi : ℂ) * (∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
            ((errCot (circDisp (lam r) (lam s)) : ℝ) : ℂ)) := by
          congr 1
          · congr 1
            apply Finset.sum_congr rfl
            intro r hr
            exact herase_cot r hr
          · congr 1
            apply Finset.sum_congr rfl
            intro r hr
            exact herase_err r hr
  rw [hsum_eq]
  have hnormπ : ‖(Real.pi : ℂ)‖ = Real.pi := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hπ]
  have hle2 : Real.pi * ((5 / δ) * (∑ r ∈ P, ‖a r‖ ^ 2)) +
      Real.pi * ((3 / (2 * δ)) * (∑ r ∈ P, ‖a r‖ ^ 2)) ≤
      (7 * Real.pi / δ) * ∑ r ∈ P, ‖a r‖ ^ 2 := by
    have heq : Real.pi * ((5 / δ) * (∑ r ∈ P, ‖a r‖ ^ 2)) +
        Real.pi * ((3 / (2 * δ)) * (∑ r ∈ P, ‖a r‖ ^ 2)) =
        (13 * Real.pi / 2) / δ * (∑ r ∈ P, ‖a r‖ ^ 2) := by
      field_simp
      ring
    rw [heq]
    apply mul_le_mul_of_nonneg_right _ hS0
    rw [div_le_div_iff_of_pos_right hδpos]
    have hπnn : (0 : ℝ) ≤ Real.pi := hπ.le
    nlinarith [hπnn]
  calc ‖(Real.pi : ℂ) * (∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
        ((cotPi (circDisp (lam r) (lam s)) : ℝ) : ℂ)) -
      (Real.pi : ℂ) * (∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
        ((errCot (circDisp (lam r) (lam s)) : ℝ) : ℂ))‖
      ≤ ‖(Real.pi : ℂ) * (∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
          ((cotPi (circDisp (lam r) (lam s)) : ℝ) : ℂ))‖ +
        ‖(Real.pi : ℂ) * (∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
          ((errCot (circDisp (lam r) (lam s)) : ℝ) : ℂ))‖ :=
        norm_sub_le _ _
    _ = Real.pi * ‖∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
          ((cotPi (circDisp (lam r) (lam s)) : ℝ) : ℂ)‖ +
        Real.pi * ‖∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
          ((errCot (circDisp (lam r) (lam s)) : ℝ) : ℂ)‖ := by
        rw [norm_mul, norm_mul, hnormπ]
    _ ≤ Real.pi * ((5 / δ) * (∑ r ∈ P, ‖a r‖ ^ 2)) +
        Real.pi * ((3 / (2 * δ)) * (∑ r ∈ P, ‖a r‖ ^ 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left hcot hπ.le)
          (mul_le_mul_of_nonneg_left herr hπ.le)
    _ ≤ (7 * Real.pi / δ) * ∑ r ∈ P, ‖a r‖ ^ 2 := hle2

theorem cotPi_add_one (θ : ℝ) : cotPi (θ + 1) = cotPi θ := by
  unfold cotPi
  have e : Real.pi * (θ + 1) = Real.pi * θ + Real.pi := by ring
  rw [e, Real.cos_add_pi, Real.sin_add_pi, neg_div_neg_eq]

theorem cotPi_sub_one (θ : ℝ) : cotPi (θ - 1) = cotPi θ := by
  unfold cotPi
  have e : Real.pi * (θ - 1) = Real.pi * θ - Real.pi := by ring
  rw [e, Real.cos_sub_pi, Real.sin_sub_pi, neg_div_neg_eq]

/-- Cardinality of `δ`-separated points on the line in an interval of
length `D`: at most `D/δ + 1`. -/
theorem card_le_of_spaced_line {ι : Type*} (P : Finset ι) (lam : ι → ℝ) {δ : ℝ}
    (hδpos : 0 < δ)
    (hsp : ∀ r ∈ P, ∀ s ∈ P, r ≠ s → δ ≤ |lam r - lam s|)
    {r0 : ι} (_hr0 : r0 ∈ P) (hmin : ∀ r ∈ P, lam r0 ≤ lam r)
    {D : ℝ} (hD : ∀ r ∈ P, lam r - lam r0 ≤ D) (hDnn : 0 ≤ D) :
    (P.card : ℝ) ≤ D / δ + 1 := by
  set f : ι → ℕ := fun r => ⌊(lam r - lam r0) / δ⌋₊ with hfdef
  set N : ℕ := ⌊D / δ⌋₊ with hNdef
  have hmaps : ∀ r ∈ P, f r ∈ Finset.range (N + 1) := by
    intro r hr
    have h1 : (lam r - lam r0) / δ ≤ D / δ :=
      div_le_div_of_nonneg_right (hD r hr) hδpos.le
    have h2 : f r ≤ N := Nat.floor_mono h1
    simp only [Finset.mem_range]
    omega
  have hinj : Set.InjOn f P := by
    intro r hr s hs hfs
    by_contra hne
    have hrP : r ∈ P := hr
    have hsP : s ∈ P := hs
    set j := f r with hjdef
    have hrge : (j : ℝ) ≤ (lam r - lam r0) / δ :=
      Nat.floor_le (div_nonneg (sub_nonneg.mpr (hmin r hrP)) hδpos.le)
    have hrlt : (lam r - lam r0) / δ < (j : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hsge : (j : ℝ) ≤ (lam s - lam r0) / δ := by
      have h : (f s : ℝ) ≤ (lam s - lam r0) / δ :=
        Nat.floor_le (div_nonneg (sub_nonneg.mpr (hmin s hsP)) hδpos.le)
      rwa [← hfs] at h
    have hslt : (lam s - lam r0) / δ < (j : ℝ) + 1 := by
      have h : (lam s - lam r0) / δ < ((⌊(lam s - lam r0) / δ⌋₊ : ℕ) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hfs' : ⌊(lam s - lam r0) / δ⌋₊ = j := hfs.symm
      rwa [hfs'] at h
    have hlt : |lam r - lam s| < δ := by
      have hdiff : |((lam r - lam r0) / δ) - ((lam s - lam r0) / δ)| < 1 := by
        rw [abs_lt]; constructor <;> linarith [hrge, hrlt, hsge, hslt]
      have heq : ((lam r - lam r0) / δ) - ((lam s - lam r0) / δ) =
          (lam r - lam s) / δ := by ring
      rw [heq, abs_div, abs_of_pos hδpos, div_lt_iff₀ hδpos] at hdiff
      simpa using hdiff
    have hsp' : δ ≤ |lam r - lam s| := hsp r hrP s hsP hne
    linarith [hlt, hsp']
  have hcard : P.card ≤ N + 1 := by
    have h := Finset.card_le_card_of_injOn f hmaps hinj
    simpa using h
  have hNle : (N : ℝ) ≤ D / δ := by
    rw [hNdef]
    exact Nat.floor_le (div_nonneg hDnn hδpos.le)
  have h1 : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
  have h2 : (P.card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
  linarith [h2, h1 ▸ h2, hNle]

/-- **Signed Hilbert inequality on the line (Montgomery–Vaughan).**
For `δ`-separated real points `λ_r`,
`‖∑_{r≠s} a_r conj(a_s)/(λ_r-λ_s)‖ ≤ (6π/δ)∑‖a_r‖²`, by transporting
the circular cotangent form to a circle of circumference `Λ = 2D+2δ`
(`D` = diameter) and using `cot(πθ) = 1/(πθ) + E(θ)`, `|E| ≤ 1`. -/
theorem hilbert_signed_le_line {ι : Type*} (P : Finset ι) (lam : ι → ℝ) {δ : ℝ}
    (hδpos : 0 < δ)
    (hsp : ∀ r ∈ P, ∀ s ∈ P, r ≠ s → δ ≤ |lam r - lam s|) (a : ι → ℂ) :
    ‖∑ r ∈ P, ∑ s ∈ P.erase r, a r * (starRingEnd ℂ) (a s) /
      ((lam r - lam s : ℝ) : ℂ)‖ ≤
      (6 * Real.pi / δ) * ∑ r ∈ P, ‖a r‖ ^ 2 := by
  have hS0 : (0 : ℝ) ≤ ∑ r ∈ P, ‖a r‖ ^ 2 :=
    Finset.sum_nonneg fun r _ => by positivity
  have hδne : δ ≠ 0 := hδpos.ne'
  rcases Finset.eq_empty_or_nonempty P with rfl | hPne
  · simp
  · obtain ⟨rmin, hrminP, hmin⟩ := Finset.exists_min_image P lam hPne
    obtain ⟨rmax, hrmaxP, hmax⟩ := Finset.exists_max_image P lam hPne
    set D : ℝ := lam rmax - lam rmin with hDdef
    set Λ : ℝ := 2 * D + 2 * δ with hΛdef
    have hDnn : 0 ≤ D := by
      have h := hmin rmax hrmaxP
      rw [hDdef]
      linarith [h]
    have hΛpos : 0 < Λ := by
      rw [hΛdef]; linarith [hDnn, hδpos]
    have hΛne : Λ ≠ 0 := hΛpos.ne'
    have hlamD : ∀ r ∈ P, lam r - lam rmin ≤ D := by
      intro r hr
      have h := hmax r hr
      rw [hDdef]
      linarith [h]
    set lam' : ι → ℝ := fun r => (lam r - lam rmin) / Λ with hlam'def
    have hlam'diff : ∀ r s : ι, lam' r - lam' s = (lam r - lam s) / Λ := by
      intro r s
      show ((lam r - lam rmin) / Λ) - ((lam s - lam rmin) / Λ) = (lam r - lam s) / Λ
      rw [← sub_div]
      congr 1
      ring
    have hlam' : ∀ r ∈ P, 0 ≤ lam' r ∧ lam' r < 1 := by
      intro r hr
      constructor
      · show (0 : ℝ) ≤ (lam r - lam rmin) / Λ
        exact div_nonneg (sub_nonneg.mpr (hmin r hr)) hΛpos.le
      · show (lam r - lam rmin) / Λ < 1
        rw [div_lt_one hΛpos]
        have h1 := hlamD r hr
        rw [hΛdef]
        linarith [h1, hDnn, hδpos]
    have hsp' : ∀ r ∈ P, ∀ s ∈ P, r ≠ s → δ / Λ ≤ circDist (lam' r) (lam' s) := by
      intro r hr s hs hne
      have habsle : |lam r - lam s| ≤ D := by
        rw [hDdef, abs_le]
        constructor
        · have h1 := hmin r hr
          have h2 := hmax s hs
          linarith [h1, h2]
        · have h1 := hmin s hs
          have h2 := hmax r hr
          linarith [h1, h2]
      have hdiff_abs : |lam' r - lam' s| = |lam r - lam s| / Λ := by
        rw [hlam'diff, abs_div, abs_of_pos hΛpos]
      unfold circDist
      apply le_min
      · rw [hdiff_abs]
        exact div_le_div_of_nonneg_right (hsp r hr s hs hne) hΛpos.le
      · have e : (1 : ℝ) - |lam' r - lam' s| = (Λ - |lam r - lam s|) / Λ := by
          rw [hdiff_abs]
          field_simp
        rw [e]
        apply div_le_div_of_nonneg_right _ hΛpos.le
        rw [hΛdef]
        linarith [habsle, hDnn, hδpos]
    have hδ'pos : 0 < δ / Λ := div_pos hδpos hΛpos
    have hδ'half : δ / Λ ≤ 1 / 2 := by
      rw [div_le_iff₀ hΛpos, hΛdef]
      linarith [hDnn, hδpos]
    have hcot' := hilbert_cot_le P lam' hδ'pos hδ'half hlam' hsp' a
    -- cardinality bound `#P ≤ Λ/δ`
    have hcardΛ : (P.card : ℝ) ≤ Λ / δ := by
      have hcard := card_le_of_spaced_line P lam hδpos hsp hrminP hmin hlamD hDnn
      have hDδnn : (0 : ℝ) ≤ D / δ := div_nonneg hDnn hδpos.le
      have heq : Λ / δ = 2 * (D / δ) + 2 := by
        rw [hΛdef]
        field_simp
      rw [heq]
      linarith [hcard, hDδnn]
    -- error bilinear bound
    have herr : ‖∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
        ((errCot ((lam r - lam s) / Λ) : ℝ) : ℂ)‖ ≤ (Λ / δ) * ∑ r ∈ P, ‖a r‖ ^ 2 := by
      apply norm_bilin_le P (fun r s => ((errCot ((lam r - lam s) / Λ) : ℝ) : ℂ))
      · intro r hr s hs
        simp only [Complex.norm_real, Real.norm_eq_abs]
        rw [show (lam s - lam r) / Λ = -((lam r - lam s) / Λ) by ring, errCot_neg, abs_neg]
      · intro r hr
        calc ∑ s ∈ P, ‖((errCot ((lam r - lam s) / Λ) : ℝ) : ℂ)‖
            ≤ ∑ s ∈ P, (1 : ℝ) := by
              apply Finset.sum_le_sum
              intro s hs
              rw [Complex.norm_real, Real.norm_eq_abs]
              by_cases hrs : s = r
              · subst hrs
                simp [errCot_zero]
              · have hdiffne : lam r - lam s ≠ 0 := by
                  intro hz
                  have hsp' : δ ≤ |lam r - lam s| :=
                    hsp r hr s hs (fun h => hrs h.symm)
                  rw [sub_eq_zero] at hz
                  rw [hz] at hsp'
                  simp at hsp'
                  linarith [hδpos, hsp']
                have hargne : (lam r - lam s) / Λ ≠ 0 := div_ne_zero hdiffne hΛne
                have harghalf : |(lam r - lam s) / Λ| ≤ 1 / 2 := by
                  rw [abs_div, abs_of_pos hΛpos, div_le_iff₀ hΛpos]
                  have habsle : |lam r - lam s| ≤ D := by
                    rw [hDdef, abs_le]
                    constructor
                    · have h1 := hmin r hr
                      have h2 := hmax s hs
                      linarith [h1, h2]
                    · have h1 := hmin s hs
                      have h2 := hmax r hr
                      linarith [h1, h2]
                  rw [hΛdef] at *
                  linarith [habsle, hDnn, hδpos]
                exact abs_errCot_le_one hargne harghalf
          _ = (P.card : ℝ) := by simp
          _ ≤ Λ / δ := hcardΛ
    -- per-pair identity
    have hpair : ∀ r ∈ P, ∀ s ∈ P.erase r,
        a r * (starRingEnd ℂ) (a s) / ((lam r - lam s : ℝ) : ℂ) =
          ((Real.pi / Λ : ℝ) : ℂ) * (a r * (starRingEnd ℂ) (a s) *
            ((cotPi (circDisp (lam' r) (lam' s)) : ℝ) : ℂ)) -
          ((Real.pi / Λ : ℝ) : ℂ) * (a r * (starRingEnd ℂ) (a s) *
            ((errCot ((lam r - lam s) / Λ) : ℝ) : ℂ)) := by
      intro r hr s hs
      obtain ⟨hsr, hsP⟩ := Finset.mem_erase.mp hs
      have hdiffne : lam r - lam s ≠ 0 := by
        intro hz
        have hsp' : δ ≤ |lam r - lam s| := hsp r hr s hsP (fun h => hsr h.symm)
        rw [sub_eq_zero] at hz
        rw [hz] at hsp'
        simp at hsp'
        linarith [hδpos, hsp']
      have hcotθ : cotPi (circDisp (lam' r) (lam' s)) = cotPi ((lam r - lam s) / Λ) := by
        unfold circDisp
        split_ifs with h1 h2
        · rw [hlam'diff]
          exact cotPi_sub_one _
        · rw [hlam'diff]
          exact cotPi_add_one _
        · rw [hlam'diff]
      have hreal : (lam r - lam s)⁻¹ =
          (Real.pi / Λ) * cotPi ((lam r - lam s) / Λ) -
            (Real.pi / Λ) * errCot ((lam r - lam s) / Λ) := by
        unfold errCot
        have hπne : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp
        ring
      have hcast : (((lam r - lam s)⁻¹ : ℝ) : ℂ) =
          ((Real.pi / Λ : ℝ) : ℂ) * ((cotPi ((lam r - lam s) / Λ) : ℝ) : ℂ) -
            ((Real.pi / Λ : ℝ) : ℂ) * ((errCot ((lam r - lam s) / Λ) : ℝ) : ℂ) := by
        rw [hreal]
        push_cast
        ring
      rw [hcotθ]
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, hcast]
      ring
    have hsum_eq : (∑ r ∈ P, ∑ s ∈ P.erase r, a r * (starRingEnd ℂ) (a s) /
        ((lam r - lam s : ℝ) : ℂ)) =
        ((Real.pi / Λ : ℝ) : ℂ) * (∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
          ((cotPi (circDisp (lam' r) (lam' s)) : ℝ) : ℂ)) -
        ((Real.pi / Λ : ℝ) : ℂ) * (∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
          ((errCot ((lam r - lam s) / Λ) : ℝ) : ℂ)) := by
      have herase_cot : ∀ r ∈ P, (∑ s ∈ P.erase r, a r * (starRingEnd ℂ) (a s) *
          ((cotPi (circDisp (lam' r) (lam' s)) : ℝ) : ℂ)) =
          ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
            ((cotPi (circDisp (lam' r) (lam' s)) : ℝ) : ℂ) := by
        intro r hr
        rw [← Finset.add_sum_erase P _ hr]
        simp [circDisp_self, cotPi_zero]
      have herase_err : ∀ r ∈ P, (∑ s ∈ P.erase r, a r * (starRingEnd ℂ) (a s) *
          ((errCot ((lam r - lam s) / Λ) : ℝ) : ℂ)) =
          ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
            ((errCot ((lam r - lam s) / Λ) : ℝ) : ℂ) := by
        intro r hr
        rw [← Finset.add_sum_erase P _ hr]
        simp [errCot_zero]
      calc (∑ r ∈ P, ∑ s ∈ P.erase r, a r * (starRingEnd ℂ) (a s) /
          ((lam r - lam s : ℝ) : ℂ))
          = ∑ r ∈ P, ∑ s ∈ P.erase r,
              (((Real.pi / Λ : ℝ) : ℂ) * (a r * (starRingEnd ℂ) (a s) *
                ((cotPi (circDisp (lam' r) (lam' s)) : ℝ) : ℂ)) -
              ((Real.pi / Λ : ℝ) : ℂ) * (a r * (starRingEnd ℂ) (a s) *
                ((errCot ((lam r - lam s) / Λ) : ℝ) : ℂ))) := by
            apply Finset.sum_congr rfl
            intro r hr
            apply Finset.sum_congr rfl
            intro s hs
            exact hpair r hr s hs
        _ = ((Real.pi / Λ : ℝ) : ℂ) * (∑ r ∈ P, ∑ s ∈ P.erase r, a r * (starRingEnd ℂ) (a s) *
              ((cotPi (circDisp (lam' r) (lam' s)) : ℝ) : ℂ)) -
            ((Real.pi / Λ : ℝ) : ℂ) * (∑ r ∈ P, ∑ s ∈ P.erase r, a r * (starRingEnd ℂ) (a s) *
              ((errCot ((lam r - lam s) / Λ) : ℝ) : ℂ)) := by
            simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = ((Real.pi / Λ : ℝ) : ℂ) * (∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
              ((cotPi (circDisp (lam' r) (lam' s)) : ℝ) : ℂ)) -
            ((Real.pi / Λ : ℝ) : ℂ) * (∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
              ((errCot ((lam r - lam s) / Λ) : ℝ) : ℂ)) := by
            congr 1
            · congr 1
              apply Finset.sum_congr rfl
              intro r hr
              exact herase_cot r hr
            · congr 1
              apply Finset.sum_congr rfl
              intro r hr
              exact herase_err r hr
    rw [hsum_eq]
    have hCnorm : ‖((Real.pi / Λ : ℝ) : ℂ)‖ = Real.pi / Λ := by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg Real.pi_pos.le hΛpos.le)]
    have hcot'bound : Real.pi / Λ *
        (‖∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
          ((cotPi (circDisp (lam' r) (lam' s)) : ℝ) : ℂ)‖) ≤
        (5 * Real.pi / δ) * ∑ r ∈ P, ‖a r‖ ^ 2 := by
      have h1 : Real.pi / Λ * ((5 / (δ / Λ)) * (∑ r ∈ P, ‖a r‖ ^ 2)) =
          (5 * Real.pi / δ) * ∑ r ∈ P, ‖a r‖ ^ 2 := by
        field_simp
      have hnn : (0 : ℝ) ≤ Real.pi / Λ := div_nonneg Real.pi_pos.le hΛpos.le
      calc Real.pi / Λ * ‖∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
            ((cotPi (circDisp (lam' r) (lam' s)) : ℝ) : ℂ)‖
          ≤ Real.pi / Λ * ((5 / (δ / Λ)) * (∑ r ∈ P, ‖a r‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hcot' hnn
        _ = (5 * Real.pi / δ) * ∑ r ∈ P, ‖a r‖ ^ 2 := h1
    have herrbound : Real.pi / Λ *
        (‖∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
          ((errCot ((lam r - lam s) / Λ) : ℝ) : ℂ)‖) ≤
        (Real.pi / δ) * ∑ r ∈ P, ‖a r‖ ^ 2 := by
      have h1 : Real.pi / Λ * ((Λ / δ) * (∑ r ∈ P, ‖a r‖ ^ 2)) =
          (Real.pi / δ) * ∑ r ∈ P, ‖a r‖ ^ 2 := by
        field_simp
      have hnn : (0 : ℝ) ≤ Real.pi / Λ := div_nonneg Real.pi_pos.le hΛpos.le
      calc Real.pi / Λ * ‖∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
            ((errCot ((lam r - lam s) / Λ) : ℝ) : ℂ)‖
          ≤ Real.pi / Λ * ((Λ / δ) * (∑ r ∈ P, ‖a r‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left herr hnn
        _ = (Real.pi / δ) * ∑ r ∈ P, ‖a r‖ ^ 2 := h1
    have hle2 : (5 * Real.pi / δ) * (∑ r ∈ P, ‖a r‖ ^ 2) +
        (Real.pi / δ) * (∑ r ∈ P, ‖a r‖ ^ 2) =
        (6 * Real.pi / δ) * ∑ r ∈ P, ‖a r‖ ^ 2 := by ring
    calc ‖((Real.pi / Λ : ℝ) : ℂ) * (∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
          ((cotPi (circDisp (lam' r) (lam' s)) : ℝ) : ℂ)) -
        ((Real.pi / Λ : ℝ) : ℂ) * (∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
          ((errCot ((lam r - lam s) / Λ) : ℝ) : ℂ))‖
        ≤ ‖((Real.pi / Λ : ℝ) : ℂ) * (∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
            ((cotPi (circDisp (lam' r) (lam' s)) : ℝ) : ℂ))‖ +
          ‖((Real.pi / Λ : ℝ) : ℂ) * (∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
            ((errCot ((lam r - lam s) / Λ) : ℝ) : ℂ))‖ :=
          norm_sub_le _ _
      _ = Real.pi / Λ * ‖∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
            ((cotPi (circDisp (lam' r) (lam' s)) : ℝ) : ℂ)‖ +
          Real.pi / Λ * ‖∑ r ∈ P, ∑ s ∈ P, a r * (starRingEnd ℂ) (a s) *
            ((errCot ((lam r - lam s) / Λ) : ℝ) : ℂ)‖ := by
          rw [norm_mul, norm_mul, hCnorm]
      _ ≤ (5 * Real.pi / δ) * (∑ r ∈ P, ‖a r‖ ^ 2) +
          (Real.pi / δ) * (∑ r ∈ P, ‖a r‖ ^ 2) :=
          add_le_add hcot'bound herrbound
      _ = (6 * Real.pi / δ) * ∑ r ∈ P, ‖a r‖ ^ 2 := hle2

/-- Twisted coefficients `b_r e^{-2πi k λ_r}` (preserve `∑‖b_r‖²`). -/
noncomputable def twistB {ι : Type*} (b : ι → ℂ) (lam : ι → ℝ) (k : ℕ) (r : ι) : ℂ :=
  b r * exp2pi (-(((k : ℝ)) * lam r))

theorem norm_twistB {ι : Type*} (b : ι → ℂ) (lam : ι → ℝ) (k : ℕ) (r : ι) :
    ‖twistB b lam k r‖ = ‖b r‖ := by
  unfold twistB
  rw [norm_mul, norm_exp2pi, mul_one]

theorem twistB_mul_conj {ι : Type*} (b : ι → ℂ) (lam : ι → ℝ) (k : ℕ) (r s : ι) :
    twistB b lam k r * (starRingEnd ℂ) (twistB b lam k s) =
      b r * (starRingEnd ℂ) (b s) *
        (exp2pi (circDisp (lam s) (lam r))) ^ k := by
  unfold twistB
  rw [map_mul, conj_exp2pi]
  simp only [neg_neg]
  have hpow : (exp2pi (circDisp (lam s) (lam r))) ^ k =
      exp2pi (((k : ℝ)) * lam s) * exp2pi (-(((k : ℝ)) * lam r)) := by
    calc (exp2pi (circDisp (lam s) (lam r))) ^ k
        = (exp2pi (lam s - lam r)) ^ k := by
          rw [exp2pi_sub_eq_exp2pi_circDisp]
      _ = exp2pi (((k : ℝ)) * (lam s - lam r)) := (exp2pi_nat_mul _ _).symm
      _ = exp2pi (((k : ℝ)) * lam s) * exp2pi (-(((k : ℝ)) * lam r)) := by
          rw [← exp2pi_add]
          congr 1
          ring
  rw [hpow]
  ring

/-- **Dual additive large sieve (sharp).** For `δ`-spaced points,
`∑_{n≤N}‖∑_r b_r e^{-2πinλ_r}‖² ≤ (N + 1 + 13/(2δ))∑‖b_r‖²`, with no
logarithm: the geometric kernel is written exactly via
`cot(πθ) = i(z+1)/(z-1)`, the `z^k·cot` forms are absorbed by twisting
`b_r ↦ b_r e^{-2πikλ_r}`, and `hilbert_cot_le` applies. -/
theorem dual_additive_sharp {ι : Type*} (P : Finset ι) (lam : ι → ℝ) {δ : ℝ}
    (hδpos : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (hlam : ∀ r ∈ P, 0 ≤ lam r ∧ lam r < 1)
    (hsp : ∀ r ∈ P, ∀ s ∈ P, r ≠ s → δ ≤ circDist (lam r) (lam s))
    (N : ℕ) (b : ι → ℂ) :
    (∑ n ∈ Finset.Icc 1 N,
      ‖∑ r ∈ P, b r * exp2pi (-((n : ℝ) * lam r))‖ ^ 2) ≤
      ((N : ℝ) + 1 + 13 / (2 * δ)) * ∑ r ∈ P, ‖b r‖ ^ 2 := by
  set S : ℝ := ∑ r ∈ P, ‖b r‖ ^ 2 with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun r _ => by positivity
  have hδne : δ ≠ 0 := hδpos.ne'
  -- expansion of the square (as in Phase 132 `dual_additive_le`)
  have hexp : (((∑ n ∈ Finset.Icc 1 N,
        ‖∑ r ∈ P, b r * exp2pi (-((n : ℝ) * lam r))‖ ^ 2 : ℝ)) : ℂ) =
      ∑ r ∈ P, ∑ s ∈ P, b r * (starRingEnd ℂ) (b s) *
        (∑ n ∈ Finset.Icc 1 N, exp2pi ((n : ℝ) * circDisp (lam s) (lam r))) := by
    have hterm : ∀ n : ℕ,
        ((‖∑ r ∈ P, b r * exp2pi (-((n : ℝ) * lam r))‖ ^ 2 : ℝ) : ℂ) =
          ∑ r ∈ P, ∑ s ∈ P, b r * (starRingEnd ℂ) (b s) *
            exp2pi ((n : ℝ) * circDisp (lam s) (lam r)) := by
      intro n
      have hns : ((‖∑ r ∈ P, b r * exp2pi (-((n : ℝ) * lam r))‖ ^ 2 : ℝ) : ℂ) =
          (∑ r ∈ P, b r * exp2pi (-((n : ℝ) * lam r))) *
            (starRingEnd ℂ) (∑ r ∈ P, b r * exp2pi (-((n : ℝ) * lam r))) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hns, map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [map_mul]
      have hconjF : (starRingEnd ℂ) (exp2pi (-((n : ℝ) * lam s))) =
          exp2pi ((n : ℝ) * lam s) := by
        rw [conj_exp2pi]
        congr 2
        ring
      have eF : exp2pi (-((n : ℝ) * lam r)) *
          (starRingEnd ℂ) (exp2pi (-((n : ℝ) * lam s))) =
          exp2pi ((n : ℝ) * circDisp (lam s) (lam r)) := by
        rw [hconjF, ← exp2pi_add]
        have harg : -((n : ℝ) * lam r) + (n : ℝ) * lam s =
            (n : ℝ) * (lam s - lam r) := by ring
        rw [harg, exp2pi_nat_mul, exp2pi_nat_mul, exp2pi_sub_eq_exp2pi_circDisp]
      calc b r * exp2pi (-((n : ℝ) * lam r)) *
            ((starRingEnd ℂ) (b s) *
              (starRingEnd ℂ) (exp2pi (-((n : ℝ) * lam s))))
          = b r * (starRingEnd ℂ) (b s) *
              (exp2pi (-((n : ℝ) * lam r)) *
                (starRingEnd ℂ) (exp2pi (-((n : ℝ) * lam s)))) := by
            ring
        _ = b r * (starRingEnd ℂ) (b s) *
              exp2pi ((n : ℝ) * circDisp (lam s) (lam r)) := by rw [eF]
    calc (((∑ n ∈ Finset.Icc 1 N,
          ‖∑ r ∈ P, b r * exp2pi (-((n : ℝ) * lam r))‖ ^ 2 : ℝ)) : ℂ)
        = ∑ n ∈ Finset.Icc 1 N, ∑ r ∈ P, ∑ s ∈ P, b r * (starRingEnd ℂ) (b s) *
            exp2pi ((n : ℝ) * circDisp (lam s) (lam r)) := by
          push_cast
          apply Finset.sum_congr rfl
          intro n _
          rw [← Complex.ofReal_pow]
          exact hterm n
      _ = ∑ r ∈ P, ∑ n ∈ Finset.Icc 1 N, ∑ s ∈ P, b r * (starRingEnd ℂ) (b s) *
            exp2pi ((n : ℝ) * circDisp (lam s) (lam r)) := Finset.sum_comm
      _ = ∑ r ∈ P, ∑ s ∈ P, ∑ n ∈ Finset.Icc 1 N, b r * (starRingEnd ℂ) (b s) *
            exp2pi ((n : ℝ) * circDisp (lam s) (lam r)) := by
          apply Finset.sum_congr rfl
          intro r _
          exact Finset.sum_comm
      _ = ∑ r ∈ P, ∑ s ∈ P, b r * (starRingEnd ℂ) (b s) *
            (∑ n ∈ Finset.Icc 1 N,
              exp2pi ((n : ℝ) * circDisp (lam s) (lam r))) := by
          apply Finset.sum_congr rfl
          intro r _
          apply Finset.sum_congr rfl
          intro s _
          rw [Finset.mul_sum]
  -- geometric sum identity, off diagonal
  have hgeom : ∀ r ∈ P, ∀ s ∈ P.erase r,
      (∑ n ∈ Finset.Icc 1 N, exp2pi ((n : ℝ) * circDisp (lam s) (lam r))) =
        (1 / 2) * (exp2pi (circDisp (lam s) (lam r)) -
          (exp2pi (circDisp (lam s) (lam r))) ^ (N + 1)) +
        (Complex.I / 2) * (exp2pi (circDisp (lam s) (lam r)) -
          (exp2pi (circDisp (lam s) (lam r))) ^ (N + 1)) *
          ((cotPi (circDisp (lam s) (lam r)) : ℝ) : ℂ) := by
    intro r hr s hs
    obtain ⟨hsr, hsP⟩ := Finset.mem_erase.mp hs
    have hslam := hlam s hsP
    have hrlam := hlam r hr
    set θ : ℝ := circDisp (lam s) (lam r) with hθdef
    set z : ℂ := exp2pi θ with hzdef
    have hθne : θ ≠ 0 := by
      intro hz
      have hsp' : δ ≤ circDist (lam s) (lam r) := hsp s hsP r hr hsr
      rw [← abs_circDisp_eq_circDist hslam.1 hslam.2 hrlam.1 hrlam.2, ← hθdef, hz] at hsp'
      simp at hsp'
      linarith [hδpos, hsp']
    have hz1 : z ≠ 1 := by
      have hhalf : |θ| ≤ 1 / 2 := by
        rw [hθdef]
        exact abs_circDisp_le_half hslam.1 hslam.2 hrlam.1 hrlam.2
      have h := four_mul_abs_le_norm_exp2pi_sub_one hhalf
      rw [← hzdef] at h
      have hpos : (0 : ℝ) < 4 * |θ| := by
        have : 0 < |θ| := abs_pos.mpr hθne
        positivity
      intro hz
      rw [hz] at h
      simp at h
      linarith
    have hsumz : (∑ n ∈ Finset.Icc 1 N, exp2pi ((n : ℝ) * θ)) =
        z * ∑ i ∈ Finset.range N, z ^ i := by
      have hIcc : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_Ico]
        omega
      rw [hIcc, Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [exp2pi_nat_mul, ← hzdef, pow_add]
      simp
    calc (∑ n ∈ Finset.Icc 1 N, exp2pi ((n : ℝ) * circDisp (lam s) (lam r)))
        = ∑ n ∈ Finset.Icc 1 N, exp2pi ((n : ℝ) * θ) := rfl
      _ = z * ∑ i ∈ Finset.range N, z ^ i := hsumz
      _ = (1 / 2) * (z - z ^ (N + 1)) +
            (Complex.I / 2) * (z - z ^ (N + 1)) * ((cotPi θ : ℝ) : ℂ) := by
          have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
          have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (fun h => hz1 h.symm)
          rw [geom_sum_eq hz1 N, cotPi_cast hz1, ← hzdef, pow_succ]
          field_simp
          simp only [pow_two, Complex.I_mul_I]
          ring
      _ = (1 / 2) * (exp2pi (circDisp (lam s) (lam r)) -
            (exp2pi (circDisp (lam s) (lam r))) ^ (N + 1)) +
          (Complex.I / 2) * (exp2pi (circDisp (lam s) (lam r)) -
            (exp2pi (circDisp (lam s) (lam r))) ^ (N + 1)) *
            ((cotPi (circDisp (lam s) (lam r)) : ℝ) : ℂ) := rfl
  -- split diagonal / off-diagonal in the expanded sum
  have hdiag_sum : (∑ r ∈ P, ∑ s ∈ P, b r * (starRingEnd ℂ) (b s) *
      (∑ n ∈ Finset.Icc 1 N, exp2pi ((n : ℝ) * circDisp (lam s) (lam r)))) =
      ((N : ℝ) * S : ℂ) + ∑ r ∈ P, ∑ s ∈ P.erase r, b r * (starRingEnd ℂ) (b s) *
        (∑ n ∈ Finset.Icc 1 N, exp2pi ((n : ℝ) * circDisp (lam s) (lam r))) := by
    have hdiag_term : ∀ r ∈ P, (∑ n ∈ Finset.Icc 1 N,
        exp2pi ((n : ℝ) * circDisp (lam r) (lam r))) = ((N : ℝ) : ℂ) := by
      intro r _
      rw [circDisp_self]
      simp [Finset.sum_const, Nat.card_Icc, exp2pi]
    calc (∑ r ∈ P, ∑ s ∈ P, b r * (starRingEnd ℂ) (b s) *
        (∑ n ∈ Finset.Icc 1 N, exp2pi ((n : ℝ) * circDisp (lam s) (lam r))))
        = ∑ r ∈ P, (b r * (starRingEnd ℂ) (b r) * ((N : ℝ) : ℂ) +
            ∑ s ∈ P.erase r, b r * (starRingEnd ℂ) (b s) *
              (∑ n ∈ Finset.Icc 1 N, exp2pi ((n : ℝ) * circDisp (lam s) (lam r)))) := by
          apply Finset.sum_congr rfl
          intro r hr
          rw [← Finset.add_sum_erase P _ hr, hdiag_term r hr]
      _ = ((N : ℝ) * S : ℂ) + ∑ r ∈ P, ∑ s ∈ P.erase r, b r * (starRingEnd ℂ) (b s) *
            (∑ n ∈ Finset.Icc 1 N, exp2pi ((n : ℝ) * circDisp (lam s) (lam r))) := by
          rw [Finset.sum_add_distrib]
          congr 1
          · rw [hSdef, Complex.ofReal_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro r _
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
            ring
  -- off-diagonal decomposition bounds
  have hcardP : (P.card : ℝ) ≤ 3 / (2 * δ) :=
    card_le_of_spaced_circle P lam hδpos hδhalf hlam hsp
  have hSk : ∀ k : ℕ, ‖∑ r ∈ P, ∑ s ∈ P.erase r,
      twistB b lam k r * (starRingEnd ℂ) (twistB b lam k s)‖ ≤
      ((3 / (2 * δ)) + 1) * S := by
    intro k
    have hfull : (∑ r ∈ P, ∑ s ∈ P, twistB b lam k r *
        (starRingEnd ℂ) (twistB b lam k s)) =
        ((‖∑ r ∈ P, twistB b lam k r‖ ^ 2 : ℝ) : ℂ) := by
      have hns : ((‖∑ r ∈ P, twistB b lam k r‖ ^ 2 : ℝ) : ℂ) =
          (∑ r ∈ P, twistB b lam k r) * (starRingEnd ℂ) (∑ r ∈ P, twistB b lam k r) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hns, map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.mul_sum]
    have hsplit : (∑ r ∈ P, ∑ s ∈ P, twistB b lam k r *
        (starRingEnd ℂ) (twistB b lam k s)) =
        ((S : ℝ) : ℂ) + ∑ r ∈ P, ∑ s ∈ P.erase r,
          twistB b lam k r * (starRingEnd ℂ) (twistB b lam k s) := by
      calc (∑ r ∈ P, ∑ s ∈ P, twistB b lam k r * (starRingEnd ℂ) (twistB b lam k s))
          = ∑ r ∈ P, (twistB b lam k r * (starRingEnd ℂ) (twistB b lam k r) +
              ∑ s ∈ P.erase r, twistB b lam k r * (starRingEnd ℂ) (twistB b lam k s)) := by
            apply Finset.sum_congr rfl
            intro r hr
            rw [← Finset.add_sum_erase P _ hr]
        _ = ((S : ℝ) : ℂ) + ∑ r ∈ P, ∑ s ∈ P.erase r,
              twistB b lam k r * (starRingEnd ℂ) (twistB b lam k s) := by
            rw [Finset.sum_add_distrib]
            congr 1
            rw [hSdef, Complex.ofReal_sum]
            apply Finset.sum_congr rfl
            intro r _
            have hnorm1 : ‖twistB b lam k r‖ = ‖b r‖ := norm_twistB b lam k r
            have h1 : twistB b lam k r * (starRingEnd ℂ) (twistB b lam k r) =
                ((‖b r‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1]
            rw [h1]
    have hCS : ‖∑ r ∈ P, twistB b lam k r‖ ^ 2 ≤ (3 / (2 * δ)) * S := by
      have h := norm_sum_sq_le_card_mul_sum_norm_sq P (fun r => twistB b lam k r)
      have heq : (∑ r ∈ P, ‖twistB b lam k r‖ ^ 2) = S := by
        apply Finset.sum_congr rfl
        intro r _
        rw [norm_twistB]
      rw [heq] at h
      exact h.trans (mul_le_mul_of_nonneg_right hcardP hS0)
    have hoff_eq : (∑ r ∈ P, ∑ s ∈ P.erase r,
        twistB b lam k r * (starRingEnd ℂ) (twistB b lam k s)) =
        ((‖∑ r ∈ P, twistB b lam k r‖ ^ 2 : ℝ) : ℂ) - ((S : ℝ) : ℂ) := by
      rw [← hfull, hsplit]
      abel
    rw [hoff_eq]
    calc ‖((‖∑ r ∈ P, twistB b lam k r‖ ^ 2 : ℝ) : ℂ) - ((S : ℝ) : ℂ)‖
        ≤ ‖((‖∑ r ∈ P, twistB b lam k r‖ ^ 2 : ℝ) : ℂ)‖ + ‖((S : ℝ) : ℂ)‖ :=
          norm_sub_le _ _
      _ = ‖∑ r ∈ P, twistB b lam k r‖ ^ 2 + S := by
          rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by positivity), abs_of_nonneg hS0]
      _ ≤ (3 / (2 * δ)) * S + S := by linarith [hCS]
      _ = ((3 / (2 * δ)) + 1) * S := by ring
  have hCk : ∀ k : ℕ, ‖∑ r ∈ P, ∑ s ∈ P.erase r, twistB b lam k r *
      (starRingEnd ℂ) (twistB b lam k s) *
      ((cotPi (circDisp (lam r) (lam s)) : ℝ) : ℂ)‖ ≤ (5 / δ) * S := by
    intro k
    have hcotk := hilbert_cot_le P lam hδpos hδhalf hlam hsp (twistB b lam k)
    have herase_eq : (∑ r ∈ P, ∑ s ∈ P.erase r, twistB b lam k r *
        (starRingEnd ℂ) (twistB b lam k s) *
        ((cotPi (circDisp (lam r) (lam s)) : ℝ) : ℂ)) =
        ∑ r ∈ P, ∑ s ∈ P, twistB b lam k r * (starRingEnd ℂ) (twistB b lam k s) *
          ((cotPi (circDisp (lam r) (lam s)) : ℝ) : ℂ) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [← Finset.add_sum_erase P _ hr]
      simp [circDisp_self, cotPi_zero]
    rw [herase_eq]
    have heqS : (∑ r ∈ P, ‖twistB b lam k r‖ ^ 2) = S := by
      apply Finset.sum_congr rfl
      intro r _
      rw [norm_twistB]
    rw [heqS] at hcotk
    exact hcotk
  have hoff_bound : ‖∑ r ∈ P, ∑ s ∈ P.erase r, b r * (starRingEnd ℂ) (b s) *
      (∑ n ∈ Finset.Icc 1 N, exp2pi ((n : ℝ) * circDisp (lam s) (lam r)))‖ ≤
      (1 + 13 / (2 * δ)) * S := by
    have hdecomp : (∑ r ∈ P, ∑ s ∈ P.erase r, b r * (starRingEnd ℂ) (b s) *
        (∑ n ∈ Finset.Icc 1 N, exp2pi ((n : ℝ) * circDisp (lam s) (lam r)))) =
        (1 / 2) * ((∑ r ∈ P, ∑ s ∈ P.erase r, twistB b lam 1 r *
            (starRingEnd ℂ) (twistB b lam 1 s)) -
          (∑ r ∈ P, ∑ s ∈ P.erase r, twistB b lam (N + 1) r *
            (starRingEnd ℂ) (twistB b lam (N + 1) s))) +
        (Complex.I / 2) * (-(∑ r ∈ P, ∑ s ∈ P.erase r, twistB b lam 1 r *
            (starRingEnd ℂ) (twistB b lam 1 s) *
            ((cotPi (circDisp (lam r) (lam s)) : ℝ) : ℂ)) +
          (∑ r ∈ P, ∑ s ∈ P.erase r, twistB b lam (N + 1) r *
            (starRingEnd ℂ) (twistB b lam (N + 1) s) *
            ((cotPi (circDisp (lam r) (lam s)) : ℝ) : ℂ))) := by
      have htw1 : ∀ r s : ι, twistB b lam 1 r * (starRingEnd ℂ) (twistB b lam 1 s) =
          b r * (starRingEnd ℂ) (b s) * exp2pi (circDisp (lam s) (lam r)) := by
        intro r s
        rw [twistB_mul_conj, pow_one]
      have hcotneg : ∀ r s : ι, ((cotPi (circDisp (lam s) (lam r)) : ℝ) : ℂ) =
          -((cotPi (circDisp (lam r) (lam s)) : ℝ) : ℂ) := by
        intro r s
        rw [circDisp_comm_neg (lam r) (lam s), cotPi_neg]
        push_cast
        ring
      calc (∑ r ∈ P, ∑ s ∈ P.erase r, b r * (starRingEnd ℂ) (b s) *
          (∑ n ∈ Finset.Icc 1 N, exp2pi ((n : ℝ) * circDisp (lam s) (lam r))))
          = ∑ r ∈ P, ∑ s ∈ P.erase r,
              ((1 / 2) * (twistB b lam 1 r * (starRingEnd ℂ) (twistB b lam 1 s) -
                twistB b lam (N + 1) r * (starRingEnd ℂ) (twistB b lam (N + 1) s)) +
              (-(Complex.I / 2)) * (twistB b lam 1 r * (starRingEnd ℂ) (twistB b lam 1 s) *
                ((cotPi (circDisp (lam r) (lam s)) : ℝ) : ℂ)) +
              (Complex.I / 2) * (twistB b lam (N + 1) r * (starRingEnd ℂ) (twistB b lam (N + 1) s) *
                ((cotPi (circDisp (lam r) (lam s)) : ℝ) : ℂ))) := by
            apply Finset.sum_congr rfl
            intro r hr
            apply Finset.sum_congr rfl
            intro s hs
            calc b r * (starRingEnd ℂ) (b s) *
                (∑ n ∈ Finset.Icc 1 N, exp2pi ((n : ℝ) * circDisp (lam s) (lam r)))
                = (1 / 2) * (b r * (starRingEnd ℂ) (b s) *
                      exp2pi (circDisp (lam s) (lam r)) -
                    b r * (starRingEnd ℂ) (b s) *
                      (exp2pi (circDisp (lam s) (lam r))) ^ (N + 1)) +
                  (-(Complex.I / 2)) * (b r * (starRingEnd ℂ) (b s) *
                      exp2pi (circDisp (lam s) (lam r)) *
                      ((cotPi (circDisp (lam r) (lam s)) : ℝ) : ℂ)) +
                  (Complex.I / 2) * (b r * (starRingEnd ℂ) (b s) *
                      (exp2pi (circDisp (lam s) (lam r))) ^ (N + 1) *
                      ((cotPi (circDisp (lam r) (lam s)) : ℝ) : ℂ)) := by
                  rw [hgeom r hr s hs, hcotneg r s]
                  ring
              _ = (1 / 2) * (twistB b lam 1 r * (starRingEnd ℂ) (twistB b lam 1 s) -
                    twistB b lam (N + 1) r * (starRingEnd ℂ) (twistB b lam (N + 1) s)) +
                  (-(Complex.I / 2)) * (twistB b lam 1 r * (starRingEnd ℂ) (twistB b lam 1 s) *
                    ((cotPi (circDisp (lam r) (lam s)) : ℝ) : ℂ)) +
                  (Complex.I / 2) * (twistB b lam (N + 1) r * (starRingEnd ℂ) (twistB b lam (N + 1) s) *
                    ((cotPi (circDisp (lam r) (lam s)) : ℝ) : ℂ)) := by
                  rw [← htw1 r s, ← twistB_mul_conj b lam (N + 1) r s]
        _ = (1 / 2) * ((∑ r ∈ P, ∑ s ∈ P.erase r, twistB b lam 1 r *
              (starRingEnd ℂ) (twistB b lam 1 s)) -
            (∑ r ∈ P, ∑ s ∈ P.erase r, twistB b lam (N + 1) r *
              (starRingEnd ℂ) (twistB b lam (N + 1) s))) +
          (Complex.I / 2) * (-(∑ r ∈ P, ∑ s ∈ P.erase r, twistB b lam 1 r *
              (starRingEnd ℂ) (twistB b lam 1 s) *
              ((cotPi (circDisp (lam r) (lam s)) : ℝ) : ℂ)) +
            (∑ r ∈ P, ∑ s ∈ P.erase r, twistB b lam (N + 1) r *
              (starRingEnd ℂ) (twistB b lam (N + 1) s) *
              ((cotPi (circDisp (lam r) (lam s)) : ℝ) : ℂ))) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
            ring
    rw [hdecomp]
    have hnorm12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have hnormI2 : ‖Complex.I / 2‖ = 1 / 2 := by norm_num
    calc ‖(1 / 2) * ((∑ r ∈ P, ∑ s ∈ P.erase r, twistB b lam 1 r *
            (starRingEnd ℂ) (twistB b lam 1 s)) -
          (∑ r ∈ P, ∑ s ∈ P.erase r, twistB b lam (N + 1) r *
            (starRingEnd ℂ) (twistB b lam (N + 1) s))) +
        (Complex.I / 2) * (-(∑ r ∈ P, ∑ s ∈ P.erase r, twistB b lam 1 r *
            (starRingEnd ℂ) (twistB b lam 1 s) *
            ((cotPi (circDisp (lam r) (lam s)) : ℝ) : ℂ)) +
          (∑ r ∈ P, ∑ s ∈ P.erase r, twistB b lam (N + 1) r *
            (starRingEnd ℂ) (twistB b lam (N + 1) s) *
            ((cotPi (circDisp (lam r) (lam s)) : ℝ) : ℂ)))‖
        ≤ ‖(1 / 2 : ℂ) * ((∑ r ∈ P, ∑ s ∈ P.erase r, twistB b lam 1 r *
            (starRingEnd ℂ) (twistB b lam 1 s)) -
          (∑ r ∈ P, ∑ s ∈ P.erase r, twistB b lam (N + 1) r *
            (starRingEnd ℂ) (twistB b lam (N + 1) s)))‖ +
          ‖(Complex.I / 2) * (-(∑ r ∈ P, ∑ s ∈ P.erase r, twistB b lam 1 r *
            (starRingEnd ℂ) (twistB b lam 1 s) *
            ((cotPi (circDisp (lam r) (lam s)) : ℝ) : ℂ)) +
          (∑ r ∈ P, ∑ s ∈ P.erase r, twistB b lam (N + 1) r *
            (starRingEnd ℂ) (twistB b lam (N + 1) s) *
            ((cotPi (circDisp (lam r) (lam s)) : ℝ) : ℂ)))‖ :=
          norm_add_le _ _
      _ ≤ (1 / 2) * (((3 / (2 * δ)) + 1) * S + ((3 / (2 * δ)) + 1) * S) +
          (1 / 2) * ((5 / δ) * S + (5 / δ) * S) := by
          apply add_le_add
          · rw [norm_mul, hnorm12]
            exact mul_le_mul_of_nonneg_left
              ((norm_sub_le _ _).trans (add_le_add (hSk 1) (hSk (N + 1)))) (by norm_num)
          · rw [norm_mul, hnormI2]
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            calc ‖-(∑ r ∈ P, ∑ s ∈ P.erase r, twistB b lam 1 r *
                  (starRingEnd ℂ) (twistB b lam 1 s) *
                  ((cotPi (circDisp (lam r) (lam s)) : ℝ) : ℂ)) +
                (∑ r ∈ P, ∑ s ∈ P.erase r, twistB b lam (N + 1) r *
                  (starRingEnd ℂ) (twistB b lam (N + 1) s) *
                  ((cotPi (circDisp (lam r) (lam s)) : ℝ) : ℂ))‖
                ≤ ‖-(∑ r ∈ P, ∑ s ∈ P.erase r, twistB b lam 1 r *
                    (starRingEnd ℂ) (twistB b lam 1 s) *
                    ((cotPi (circDisp (lam r) (lam s)) : ℝ) : ℂ))‖ +
                  ‖∑ r ∈ P, ∑ s ∈ P.erase r, twistB b lam (N + 1) r *
                    (starRingEnd ℂ) (twistB b lam (N + 1) s) *
                    ((cotPi (circDisp (lam r) (lam s)) : ℝ) : ℂ)‖ :=
                  norm_add_le _ _
              _ ≤ (5 / δ) * S + (5 / δ) * S := by
                  rw [norm_neg]
                  exact add_le_add (hCk 1) (hCk (N + 1))
      _ = (1 + 13 / (2 * δ)) * S := by
          field_simp
          ring
  -- assemble
  have hLHSnn : (0 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N,
      ‖∑ r ∈ P, b r * exp2pi (-((n : ℝ) * lam r))‖ ^ 2 :=
    Finset.sum_nonneg fun n _ => by positivity
  have hnormeq : (∑ n ∈ Finset.Icc 1 N,
        ‖∑ r ∈ P, b r * exp2pi (-((n : ℝ) * lam r))‖ ^ 2) =
      ‖∑ r ∈ P, ∑ s ∈ P, b r * (starRingEnd ℂ) (b s) *
        (∑ n ∈ Finset.Icc 1 N, exp2pi ((n : ℝ) * circDisp (lam s) (lam r)))‖ := by
    rw [← hexp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hLHSnn]
  rw [hnormeq, hdiag_sum]
  have hdiag_norm : ‖((N : ℝ) : ℂ) * ((S : ℝ) : ℂ)‖ = (N : ℝ) * S := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)), abs_of_nonneg hS0]
  calc ‖((N : ℝ) : ℂ) * ((S : ℝ) : ℂ) + ∑ r ∈ P, ∑ s ∈ P.erase r, b r * (starRingEnd ℂ) (b s) *
        (∑ n ∈ Finset.Icc 1 N, exp2pi ((n : ℝ) * circDisp (lam s) (lam r)))‖
      ≤ ‖((N : ℝ) : ℂ) * ((S : ℝ) : ℂ)‖ +
        ‖∑ r ∈ P, ∑ s ∈ P.erase r, b r * (starRingEnd ℂ) (b s) *
          (∑ n ∈ Finset.Icc 1 N, exp2pi ((n : ℝ) * circDisp (lam s) (lam r)))‖ :=
        norm_add_le _ _
    _ ≤ (N : ℝ) * S + (1 + 13 / (2 * δ)) * S := by
        rw [hdiag_norm]
        exact add_le_add le_rfl hoff_bound
    _ = ((N : ℝ) + 1 + 13 / (2 * δ)) * ∑ r ∈ P, ‖b r‖ ^ 2 := by
        rw [hSdef]
        ring

/-- **Direct additive large sieve (sharp).** Duality from
`dual_additive_sharp`: `∑_r‖∑_n a_n e^{2πinλ_r}‖² ≤ (N+1+13/(2δ))∑‖a_n‖²`. -/
theorem additive_sharp_le {ι : Type*} (P : Finset ι) (lam : ι → ℝ) {δ : ℝ}
    (hδpos : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (hlam : ∀ r ∈ P, 0 ≤ lam r ∧ lam r < 1)
    (hsp : ∀ r ∈ P, ∀ s ∈ P, r ≠ s → δ ≤ circDist (lam r) (lam s))
    (N : ℕ) (a : ℕ → ℂ) :
    (∑ r ∈ P, ‖∑ n ∈ Finset.Icc 1 N, a n * exp2pi ((n : ℝ) * lam r)‖ ^ 2) ≤
      ((N : ℝ) + 1 + 13 / (2 * δ)) *
        ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  set Y : ℝ := ∑ r ∈ P, ‖∑ n ∈ Finset.Icc 1 N, a n * exp2pi ((n : ℝ) * lam r)‖ ^ 2 with hYdef
  set Aann : ℝ := ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 with hAdef
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun r _ => by positivity
  have hA0 : 0 ≤ Aann := Finset.sum_nonneg fun n _ => by positivity
  by_cases hY : Y = 0
  · rw [hY]
    have hfac : (0 : ℝ) ≤ (N : ℝ) + 1 + 13 / (2 * δ) := by positivity
    exact mul_nonneg hfac hA0
  · have hYpos : 0 < Y := lt_of_le_of_ne hY0 (fun h => hY h.symm)
    set b : ι → ℂ := fun r => ∑ n ∈ Finset.Icc 1 N, a n * exp2pi ((n : ℝ) * lam r) with hbdef
    have hbapply : ∀ r, b r = ∑ n ∈ Finset.Icc 1 N, a n * exp2pi ((n : ℝ) * lam r) :=
      fun r => by rw [hbdef]
    have hdual := dual_additive_sharp P lam hδpos hδhalf hlam hsp N b
    have hbY : (∑ r ∈ P, ‖b r‖ ^ 2) = Y := by
      rw [hYdef]
    have hinner : (∑ n ∈ Finset.Icc 1 N,
        (starRingEnd ℂ) (∑ r ∈ P, b r * exp2pi (-((n : ℝ) * lam r))) * a n) =
        ((Y : ℝ) : ℂ) := by
      have hconjT : ∀ n : ℕ, (starRingEnd ℂ)
          (∑ r ∈ P, b r * exp2pi (-((n : ℝ) * lam r))) =
          ∑ r ∈ P, (starRingEnd ℂ) (b r) * exp2pi ((n : ℝ) * lam r) := by
        intro n
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro r _
        rw [map_mul, conj_exp2pi]
        simp only [neg_neg]
      calc (∑ n ∈ Finset.Icc 1 N,
            (starRingEnd ℂ) (∑ r ∈ P, b r * exp2pi (-((n : ℝ) * lam r))) * a n)
          = ∑ n ∈ Finset.Icc 1 N, ∑ r ∈ P,
              (starRingEnd ℂ) (b r) * exp2pi ((n : ℝ) * lam r) * a n := by
            apply Finset.sum_congr rfl
            intro n _
            rw [hconjT n, Finset.sum_mul]
        _ = ∑ r ∈ P, ∑ n ∈ Finset.Icc 1 N,
              (starRingEnd ℂ) (b r) * exp2pi ((n : ℝ) * lam r) * a n :=
            Finset.sum_comm
        _ = ∑ r ∈ P, (starRingEnd ℂ) (b r) *
              (∑ n ∈ Finset.Icc 1 N, a n * exp2pi ((n : ℝ) * lam r)) := by
            apply Finset.sum_congr rfl
            intro r _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro n _
            ring
        _ = ∑ r ∈ P, ((‖∑ n ∈ Finset.Icc 1 N,
              a n * exp2pi ((n : ℝ) * lam r)‖ ^ 2 : ℝ) : ℂ) := by
            apply Finset.sum_congr rfl
            intro r _
            rw [hbapply r, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        _ = ((Y : ℝ) : ℂ) := by
            rw [hYdef]
            push_cast
            rfl
    have hcs := norm_sum_mul_sq_le (Finset.Icc 1 N)
      (fun n => (starRingEnd ℂ) (∑ r ∈ P, b r * exp2pi (-((n : ℝ) * lam r)))) a
    rw [hinner] at hcs
    have hnormY : ‖((Y : ℝ) : ℂ)‖ ^ 2 = Y ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hY0]
    rw [hnormY] at hcs
    have hconj_norm : (∑ n ∈ Finset.Icc 1 N,
        ‖(starRingEnd ℂ) (∑ r ∈ P, b r * exp2pi (-((n : ℝ) * lam r)))‖ ^ 2) =
        ∑ n ∈ Finset.Icc 1 N,
          ‖∑ r ∈ P, b r * exp2pi (-((n : ℝ) * lam r))‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro n _
      rw [Complex.norm_conj]
    rw [hconj_norm] at hcs
    have hbound : Y ^ 2 ≤ (((N : ℝ) + 1 + 13 / (2 * δ)) * Y) * Aann := by
      calc Y ^ 2 ≤ (∑ n ∈ Finset.Icc 1 N,
              ‖∑ r ∈ P, b r * exp2pi (-((n : ℝ) * lam r))‖ ^ 2) * Aann := hcs
        _ ≤ (((N : ℝ) + 1 + 13 / (2 * δ)) *
              ∑ r ∈ P, ‖b r‖ ^ 2) * Aann :=
            mul_le_mul_of_nonneg_right hdual hA0
        _ = (((N : ℝ) + 1 + 13 / (2 * δ)) * Y) * Aann := by
            rw [hbY]
    have hdiv : Y ≤ ((N : ℝ) + 1 + 13 / (2 * δ)) * Aann := by
      apply (mul_le_mul_iff_left₀ hYpos).mp
      calc Y * Y = Y ^ 2 := by ring
        _ ≤ (((N : ℝ) + 1 + 13 / (2 * δ)) * Y) * Aann := hbound
        _ = (((N : ℝ) + 1 + 13 / (2 * δ)) * Aann) * Y := by ring
    exact hdiv

/-- **Additive Farey large sieve (sharp):**
`∑_{q≤Q}∑_{(a,q)=1}‖∑_{n≤N}a_n e^{2πina/q}‖² ≤ (N+1+13Q²/2)∑‖a_n‖²`. -/
theorem additive_farey_sharp (Q N : ℕ) (a : ℕ → ℂ) :
    (∑ p ∈ fareyPoints Q,
      ‖∑ n ∈ Finset.Icc 1 N, a n * exp2pi ((n : ℝ) * fareyLam p)‖ ^ 2) ≤
      ((N : ℝ) + 1 + 13 * (Q : ℝ) ^ 2 / 2) *
        ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  rcases (show Q = 0 ∨ Q = 1 ∨ 2 ≤ Q by omega) with hQ0 | hQ1 | hQ2
  · subst hQ0
    have hempty : fareyPoints 0 = ∅ := by simp [fareyPoints]
    rw [hempty]
    simp only [Finset.sum_empty]
    have hA : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
      Finset.sum_nonneg fun n _ => by positivity
    have hfac : (0 : ℝ) ≤ (N : ℝ) + 1 + 13 * ((0 : ℕ) : ℝ) ^ 2 / 2 := by positivity
    exact mul_nonneg hfac hA
  · subst hQ1
    have hpts : fareyPoints 1 = {⟨1, 0⟩} := by
      ext p
      obtain ⟨q, a0⟩ := p
      simp only [fareyPoints, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
        Finset.mem_Icc, Finset.mem_singleton, Sigma.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, -⟩
        have hq : q = 1 := by omega
        subst hq
        have ha0 : a0 = 0 := by omega
        subst ha0
        exact ⟨rfl, HEq.rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨le_refl 1, le_refl 1⟩, by norm_num, by decide⟩
    rw [hpts]
    simp only [Finset.sum_singleton]
    have hA : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
      Finset.sum_nonneg fun n _ => by positivity
    have hsum_eq : (∑ n ∈ Finset.Icc 1 N,
        a n * exp2pi ((n : ℝ) * fareyLam ⟨1, 0⟩)) =
        ∑ n ∈ Finset.Icc 1 N, a n := by
      apply Finset.sum_congr rfl
      intro n _
      simp [fareyLam, exp2pi]
    rw [hsum_eq]
    have hcs := norm_sum_sq_le_card_mul_sum_norm_sq (Finset.Icc 1 N) a
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hcs
    have hfactor : (N : ℝ) ≤ (N : ℝ) + 1 + 13 * ((1 : ℕ) : ℝ) ^ 2 / 2 := by
      have hnn : (0 : ℝ) ≤ 1 + 13 * ((1 : ℕ) : ℝ) ^ 2 / 2 := by positivity
      linarith [hnn]
    calc ‖∑ n ∈ Finset.Icc 1 N, a n‖ ^ 2
        ≤ (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := hcs
      _ ≤ ((N : ℝ) + 1 + 13 * ((1 : ℕ) : ℝ) ^ 2 / 2) *
            ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hfactor hA
  · have hQposℝ : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
    have hδpos : (0 : ℝ) < 1 / (Q : ℝ) ^ 2 := by positivity
    have hδhalf : (1 : ℝ) / (Q : ℝ) ^ 2 ≤ 1 / 2 := by
      have h4 : (4 : ℝ) ≤ (Q : ℝ) ^ 2 := by
        have h2 : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
        nlinarith [h2]
      have hle : (1 : ℝ) / (Q : ℝ) ^ 2 ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) h4
      linarith [hle]
    have hspQ : ∀ p ∈ fareyPoints Q, ∀ p' ∈ fareyPoints Q, p ≠ p' →
        (1 : ℝ) / (Q : ℝ) ^ 2 ≤ circDist (fareyLam p) (fareyLam p') :=
      fun p hp p' hp' hne => farey_spacing (by omega) hp hp' hne
    have h := additive_sharp_le (fareyPoints Q) fareyLam hδpos hδhalf
      (fun p hp => fareyLam_mem hp) hspQ N a
    have heq : 13 / (2 * (1 / (Q : ℝ) ^ 2)) = 13 * (Q : ℝ) ^ 2 / 2 := by
      field_simp
    rwa [heq] at h

/-- **Large sieve with sharp bound (no logarithm):**
`∑_{q≤Q}∑^*_χ‖∑_{n≤N}a_nχ(n)‖² ≤ 8(N+Q²)∑‖a_n‖²`.
This removes the `log(Q+2)` factor of Phase 132's `largeSieve_prim_log`
by rerunning its Gauss-sum transfer with `additive_farey_sharp`. -/
theorem largeSieve_prim_sharp (Q N : ℕ) (a : ℕ → ℂ) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
      if χ.IsPrimitive then
        ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q)‖ ^ 2
      else 0)
      ≤ 8 * ((N : ℝ) + (Q : ℝ) ^ 2) *
          ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  have hAann : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
    Finset.sum_nonneg fun n _ => by positivity
  by_cases hQ0 : Q = 0
  · subst hQ0
    have hempty : Finset.Icc 1 0 = (∅ : Finset ℕ) :=
      Finset.Icc_eq_empty (by norm_num)
    rw [hempty]
    simp only [Finset.sum_empty]
    positivity
  · have hQ1 : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr hQ0
    have hper : ∀ q ∈ Finset.Icc 1 Q,
        (∑ χ : DirichletCharacter ℂ q,
          if χ.IsPrimitive then
            ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q)‖ ^ 2
          else 0) ≤
          ∑ a0 ∈ (Finset.range q).filter (fun a0 : ℕ => Nat.Coprime a0 q),
            ‖∑ n ∈ Finset.Icc 1 N,
              a n * exp2pi ((n : ℝ) * ((a0 : ℝ) / (q : ℝ)))‖ ^ 2 := by
      intro q hq
      have : NeZero q := ⟨by
        have := (Finset.mem_Icc.mp hq).1; omega⟩
      calc (∑ χ : DirichletCharacter ℂ q,
            if χ.IsPrimitive then
              ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q)‖ ^ 2
            else 0)
          = ∑ χ ∈ Finset.univ.filter
              (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
              ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q)‖ ^ 2 := by
            rw [Finset.sum_filter]
        _ ≤ ∑ u ∈ Finset.univ.filter (fun u : ZMod q => IsUnit u),
              ‖additiveFourier N a u‖ ^ 2 :=
            sum_primitive_le_additive N a
        _ = ∑ a0 ∈ (Finset.range q).filter (fun a0 : ℕ => Nat.Coprime a0 q),
              ‖∑ n ∈ Finset.Icc 1 N,
                a n * exp2pi ((n : ℝ) * ((a0 : ℝ) / (q : ℝ)))‖ ^ 2 :=
            sum_filter_unit_additiveFourier_eq N a
    have hsigma : (∑ q ∈ Finset.Icc 1 Q,
          ∑ a0 ∈ (Finset.range q).filter (fun a0 : ℕ => Nat.Coprime a0 q),
            ‖∑ n ∈ Finset.Icc 1 N,
              a n * exp2pi ((n : ℝ) * ((a0 : ℝ) / (q : ℝ)))‖ ^ 2) =
        ∑ p ∈ fareyPoints Q,
          ‖∑ n ∈ Finset.Icc 1 N, a n * exp2pi ((n : ℝ) * fareyLam p)‖ ^ 2 := by
      rw [fareyPoints, Finset.sum_sigma']
      apply Finset.sum_congr rfl
      intro p _
      unfold fareyLam
      rfl
    have hfactor : (N : ℝ) + 1 + 13 * (Q : ℝ) ^ 2 / 2 ≤
        8 * ((N : ℝ) + (Q : ℝ) ^ 2) := by
      have hQ1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
      have hNnn : (0 : ℝ) ≤ (N : ℝ) := by positivity
      have hprod : (0 : ℝ) ≤ ((Q : ℝ) - 1) * ((Q : ℝ) + 1) :=
        mul_nonneg (by linarith [hQ1R]) (by linarith [hQ1R])
      nlinarith [hprod, hNnn]
    calc (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
          if χ.IsPrimitive then
            ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q)‖ ^ 2
          else 0)
        ≤ ∑ q ∈ Finset.Icc 1 Q,
            ∑ a0 ∈ (Finset.range q).filter (fun a0 : ℕ => Nat.Coprime a0 q),
              ‖∑ n ∈ Finset.Icc 1 N,
                a n * exp2pi ((n : ℝ) * ((a0 : ℝ) / (q : ℝ)))‖ ^ 2 :=
          Finset.sum_le_sum hper
      _ = ∑ p ∈ fareyPoints Q,
            ‖∑ n ∈ Finset.Icc 1 N, a n * exp2pi ((n : ℝ) * fareyLam p)‖ ^ 2 := hsigma
      _ ≤ ((N : ℝ) + 1 + 13 * (Q : ℝ) ^ 2 / 2) *
            ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
          additive_farey_sharp Q N a
      _ ≤ (8 * ((N : ℝ) + (Q : ℝ) ^ 2)) *
            ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hfactor hAann

end ProofGen.Erdos479















