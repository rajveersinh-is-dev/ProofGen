module

public import ProofGen.Erdos479.Phase156Interp01
public import ProofGen.Erdos479.Phase152GammaDecay
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

/-!
# Erdős Problem 479: Phase 180 — The Riemann Xi function

**Goal.** The Riemann Xi function `ξ(s) = (s(s-1)/2)·Λ(s)` as an entire,
real-symmetric function generalizing `(s(s-1)/2)·completedRiemannZeta s`.

**Statement-integrity findings (read first).** With the literal definition
`xi180 s = (s(s-1)/2)·completedRiemannZeta s` the value at the poles of `Λ`
is *zero* because `Λ` is total in Mathlib: `xi180 0 = 0` and `xi180 1 = 0`.
Hence:
* `xi180 0 ≠ 0 ∧ xi180 1 ≠ 0` is **false** (`xi180_zero`, `xi180_one`);
* `xi180` is **not** differentiable (not even continuous) at `0` and `1`:
  `xi180 s → 1/2` as `s → 0` (or `s → 1`) yet `xi180 0 = xi180 1 = 0`.
  What is proved is `differentiableOn_xi180` on `{0,1}ᶜ`.

The identity `xi180_eq180_of_ne` (only for `s ≠ 0, 1`)
`xi180 s = (s(s-1)/2)·Λ₀(s) + 1/2` shows `xi180` agrees with the entire
function `(s(s-1)/2)·Λ₀(s) + 1/2` away from `{0,1}`, so the "entire ξ" is the
continuous extension with value `1/2` at `0` and `1` (the classical
`ξ(0) = ξ(1) = 1/2`).

**Proved here.**
* `xi180_eq180_of_ne`, `differentiableOn_xi180` (statement 1, corrected);
* `xi180_one_sub` (statement 2, unconditional);
* `xi180_zero`, `xi180_one` (statement 3, corrected: the values are `0`);
* `xi180_eq_zero_iff` (statement 4);
* `xi180_growth` (statement 5):
  `‖xi180 s‖ ≤ exp (A + B·(‖s‖+2)·log (‖s‖+2))`.

-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Finset Complex
open scoped Topology

noncomputable section

/-- The Riemann Xi function `ξ(s) = (s(s-1)/2)·Λ(s)` where `Λ = completedRiemannZeta`.
Away from `s = 0, 1` this is `(s(s-1)/2)·Λ₀(s) + 1/2`; at `0` and `1` the
`Λ`-factors multiply with `s(s-1) = 0`, so the literal product is `0` there
(it is not the classical entire `ξ`, which equals `1/2` at `0` and `1`). -/
def xi180 (s : ℂ) : ℂ := ((s * (s - 1)) / 2) * completedRiemannZeta s

/-- **Statement 2:** `ξ(1-s) = ξ(s)`, from `completedRiemannZeta_one_sub`
and the symmetry `(1-s)((1-s)-1) = s(s-1)`. -/
theorem xi180_one_sub (s : ℂ) : xi180 (1 - s) = xi180 s := by
  unfold xi180
  rw [completedRiemannZeta_one_sub]
  congr 1
  ring

/-- **Statement 3 (corrected):** `xi180 0 = 0`, since the factor `s(s-1)/2`
vanishes at `0` (the classical entire `ξ` has `ξ(0) = 1/2`). -/
theorem xi180_zero : xi180 0 = 0 := by
  unfold xi180
  norm_num

/-- **Statement 3 (corrected):** `xi180 1 = 0`, since the factor `s(s-1)/2`
vanishes at `1` (the classical entire `ξ` has `ξ(1) = 1/2`). -/
theorem xi180_one : xi180 1 = 0 := by
  unfold xi180
  norm_num

/-- **Statement 1 (identity, corrected to `s ≠ 0, 1`):**
`xi180 s = (s(s-1)/2)·Λ₀(s) + 1/2`. From `Λ s = Λ₀ s - 1/s - 1/(1-s)` and
`(s(s-1)/2)·(1/s) = (s-1)/2`, `(s(s-1)/2)·(1/(1-s)) = -s/2`. -/
theorem xi180_eq180_of_ne {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    xi180 s = ((s * (s - 1)) / 2) * completedRiemannZeta₀ s + 1 / 2 := by
  unfold xi180
  rw [completedRiemannZeta_eq]
  have h1' : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  field_simp [h0, h1']
  ring

/-- **Statement 1 (corrected):** `xi180` is differentiable at every `s ∉ {0, 1}`,
being the product of the polynomial `s(s-1)/2` with `Λ`, which is
differentiable away from its poles. -/
theorem differentiableAt_xi180 {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    DifferentiableAt ℂ xi180 s := by
  unfold xi180
  have hpoly : DifferentiableAt ℂ (fun z : ℂ => (z * (z - 1)) / 2) s := by fun_prop
  exact hpoly.mul (differentiableAt_completedZeta h0 h1)

/-- **Statement 1 (corrected):** `xi180` is differentiable on `{0,1}ᶜ`.
It is *not* differentiable at `0` or `1` (see the file header). -/
theorem differentiableOn_xi180 : DifferentiableOn ℂ xi180 {0, 1}ᶜ := by
  intro s hs
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs
  exact (differentiableAt_xi180 hs.1 hs.2).differentiableWithinAt

/-- `Λ(s) = Γ_ℝ(s)·ζ(s)` away from `s = 0` and the zeros of `Γ_ℝ`. -/
theorem completedRiemannZeta_eq_Gammaℝ_mul_riemannZeta {s : ℂ} (hs : s ≠ 0)
    (hΓ : Gammaℝ s ≠ 0) :
    completedRiemannZeta s = Gammaℝ s * riemannZeta s := by
  have h := congrArg (fun z : ℂ => z * Gammaℝ s) (riemannZeta_def_of_ne_zero hs)
  rw [div_mul_cancel₀ _ hΓ] at h
  rw [mul_comm] at h
  exact h.symm

/-- **Statement 4:** on the open strip `0 < Re s < 1`, `xi180 s = 0 ↔ ζ(s) = 0`.
Indeed `xi180 s = ((s(s-1)/2)·Γ_ℝ(s))·ζ(s)` and the first factor is nonzero on
the strip (`s ≠ 0, 1` and `Γ_ℝ s ≠ 0` for `Re s > 0`). -/
theorem xi180_eq_zero_iff {s : ℂ} (h1 : 0 < s.re) (h2 : s.re < 1) :
    xi180 s = 0 ↔ riemannZeta s = 0 := by
  have h0 : s ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have h1ne : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hΓ : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos h1
  have hΛ : completedRiemannZeta s = Gammaℝ s * riemannZeta s :=
    completedRiemannZeta_eq_Gammaℝ_mul_riemannZeta h0 hΓ
  have hfac : ((s * (s - 1)) / 2) * Gammaℝ s ≠ 0 := by
    refine mul_ne_zero (div_ne_zero ?_ (by norm_num)) hΓ
    exact mul_ne_zero h0 (sub_ne_zero.mpr h1ne)
  have heq : xi180 s = (((s * (s - 1)) / 2) * Gammaℝ s) * riemannZeta s := by
    rw [xi180, hΛ]
    ring
  rw [heq, mul_eq_zero]
  constructor
  · rintro (hA | hζ)
    · exact absurd hA hfac
    · exact hζ
  · exact Or.inr

/-- **`Γ_ℝ` is bounded by `4` on `1/2 ≤ Re s ≤ 2`:** `‖Γ_ℝ s‖ = π^{-Re s/2}·‖Γ(s/2)‖`,
the first factor is `≤ 1` and `‖Γ(s/2)‖ ≤ Γ(Re s/2) ≤ 4` (Phase 151/152). -/
theorem norm_Gammaℝ_le_four {s : ℂ} (h1 : (1 : ℝ) / 2 ≤ s.re) (h2 : s.re ≤ 2) :
    ‖Gammaℝ s‖ ≤ 4 := by
  rw [Gammaℝ_def, norm_mul]
  have hπ : ‖(Real.pi : ℂ) ^ (-s / 2)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    have hre : (-s / 2).re = -s.re / 2 := by simp
    rw [hre]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
      (by linarith)
  have hΓ : ‖Complex.Gamma (s / 2)‖ ≤ 4 := by
    have hre : (s / 2).re = s.re / 2 := by simp
    refine (norm_Gamma_le_realGamma (by rw [hre]; linarith)).trans ?_
    rw [hre]
    exact realGamma_le_four_of_mem (by linarith) (by linarith)
  calc ‖(Real.pi : ℂ) ^ (-s / 2)‖ * ‖Complex.Gamma (s / 2)‖ ≤ 1 * 4 :=
        mul_le_mul hπ hΓ (norm_nonneg _) (by norm_num)
    _ = 4 := by norm_num

/-- **Uniform `ζ` bound on the strip `1/2 ≤ Re z ≤ 2`, `|Im z| ≥ 2`:**
`‖ζ z‖ ≤ C·(|Im z|+2)^{1/2}·(4 + log(|Im z|+2))`, combining Phase 155
(`1 ≤ Re ≤ 2`, exponent `2-Re z`) and Phase 156 (`0 ≤ Re ≤ 1`, exponent `1-Re z`). -/
theorem exists_norm_riemannZeta_le_strip_interp :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : ℂ, (1 : ℝ) / 2 ≤ z.re → z.re ≤ 2 → 2 ≤ |z.im| →
      ‖riemannZeta z‖
        ≤ C * ((|z.im| + 2) ^ ((1 : ℝ) / 2) * (4 + Real.log (|z.im| + 2))) := by
  obtain ⟨C1, hC1, h1⟩ := exists_norm_riemannZeta_le_rpow_log_interp
  obtain ⟨C0, hC0, h0⟩ := exists_norm_riemannZeta_le_rpow_interp01
  refine ⟨max (max C0 C1) 1, le_max_right _ _, fun z hz1 hz2 ht => ?_⟩
  have hP2 : (1 : ℝ) ≤ |z.im| + 2 := by linarith [abs_nonneg z.im]
  have hL1 : (1 : ℝ) ≤ 4 + Real.log (|z.im| + 2) := by
    have hlog := Real.log_nonneg hP2
    linarith
  have hlog : (0 : ℝ) ≤ 4 + Real.log (|z.im| + 2) := by linarith
  have hsqrt1 : (1 : ℝ) ≤ (|z.im| + 2) ^ ((1 : ℝ) / 2) := by
    rw [show (1 : ℝ) = (|z.im| + 2) ^ (0 : ℝ) by simp]
    exact Real.rpow_le_rpow_of_exponent_le hP2 (by norm_num)
  have hC0' : C0 ≤ max (max C0 C1) 1 :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hC1' : C1 ≤ max (max C0 C1) 1 :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hXnn : (0 : ℝ) ≤ (|z.im| + 2) ^ ((1 : ℝ) / 2) * (4 + Real.log (|z.im| + 2)) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) hlog
  rcases le_or_gt z.re 1 with hre | hre
  · have h := h0 z (by linarith) hre (by linarith : (1 : ℝ) ≤ |z.im|)
    have hP : (|z.im| + 2) ^ (1 - z.re) ≤ (|z.im| + 2) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hP2 (by linarith)
    refine h.trans ?_
    calc C0 * ((|z.im| + 2) ^ (1 - z.re) * (4 + Real.log (|z.im| + 2)))
        ≤ C0 * ((|z.im| + 2) ^ ((1 : ℝ) / 2) * (4 + Real.log (|z.im| + 2))) := by
          apply mul_le_mul_of_nonneg_left _ hC0
          exact mul_le_mul_of_nonneg_right hP hlog
      _ ≤ max (max C0 C1) 1
            * ((|z.im| + 2) ^ ((1 : ℝ) / 2) * (4 + Real.log (|z.im| + 2))) :=
          mul_le_mul_of_nonneg_right hC0' hXnn
  · have h := h1 z hre.le hz2 ht
    have hP : (4 + Real.log (|z.im| + 2)) ^ (2 - z.re) ≤ 4 + Real.log (|z.im| + 2) := by
      have h := Real.rpow_le_rpow_of_exponent_le hL1 (show 2 - z.re ≤ 1 by linarith)
      rwa [Real.rpow_one] at h
    refine h.trans ?_
    calc C1 * (4 + Real.log (|z.im| + 2)) ^ (2 - z.re)
        ≤ C1 * (4 + Real.log (|z.im| + 2)) :=
          mul_le_mul_of_nonneg_left hP hC1
      _ ≤ C1 * ((|z.im| + 2) ^ ((1 : ℝ) / 2) * (4 + Real.log (|z.im| + 2))) := by
          apply mul_le_mul_of_nonneg_left _ hC1
          exact le_mul_of_one_le_left hlog hsqrt1
      _ ≤ max (max C0 C1) 1
            * ((|z.im| + 2) ^ ((1 : ℝ) / 2) * (4 + Real.log (|z.im| + 2))) :=
          mul_le_mul_of_nonneg_right hC1' hXnn

/-- **Real `Γ` growth for `y ≥ 1`:** `Γ(y) ≤ exp((y+1)·log(y+1))`.
On `[1,2]` this is `Γ ≤ 1`; for `y > 2` use monotonicity on `[2,∞)`
(`Real.Gamma_strictMonoOn_Ici`), `Γ(n) = (n-1)! ≤ n^n` at `n = ⌈y⌉`
and `n ≤ y+1`. -/
theorem realGamma_le_exp_log {y : ℝ} (hy : 1 ≤ y) :
    Real.Gamma y ≤ Real.exp ((y + 1) * Real.log (y + 1)) := by
  have hexp_ge_one : (1 : ℝ) ≤ Real.exp ((y + 1) * Real.log (y + 1)) := by
    apply Real.one_le_exp_iff.mpr
    exact mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  rcases le_or_gt y 2 with hy2 | hy2
  · have hG : Real.Gamma y ≤ 1 := by
      have h := realGamma_le_max_endpoint (a := 1) (b := 2) (σ := y) one_pos two_pos hy hy2
      rw [Real.Gamma_one] at h
      have h2 : Real.Gamma (2 : ℝ) = 1 := by
        have h := Real.Gamma_nat_eq_factorial 1
        norm_num at h ⊢
      rw [h2, max_self] at h
      exact h
    exact hG.trans hexp_ge_one
  · set n : ℕ := ⌈y⌉₊ with hn
    have hyn : y ≤ (n : ℝ) := Nat.le_ceil y
    have hn2 : 2 ≤ n := by
      have h : (2 : ℝ) < (n : ℝ) := lt_of_lt_of_le hy2 hyn
      exact_mod_cast h.le
    have hmono : Real.Gamma y ≤ Real.Gamma (n : ℝ) :=
      Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.mpr hy2.le)
        (Set.mem_Ici.mpr (by exact_mod_cast hn2)) hyn
    have hnfact : Real.Gamma (n : ℝ) = (Nat.factorial (n - 1) : ℕ) := by
      have h := Real.Gamma_nat_eq_factorial (n - 1)
      have hcast : (((n - 1 : ℕ)) : ℝ) + 1 = (n : ℝ) := by
        have h1 : 1 ≤ n := by omega
        push_cast [Nat.cast_sub h1]
        ring
      rwa [hcast] at h
    have hfact : (Nat.factorial (n - 1) : ℕ) ≤ n ^ n := by
      refine (Nat.factorial_le_pow (n - 1)).trans ?_
      refine (Nat.pow_le_pow_left (Nat.sub_le n 1) (n - 1)).trans ?_
      exact pow_le_pow_right₀ (by omega) (Nat.sub_le n 1)
    have h1 : Real.Gamma y ≤ (n : ℝ) ^ n := by
      calc Real.Gamma y ≤ Real.Gamma (n : ℝ) := hmono
        _ = (Nat.factorial (n - 1) : ℕ) := hnfact
        _ ≤ (n : ℝ) ^ n := by exact_mod_cast hfact
    have hlt : (n : ℝ) < y + 1 := Nat.ceil_lt_add_one (by linarith)
    have h2 : (n : ℝ) ^ n ≤ (y + 1) ^ n :=
      pow_le_pow_left₀ (by positivity) hlt.le n
    have h3 : (y + 1) ^ n ≤ (y + 1) ^ (y + 1) := by
      calc (y + 1) ^ n = (y + 1) ^ ((n : ℝ)) := (Real.rpow_natCast _ _).symm
        _ ≤ (y + 1) ^ (y + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hlt.le
    have h4 : (y + 1) ^ (y + 1) = Real.exp ((y + 1) * Real.log (y + 1)) := by
      rw [Real.rpow_def_of_pos (by linarith)]
      ring_nf
    linarith [h1, h2, h3, h4.le, h4.ge]

/-- `‖π^{-s/2}‖ = π^{-Re s/2} ≤ 1` for `Re s ≥ 0`. -/
theorem norm_pi_cpow_neg_div_two_le_one {s : ℂ} (hs : 0 ≤ s.re) :
    ‖(Real.pi : ℂ) ^ (-s / 2)‖ ≤ 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  have hre : (-s / 2).re = -s.re / 2 := by simp
  rw [hre]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
    (by linarith)

/-- **Statement 5:** `xi180` has at most polynomial-times-log growth:
`∃ A B, ∀ s, ‖xi180 s‖ ≤ exp (A + B·(‖s‖+2)·log (‖s‖+2))`.

Route: `‖s‖ ≤ 3` is compact (bound on `Λ₀`); for `1/2 ≤ Re s` and `‖s‖ ≥ 3`:
* `1/2 ≤ Re s ≤ 2`: `‖ξ(s)‖ = |s(s-1)/2|·‖Γ_ℝ s‖·‖ζ s‖` with `‖Γ_ℝ s‖ ≤ 4`
  (`norm_Gammaℝ_le_four`) and the interpolated strip bound for `ζ`
  (`exists_norm_riemannZeta_le_strip_interp`);
* `Re s ≥ 2`: `‖ζ s‖ ≤ 2` (Dirichlet series) and `Γ(Re s/2) ≤ exp((Re s/2+1)·log(Re s/2+1))`
  (`realGamma_le_exp_log`).
Finally `xi180_one_sub` removes the hypothesis `1/2 ≤ Re s`. -/
theorem xi180_growth :
    ∃ A B : ℝ, ∀ s : ℂ,
      ‖xi180 s‖ ≤ Real.exp (A + B * (‖s‖ + 2) * Real.log (‖s‖ + 2)) := by
  -- (i) a compact bound for `Λ₀` on `‖z‖ ≤ 3`
  obtain ⟨M, hM1, hM⟩ : ∃ M : ℝ, 1 ≤ M ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 3, ‖completedRiemannZeta₀ z‖ ≤ M := by
    have hK : IsCompact (Metric.closedBall (0 : ℂ) 3) := isCompact_closedBall _ _
    have hcont : ContinuousOn (fun z : ℂ => ‖completedRiemannZeta₀ z‖)
        (Metric.closedBall (0 : ℂ) 3) :=
      differentiable_completedZeta₀.continuous.norm.continuousOn
    obtain ⟨M, hM⟩ := hK.bddAbove_image hcont
    exact ⟨max M 1, le_max_right _ _, fun z hz =>
      (hM ⟨z, hz, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨Cζ, hCζ, hζ⟩ := exists_norm_riemannZeta_le_strip_interp
  set A : ℝ := max (max (Real.log (6 * M + 1)) (Real.log (20 * Cζ))) 1 with hAdef
  have hAM : Real.log (6 * M + 1) ≤ A :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hAC : Real.log (20 * Cζ) ≤ A :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hA1 : (1 : ℝ) ≤ A := le_max_right _ _
  -- (ii) the bound for `Re z ≥ 1/2`, exponent `4`
  have hmain : ∀ z : ℂ, (1 : ℝ) / 2 ≤ z.re →
      ‖xi180 z‖ ≤ Real.exp (A + 4 * (‖z‖ + 2) * Real.log (‖z‖ + 2)) := by
    intro z hz
    set x : ℝ := ‖z‖ + 2 with hxdef
    have hx2 : (2 : ℝ) ≤ x := by rw [hxdef]; linarith [norm_nonneg z]
    have hlogx : (0 : ℝ) ≤ Real.log x := Real.log_nonneg (by linarith)
    have hlogx' : Real.log x ≤ x := Real.log_le_self (by linarith)
    rcases le_or_gt ‖z‖ 3 with hsmall | hbig
    · -- `‖z‖ ≤ 3`: compact bound
      have hzmem : z ∈ Metric.closedBall (0 : ℂ) 3 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hsmall
      have hΛ := hM z hzmem
      rcases eq_or_ne z 0 with hz0 | hz0
      · subst hz0
        rw [xi180_zero, norm_zero]
        exact (Real.exp_pos _).le
      rcases eq_or_ne z 1 with hz1 | hz1
      · subst hz1
        rw [xi180_one, norm_zero]
        exact (Real.exp_pos _).le
      rw [xi180_eq180_of_ne hz0 hz1]
      have hpoly :
          ‖((z * (z - 1)) / 2) * completedRiemannZeta₀ z + 1 / 2‖ ≤ 6 * M + 1 := by
        have hz1norm : ‖z - 1‖ ≤ 4 := by
          calc ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = ‖z‖ + 1 := by simp
            _ ≤ 4 := by linarith
        have hzn : ‖(z * (z - 1)) / 2‖ ≤ 6 := by
          rw [norm_div, norm_mul, Complex.norm_two]
          nlinarith [norm_nonneg z, norm_nonneg (z - 1)]
        have hmul : ‖((z * (z - 1)) / 2) * completedRiemannZeta₀ z‖ ≤ 6 * M := by
          rw [norm_mul]
          exact mul_le_mul hzn hΛ (norm_nonneg _) (by norm_num)
        calc ‖((z * (z - 1)) / 2) * completedRiemannZeta₀ z + 1 / 2‖
            ≤ ‖((z * (z - 1)) / 2) * completedRiemannZeta₀ z‖ + ‖(1 / 2 : ℂ)‖ :=
              norm_add_le _ _
          _ ≤ 6 * M + 1 := by
              have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
                rw [norm_div, norm_one, Complex.norm_two]
              rw [h12]
              linarith [hmul]
      refine hpoly.trans ?_
      calc 6 * M + 1 = Real.exp (Real.log (6 * M + 1)) :=
            (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp A := Real.exp_le_exp.mpr hAM
        _ ≤ Real.exp (A + 4 * x * Real.log x) := by
            apply Real.exp_le_exp.mpr
            have hX : (0 : ℝ) ≤ 4 * x * Real.log x :=
              mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hlogx
            linarith
    · -- `‖z‖ ≥ 3`
      have hz0 : z ≠ 0 := by
        intro h
        rw [h] at hz
        simp only [Complex.zero_re] at hz
        linarith
      have hz1 : z ≠ 1 := by
        intro h
        rw [h] at hbig
        have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
        rw [h1] at hbig
        linarith
      have hΓ : Gammaℝ z ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
      have hΛ : completedRiemannZeta z = Gammaℝ z * riemannZeta z :=
        completedRiemannZeta_eq_Gammaℝ_mul_riemannZeta hz0 hΓ
      have heq : ‖xi180 z‖
          = (‖z‖ * ‖z - 1‖ / 2) * ‖Gammaℝ z‖ * ‖riemannZeta z‖ := by
        rw [xi180, hΛ]
        simp only [norm_mul, norm_div, Complex.norm_two]
        ring
      have hnorm1 : ‖z - 1‖ ≤ ‖z‖ + 1 := by
        calc ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = ‖z‖ + 1 := by simp
      rcases le_or_gt z.re 2 with hz2 | hz2
      · -- `1/2 ≤ Re z ≤ 2`
        have ht : (2 : ℝ) ≤ |z.im| := by
          have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq]
            simp [Complex.normSq_apply]
            ring
          have hre2 : z.re ^ 2 ≤ 4 := by
            have h1 : |z.re| ≤ 2 := abs_le.mpr ⟨by linarith, hz2⟩
            nlinarith [sq_abs z.re]
          have him2 : (2 : ℝ) ^ 2 ≤ z.im ^ 2 := by nlinarith
          nlinarith [abs_nonneg z.im, sq_abs z.im]
        have h1 : ‖z‖ * ‖z - 1‖ / 2 ≤ x * (x + 1) / 2 := by
          have hmul1 : ‖z‖ * ‖z - 1‖ ≤ ‖z‖ * (‖z‖ + 1) :=
            mul_le_mul_of_nonneg_left hnorm1 (norm_nonneg z)
          have hmul2 : ‖z‖ * (‖z‖ + 1) ≤ x * (x + 1) := by
            apply mul_le_mul
            · rw [hxdef]; linarith
            · rw [hxdef]; linarith [norm_nonneg z]
            · linarith [norm_nonneg z]
            · linarith
          linarith
        have h2 : ‖Gammaℝ z‖ ≤ 4 := norm_Gammaℝ_le_four hz hz2
        have h3 : ‖riemannZeta z‖
            ≤ Cζ * ((|z.im| + 2) ^ ((1 : ℝ) / 2) * (4 + Real.log (|z.im| + 2))) :=
          hζ z hz hz2 ht
        have hbound : ‖xi180 z‖
            ≤ (x * (x + 1) / 2) * 4
              * (Cζ * ((|z.im| + 2) ^ ((1 : ℝ) / 2)
                * (4 + Real.log (|z.im| + 2)))) := by
          rw [heq]
          refine mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3
            (norm_nonneg _) (by positivity)
        have hdst : |z.im| + 2 ≤ x := by
          have := Complex.abs_im_le_norm z
          rw [hxdef]; linarith
        have hsqrt : (|z.im| + 2) ^ ((1 : ℝ) / 2) ≤ x := by
          refine (Real.rpow_le_rpow (by linarith [abs_nonneg z.im]) hdst
            (by norm_num)).trans ?_
          have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x)
            (by norm_num : (1 : ℝ) / 2 ≤ 1)
          rwa [Real.rpow_one] at h
        have hlog4 : 4 + Real.log (|z.im| + 2) ≤ 5 * x := by
          have h1 : Real.log (|z.im| + 2) ≤ Real.log x :=
            Real.log_le_log (by linarith [abs_nonneg z.im]) hdst
          linarith
        have hfin : (x * (x + 1) / 2) * 4
              * (Cζ * ((|z.im| + 2) ^ ((1 : ℝ) / 2)
                * (4 + Real.log (|z.im| + 2)))) ≤ 20 * Cζ * x ^ 4 := by
          have hxx : x * (x + 1) / 2 * 4 ≤ 4 * x ^ 2 := by
            have h : x * (x + 1) / 2 ≤ x ^ 2 := by nlinarith
            nlinarith
          have hprod : (|z.im| + 2) ^ ((1 : ℝ) / 2) * (4 + Real.log (|z.im| + 2))
              ≤ 5 * x ^ 2 := by
            calc (|z.im| + 2) ^ ((1 : ℝ) / 2) * (4 + Real.log (|z.im| + 2))
                ≤ x * (5 * x) :=
                  mul_le_mul hsqrt hlog4
                    (by have h := Real.log_nonneg (by linarith [abs_nonneg z.im] :
                        (1 : ℝ) ≤ |z.im| + 2); linarith)
                    (by linarith)
              _ = 5 * x ^ 2 := by ring
          calc (x * (x + 1) / 2) * 4
                * (Cζ * ((|z.im| + 2) ^ ((1 : ℝ) / 2)
                  * (4 + Real.log (|z.im| + 2))))
              = (x * (x + 1) / 2 * 4)
                * (Cζ * ((|z.im| + 2) ^ ((1 : ℝ) / 2)
                  * (4 + Real.log (|z.im| + 2)))) := by ring
            _ ≤ (4 * x ^ 2) * (Cζ * (5 * x ^ 2)) := by
                apply mul_le_mul hxx _ (by
                  refine mul_nonneg (by linarith)
                    (mul_nonneg (Real.rpow_nonneg (by linarith) _) ?_)
                  have h := Real.log_nonneg (by linarith [abs_nonneg z.im] :
                    (1 : ℝ) ≤ |z.im| + 2)
                  linarith) (by positivity)
                exact mul_le_mul_of_nonneg_left hprod (by linarith)
            _ = 20 * Cζ * x ^ 4 := by ring
        have hx4exp : x ^ 4 = Real.exp (4 * Real.log x) := by
          rw [show (4 : ℝ) * Real.log x = ((4 : ℕ) : ℝ) * Real.log x by norm_num,
            Real.exp_nat_mul, Real.exp_log (by linarith)]
        refine (hbound.trans hfin).trans ?_
        calc 20 * Cζ * x ^ 4
            = Real.exp (Real.log (20 * Cζ)) * Real.exp (4 * Real.log x) := by
              rw [Real.exp_log (by positivity), hx4exp]
          _ = Real.exp (Real.log (20 * Cζ) + 4 * Real.log x) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (A + 4 * x * Real.log x) := by
              apply Real.exp_le_exp.mpr
              have h4 : 4 * Real.log x ≤ 4 * x * Real.log x := by
                have := mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * x - 4) hlogx
                nlinarith
              linarith
      · -- `Re z ≥ 2`
        have hΓ_bound : ‖Gammaℝ z‖ ≤ Real.exp (x * Real.log x) := by
          have h1 : ‖Gammaℝ z‖ ≤ Real.Gamma (z.re / 2) := by
            rw [Gammaℝ_def, norm_mul]
            have hπ : ‖(Real.pi : ℂ) ^ (-z / 2)‖ ≤ 1 :=
              norm_pi_cpow_neg_div_two_le_one (by linarith)
            have hΓ : ‖Complex.Gamma (z / 2)‖ ≤ Real.Gamma (z.re / 2) := by
              have hre : (z / 2).re = z.re / 2 := by simp
              have := norm_Gamma_le_realGamma (s := z / 2) (by rw [hre]; linarith)
              rwa [hre] at this
            calc ‖(Real.pi : ℂ) ^ (-z / 2)‖ * ‖Complex.Gamma (z / 2)‖
                ≤ 1 * Real.Gamma (z.re / 2) :=
                  mul_le_mul hπ hΓ (norm_nonneg _) (by positivity)
              _ = Real.Gamma (z.re / 2) := one_mul _
          refine h1.trans ?_
          have hy1 : (1 : ℝ) ≤ z.re / 2 := by linarith
          refine (realGamma_le_exp_log hy1).trans (Real.exp_le_exp.mpr ?_)
          have hzre : z.re ≤ ‖z‖ := Complex.re_le_norm z
          have h1' : z.re / 2 + 1 ≤ x / 2 := by rw [hxdef]; linarith
          have h2' : z.re / 2 + 1 ≤ x := by rw [hxdef]; linarith [norm_nonneg z]
          have h3' : Real.log (z.re / 2 + 1) ≤ Real.log x :=
            Real.log_le_log (by linarith) h2'
          have h4' : (0 : ℝ) ≤ Real.log (z.re / 2 + 1) := Real.log_nonneg (by linarith)
          calc (z.re / 2 + 1) * Real.log (z.re / 2 + 1) ≤ (x / 2) * Real.log x :=
                mul_le_mul h1' h3' h4' (by linarith)
            _ ≤ x * Real.log x :=
                mul_le_mul (by linarith : x / 2 ≤ x) le_rfl hlogx (by linarith)
        have hζ2 : ‖riemannZeta z‖ ≤ 2 := by
          have h := norm_riemannZeta_le_of_one_lt_re (s := z) (by linarith)
          have h2 : (1 : ℝ) + 1 / (z.re - 1) ≤ 2 := by
            have h3 : 1 / (z.re - 1) ≤ 1 := by
              rw [div_le_one (by linarith)]
              linarith
            linarith
          linarith
        have hbound : ‖xi180 z‖ ≤ x ^ 2 * Real.exp (x * Real.log x) := by
          rw [heq]
          have h1 : ‖z‖ * ‖z - 1‖ / 2 ≤ x ^ 2 / 2 := by
            have hzle : ‖z‖ ≤ x := by rw [hxdef]; linarith
            have hzle1 : ‖z‖ + 1 ≤ x := by rw [hxdef]; linarith [norm_nonneg z]
            have hmul : ‖z‖ * ‖z - 1‖ ≤ x * x := by
              refine (mul_le_mul hzle hnorm1 (norm_nonneg _) (by linarith)).trans ?_
              exact mul_le_mul le_rfl hzle1 (by linarith) (by linarith)
            nlinarith
          calc (‖z‖ * ‖z - 1‖ / 2) * ‖Gammaℝ z‖ * ‖riemannZeta z‖
              ≤ (x ^ 2 / 2) * Real.exp (x * Real.log x) * 2 := by
                apply mul_le_mul
                · exact mul_le_mul h1 hΓ_bound (norm_nonneg _) (by positivity)
                · exact hζ2
                · exact norm_nonneg _
                · positivity
            _ = x ^ 2 * Real.exp (x * Real.log x) := by ring
        refine hbound.trans ?_
        have hx2exp : x ^ 2 = Real.exp (2 * Real.log x) := by
          rw [show (2 : ℝ) * Real.log x = ((2 : ℕ) : ℝ) * Real.log x by norm_num,
            Real.exp_nat_mul, Real.exp_log (by linarith)]
        calc x ^ 2 * Real.exp (x * Real.log x)
            = Real.exp (2 * Real.log x) * Real.exp (x * Real.log x) := by
              rw [hx2exp]
          _ = Real.exp (2 * Real.log x + x * Real.log x) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (4 * x * Real.log x) := by
              apply Real.exp_le_exp.mpr
              have hmul : 2 * Real.log x ≤ 3 * x * Real.log x :=
                mul_le_mul (by linarith : (2 : ℝ) ≤ 3 * x) le_rfl hlogx (by linarith)
              linarith
          _ ≤ Real.exp (A + 4 * x * Real.log x) := by
              apply Real.exp_le_exp.mpr
              linarith [hA1]
  -- (iii) symmetry removes the hypothesis `1/2 ≤ Re s`
  refine ⟨A, 16, fun s => ?_⟩
  rcases le_or_gt ((1 : ℝ) / 2) s.re with hre | hre
  · refine (hmain s hre).trans (Real.exp_le_exp.mpr ?_)
    have hX : (0 : ℝ) ≤ (‖s‖ + 2) * Real.log (‖s‖ + 2) :=
      mul_nonneg (by linarith [norm_nonneg s]) (Real.log_nonneg (by linarith [norm_nonneg s]))
    nlinarith
  · rw [← xi180_one_sub s]
    have hw : (1 : ℝ) / 2 ≤ (1 - s).re := by
      have h1 : (1 - s).re = 1 - s.re := by simp
      rw [h1]; linarith
    refine (hmain (1 - s) hw).trans (Real.exp_le_exp.mpr ?_)
    set x : ℝ := ‖s‖ + 2 with hxdef
    set y : ℝ := ‖1 - s‖ + 2 with hydef
    have hx2 : (2 : ℝ) ≤ x := by rw [hxdef]; linarith [norm_nonneg s]
    have hlogx : (0 : ℝ) ≤ Real.log x := Real.log_nonneg (by linarith)
    have hyle : y ≤ x + 1 := by
      have h1 : ‖1 - s‖ ≤ ‖s‖ + 1 := by
        calc ‖1 - s‖ ≤ ‖(1 : ℂ)‖ + ‖s‖ := norm_sub_le 1 s
          _ = 1 + ‖s‖ := by simp
          _ = ‖s‖ + 1 := by ring
      rw [hydef, hxdef]; linarith
    have hylog : y * Real.log y ≤ 4 * x * Real.log x := by
      have hy2 : (2 : ℝ) ≤ y := by rw [hydef]; linarith [norm_nonneg (1 - s)]
      have h1 : y * Real.log y ≤ (x + 1) * Real.log (x + 1) :=
        mul_le_mul hyle (Real.log_le_log (by linarith) hyle)
          (Real.log_nonneg (by linarith)) (by linarith)
      have h2 : (x + 1) * Real.log (x + 1) ≤ 4 * x * Real.log x := by
        have hsq : x + 1 ≤ x ^ 2 := by nlinarith
        have hlog2 : Real.log (x + 1) ≤ 2 * Real.log x := by
          calc Real.log (x + 1) ≤ Real.log (x ^ 2) := Real.log_le_log (by linarith) hsq
            _ = 2 * Real.log x := by rw [Real.log_pow]; push_cast; ring
        have hxle : x + 1 ≤ 2 * x := by linarith
        calc (x + 1) * Real.log (x + 1) ≤ (2 * x) * (2 * Real.log x) :=
              mul_le_mul hxle hlog2 (Real.log_nonneg (by linarith)) (by linarith)
          _ = 4 * x * Real.log x := by ring
      linarith
    nlinarith [hylog]

end

end ProofGen.Erdos479
