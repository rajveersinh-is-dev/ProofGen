module

public import ProofGen.Erdos479.Phase179PerronRect
public import ProofGen.Erdos479.Phase228Discover5

/-!
# Erdős Problem 479: Phase 230 — Λ-Perron formula for `ψ_K` (mirroring Phase 179 for `ζ`)

## Goal

Phase 179 proved the corrected truncated Perron formula for `ψ` and the
rectangle shift identity for `X^s/s·(−ζ'/ζ)(s)`. This phase mirrors both for a
number field `K` and its Dedekind zeta `ζ_K = NumberField.dedekindZeta K`,
with `Λ_K` the prime-ideal von Mangoldt function (`Phase77WienerIkehara`,
`LambdaK K`) and `ψ_K` the Phase 44 summatory function (`psiK K`).

## What is delivered (Tier A, with the rectangle under a named zero-free hypothesis)

* **Series (Tier C).** `hasSum_lamCK230`: for `Re s > 1`,
  `HasSum (fun n => LSeries.term (Λ_K) s n) (−ζ_K'/ζ_K(s))`, from
  `zetaKLogDerivHyp_proved` (`Phase77WienerIkehara.lean:971`:
  `LSeries Λ_K = −ζ_K'/ζ_K` on `Re s > 1`) and `lseriesSummable_LambdaK`
  (`:795`). The pointwise bound `Λ_K(n) ≤ [K:ℚ]·Λ(n)`
  (`LambdaK_le_finrank_mul_vonMangoldt`) gives summability of
  `Λ_K(n)·n^{−c}` from Phase 173's `summable_lam_div_rpow173`.
* **Continued integrand.** Mathlib's `dedekindZeta K` is an `LSeries`, junk
  off `Re s > 1`, so the Perron integrand on a rectangle reaching `Re s < 1`
  is defined through the Phase 79 continuation
  `H = zetaExtension K κ` of `(s−1)ζ_K(s)` (holomorphic for `Re s > θ_K`
  under the ideal-counting package):
  `perronIntegrandK230 K κ X s = X^s/s · ((s−1)⁻¹ − H'(s)/H(s))`.
  `perronK_eq_dedekind230` proves this equals
  `X^s/s·(−ζ_K'/ζ_K)(s)` for `Re s > 1` (the η = ζ_{K,1}-analogue identity
  `H'/H = (s−1)⁻¹ + ζ_K'/ζ_K`, exactly as in `exists_sigmaTerm228`,
  `Phase228Discover5.lean:498`). All rectangle statements are about this
  continued integrand; its right edge (`Re s = c > 1`) is the genuine
  `ζ_K` Perron integrand.
* **Perron formula (Tier B).** `perron_corrected230`: for `X ≥ 3`, `T ≥ 2`,
  `c = 1 + 1/log X`,
  `‖(ψ_K(X) − Λ_K(X)/2) − (2π)⁻¹∫_{−T}^{T} X^{c+it}/(c+it)·(−ζ_K'/ζ_K)(c+it) dt‖
   ≤ 200·[K:ℚ]·X(1+log X)²/T`.
  The kernel `kernel163` and its bounds are Phase 163's, reused verbatim
  (the kernel is about `1/s`, field-independent); the only `K`-input is
  `Λ_K(n) ≤ [K:ℚ]·Λ(n)`, transported through Phase 173's
  `norm_lamErr173_le`/`tsum_boundLam173_le` by the factorisation
  `err_K = Λ_K(n)·(K_T − target factor)` (`norm_lamKErr230_le`).
  `perron_corrected230_exists` discharges the counting package from
  Phase 90 (`idealCountingHyp_proved`, `θ = 1 − 1/[K:ℚ]`), so the Perron
  formula itself is unconditional per field.
* **Rectangle (Tier A under named zero-free).** `boundary_perronK230`:
  for `0 < σ₀ < 1 < c`, `θ < σ₀`, `T > 0`, and the named zero-free condition
  `ZKRect230 K κ σ₀ c T` (`H(s) ≠ 0` on `[σ₀,c] × [−T,T]`),
  `bottom − top + i·right − i·left = 2πi·X` for the continued Perron
  integrand — the only pole inside is `s = 1` with residue `X`. Proved by
  Cauchy–Goursat for `G230 = F − X/(s−1)` (continuous at `s = 1` via the
  `dslope` of `X^s/s`) plus the reused `boundary_inv_shift179`. Corollaries:
  `norm_perronK_edge230` and the combined `psiK_rect230` bound.

## Honest status

`ZKRect230` is **not** proved: the tree has no zero-free strip for `ζ_K`
(Phase 228: the additive 3–4-1 for `ζ_K` is proved on `Re s > 1`, but the
sharp-width assembly needs the absent `Ξ_K`/Hadamard/partial-fractions
inputs K1–K6; Phase 78 gives only qualitative nonvanishing on `Re s = 1`).
The rectangle identity is therefore conditional on `ZKRect230`, which is
also *false* if the rectangle contains a nontrivial zero of the continued
`ζ_K` — the hypothesis is the exact missing input, named, not hidden.
Erdős 479 remains open; no `ψ_K` rate is claimed.

No `sorry`/`admit`/`native_decide`/custom axiom is used.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics
open scoped Topology ArithmeticFunction NumberField

variable (K : Type*) [Field K] [NumberField K]

/-! ## The `Λ_K` series and the continued Perron integrand -/

/-- Complexified `Λ_K`: `((Λ_K(n) : ℝ) : ℂ)` (the function in
`zetaKLogDerivHyp_proved` / `lseriesSummable_LambdaK`). -/
noncomputable def lamKC230 (n : ℕ) : ℂ :=
  ((LambdaK K n : ℝ) : ℂ)

/-- `Λ_K(0) = 0` complexified. -/
theorem lamKC230_zero : lamKC230 K 0 = 0 := by
  simp [lamKC230, LambdaK_zero K]

/-- Norm of the complexified `Λ_K`. -/
theorem norm_lamKC230 (n : ℕ) : ‖lamKC230 K n‖ = LambdaK K n := by
  rw [lamKC230, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (LambdaK_nonneg K n)]

/-- The continued Perron integrand for `ψ_K`:
`X^s/s · ((s−1)⁻¹ − H'(s)/H(s))` with `H = zetaExtension K κ` the Phase 79
continuation of `(s−1)ζ_K(s)`. For `Re s > 1` this is
`X^s/s·(−ζ_K'/ζ_K)(s)` (`perronK_eq_dedekind230`). -/
noncomputable def perronIntegrandK230 (κ : ℝ) (X : ℕ) (s : ℂ) : ℂ :=
  (X : ℂ) ^ s / s *
    ((s - 1)⁻¹ - deriv (zetaExtension K κ) s / zetaExtension K κ s)

/-- **The continued integrand agrees with the Dedekind integrand on
`Re s > 1`:** `X^s/s·((s−1)⁻¹ − H'/H) = X^s/s·(−ζ_K'/ζ_K)`, from
`H'/H = (s−1)⁻¹ + ζ_K'/ζ_K` (the Phase 228 §4 computation at a general
`s` with `Re s > 1`). -/
theorem perronK_eq_dedekind230 {κ θ C : ℝ} (hθ : θ < 1) (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → |(idealSummatory K x) - κ * x| ≤ C * x ^ θ)
    {X : ℕ} {s : ℂ} (hs : 1 < s.re) :
    perronIntegrandK230 K κ X s
      = (X : ℂ) ^ s / s
        * (-(deriv (NumberField.dedekindZeta K) s
            / NumberField.dedekindZeta K s)) := by
  have hζdiff : DifferentiableAt ℂ (NumberField.dedekindZeta K) s :=
    differentiableAt_dedekindZeta K hs
  have hζne : NumberField.dedekindZeta K s ≠ 0 :=
    dedekindZeta_ne_zero_of_one_lt_re K hs
  have hs1ne : (s - 1) ≠ 0 := by
    intro hh
    have hre := congrArg Complex.re hh
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  have hHσ : zetaExtension K κ s =
      (s - 1) * NumberField.dedekindZeta K s :=
    zetaExtension_eq K hθ hκ hC hbound hs
  have hderivH : deriv (zetaExtension K κ) s =
      NumberField.dedekindZeta K s +
        (s - 1) * deriv (NumberField.dedekindZeta K) s := by
    have hev : zetaExtension K κ =ᶠ[𝓝 s]
        (fun z : ℂ => (z - 1) * NumberField.dedekindZeta K z) := by
      have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 s :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
      filter_upwards [hmem] with z hz using zetaExtension_eq K hθ hκ hC hbound hz
    rw [hev.deriv_eq]
    have hmul := ((hasDerivAt_id' s).sub_const (1 : ℂ)).mul hζdiff.hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => (z - 1) * NumberField.dedekindZeta K z)
        (NumberField.dedekindZeta K s +
          (s - 1) * deriv (NumberField.dedekindZeta K) s) s := by
      have hfun : (fun z : ℂ => (z - 1) * NumberField.dedekindZeta K z) =
          (fun z : ℂ => z - 1) * NumberField.dedekindZeta K := rfl
      rw [hfun]
      simpa using hmul
    exact h2.deriv
  have heq : deriv (zetaExtension K κ) s / zetaExtension K κ s =
      (s - 1)⁻¹ +
        deriv (NumberField.dedekindZeta K) s /
          NumberField.dedekindZeta K s := by
    rw [hderivH, hHσ]
    field_simp
  rw [perronIntegrandK230, heq]
  ring

/-- **The `Λ_K` Dirichlet series:** for `Re s > 1`,
`HasSum (fun n => LSeries.term Λ_K s n) (−ζ_K'/ζ_K(s))`. -/
theorem hasSum_lamCK230 {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n => LSeries.term (lamKC230 K) s n)
      (-(deriv (NumberField.dedekindZeta K) s
        / NumberField.dedekindZeta K s)) := by
  have hsumm : LSeriesSummable (lamKC230 K) s :=
    lseriesSummable_LambdaK K hs
  have hhas := hsumm.LSeriesHasSum
  have hL : LSeries (lamKC230 K) s
      = -(deriv (NumberField.dedekindZeta K) s
        / NumberField.dedekindZeta K s) := by
    have h := zetaKLogDerivHyp_proved K s hs
    rw [← neg_div]
    exact h
  rw [hL] at hhas
  simpa [LSeriesHasSum] using hhas

/-- `∑ Λ_K(n)·n^{−c}` is summable for `c > 1`, by comparison with
`∑ Λ(n)·n^{−c}` (`summable_lam_div_rpow173`) via `Λ_K ≤ [K:ℚ]·Λ`. -/
theorem summable_LambdaK_div_rpow230 {c : ℝ} (hc : 1 < c) :
    Summable (fun n : ℕ => LambdaK K n * (((n : ℝ) ^ c)⁻¹)) := by
  refine ((summable_lam_div_rpow173 hc).mul_left
    (Module.finrank ℚ K : ℝ)).of_nonneg_of_le
    (fun n => mul_nonneg (LambdaK_nonneg K n)
      (inv_nonneg.mpr (Real.rpow_nonneg (by positivity) _))) (fun n => ?_)
  calc LambdaK K n * (((n : ℝ) ^ c)⁻¹)
      ≤ ((Module.finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt n)
          * (((n : ℝ) ^ c)⁻¹) :=
        mul_le_mul_of_nonneg_right (LambdaK_le_finrank_mul_vonMangoldt K n)
          (inv_nonneg.mpr (Real.rpow_nonneg (by positivity) _))
    _ = (Module.finrank ℚ K : ℝ)
          * (ArithmeticFunction.vonMangoldt n * (((n : ℝ) ^ c)⁻¹)) := by ring

/-! ## Series expansion on the line `Re s = c > 1` and integral interchange -/

/-- The `n`-th kernel integrand for `ψ_K`. -/
noncomputable def FK230 (X : ℕ) (c : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  if n = 0 then 0
  else lamKC230 K n * ((Complex.ofReal ((X : ℝ) / (n : ℝ)))
    ^ ((c : ℂ) + (t : ℂ) * Complex.I)
    * (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹)

/-- Pointwise series expansion of the `ψ_K` Perron integrand on `Re s = c > 1`. -/
theorem perronK_eq_tsum230 {κ θ C : ℝ} (hθ : θ < 1) (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → |(idealSummatory K x) - κ * x| ≤ C * x ^ θ)
    {X : ℕ} {c t : ℝ} (hX : 0 < X) (hc : 1 < c) :
    perronIntegrandK230 K κ X ((c : ℂ) + (t : ℂ) * Complex.I)
      = ∑' n, FK230 K X c n t := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hsre : (((c : ℂ) + (t : ℂ) * Complex.I)).re = c := by simp
  have heqK := perronK_eq_dedekind230 K hθ hκ hC hbound (X := X)
    (s := ((c : ℂ) + (t : ℂ) * Complex.I)) (by rw [hsre]; exact hc)
  have hsum := hasSum_lamCK230 K (s := ((c : ℂ) + (t : ℂ) * Complex.I))
    (by rw [hsre]; exact hc)
  have htsum : -(deriv (NumberField.dedekindZeta K)
        ((c : ℂ) + (t : ℂ) * Complex.I)
        / NumberField.dedekindZeta K ((c : ℂ) + (t : ℂ) * Complex.I))
      = ∑' n, LSeries.term (lamKC230 K) (((c : ℂ) + (t : ℂ) * Complex.I)) n :=
    hsum.tsum_eq.symm
  rw [heqK, htsum, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [FK230]
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [LSeries.term_of_ne_zero hn]
    have hXcast : ((X : ℂ)) = (((X : ℝ) : ℂ)) := by push_cast; ring
    have hncast : ((n : ℂ)) = (((n : ℝ) : ℂ)) := by push_cast; ring
    rw [hXcast, hncast]
    have hdiv : (((X : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
          / (((n : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
        = ((Complex.ofReal ((X : ℝ) / (n : ℝ))))
          ^ ((c : ℂ) + (t : ℂ) * Complex.I) :=
      ofReal_cpow_div163 hXpos hnpos _
    have heq : (((X : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
          / ((c : ℂ) + (t : ℂ) * Complex.I)
          * (lamKC230 K n / (((n : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I))
        = lamKC230 K n * (((((X : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
            / (((n : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I))
          * (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [heq, hdiv]
    simp [FK230, hn]

/-- Continuity of `FK230 X c n` in `t`. -/
theorem continuous_FK230 {X : ℕ} {c : ℝ} (hX : 0 < X) (hc : 0 < c) (n : ℕ) :
    Continuous (FK230 K X c n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have heq0 : FK230 K X c 0 = (fun _ : ℝ => (0 : ℂ)) := by
      funext t
      simp [FK230]
    rw [heq0]
    exact continuous_const
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
    have hcont := continuous_kernel_integrand_path163
      (y := (X : ℝ) / (n : ℝ)) (div_pos hXpos hnpos)
      (p := fun t : ℝ => ((c : ℂ) + (t : ℂ) * Complex.I)) (by fun_prop) (by
        intro t ht
        have hre := congrArg Complex.re ht
        simp at hre
        exact hc.ne' hre)
    have heq : FK230 K X c n
        = (fun t : ℝ => lamKC230 K n * ((Complex.ofReal ((X : ℝ) / (n : ℝ)))
          ^ ((c : ℂ) + (t : ℂ) * Complex.I)
          * (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹)) := by
      funext t
      simp [FK230, hn]
    rw [heq]
    exact continuous_const.mul hcont

/-- Integrability of `FK230` on the segment. -/
theorem integrable_FK230 {X : ℕ} {c T : ℝ} (hX : 0 < X) (hc : 0 < c) (n : ℕ) :
    MeasureTheory.Integrable (FK230 K X c n)
      (MeasureTheory.volume.restrict (Set.Ioc (-T) T)) := by
  exact ((continuous_FK230 K hX hc n).integrableOn_Icc).mono_set
    Set.Ioc_subset_Icc_self

/-- Bound for `∫ ‖FK230‖`; the dominating series is `Σ Λ_K(n)·n^{−c}`. -/
theorem integral_norm_FK230_le {X : ℕ} {c T : ℝ} (hX : 0 < X) (hc : 1 < c)
    (hT : 0 < T) (n : ℕ) :
    ∫ t, ‖FK230 K X c n t‖
        ∂(MeasureTheory.volume.restrict (Set.Ioc (-T) T))
      ≤ (2 * T) * (((X : ℝ) ^ c / c)
          * (LambdaK K n * (((n : ℝ) ^ c))⁻¹)) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hcpos : 0 < c := by linarith [hc]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [FK230, LambdaK_zero K, Real.zero_rpow hcpos.ne']
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hΛnn : 0 ≤ LambdaK K n := LambdaK_nonneg K n
    have hpt : ∀ t ∈ Set.Icc (-T) T, ‖FK230 K X c n t‖
        ≤ ((X : ℝ) ^ c / c) * (LambdaK K n * (((n : ℝ) ^ c))⁻¹) := by
      intro t _
      have hF : FK230 K X c n t
          = lamKC230 K n * ((Complex.ofReal ((X : ℝ) / (n : ℝ)))
            ^ ((c : ℂ) + (t : ℂ) * Complex.I)
            * (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹) := by
        simp [FK230, hn]
      rw [hF, norm_mul, norm_mul, norm_lamKC230]
      have hpow : ‖(Complex.ofReal ((X : ℝ) / (n : ℝ)))
            ^ ((c : ℂ) + (t : ℂ) * Complex.I)‖
          = ((X : ℝ) / (n : ℝ)) ^ c := by
        rw [norm_ofReal_cpow163 (div_pos hXpos hnpos)]
        simp
      have hinvle : ‖(((c : ℂ) + (t : ℂ) * Complex.I))⁻¹‖ ≤ c⁻¹ := by
        rw [norm_inv]
        have hnorm : c ≤ ‖((c : ℂ) + (t : ℂ) * Complex.I)‖ := by
          have h := Complex.abs_re_le_norm (((c : ℂ) + (t : ℂ) * Complex.I))
          simpa [abs_of_pos hcpos] using h
        exact inv_anti₀ hcpos hnorm
      have hAeq : ((X : ℝ) / (n : ℝ)) ^ c * c⁻¹
          = ((X : ℝ) ^ c / c) * (((n : ℝ) ^ c))⁻¹ := by
        rw [Real.div_rpow hXpos.le hnpos.le, div_eq_mul_inv, div_eq_mul_inv]
        ring
      calc LambdaK K n
            * (‖(Complex.ofReal ((X : ℝ) / (n : ℝ)))
              ^ ((c : ℂ) + (t : ℂ) * Complex.I)‖
            * ‖(((c : ℂ) + (t : ℂ) * Complex.I))⁻¹‖)
          ≤ LambdaK K n * (((X : ℝ) / (n : ℝ)) ^ c * c⁻¹) := by
            rw [hpow]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hinvle
                (Real.rpow_nonneg (div_pos hXpos hnpos).le _))
              hΛnn
        _ = ((X : ℝ) ^ c / c)
              * (LambdaK K n * (((n : ℝ) ^ c))⁻¹) := by
            rw [hAeq]
            ring
    have hint_norm : IntervalIntegrable (fun t => ‖FK230 K X c n t‖)
        MeasureTheory.volume (-T) T :=
      ((continuous_FK230 K hX hcpos n).norm).intervalIntegrable _ _
    have hint_const : IntervalIntegrable
        (fun _ : ℝ => ((X : ℝ) ^ c / c)
          * (LambdaK K n * (((n : ℝ) ^ c))⁻¹))
        MeasureTheory.volume (-T) T :=
      continuous_const.intervalIntegrable _ _
    have hle_interval : (∫ t in (-T)..T, ‖FK230 K X c n t‖)
        ≤ ∫ _t in (-T)..T,
          ((X : ℝ) ^ c / c) * (LambdaK K n * (((n : ℝ) ^ c))⁻¹) :=
      intervalIntegral.integral_mono_on (by linarith [hT.le]) hint_norm hint_const hpt
    have hconst_int : (∫ _t in (-T)..T,
          ((X : ℝ) ^ c / c) * (LambdaK K n * (((n : ℝ) ^ c))⁻¹))
        = (2 * T) * (((X : ℝ) ^ c / c)
            * (LambdaK K n * (((n : ℝ) ^ c))⁻¹)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hIoc : (∫ t, ‖FK230 K X c n t‖
          ∂(MeasureTheory.volume.restrict (Set.Ioc (-T) T)))
        = ∫ t in (-T)..T, ‖FK230 K X c n t‖ :=
      (intervalIntegral.integral_of_le (by linarith [hT.le])).symm
    rw [hIoc]
    exact hle_interval.trans_eq hconst_int

/-- Summability of the dominating bounds in the interchange. -/
theorem summable_integral_norm_FK230 {X : ℕ} {c T : ℝ} (hX : 0 < X) (hc : 1 < c)
    (hT : 0 < T) :
    Summable (fun n => ∫ t, ‖FK230 K X c n t‖
      ∂(MeasureTheory.volume.restrict (Set.Ioc (-T) T))) := by
  have hsumm : Summable (fun n : ℕ => (2 * T)
      * ((X : ℝ) ^ c / c * (LambdaK K n * (((n : ℝ) ^ c)⁻¹)))) := by
    have h := (summable_LambdaK_div_rpow230 K hc).mul_left ((2 * T) * ((X : ℝ) ^ c / c))
    refine h.congr (fun n => ?_)
    ring
  refine hsumm.of_nonneg_of_le (fun n => MeasureTheory.integral_nonneg (fun t => norm_nonneg _))
    (fun n => integral_norm_FK230_le K hX hc hT n)

/-- **Integral–series interchange for `Λ_K`:** the Perron integral equals
`∑' n, Λ_K(n)·K_T(X/n)` (kernel `kernel163` reused verbatim). -/
theorem perronK_integral_eq_tsum230 {κ θ C : ℝ} (hθ : θ < 1) (hκ : 0 ≤ κ)
    (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → |(idealSummatory K x) - κ * x| ≤ C * x ^ θ)
    {X : ℕ} {c T : ℝ} (hX : 0 < X) (hc : 1 < c) (hT : 0 < T) :
    (((2 * Real.pi)⁻¹ : ℝ) : ℂ)
        * (∫ t in (-T)..T, perronIntegrandK230 K κ X ((c : ℂ) + (t : ℂ) * Complex.I))
      = ∑' n, lamKC230 K n * kernel163 ((X : ℝ) / (n : ℝ)) c T := by
  have hcpos : 0 < c := by linarith [hc]
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm
    (μ := MeasureTheory.volume.restrict (Set.Ioc (-T) T)) (F := FK230 K X c)
    (fun n => integrable_FK230 K hX hcpos n)
    (summable_integral_norm_FK230 K hX hc hT)
  have hIntEq : (∫ t in (-T)..T, perronIntegrandK230 K κ X ((c : ℂ) + (t : ℂ) * Complex.I))
      = ∫ t in (-T)..T, ∑' n, FK230 K X c n t := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    exact perronK_eq_tsum230 K hθ hκ hC hbound hX hc
  have hswap_interval : (∫ t in (-T)..T, ∑' n, FK230 K X c n t)
      = ∑' n, ∫ t in (-T)..T, FK230 K X c n t := by
    rw [intervalIntegral.integral_of_le (by linarith [hT.le] : (-T) ≤ T), ← hswap]
    apply tsum_congr
    intro n
    exact (intervalIntegral.integral_of_le (by linarith [hT.le] : (-T) ≤ T)).symm
  rw [hIntEq, hswap_interval, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [FK230, lamKC230_zero K]
  · have hFint : (∫ t in (-T)..T, FK230 K X c n t)
        = lamKC230 K n * ∫ t in (-T)..T,
          ((Complex.ofReal ((X : ℝ) / (n : ℝ))) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
            * (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      simp [FK230, hn]
    rw [hFint, kernel163]
    ring

/-! ## Target coefficients for `Λ_K` and the kernel error bound -/

/-- Target (main-term) coefficients for `Λ_K`: `Λ_K(n)` for `n < X`,
`Λ_K(X)/2` for `n = X`, else `0`. -/
noncomputable def targetLamK230 (X n : ℕ) : ℂ :=
  if n < X then lamKC230 K n else if n = X then lamKC230 K n / 2 else 0

theorem targetLamK230_eq_zero_of_not_mem {X n : ℕ} (hn : n ∉ Finset.Icc 0 X) :
    targetLamK230 K X n = 0 := by
  have hgt : X < n := by
    rw [Finset.mem_Icc] at hn
    omega
  simp only [targetLamK230,
    ite_eq_right (show ¬n < X by omega), ite_eq_right (show n ≠ X by omega)]

theorem summable_targetLamK230 (X : ℕ) : Summable (targetLamK230 K X) :=
  summable_of_ne_finset_zero (fun _n hn => targetLamK230_eq_zero_of_not_mem K hn)

/-- The target series sums to `ψ_K(X) − Λ_K(X)/2` (the `1/2` is the jump
contribution at `n = X`, as in Phases 163/173). -/
theorem tsum_targetLamK230 {X : ℕ} (hX : 1 ≤ X) :
    (∑' n, targetLamK230 K X n)
      = (((psiK K X - LambdaK K X / 2 : ℝ)) : ℂ) := by
  rw [tsum_eq_sum (s := Finset.Icc 0 X)
    (fun n hn => targetLamK230_eq_zero_of_not_mem K hn)]
  have hpoint : ∀ n ∈ Finset.Icc 0 X,
      targetLamK230 K X n = lamKC230 K n -
        (if n = X then lamKC230 K X / 2 else 0) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    by_cases hlt : n < X
    · have hne : n ≠ X := by omega
      simp [targetLamK230, hlt, hne]
    · have heq : n = X := by omega
      subst heq
      simp [targetLamK230]
      ring
  rw [Finset.sum_congr rfl hpoint, Finset.sum_sub_distrib]
  have hsum_if : (∑ n ∈ Finset.Icc 0 X,
        (if n = X then lamKC230 K X / 2 else 0)) = lamKC230 K X / 2 := by
    refine (Finset.sum_eq_single X ?_ ?_).trans ?_
    · intro b _ hb
      exact ite_eq_right hb
    · intro hXmem
      exact absurd (Finset.mem_Icc.mpr ⟨Nat.zero_le X, le_refl X⟩) hXmem
    · simp
  have hpsi : (((psiK K X : ℝ)) : ℂ)
      = ∑ n ∈ Finset.Icc 0 X, lamKC230 K n := by
    rw [psiK_eq_sum_LambdaK K X]
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    rfl
  have hlamX : lamKC230 K X = ((LambdaK K X : ℝ) : ℂ) := rfl
  rw [hsum_if, ← hpsi, hlamX]
  push_cast
  ring

/-- Explicit bound for the `Λ_K` Perron error terms:
`[K:ℚ] · boundLam173` (Phase 173's bound, the `Λ_K ≤ [K:ℚ]·Λ` factor). -/
noncomputable def boundLamK230 (X : ℕ) (c T : ℝ) (n : ℕ) : ℝ :=
  (Module.finrank ℚ K : ℝ) * boundLam173 X c T n

/-- Generic target factorisation: the target for coefficient `a` is
`a · (1, 1/2, or 0)` according to the position of `n` relative to `X`. -/
theorem target_factor230 {X n : ℕ} {a : ℂ} :
    (if n < X then a else if n = X then a / 2 else 0)
      = a * (if n < X then (1 : ℂ) else if n = X then (1 : ℂ) / 2 else 0) := by
  split_ifs <;> ring

/-- **Pointwise `Λ_K` kernel error bound:** the Phase 173 bound transported
through `Λ_K(n) ≤ [K:ℚ]·Λ(n)`, by factoring
`err = coeff · (K_T(X/n) − target factor)` on both sides. -/
theorem norm_lamKErr230_le {X : ℕ} {c T : ℝ} (hX : 3 ≤ X) (hc1 : 1 < c)
    (hc2 : c ≤ 2) (hT : 2 ≤ T) (n : ℕ) :
    ‖lamKC230 K n * kernel163 ((X : ℝ) / (n : ℝ)) c T
      - targetLamK230 K X n‖
      ≤ boundLamK230 K X c T n := by
  set tf : ℂ := if n < X then (1 : ℂ) else if n = X then (1 : ℂ) / 2 else 0 with htfdef
  have htK : targetLamK230 K X n = lamKC230 K n * tf := by
    simp only [targetLamK230, htfdef]
    exact target_factor230
  have ht173 : targetLam173 X n = lamC173 n * tf := by
    simp only [targetLam173, htfdef]
    exact target_factor230
  have herrK : lamKC230 K n * kernel163 ((X : ℝ) / (n : ℝ)) c T
        - targetLamK230 K X n
      = lamKC230 K n * (kernel163 ((X : ℝ) / (n : ℝ)) c T - tf) := by
    rw [htK]
    ring
  have herr173 : lamC173 n * kernel163 ((X : ℝ) / (n : ℝ)) c T
        - targetLam173 X n
      = lamC173 n * (kernel163 ((X : ℝ) / (n : ℝ)) c T - tf) := by
    rw [ht173]
    ring
  have hdnn : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by positivity
  calc ‖lamKC230 K n * kernel163 ((X : ℝ) / (n : ℝ)) c T
        - targetLamK230 K X n‖
      = LambdaK K n * ‖kernel163 ((X : ℝ) / (n : ℝ)) c T - tf‖ := by
        rw [herrK, norm_mul, norm_lamKC230]
    _ ≤ ((Module.finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt n)
          * ‖kernel163 ((X : ℝ) / (n : ℝ)) c T - tf‖ :=
        mul_le_mul_of_nonneg_right (LambdaK_le_finrank_mul_vonMangoldt K n)
          (norm_nonneg _)
    _ = (Module.finrank ℚ K : ℝ)
          * ‖lamC173 n * kernel163 ((X : ℝ) / (n : ℝ)) c T
              - targetLam173 X n‖ := by
        rw [herr173, norm_mul, norm_lamC173]
        ring
    _ ≤ (Module.finrank ℚ K : ℝ) * boundLam173 X c T n :=
        mul_le_mul_of_nonneg_left (norm_lamErr173_le hX hc1 hc2 hT n) hdnn
    _ = boundLamK230 K X c T n := rfl

/-- `boundLamK230` is summable, from `summable_boundLam173`. -/
theorem summable_boundLamK230 {X : ℕ} {c T : ℝ} (hX : 3 ≤ X) (hc : 1 < c)
    (hT : 0 < T) : Summable (boundLamK230 K X c T) := by
  have h := (summable_boundLam173 hX hc hT).mul_left (Module.finrank ℚ K : ℝ)
  exact h

/-- **Total `Λ_K` kernel bound:** `∑' boundLamK230 ≤ 200·[K:ℚ]·X(1+log X)²/T`
at `c = 1+1/log X`, from Phase 173's `tsum_boundLam173_le`. -/
theorem tsum_boundLamK230_le {X : ℕ} {T : ℝ} (hX : 3 ≤ X) (hT : 2 ≤ T) :
    (∑' n, boundLamK230 K X (1 + 1 / Real.log (X : ℝ)) T n)
      ≤ (200 * (Module.finrank ℚ K : ℝ))
          * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T) := by
  have hdnn : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by positivity
  simp only [boundLamK230]
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left (tsum_boundLam173_le hX hT) hdnn).trans_eq ?_
  ring

/-! ## Corrected truncated Perron formula for `ψ_K` -/

/-- **Corrected truncated Perron formula for `ψ_K`:** for `X ≥ 3`, `T ≥ 2`,
`c = 1+1/log X`,
`‖(ψ_K(X) − Λ_K(X)/2) − (2π)⁻¹∫_{−T}^{T} X^{c+it}/(c+it)·(−ζ_K'/ζ_K)(c+it) dt‖
  ≤ 200·[K:ℚ]·X(1+log X)²/T`, where the integrand is the continued
`perronIntegrandK230` (equal to the Dedekind integrand on `Re s = c > 1` by
`perronK_eq_dedekind230`). The counting package `(κ, θ, C)` is Phase 79's;
it is discharged per field in `perron_corrected230_exists` (Phase 90). -/
theorem perron_corrected230 {κ θ C : ℝ} (hθ : θ < 1) (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → |(idealSummatory K x) - κ * x| ≤ C * x ^ θ)
    {X : ℕ} {T : ℝ} (hX : 3 ≤ X) (hT : 2 ≤ T) :
    ‖(((psiK K X - LambdaK K X / 2 : ℝ)) : ℂ)
      - (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (∫ t in (-T)..T,
        perronIntegrandK230 K κ X
          (((1 + 1 / Real.log (X : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖
      ≤ (200 * (Module.finrank ℚ K : ℝ))
          * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T) := by
  set c : ℝ := 1 + 1 / Real.log (X : ℝ) with hcdef
  have hXposR : (0 : ℝ) < (X : ℝ) := by
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hXpos : 0 < X := by omega
  have hTpos : (0 : ℝ) < T := by linarith [hT]
  have hlogX1 : (1 : ℝ) ≤ Real.log (X : ℝ) :=
    (Real.le_log_iff_exp_le hXposR).mpr (by
      have hexp28 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
      have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith [hexp28, h3])
  have hlogXpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith [hlogX1]
  have hc1 : 1 < c := by
    rw [hcdef]
    have h : (0 : ℝ) < 1 / Real.log (X : ℝ) := by positivity
    linarith
  have hc2 : c ≤ 2 := by
    rw [hcdef]
    have h1log : (1 : ℝ) / Real.log (X : ℝ) ≤ 1 := by
      rw [div_le_one hlogXpos]
      exact hlogX1
    linarith
  have hinterchange := perronK_integral_eq_tsum230 K hθ hκ hC hbound
    (c := c) (κ := κ) hXpos hc1 hTpos
  have htarget_tsum := tsum_targetLamK230 K (X := X) (by omega)
  have herr_norm_summable :
      Summable (fun n => ‖lamKC230 K n * kernel163 ((X : ℝ) / (n : ℝ)) c T
        - targetLamK230 K X n‖) :=
    (summable_boundLamK230 K hX hc1 hTpos).of_nonneg_of_le
      (fun n => norm_nonneg _)
      (fun n => norm_lamKErr230_le K hX hc1 hc2 hT n)
  have herr_summable :
      Summable (fun n => lamKC230 K n * kernel163 ((X : ℝ) / (n : ℝ)) c T
        - targetLamK230 K X n) :=
    herr_norm_summable.of_norm
  have hlamK_summable :
      Summable (fun n => lamKC230 K n * kernel163 ((X : ℝ) / (n : ℝ)) c T) := by
    have h := herr_summable.add (summable_targetLamK230 K X)
    refine h.congr (fun n => ?_)
    simp
  have hdiff_tsum :
      (∑' n, (lamKC230 K n * kernel163 ((X : ℝ) / (n : ℝ)) c T
          - targetLamK230 K X n))
        = (∑' n, lamKC230 K n * kernel163 ((X : ℝ) / (n : ℝ)) c T)
          - (∑' n, targetLamK230 K X n) :=
    hlamK_summable.tsum_sub (summable_targetLamK230 K X)
  have heqnorm : ‖(((psiK K X - LambdaK K X / 2 : ℝ)) : ℂ)
        - (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (∫ t in (-T)..T,
          perronIntegrandK230 K κ X ((c : ℂ) + (t : ℂ) * Complex.I))‖
      = ‖∑' n, (lamKC230 K n * kernel163 ((X : ℝ) / (n : ℝ)) c T
          - targetLamK230 K X n)‖ := by
    rw [← htarget_tsum, hinterchange]
    have hneg : (∑' n, targetLamK230 K X n)
          - (∑' n, lamKC230 K n * kernel163 ((X : ℝ) / (n : ℝ)) c T)
        = -(∑' n, (lamKC230 K n * kernel163 ((X : ℝ) / (n : ℝ)) c T
            - targetLamK230 K X n)) := by
      rw [hdiff_tsum]
      ring
    rw [hneg, norm_neg]
  rw [heqnorm]
  calc ‖∑' n, (lamKC230 K n * kernel163 ((X : ℝ) / (n : ℝ)) c T
          - targetLamK230 K X n)‖
      ≤ ∑' n, ‖lamKC230 K n * kernel163 ((X : ℝ) / (n : ℝ)) c T
          - targetLamK230 K X n‖ :=
        norm_tsum_le_tsum_norm herr_norm_summable
    _ ≤ ∑' n, boundLamK230 K X c T n :=
        herr_norm_summable.tsum_le_tsum
          (fun n => norm_lamKErr230_le K hX hc1 hc2 hT n)
          (summable_boundLamK230 K hX hc1 hTpos)
    _ ≤ (200 * (Module.finrank ℚ K : ℝ))
          * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T) := by
        have h := tsum_boundLamK230_le K hX hT
        rw [← hcdef] at h
        exact h

/-- **Unconditional (per field) Perron formula for `ψ_K`:** there is a
counting package `(κ, θ, C)` with `θ = 1 − 1/[K:ℚ] < 1` (Phase 90,
`idealCountingHyp_proved`) for which `perron_corrected230` holds; no
uniformity in `K` is claimed (the constant carries `[K:ℚ]`). -/
theorem perron_corrected230_exists {X : ℕ} {T : ℝ} (hX : 3 ≤ X) (hT : 2 ≤ T) :
    ∃ κ θ C : ℝ, θ < 1 ∧ 0 < κ ∧ 0 ≤ C ∧
      (∀ x : ℝ, 1 ≤ x → |(idealSummatory K x) - κ * x| ≤ C * x ^ θ) ∧
      ‖(((psiK K X - LambdaK K X / 2 : ℝ)) : ℂ)
        - (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (∫ t in (-T)..T,
          perronIntegrandK230 K κ X
            (((1 + 1 / Real.log (X : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖
        ≤ (200 * (Module.finrank ℚ K : ℝ))
            * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T) := by
  obtain ⟨κ, hκ, C, hC, hbound⟩ := idealCountingHyp_proved (K := K)
  have hdpos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast Module.finrank_pos
  have hθ : (1 - (Module.finrank ℚ K : ℝ)⁻¹) < 1 := by
    have := inv_pos.mpr hdpos
    linarith
  exact ⟨κ, 1 - (Module.finrank ℚ K : ℝ)⁻¹, C, hθ, hκ, hC, hbound,
    perron_corrected230 K hθ hκ.le hC hbound hX hT⟩

/-! ## Rectangle shift for the continued Perron integrand (under `ZKRect230`) -/

/-- **Named zero-free rectangle condition for `ζ_K` (Phase 230; OPEN):**
the Phase 79 continuation `H = zetaExtension K κ` of `(s−1)ζ_K(s)` does not
vanish on the closed rectangle `[σ₀,c] × [−T,T]`. This is the exact missing
input: the tree has no zero-free strip for `ζ_K` (Phase 228: additive
3-4-1 proved on `Re s > 1`, but K1–K6 (completed `Ξ_K`, Hadamard, partial
fractions) are absent; Phase 78 nonvanishing is only on `Re s = 1`). -/
def ZKRect230 (κ σ₀ c T : ℝ) : Prop :=
  ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → |s.im| ≤ T → zetaExtension K κ s ≠ 0

/-- `H = zetaExtension K κ` is differentiable at every `s` with `Re s > θ`
(Phase 79). -/
theorem differentiableAt_zetaExtension230 {κ θ C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → |(idealSummatory K x) - κ * x| ≤ C * x ^ θ)
    {s : ℂ} (hs : θ < s.re) :
    DifferentiableAt ℂ (zetaExtension K κ) s :=
  differentiableAt_zetaExtension K hC hbound hs

/-- `deriv H` is differentiable at every `s` with `Re s > θ`, via
`DifferentiableOn.deriv` on the open half-plane. -/
theorem differentiableAt_deriv_zetaExtension230 {κ θ C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → |(idealSummatory K x) - κ * x| ≤ C * x ^ θ)
    {s : ℂ} (hs : θ < s.re) :
    DifferentiableAt ℂ (deriv (zetaExtension K κ)) s := by
  have hdiffU : DifferentiableOn ℂ (zetaExtension K κ) {s : ℂ | θ < s.re} :=
    fun s hs => (differentiableAt_zetaExtension230 K hC hbound hs).differentiableWithinAt
  have hopen : IsOpen {s : ℂ | θ < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  exact (hdiffU.deriv hopen).differentiableAt (hopen.mem_nhds hs)

/-- The continued logarithmic derivative `H'/H` is differentiable at `s`
when `Re s > θ` and `H(s) ≠ 0`. -/
theorem differentiableAt_logDerivH230 {κ θ C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → |(idealSummatory K x) - κ * x| ≤ C * x ^ θ)
    {s : ℂ} (hs : θ < s.re) (hH : zetaExtension K κ s ≠ 0) :
    DifferentiableAt ℂ
      (fun z => deriv (zetaExtension K κ) z / zetaExtension K κ z) s :=
  (differentiableAt_deriv_zetaExtension230 K hC hbound hs).div
    (differentiableAt_zetaExtension230 K hC hbound hs) hH

/-- Differentiability of the continued Perron integrand away from `0`, `1`,
and the zeros of `H`. -/
theorem differentiableAt_perronK230 {κ θ C : ℝ} {X : ℕ} (hX : X ≠ 0)
    (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → |(idealSummatory K x) - κ * x| ≤ C * x ^ θ)
    {s : ℂ} (hsθ : θ < s.re) (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hH : zetaExtension K κ s ≠ 0) :
    DifferentiableAt ℂ (perronIntegrandK230 K κ X) s := by
  have hXne : (X : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hX
    exact_mod_cast hpos.ne'
  have hφ : DifferentiableAt ℂ (fun z : ℂ => (X : ℂ) ^ z / z) s :=
    (differentiableAt_id.const_cpow (Or.inl hXne)).div differentiableAt_id hs0
  have hinv1 : DifferentiableAt ℂ (fun z : ℂ => (z - 1)⁻¹) s :=
    (differentiableAt_id.sub_const (1 : ℂ)).inv (sub_ne_zero.mpr hs1)
  have hbrack : DifferentiableAt ℂ
      (fun z : ℂ => (z - 1)⁻¹
        - deriv (zetaExtension K κ) z / zetaExtension K κ z) s :=
    hinv1.sub (differentiableAt_logDerivH230 K hC hbound hsθ hH)
  exact hφ.mul hbrack

/-! ## The Perron integrand with the pole at `s = 1` removed -/

/-- The continued Perron integrand `X^s/s·(−ζ_{K,\mathrm{cont}}'/ζ_{K,\mathrm{cont}})`
with the principal part `X/(s−1)` at `s = 1` removed: at `s = 1` it is the
continuous limit `(d/ds[X^s/s])(1) − X·H'(1)/H(1)`. -/
noncomputable def G230 (κ : ℝ) (X : ℕ) (s : ℂ) : ℂ :=
  if s = 1 then deriv (fun u : ℂ => (X : ℂ) ^ u / u) 1
      - (X : ℂ) * (deriv (zetaExtension K κ) 1 / zetaExtension K κ 1)
  else perronIntegrandK230 K κ X s - (X : ℂ) * (s - 1)⁻¹

theorem G230_of_ne {κ : ℝ} {X : ℕ} {s : ℂ} (hs : s ≠ 1) :
    G230 K κ X s = perronIntegrandK230 K κ X s - (X : ℂ) * (s - 1)⁻¹ := by
  simp [G230, hs]

/-- Differentiability of `G230` away from `1` (and from `0`, `θ`-compl.,
zeros of `H`). -/
theorem differentiableAt_G230_of_ne {κ θ C : ℝ} {X : ℕ} (hX : X ≠ 0)
    (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → |(idealSummatory K x) - κ * x| ≤ C * x ^ θ)
    {s : ℂ} (hsθ : θ < s.re) (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hH : zetaExtension K κ s ≠ 0) :
    DifferentiableAt ℂ (G230 K κ X) s := by
  have hF : DifferentiableAt ℂ (perronIntegrandK230 K κ X) s :=
    differentiableAt_perronK230 K hX hC hbound hsθ hs0 hs1 hH
  have hP : DifferentiableAt ℂ (fun z : ℂ => (X : ℂ) * (z - 1)⁻¹) s :=
    (differentiableAt_const (X : ℂ)).mul
      ((differentiableAt_id.sub_const 1).inv (sub_ne_zero.mpr hs1))
  have heq : G230 K κ X =ᶠ[𝓝 s]
      (fun z : ℂ => perronIntegrandK230 K κ X z - (X : ℂ) * (z - 1)⁻¹) := by
    filter_upwards [eventually_ne_nhds hs1] with z hz
    exact G230_of_ne K hz
  exact (hF.sub hP).congr_of_eventuallyEq heq

/-- Continuity of `G230` at the removed pole `s = 1`: near `1`
(`s ≠ 1`), `G230(s) = φ(s)·(−H'/H)(s) + dslope φ 1 s` with
`φ(s) = X^s/s` (the `(s−1)⁻¹` in `F` cancels against `X/(s−1)` up to the
`dslope` term). -/
theorem continuousAt_G230_one {κ θ C : ℝ} {X : ℕ} (hθ : θ < 1) (hκ : 0 < κ)
    (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → |(idealSummatory K x) - κ * x| ≤ C * x ^ θ)
    (hX : X ≠ 0) :
    ContinuousAt (G230 K κ X) 1 := by
  have hXne : (X : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hX
    exact_mod_cast hpos.ne'
  have hh : DifferentiableAt ℂ (fun u : ℂ => (X : ℂ) ^ u / u) 1 :=
    (differentiableAt_id.const_cpow (Or.inl hXne)).div differentiableAt_id one_ne_zero
  have hH1 : zetaExtension K κ (1 : ℂ) = (κ : ℂ) := by simp [zetaExtension]
  have hH1ne : zetaExtension K κ (1 : ℂ) ≠ 0 := by
    rw [hH1]
    exact_mod_cast hκ.ne'
  have hHd : DifferentiableAt ℂ
      (fun s => deriv (zetaExtension K κ) s / zetaExtension K κ s) 1 :=
    differentiableAt_logDerivH230 K hC hbound (by simpa using hθ) hH1ne
  have hφrepr : ContinuousAt (fun s : ℂ =>
      (((X : ℂ) ^ s / s)
        * (-(deriv (zetaExtension K κ) s / zetaExtension K κ s))
        + dslope (fun u : ℂ => (X : ℂ) ^ u / u) 1 s)) 1 :=
    (((differentiableAt_id.const_cpow (Or.inl hXne)).div
        differentiableAt_id one_ne_zero).continuousAt.mul hHd.continuousAt.neg).add
      (continuousAt_dslope_same.mpr hh)
  have hG1 : G230 K κ X 1 = (fun s : ℂ =>
      (((X : ℂ) ^ s / s)
        * (-(deriv (zetaExtension K κ) s / zetaExtension K κ s))
        + dslope (fun u : ℂ => (X : ℂ) ^ u / u) 1 s)) 1 := by
    simp only [G230, ite_true, dslope_same]
    rw [Complex.cpow_one]
    ring
  have heq : G230 K κ X =ᶠ[𝓝 1] (fun s : ℂ =>
      (((X : ℂ) ^ s / s)
        * (-(deriv (zetaExtension K κ) s / zetaExtension K κ s))
        + dslope (fun u : ℂ => (X : ℂ) ^ u / u) 1 s)) := by
    have h1 : ∀ᶠ s : ℂ in 𝓝 1, s ≠ 1 →
        G230 K κ X s = (((X : ℂ) ^ s / s)
          * (-(deriv (zetaExtension K κ) s / zetaExtension K κ s))
          + dslope (fun u : ℂ => (X : ℂ) ^ u / u) 1 s) := by
      refine Filter.Eventually.of_forall fun s hsne => ?_
      rw [G230_of_ne K hsne, perronIntegrandK230, dslope_of_ne _ hsne,
        slope_def_field, Complex.cpow_one]
      ring
    filter_upwards [h1] with s hs
    by_cases hsne : s = 1
    · subst hsne
      exact hG1
    · exact hs hsne
  have h := hφrepr.congr' heq.symm
  rwa [← hG1] at h

/-- Continuity of `G230` on a closed rectangle in `Re > θ` on which `H`
does not vanish (`ZKRect230`). -/
theorem continuousOn_G230 {κ θ C : ℝ} {X : ℕ} {σ₀ c T : ℝ}
    (hθ : θ < 1) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → |(idealSummatory K x) - κ * x| ≤ C * x ^ θ)
    (hX : X ≠ 0) (hσ₀ : 0 < σ₀) (hσθ : θ < σ₀) (hσ₀1 : σ₀ < 1) (hc : 1 < c)
    (hT : 0 < T) (hZF : ZKRect230 K κ σ₀ c T) :
    ContinuousOn (G230 K κ X)
      {s : ℂ | s.re ∈ Set.uIcc σ₀ c ∧ s.im ∈ Set.uIcc (-T) T} := by
  intro s hs
  rw [Set.uIcc_of_le (by linarith : σ₀ ≤ c)] at hs
  rw [Set.uIcc_of_le (by linarith : (-T) ≤ T)] at hs
  obtain ⟨h1, h2⟩ := hs
  have hsen : |s.im| ≤ T := abs_le.mpr ⟨h2.1, h2.2⟩
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at h1
    simp at h1
    linarith [h1.1, hσ₀]
  by_cases hs1 : s = 1
  · subst hs1
    exact (continuousAt_G230_one K hθ hκ hC hbound hX).continuousWithinAt
  · exact (differentiableAt_G230_of_ne K hX hC hbound
      (hσθ.trans_le h1.1) hs0 hs1 (hZF s h1.1 h1.2 hsen)).continuousAt.continuousWithinAt

/-- Splitting an edge integral of `G230` into the Perron integrand minus
the principal part `X/(s−1)`. -/
theorem integral_G230_edge {κ θ C : ℝ} {X : ℕ} {a b : ℝ} {p : ℝ → ℂ}
    (hX : X ≠ 0) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → |(idealSummatory K x) - κ * x| ≤ C * x ^ θ)
    (hp : Continuous p) (hp0 : ∀ u, p u ≠ 0) (hp1 : ∀ u, p u ≠ 1)
    (hθp : ∀ u ∈ Set.uIcc a b, θ < (p u).re)
    (hH : ∀ u ∈ Set.uIcc a b, zetaExtension K κ (p u) ≠ 0) :
    (∫ u in a..b, G230 K κ X (p u))
      = (∫ u in a..b, perronIntegrandK230 K κ X (p u))
        - (X : ℂ) * (∫ u in a..b, (p u - 1)⁻¹) := by
  have hF : ContinuousOn (fun u => perronIntegrandK230 K κ X (p u)) (Set.uIcc a b) := by
    intro u hu
    exact ((differentiableAt_perronK230 K hX hC hbound (hθp u hu) (hp0 u) (hp1 u)
      (hH u hu)).continuousAt.comp hp.continuousAt).continuousWithinAt
  have hP : ContinuousOn (fun u => (X : ℂ) * (p u - 1)⁻¹) (Set.uIcc a b) :=
    (continuous_const.mul ((hp.sub continuous_const).inv₀
      (fun u => sub_ne_zero.mpr (hp1 u)))).continuousOn
  have heq : (∫ u in a..b, G230 K κ X (p u))
      = ∫ u in a..b, (perronIntegrandK230 K κ X (p u) - (X : ℂ) * (p u - 1)⁻¹) := by
    apply intervalIntegral.integral_congr
    intro u _
    exact G230_of_ne K (hp1 u)
  rw [heq, intervalIntegral.integral_sub hF.intervalIntegrable hP.intervalIntegrable,
    intervalIntegral.integral_const_mul]

/-- **Rectangle shift identity for the `ψ_K` Perron integrand (Phase 230).**
For `0 < σ₀ < 1 < c`, `θ < σ₀`, `T > 0`, and `ZKRect230` (`H ≠ 0` on
`[σ₀,c] × [−T,T]`), the right-edge integral equals `2πi·X` plus the left
and horizontal edge integrals:
`bottom − top + i·right − i·left = 2πi·X`. The only pole inside is `s = 1`
with residue `X`. -/
theorem boundary_perronK230 {κ θ C : ℝ} {X : ℕ} {σ₀ c T : ℝ}
    (hθ : θ < 1) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → |(idealSummatory K x) - κ * x| ≤ C * x ^ θ)
    (hX : 3 ≤ X) (hT : 0 < T) (hσ₀ : 0 < σ₀) (hσθ : θ < σ₀) (hσ₀1 : σ₀ < 1)
    (hc : 1 < c) (hZF : ZKRect230 K κ σ₀ c T) :
    (∫ σ in σ₀..c, perronIntegrandK230 K κ X ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      - (∫ σ in σ₀..c, perronIntegrandK230 K κ X ((σ : ℂ) + (T : ℂ) * Complex.I))
      + Complex.I *
        (∫ t in (-T)..T, perronIntegrandK230 K κ X ((c : ℂ) + (t : ℂ) * Complex.I))
      - Complex.I *
        (∫ t in (-T)..T, perronIntegrandK230 K κ X ((σ₀ : ℂ) + (t : ℂ) * Complex.I))
      = ((2 * Real.pi : ℝ) : ℂ) * Complex.I * (X : ℂ) := by
  have hX0 : X ≠ 0 := by omega
  set z : ℂ := (σ₀ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I with hzdef
  set w : ℂ := (c : ℂ) + (T : ℂ) * Complex.I with hwdef
  have hzre : z.re = σ₀ := by simp [hzdef]
  have hwre : w.re = c := by simp [hwdef]
  have hzim : z.im = -T := by simp [hzdef]
  have hwim : w.im = T := by simp [hwdef]
  have hcont : ContinuousOn (G230 K κ X)
      (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := by
    rw [hzre, hwre, hzim, hwim]
    exact continuousOn_G230 K hθ hκ hC hbound hX0 hσ₀ hσθ hσ₀1 hc hT hZF
  have hdiff : ∀ x ∈ Set.Ioo (min z.re w.re) (max z.re w.re) ×ℂ
      Set.Ioo (min z.im w.im) (max z.im w.im) \ {1}, DifferentiableAt ℂ (G230 K κ X) x := by
    intro x hx
    rw [Set.mem_sdiff, Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo,
      Set.mem_singleton_iff] at hx
    have hmin1 : min z.re w.re = σ₀ := by
      rw [hzre, hwre, min_def, ite_eq_left (by linarith)]
    have hmax1 : max z.re w.re = c := by
      rw [hzre, hwre, max_def, ite_eq_left (by linarith)]
    have hmin2 : min z.im w.im = -T := by
      rw [hzim, hwim, min_def, ite_eq_left (by linarith)]
    have hmax2 : max z.im w.im = T := by
      rw [hzim, hwim, max_def, ite_eq_left (by linarith)]
    rw [hmin1, hmax1, hmin2, hmax2] at hx
    obtain ⟨⟨⟨hxr1, hxr2⟩, hxim1, hxim2⟩, hxne1⟩ := hx
    have hx0 : x ≠ 0 := by
      intro h
      rw [h] at hxr1
      simp at hxr1
      linarith
    exact differentiableAt_G230_of_ne K hX0 hC hbound (hσθ.trans_le hxr1.le) hx0 hxne1
      (hZF x hxr1.le hxr2.le (abs_le.mpr ⟨hxim1.le, hxim2.le⟩))
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    (G230 K κ X) z w {1} (Set.countable_singleton 1) hcont hdiff
  simp only [hzre, hwre, hzim, hwim, smul_eq_mul] at hrect
  -- edge rewrites
  have hbot := integral_G230_edge K hX0 hC hbound (a := σ₀) (b := c)
    (p := fun u : ℝ => (u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
    (by fun_prop)
    (fun u h => by
      have him := congrArg Complex.im h
      simp at him
      linarith [hT])
    (fun u h => by
      have him := congrArg Complex.im h
      simp at him
      linarith [hT])
    (fun u hu => by
      rw [Set.uIcc_of_le (by linarith : σ₀ ≤ c)] at hu
      simpa using hσθ.trans_le hu.1)
    (fun u hu => by
      rw [Set.uIcc_of_le (by linarith : σ₀ ≤ c)] at hu
      exact hZF _ (by simpa using hu.1) (by simpa using hu.2)
        (by simp [abs_of_pos hT]))
  have htop := integral_G230_edge K hX0 hC hbound (a := σ₀) (b := c)
    (p := fun u : ℝ => (u : ℂ) + (T : ℂ) * Complex.I)
    (by fun_prop)
    (fun u h => by
      have him := congrArg Complex.im h
      simp at him
      linarith [hT])
    (fun u h => by
      have him := congrArg Complex.im h
      simp at him
      linarith [hT])
    (fun u hu => by
      rw [Set.uIcc_of_le (by linarith : σ₀ ≤ c)] at hu
      simpa using hσθ.trans_le hu.1)
    (fun u hu => by
      rw [Set.uIcc_of_le (by linarith : σ₀ ≤ c)] at hu
      exact hZF _ (by simpa using hu.1) (by simpa using hu.2)
        (by simp [abs_of_pos hT]))
  have hright := integral_G230_edge K hX0 hC hbound (a := -T) (b := T)
    (p := fun u : ℝ => (c : ℂ) + (u : ℂ) * Complex.I)
    (by fun_prop)
    (fun u h => by
      have hre := congrArg Complex.re h
      simp at hre
      linarith [hc])
    (fun u h => by
      have hre := congrArg Complex.re h
      simp at hre
      linarith [hc])
    (fun u _ => by simpa using hθ.trans hc)
    (fun u hu => by
      rw [Set.uIcc_of_le (by linarith : (-T) ≤ T)] at hu
      exact hZF _ (by simpa using hσ₀1.le.trans hc.le) (by simp) (by
        rw [show ((c : ℂ) + (u : ℂ) * Complex.I).im = u from by simp]
        exact abs_le.mpr ⟨hu.1, hu.2⟩))
  have hleft := integral_G230_edge K hX0 hC hbound (a := -T) (b := T)
    (p := fun u : ℝ => (σ₀ : ℂ) + (u : ℂ) * Complex.I)
    (by fun_prop)
    (fun u h => by
      have hre := congrArg Complex.re h
      simp at hre
      linarith [hσ₀])
    (fun u h => by
      have hre := congrArg Complex.re h
      simp at hre
      linarith [hσ₀1])
    (fun u _ => by simpa using hσθ)
    (fun u hu => by
      rw [Set.uIcc_of_le (by linarith : (-T) ≤ T)] at hu
      exact hZF _ (by simp) (by simpa using hσ₀1.le.trans hc.le) (by
        rw [show ((σ₀ : ℂ) + (u : ℂ) * Complex.I).im = u from by simp]
        exact abs_le.mpr ⟨hu.1, hu.2⟩))
  have hBin := boundary_inv_shift179 hσ₀1 hc hT
  rw [hbot, htop, hright, hleft] at hrect
  have hfin : (∫ σ in σ₀..c,
        perronIntegrandK230 K κ X ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      - (∫ σ in σ₀..c, perronIntegrandK230 K κ X ((σ : ℂ) + (T : ℂ) * Complex.I))
      + Complex.I *
        (∫ t in (-T)..T, perronIntegrandK230 K κ X ((c : ℂ) + (t : ℂ) * Complex.I))
      - Complex.I *
        (∫ t in (-T)..T, perronIntegrandK230 K κ X ((σ₀ : ℂ) + (t : ℂ) * Complex.I))
      = ((2 * Real.pi : ℝ) : ℂ) * Complex.I * (X : ℂ) := by
    linear_combination hrect + (X : ℂ) * hBin
  exact hfin

/-- **Norm form of the rectangle identity.** The right-edge Perron integral
(over `Re = c`) satisfies
`‖(2π)⁻¹·∫_{c−iT}^{c+iT} F − X‖ ≤ (2π)⁻¹·(∫_vertical + ∫_bottom + ∫_top ‖F‖)`
for the continued `ψ_K` Perron integrand, under `ZKRect230`. -/
theorem norm_perronK_edge230 {κ θ C : ℝ} {X : ℕ} {σ₀ c T : ℝ}
    (hθ : θ < 1) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → |(idealSummatory K x) - κ * x| ≤ C * x ^ θ)
    (hX : 3 ≤ X) (hT : 0 < T) (hσ₀ : 0 < σ₀) (hσθ : θ < σ₀) (hσ₀1 : σ₀ < 1)
    (hc : 1 < c) (hZF : ZKRect230 K κ σ₀ c T) :
    ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
        (∫ t in (-T)..T, perronIntegrandK230 K κ X ((c : ℂ) + (t : ℂ) * Complex.I))
      - (X : ℂ)‖
      ≤ ((2 * Real.pi)⁻¹) *
        ((∫ t in (-T)..T,
            ‖perronIntegrandK230 K κ X ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
        + (∫ σ in σ₀..c,
            ‖perronIntegrandK230 K κ X ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖)
        + (∫ σ in σ₀..c,
            ‖perronIntegrandK230 K κ X ((σ : ℂ) + (T : ℂ) * Complex.I)‖)) := by
  set B : ℂ := ∫ σ in σ₀..c,
    perronIntegrandK230 K κ X ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) with hB
  set Tp : ℂ := ∫ σ in σ₀..c,
    perronIntegrandK230 K κ X ((σ : ℂ) + (T : ℂ) * Complex.I) with hTp
  set R : ℂ := ∫ t in (-T)..T,
    perronIntegrandK230 K κ X ((c : ℂ) + (t : ℂ) * Complex.I) with hR
  set L : ℂ := ∫ t in (-T)..T,
    perronIntegrandK230 K κ X ((σ₀ : ℂ) + (t : ℂ) * Complex.I) with hL
  have hrect := boundary_perronK230 K hθ hκ hC hbound hX hT hσ₀ hσθ hσ₀1 hc hZF
  rw [← hB, ← hTp, ← hR, ← hL] at hrect
  have hIsq : Complex.I ^ 2 = -1 := by
    rw [pow_two, Complex.I_mul_I]
  have hEq : R - (X : ℂ) * (((2 * Real.pi : ℝ) : ℂ))
      = L + Complex.I * (B - Tp) := by
    linear_combination -Complex.I * hrect
      + (R - (X : ℂ) * (((2 * Real.pi : ℝ) : ℂ)) - L) * hIsq
  have hfac : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    push_cast
    field_simp [Real.pi_pos.ne']
  have heq2 : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * R - (X : ℂ)
      = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (L + Complex.I * (B - Tp)) := by
    rw [← hEq]
    linear_combination ((X : ℂ)) * hfac
  rw [heq2]
  have hstep : ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (L + Complex.I * (B - Tp))‖
      ≤ ((2 * Real.pi)⁻¹) * (‖L‖ + ‖B‖ + ‖Tp‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖L + Complex.I * (B - Tp)‖ ≤ ‖L‖ + ‖Complex.I * (B - Tp)‖ := norm_add_le _ _
      _ = ‖L‖ + ‖B - Tp‖ := by rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ ‖L‖ + (‖B‖ + ‖Tp‖) := by linarith [norm_sub_le B Tp]
      _ = ‖L‖ + ‖B‖ + ‖Tp‖ := by ring
  refine hstep.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hLb : ‖L‖ ≤ ∫ t in (-T)..T,
      ‖perronIntegrandK230 K κ X ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ :=
    intervalIntegral.norm_integral_le_integral_norm (by linarith : (-T) ≤ T)
  have hBb : ‖B‖ ≤ ∫ σ in σ₀..c,
      ‖perronIntegrandK230 K κ X ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ :=
    intervalIntegral.norm_integral_le_integral_norm (by linarith : σ₀ ≤ c)
  have hTpb : ‖Tp‖ ≤ ∫ σ in σ₀..c,
      ‖perronIntegrandK230 K κ X ((σ : ℂ) + (T : ℂ) * Complex.I)‖ :=
    intervalIntegral.norm_integral_le_integral_norm (by linarith : σ₀ ≤ c)
  linarith [hLb, hBb, hTpb]

/-- **Combined bound (Phase 230):** Perron formula + rectangle shift.
Under the counting package, `X ≥ 3`, `T ≥ 2`, `0 < σ₀ < 1`, `θ < σ₀`, and
`ZKRect230 K κ σ₀ c T` at `c = 1 + 1/log X`,
`|ψ_K(X) − X| ≤ 200·[K:ℚ]·X(1+log X)²/T + Λ_K(X)/2
  + (2π)⁻¹(∫_vertical + ∫_bottom + ∫_top ‖F‖)`
for the continued Perron integrand `F`. -/
theorem psiK_rect230 {κ θ C : ℝ} {X : ℕ} {σ₀ T : ℝ}
    (hθ : θ < 1) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → |(idealSummatory K x) - κ * x| ≤ C * x ^ θ)
    (hX : 3 ≤ X) (hT : 2 ≤ T) (hσ₀ : 0 < σ₀) (hσθ : θ < σ₀) (hσ₀1 : σ₀ < 1)
    (hZF : ZKRect230 K κ σ₀ (1 + 1 / Real.log (X : ℝ)) T) :
    |psiK K X - (X : ℝ)| ≤
      (200 * (Module.finrank ℚ K : ℝ))
        * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T)
      + LambdaK K X / 2
      + (2 * Real.pi)⁻¹ *
          ((∫ t in (-T)..T,
              ‖perronIntegrandK230 K κ X ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
          + (∫ σ in σ₀..(1 + 1 / Real.log (X : ℝ)),
              ‖perronIntegrandK230 K κ X ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖)
          + (∫ σ in σ₀..(1 + 1 / Real.log (X : ℝ)),
              ‖perronIntegrandK230 K κ X ((σ : ℂ) + (T : ℂ) * Complex.I)‖)) := by
  set c : ℝ := 1 + 1 / Real.log (X : ℝ) with hcdef
  have hTpos : (0 : ℝ) < T := by linarith [hT]
  have hlogXpos : (0 : ℝ) < Real.log (X : ℝ) := by
    apply Real.log_pos
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hc1 : 1 < c := by
    rw [hcdef]
    have h : (0 : ℝ) < 1 / Real.log (X : ℝ) := by positivity
    linarith
  have hperr := perron_corrected230 K hθ hκ.le hC hbound hX hT
  rw [← hcdef] at hperr
  have hedge := norm_perronK_edge230 K hθ hκ hC hbound hX hTpos hσ₀ hσθ hσ₀1 hc1 hZF
  have hnormsum : ‖((((psiK K X - LambdaK K X / 2 : ℝ)) : ℂ)
        - (X : ℂ))‖
      ≤ (200 * (Module.finrank ℚ K : ℝ))
          * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T)
        + (2 * Real.pi)⁻¹ *
          ((∫ t in (-T)..T,
              ‖perronIntegrandK230 K κ X ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
          + (∫ σ in σ₀..c,
              ‖perronIntegrandK230 K κ X ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖)
          + (∫ σ in σ₀..c,
              ‖perronIntegrandK230 K κ X ((σ : ℂ) + (T : ℂ) * Complex.I)‖)) := by
    have hsplit : ((((psiK K X - LambdaK K X / 2 : ℝ)) : ℂ)
          - (X : ℂ))
        = ((((psiK K X - LambdaK K X / 2 : ℝ)) : ℂ)
            - (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
              (∫ t in (-T)..T, perronIntegrandK230 K κ X ((c : ℂ) + (t : ℂ) * Complex.I)))
          + ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
              (∫ t in (-T)..T, perronIntegrandK230 K κ X ((c : ℂ) + (t : ℂ) * Complex.I))
            - (X : ℂ)) := by
      ring
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add hperr hedge)
  have h2 : |psiK K X - LambdaK K X / 2 - (X : ℝ)|
      ≤ (200 * (Module.finrank ℚ K : ℝ))
          * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T)
        + (2 * Real.pi)⁻¹ *
          ((∫ t in (-T)..T,
              ‖perronIntegrandK230 K κ X ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
          + (∫ σ in σ₀..c,
              ‖perronIntegrandK230 K κ X ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖)
          + (∫ σ in σ₀..c,
              ‖perronIntegrandK230 K κ X ((σ : ℂ) + (T : ℂ) * Complex.I)‖)) := by
    have h := hnormsum
    rw [show ((X : ℂ)) = (((X : ℝ)) : ℂ) from by push_cast; ring,
      ← Complex.ofReal_sub] at h
    rwa [Complex.norm_real, Real.norm_eq_abs] at h
  have h1 : |psiK K X - (X : ℝ)| ≤
      |psiK K X - LambdaK K X / 2 - (X : ℝ)|
        + LambdaK K X / 2 := by
    have h := abs_add_le (psiK K X - LambdaK K X / 2 - (X : ℝ))
      (LambdaK K X / 2)
    have habs : |LambdaK K X / 2|
        = LambdaK K X / 2 :=
      abs_of_nonneg (div_nonneg (LambdaK_nonneg K X) (by norm_num))
    rw [habs,
      show psiK K X - LambdaK K X / 2 - (X : ℝ)
        + LambdaK K X / 2 = psiK K X - (X : ℝ) by ring] at h
    exact h
  rw [show σ₀ = σ₀ from rfl, show c = 1 + 1 / Real.log (X : ℝ) from hcdef] at h2
  linarith [h1, h2]

end ProofGen.Erdos479
