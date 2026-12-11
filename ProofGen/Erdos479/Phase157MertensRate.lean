module

public import ProofGen.Erdos479.Phase156Interp01
public import ProofGen.Erdos479.Phase149Mertens
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Erdős Problem 479: Phase 157 — quantitative Mertens rate attempt by contour shift

**Gate outcome (read first). Tier (B/C), no quantitative rate claimed.**
The Phase 156 zero-free region has width
`δ(t) = 1/(1536·log(|t|+2)·(Cd·(|t|+3)^{5/16}(4+log(|t|+3)))⁴)
≍ 1/(|t|^{5/4}(log|t|)⁵)`.
This file assembles, in Lean, everything around that width that the
classical contour-shift proof of a Mertens rate needs, proves the
rectangle contour-shift identity and the segment norm bounds, and
states the two missing Mathlib inputs as named hypotheses
(`ZetaInvBoundHyp157`, `PerronHyp157`). The resulting conditional
bound is the explicit three-term expression `contourErr157`. The
final theorem (`contourErr157_ge`) then proves, unconditionally and
by elementary real analysis, that this three-term bound is always
`≥ c·N·(log N)^{1/5}` (for `N` large, `c > 0` depending on the
hypothesis constants): with a width `≍ |t|^{-5/4}` the Perron
truncation term `≍ N·log N/T` and the shifted vertical term
`≍ N·T·N^{-δ(T)}` cannot be made `o(N)` simultaneously (balance at
`T ≈ (log N)^{4/5}`, where both terms are `≳ N·(log N)^{1/5}`).
So an exponential rate `|M(x)| ≤ C·x·exp(-c·(log x)^α)` does **not**
follow from the Phase 156 width by this route, and none is claimed.
The unconditional trivial bound `|mertensReal N| ≤ N`
(`abs_mertensReal_le`, Phase 149) is better than what this route
produces. A rate would need a zero-free width `≫ |t|^{-5/4}`, e.g.
`≍ 1/log|t|` or `≍ (log|t|)^{-A}`.

**Mathlib search inventory (this phase; greps over
`.lake/packages/mathlib/Mathlib`).**

* *No Perron formula.* `Perron`/`explicitFormula` occur only in
  `Analysis/BoxIntegral` (Henstock–Perron integral, unrelated) and a
  probability paper name. There is no truncated Perron formula, no
  `explicitFormula`, and no quantitative Wiener–Ikehara:
  `WienerIkehara.tendsto_sum_div`
  (`NumberTheory/LSeries/WienerIkehara.lean:700`) concludes only a
  `Tendsto` (Phase 149 used it for `M(x) = o(x)`). Hence
  `PerronHyp157` below is a genuinely missing input.
* *Borel–Carathéodory exists* but is not directly usable for `ζ`:
  `Complex.borelCaratheodory` and `Complex.borelCaratheodory_zero`
  (`Analysis/Complex/BorelCaratheodory.lean:109`, `:86`) bound an
  analytic `f` on a ball by `sup Re f`. To get
  `|ζ'/ζ|` or `|1/ζ|` bounds on a shifted contour one would apply
  this to a holomorphic branch of `log ζ` on discs inside the
  zero-free region; Mathlib has the log-derivative identity
  `logDeriv_riemannZeta_one_sub`
  (`NumberTheory/LSeries/RiemannZetaLogDeriv.lean:35`) but no
  holomorphic-log / lower-bound API for `ζ` in a strip
  (`norm_log_le` for `riemannZeta` returns nothing). The
  `|1/ζ|` bound on the shifted contour is therefore the named
  hypothesis `ZetaInvBoundHyp157`.
* *Rectangle Cauchy–Goursat exists*:
  `Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable`
  (`Analysis/Complex/CauchyIntegral.lean:284`) and the
  `DifferentiableOn` version at line 313; circle integrals are in
  the same file. The contour-shift equality below is proved from
  line 284 (exceptional point `s = 1`, where `1/ζ` is replaced by
  Phase 149's holomorphic extension `invZeta`).
* *Lower bounds for `ζ` in the strip:* only for `Re s > 1`:
  `le_norm_riemannZeta_of_one_lt_re_le_two`
  (`(Re s - 1)/2 ≤ ‖ζ(s)‖ ≤ 2/(Re s - 1)`, `norm_riemannZeta_bounds`,
  Phase 150), reused below as `norm_inv_riemannZeta_le_two_div`.
  No `ψ(x) - x` error term exists in Mathlib (only
  `Chebyshev.tendsto_psi_div_atTop` etc., WeakPNT.lean).

**What is proved here.**

* `delta157_le_width157`: the Phase 156 width at height `T` is a
  uniform width for all heights `|t| ≤ T`.
* `exists_riemannZeta_ne_zero_le_delta157`: unconditional
  `ζ(s) ≠ 0` for `2 ≤ |Im s| ≤ T`, `Re s ≥ 1 - delta157 Cd T`.
* `norm_inv_riemannZeta_le_two_div`: unconditional
  `‖ζ(s)⁻¹‖ ≤ 2/(Re s - 1)` for `1 < Re s ≤ 2` (Phase 150).
* `norm_integral_perronIntegrand157_c_le`: the rectangle
  contour-shift identity: the vertical integral at `Re = c` is
  bounded by the vertical integral at `Re = σ₀` plus the two
  horizontal integrals, for `F(s) = x^s·s⁻¹·(1/ζ(s))` (with
  `invZeta` at `s = 1`), assuming only `ζ ≠ 0` and an `invZeta`
  bound on the rectangle.
* `norm_integral_perronIntegrand157_vertical_le` /
  `..._horizontal_le`: the segment bounds
  `≤ 2T·x^{σ₀}·K/σ₀` (vertical) and `≤ (c-σ₀)·x^c·K/T`
  (horizontal), by `intervalIntegral.norm_integral_le_of_norm_le_const`.
* `mertensReal_abs_le_contourErr157`: **conditional** assembly:
  under `ZetaInvBoundHyp157 Cd A K` and `PerronHyp157 Cp`,
  `|M(N)| ≤ contourErr157 Cd A K Cp N T` for all `N ≥ 3`, `T ≥ 2`.
* `contourErr157_ge`: unconditional obstruction: the right-hand
  side above is `≥ min(Cp, c(K))·N·(log N)^{1/5}`; this route with
  the Phase 156 width yields no `o(N)` bound, let alone an
  exponential rate. **Tier (A) is therefore not achieved and is
  not claimed; the exact missing inputs are the two named
  hypotheses plus a wider zero-free region than Phase 156's.**
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics
open scoped Topology

/-- Phase 156 derivative-bound function `D t = Cd·(|t|+3)^{5/16}
·(4+log(|t|+3))` (written with the same association as in
`exists_riemannZeta_ne_zero_interp01`). -/
noncomputable def D157 (Cd t : ℝ) : ℝ :=
  Cd * (((|t| + 3) ^ ((5 : ℝ) / 16)) * (4 + Real.log (|t| + 3)))

/-- Phase 156 zero-free width at height `t`:
`1/(1536·log(|t|+2)·(D157 Cd t)⁴)`. -/
noncomputable def width157 (Cd t : ℝ) : ℝ :=
  1 / (1536 * Real.log (|t| + 2) * (D157 Cd t) ^ 4)

/-- Uniform width at heights `|t| ≤ T`: the Phase 156 width
evaluated at `T`. -/
noncomputable def delta157 (Cd T : ℝ) : ℝ := width157 Cd T

theorem D157_pos {Cd t : ℝ} (hCd : 0 < Cd) : 0 < D157 Cd t := by
  rw [D157]
  have h1 : (0 : ℝ) < (|t| + 3) ^ ((5 : ℝ) / 16) := by
    apply Real.rpow_pos_of_pos
    linarith [abs_nonneg t]
  have h2 : (0 : ℝ) < 4 + Real.log (|t| + 3) := by
    have hlog : (0 : ℝ) ≤ Real.log (|t| + 3) :=
      Real.log_nonneg (by linarith [abs_nonneg t])
    linarith
  positivity

theorem D157_nonneg {Cd t : ℝ} (hCd : 0 ≤ Cd) : 0 ≤ D157 Cd t := by
  rcases eq_or_lt_of_le hCd with h | h
  · rw [← h]; simp [D157]
  · exact (D157_pos h).le

theorem log_abs_add_two_pos (t : ℝ) : 0 < Real.log (|t| + 2) :=
  Real.log_pos (by linarith [abs_nonneg t])

theorem width157_pos {Cd t : ℝ} (hCd : 0 < Cd) : 0 < width157 Cd t := by
  rw [width157]
  have h1 := log_abs_add_two_pos t
  have h2 := D157_pos (Cd := Cd) (t := t) hCd
  positivity

/-- **Monotonicity of the width:** for `0 ≤ T` and `|t| ≤ T`,
`delta157 Cd T ≤ width157 Cd t` (the denominator is monotone in
`|t|`). -/
theorem delta157_le_width157 {Cd T t : ℝ} (hCd : 0 < Cd) (hT : 0 ≤ T)
    (ht : |t| ≤ T) : delta157 Cd T ≤ width157 Cd t := by
  have htabs : |T| = T := abs_of_nonneg hT
  have hDen_t_pos : 0 < 1536 * Real.log (|t| + 2) * (D157 Cd t) ^ 4 := by
    have h1 := log_abs_add_two_pos t
    have h2 := D157_pos (Cd := Cd) (t := t) hCd
    positivity
  have hlogle : Real.log (|t| + 2) ≤ Real.log (T + 2) :=
    Real.log_le_log (by linarith [abs_nonneg t]) (by linarith [ht])
  have hrpowle : (|t| + 3) ^ ((5 : ℝ) / 16) ≤ (T + 3) ^ ((5 : ℝ) / 16) :=
    Real.rpow_le_rpow (by linarith [abs_nonneg t]) (by linarith [ht]) (by norm_num)
  have hlog3le : 4 + Real.log (|t| + 3) ≤ 4 + Real.log (T + 3) := by
    have h := Real.log_le_log (by linarith [abs_nonneg t]) (show |t| + 3 ≤ T + 3 by linarith [ht])
    linarith [h]
  have hDle : D157 Cd t ≤ D157 Cd T := by
    rw [D157, D157, htabs]
    have hprod : (|t| + 3) ^ ((5 : ℝ) / 16) * (4 + Real.log (|t| + 3))
        ≤ (T + 3) ^ ((5 : ℝ) / 16) * (4 + Real.log (T + 3)) := by
      apply mul_le_mul hrpowle hlog3le _ (Real.rpow_nonneg (by linarith [hT]) _)
      have hlognn : (0 : ℝ) ≤ Real.log (|t| + 3) :=
        Real.log_nonneg (by linarith [abs_nonneg t])
      linarith
    exact mul_le_mul_of_nonneg_left hprod hCd.le
  have hD4 : (D157 Cd t) ^ 4 ≤ (D157 Cd T) ^ 4 :=
    pow_le_pow_left₀ (D157_nonneg hCd.le) hDle 4
  have hDen_le : 1536 * Real.log (|t| + 2) * (D157 Cd t) ^ 4
      ≤ 1536 * Real.log (|T| + 2) * (D157 Cd T) ^ 4 := by
    rw [htabs]
    have hlogTnn : (0 : ℝ) ≤ Real.log (T + 2) :=
      (Real.log_pos (by linarith)).le
    exact mul_le_mul (mul_le_mul_of_nonneg_left hlogle (by norm_num)) hD4
      (by positivity) (by positivity)
  rw [delta157, width157, width157]
  exact one_div_le_one_div_of_le hDen_t_pos hDen_le

/-- **Uniform ZFR at height `≤ T` (unconditional, Phase 156):**
for the `Cd` of `exists_riemannZeta_ne_zero_interp01`,
`ζ(s) ≠ 0` whenever `2 ≤ |Im s| ≤ T` and
`Re s ≥ 1 - delta157 Cd T`. -/
theorem exists_riemannZeta_ne_zero_le_delta157 :
    ∃ Cd : ℝ, 1 ≤ Cd ∧ ∀ (T : ℝ) (s : ℂ), 2 ≤ T → 2 ≤ |s.im| → |s.im| ≤ T →
      1 - delta157 Cd T ≤ s.re → riemannZeta s ≠ 0 := by
  obtain ⟨Cd, hCd1, hzone⟩ := exists_riemannZeta_ne_zero_interp01
  refine ⟨Cd, hCd1, fun T s hT ht2 htT hre => ?_⟩
  have hCdpos : 0 < Cd := lt_of_lt_of_le zero_lt_one hCd1
  have hwidth : delta157 Cd T ≤ width157 Cd s.im :=
    delta157_le_width157 hCdpos (by linarith) htT
  apply hzone s ht2
  have h1 : 1 - width157 Cd s.im ≤ 1 - delta157 Cd T := by linarith [hwidth]
  show 1 - width157 Cd s.im ≤ s.re
  exact h1.trans hre

/-- The Phase 156 width at height `T ≥ 2` is at most `1/4` (in fact
`≤ 1/1536`), so the shifted line `Re = 1 - delta157 Cd T` lies in
`[3/4, 1]`. -/
theorem delta157_le_quarter {Cd T : ℝ} (hCd : 1 ≤ Cd) (hT : 2 ≤ T) :
    delta157 Cd T ≤ 1 / 4 := by
  have hCdpos : 0 < Cd := lt_of_lt_of_le zero_lt_one hCd
  have hlog1 : (1 : ℝ) ≤ Real.log (|T| + 2) := by
    have habs : |T| = T := abs_of_nonneg (by linarith)
    rw [habs, Real.le_log_iff_exp_le (by linarith)]
    have h1 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
    linarith
  have hrpow1 : (1 : ℝ) ≤ (|T| + 3) ^ ((5 : ℝ) / 16) :=
    Real.one_le_rpow (by linarith [abs_nonneg T]) (by norm_num)
  have hlog3 : (1 : ℝ) ≤ 4 + Real.log (|T| + 3) := by
    have hlog : (0 : ℝ) ≤ Real.log (|T| + 3) :=
      Real.log_nonneg (by linarith [abs_nonneg T])
    linarith
  have hD1 : (1 : ℝ) ≤ D157 Cd T := by
    rw [D157]
    calc (1 : ℝ) = 1 * (1 * 1) := by norm_num
      _ ≤ Cd * (((|T| + 3) ^ ((5 : ℝ) / 16)) * (4 + Real.log (|T| + 3))) :=
          mul_le_mul hCd (mul_le_mul hrpow1 hlog3 (by norm_num)
            (Real.rpow_nonneg (by linarith [abs_nonneg T]) _))
            (by norm_num) (le_trans zero_le_one hCd)
  have hDen : (1536 : ℝ) ≤ 1536 * Real.log (|T| + 2) * (D157 Cd T) ^ 4 := by
    have h4 : (1 : ℝ) ≤ (D157 Cd T) ^ 4 := one_le_pow₀ hD1
    calc (1536 : ℝ) = 1536 * 1 * 1 := by norm_num
      _ ≤ 1536 * Real.log (|T| + 2) * (D157 Cd T) ^ 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlog1 (by norm_num)) h4
            zero_le_one (by
              have hlognn : (0 : ℝ) ≤ Real.log (|T| + 2) := by linarith [hlog1]
              positivity)
  rw [delta157, width157]
  calc 1 / (1536 * Real.log (|T| + 2) * (D157 Cd T) ^ 4)
      ≤ 1 / 1536 := one_div_le_one_div_of_le (by norm_num) hDen
    _ ≤ 1 / 4 := by norm_num

/-- **Unconditional `1/ζ` bound right of the line:** for
`1 < Re s ≤ 2`, `‖(ζ s)⁻¹‖ ≤ 2/(Re s - 1)`, uniform in `Im s`
(Phase 150's `le_norm_riemannZeta_of_one_lt_re_le_two`). On the
Perron line `Re s = 1 + 1/log N` this is `≤ 2·log N`. -/
theorem norm_inv_riemannZeta_le_two_div {s : ℂ} (h1 : 1 < s.re) (h2 : s.re ≤ 2) :
    ‖(riemannZeta s)⁻¹‖ ≤ 2 / (s.re - 1) := by
  have hlow := le_norm_riemannZeta_of_one_lt_re_le_two h1 h2
  have hpos : (0 : ℝ) < (s.re - 1) / 2 := by linarith
  rw [norm_inv]
  have hinv : ‖riemannZeta s‖⁻¹ ≤ ((s.re - 1) / 2)⁻¹ := by
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le hpos hlow
  refine hinv.trans_eq ?_
  rw [inv_div]

/-- `invZeta` (Phase 149) away from `1` is `(ζ s)⁻¹`. -/
theorem invZeta_of_ne {s : ℂ} (h : s ≠ 1) : invZeta s = (riemannZeta s)⁻¹ := by
  rw [invZeta, Function.update_of_ne h]

theorem invZeta_one : invZeta 1 = 0 := by
  rw [invZeta, Function.update_self]

/-- The Perron integrand for `M(x)`: `F(s) = x^s·s⁻¹·(1/ζ(s))`,
with Phase 149's extension `invZeta` at `s = 1` (so `F(1) = 0`,
matching `(s-1)ζ(s) → 1`; there is no pole of `F` at `s = 1`). -/
noncomputable def perronIntegrand157 (x : ℝ) (s : ℂ) : ℂ :=
  (x : ℂ) ^ s * s⁻¹ * invZeta s

theorem perronIntegrand157_one (x : ℝ) : perronIntegrand157 x 1 = 0 := by
  simp [perronIntegrand157, invZeta_one]

theorem norm_perronIntegrand157_eq {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ‖perronIntegrand157 x s‖ = x ^ s.re * ‖invZeta s‖ / ‖s‖ := by
  simp only [perronIntegrand157, norm_mul, norm_inv,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  rw [div_eq_mul_inv]
  ring

/-- `F` is differentiable at every `s ≠ 0, 1` with `ζ(s) ≠ 0`
(off `s = 1`, `invZeta` agrees with `(ζ)⁻¹` in a neighbourhood). -/
theorem differentiableAt_perronIntegrand157 {x : ℝ} (hx : 0 < x) {s : ℂ}
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    DifferentiableAt ℂ (perronIntegrand157 x) s := by
  have hxcne : ((x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hcpow : DifferentiableAt ℂ (fun u : ℂ => ((x : ℝ) : ℂ) ^ u) s :=
    differentiableAt_id.const_cpow (Or.inl hxcne)
  have hRHS : DifferentiableAt ℂ
      (fun u : ℂ => ((x : ℝ) : ℂ) ^ u * u⁻¹ * (riemannZeta u)⁻¹) s :=
    (hcpow.mul (differentiableAt_id.inv hs0)).mul
      ((differentiableAt_riemannZeta hs1).inv hζ)
  have hev : perronIntegrand157 x
      =ᶠ[𝓝 s] (fun u : ℂ => ((x : ℝ) : ℂ) ^ u * u⁻¹ * (riemannZeta u)⁻¹) := by
    filter_upwards [eventually_ne_nhds hs1] with u hu
    simp [perronIntegrand157, invZeta_of_ne hu]
  exact hev.differentiableAt_iff.mpr hRHS

/-- `F` is continuous at `s = 1` (value `0`), since
`(ζ s)⁻¹ → 0` as `s → 1` (`tendsto_inv_riemannZeta_nhdsNE_one`,
Phase 149) and `invZeta 1 = 0`. -/
theorem continuousAt_perronIntegrand157_one {x : ℝ} (hx : 0 < x) :
    ContinuousAt (perronIntegrand157 x) 1 := by
  have hxcne : ((x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [continuousAt_iff_punctured_nhds, perronIntegrand157_one]
  have hev : perronIntegrand157 x
      =ᶠ[𝓝[≠] (1 : ℂ)] (fun u : ℂ => ((x : ℝ) : ℂ) ^ u * u⁻¹ * (riemannZeta u)⁻¹) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu1 : u ≠ 1 := Set.mem_compl_singleton_iff.mp hu
    simp [perronIntegrand157, invZeta_of_ne hu1]
  have hcpow : ContinuousAt (fun u : ℂ => ((x : ℝ) : ℂ) ^ u) 1 :=
    (differentiableAt_id.const_cpow (Or.inl hxcne)).continuousAt
  have hinvD : DifferentiableAt ℂ (fun u : ℂ => u) 1 := differentiableAt_id
  have hinv : ContinuousAt (fun u : ℂ => u⁻¹) 1 :=
    (hinvD.inv one_ne_zero).continuousAt
  have htend : Tendsto (fun u : ℂ => ((x : ℝ) : ℂ) ^ u * u⁻¹ * (riemannZeta u)⁻¹)
      (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
    have h := ((hcpow.mul hinv).tendsto.mono_left nhdsWithin_le_nhds).mul
      tendsto_inv_riemannZeta_nhdsNE_one
    simpa using h
  exact htend.congr' hev.symm

/-- `F` is continuous on a closed rectangle
`σ₀ ≤ Re ≤ c`, `|Im| ≤ T`, provided `ζ ≠ 0` there and `σ₀ > 0`:
at `s ≠ 1` by differentiability, at `s = 1` by the removable
singularity. -/
theorem continuousOn_perronIntegrand157_rect {x σ0 c T : ℝ} (hx : 0 < x)
    (hσ0 : 0 < σ0) (hσc : σ0 ≤ c) (hT : 0 ≤ T)
    (hζne : ∀ s : ℂ, σ0 ≤ s.re → s.re ≤ c → |s.im| ≤ T → riemannZeta s ≠ 0) :
    ContinuousOn (perronIntegrand157 x)
      (Set.uIcc σ0 c ×ℂ Set.uIcc (-T) T) := by
  intro p hp
  have hp' : σ0 ≤ p.re ∧ p.re ≤ c ∧ |p.im| ≤ T := by
    have hmem := Complex.mem_reProdIm.mp hp
    rw [Set.uIcc_of_le hσc] at hmem
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at hmem
    obtain ⟨hre, him⟩ := hmem
    refine ⟨hre.1, hre.2, abs_le.mpr ⟨him.1, him.2⟩⟩
  by_cases hp1 : p = 1
  · subst hp1
    exact (continuousAt_perronIntegrand157_one hx).continuousWithinAt
  · have hp0 : p ≠ 0 := by
      intro h
      rw [h] at hp'
      simp at hp'
      linarith [hp'.1]
    exact (differentiableAt_perronIntegrand157 hx hp0 hp1
      (hζne p hp'.1 hp'.2.1 hp'.2.2)).continuousAt.continuousWithinAt

/-- **Vertical segment bound:** the integral of `F` over
`σ₀ + it`, `|t| ≤ T`, is at most `2T·x^{σ₀}·K/σ₀` if
`‖invZeta‖ ≤ K` on the segment (using `‖s‖ ≥ σ₀`). -/
theorem norm_integral_perronIntegrand157_vertical_le {x σ0 T K : ℝ} (hx : 0 < x)
    (hσ0 : 0 < σ0) (hT : 0 ≤ T) (hKnn : 0 ≤ K)
    (hK : ∀ y : ℝ, |y| ≤ T → ‖invZeta ((σ0 : ℂ) + (y : ℂ) * Complex.I)‖ ≤ K) :
    ‖∫ y in (-T)..T, perronIntegrand157 x ((σ0 : ℂ) + (y : ℂ) * Complex.I)‖
      ≤ (2 * T) * (x ^ σ0 * K / σ0) := by
  have hpt : ∀ y ∈ Set.uIcc (-T) T,
      ‖perronIntegrand157 x ((σ0 : ℂ) + (y : ℂ) * Complex.I)‖ ≤ x ^ σ0 * K / σ0 := by
    intro y hy
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at hy
    have hyT : |y| ≤ T := abs_le.mpr ⟨hy.1, hy.2⟩
    have hsre : ((σ0 : ℂ) + (y : ℂ) * Complex.I).re = σ0 := by simp
    have hsge : σ0 ≤ ‖(σ0 : ℂ) + (y : ℂ) * Complex.I‖ := by
      have h := Complex.abs_re_le_norm ((σ0 : ℂ) + (y : ℂ) * Complex.I)
      rw [hsre, abs_of_pos hσ0] at h
      exact h
    rw [norm_perronIntegrand157_eq hx, hsre]
    exact div_le_div₀ (mul_nonneg (Real.rpow_nonneg hx.le _) hKnn)
      (mul_le_mul_of_nonneg_left (hK y hyT) (Real.rpow_nonneg hx.le _)) hσ0 hsge
  have hpt' : ∀ y ∈ Set.uIoc (-T) T,
      ‖perronIntegrand157 x ((σ0 : ℂ) + (y : ℂ) * Complex.I)‖ ≤ x ^ σ0 * K / σ0 :=
    fun y hy => hpt y (Set.uIoc_subset_uIcc hy)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt'
  refine h.trans_eq ?_
  rw [show T - -T = 2 * T by ring, abs_of_nonneg (by linarith)]
  ring

/-- **Horizontal segment bound:** the integral of `F` over
`u + it₀`, `σ₀ ≤ u ≤ c`, is at most `(c-σ₀)·x^c·K/T` if
`‖invZeta‖ ≤ K` there and `|t₀| = T` (using `‖s‖ ≥ T` and
`x^u ≤ x^c`). -/
theorem norm_integral_perronIntegrand157_horizontal_le {x σ0 c T t0 K : ℝ}
    (hx : 1 ≤ x) (hσc : σ0 ≤ c) (hT : 0 < T) (ht : |t0| = T) (hKnn : 0 ≤ K)
    (hK : ∀ u ∈ Set.Icc σ0 c, ‖invZeta ((u : ℂ) + (t0 : ℂ) * Complex.I)‖ ≤ K) :
    ‖∫ u in σ0..c, perronIntegrand157 x ((u : ℂ) + (t0 : ℂ) * Complex.I)‖
      ≤ (c - σ0) * (x ^ c * K / T) := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hpt : ∀ u ∈ Set.uIcc σ0 c,
      ‖perronIntegrand157 x ((u : ℂ) + (t0 : ℂ) * Complex.I)‖ ≤ x ^ c * K / T := by
    intro u hu
    rw [Set.uIcc_of_le hσc] at hu
    have hsre : ((u : ℂ) + (t0 : ℂ) * Complex.I).re = u := by simp
    have hsim : ((u : ℂ) + (t0 : ℂ) * Complex.I).im = t0 := by simp
    have hsge : T ≤ ‖(u : ℂ) + (t0 : ℂ) * Complex.I‖ := by
      have h := Complex.abs_im_le_norm ((u : ℂ) + (t0 : ℂ) * Complex.I)
      rw [hsim, ht] at h
      exact h
    have hpow : x ^ u ≤ x ^ c := Real.rpow_le_rpow_of_exponent_le hx hu.2
    rw [norm_perronIntegrand157_eq hxpos, hsre]
    exact div_le_div₀ (mul_nonneg (Real.rpow_nonneg hxpos.le _) hKnn)
      (mul_le_mul hpow (hK u hu) (norm_nonneg _) (Real.rpow_nonneg hxpos.le _)) hT hsge
  have hpt' : ∀ u ∈ Set.uIoc σ0 c,
      ‖perronIntegrand157 x ((u : ℂ) + (t0 : ℂ) * Complex.I)‖ ≤ x ^ c * K / T :=
    fun u hu => hpt u (Set.uIoc_subset_uIcc hu)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt'
  refine h.trans_eq ?_
  rw [abs_of_nonneg (by linarith [hσc] : (0 : ℝ) ≤ c - σ0)]
  ring

/-- **Rectangle contour shift:** for `0 < σ₀ ≤ c`, the vertical
integral of `F` at `Re = c` over `|t| ≤ T` is bounded by the
vertical integral at `Re = σ₀` plus the two horizontal integrals
at `Im = ±T`. This is Mathlib's Cauchy–Goursat theorem on the
rectangle (`integral_boundary_rect_eq_zero_of_differentiable_on_off_countable`,
CauchyIntegral.lean:284) applied to `F`, differentiable on the
rectangle off the removable point `s = 1`; only `ζ ≠ 0` on the
rectangle is assumed. No poles are crossed: `F` has no pole at
`s = 1` (removable, value `0`) and `s = 0` is outside since
`σ₀ > 0`; poles of `1/ζ` would be zeros of `ζ`, excluded. -/
theorem norm_integral_perronIntegrand157_c_le {x σ0 c T : ℝ} (hx : 0 < x)
    (hσ0 : 0 < σ0) (hσc : σ0 ≤ c) (hT : 0 ≤ T)
    (hζne : ∀ s : ℂ, σ0 ≤ s.re → s.re ≤ c → |s.im| ≤ T → riemannZeta s ≠ 0) :
    ‖∫ y in (-T)..T, perronIntegrand157 x ((c : ℂ) + (y : ℂ) * Complex.I)‖
      ≤ ‖∫ y in (-T)..T, perronIntegrand157 x ((σ0 : ℂ) + (y : ℂ) * Complex.I)‖
        + ‖∫ u in σ0..c, perronIntegrand157 x ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖
        + ‖∫ u in σ0..c, perronIntegrand157 x ((u : ℂ) + (T : ℂ) * Complex.I)‖ := by
  have hcont : ContinuousOn (perronIntegrand157 x)
      (Set.uIcc (((σ0 : ℂ) + ((-T : ℝ) : ℂ) * Complex.I).re)
          (((c : ℂ) + (T : ℂ) * Complex.I).re)
        ×ℂ Set.uIcc (((σ0 : ℂ) + ((-T : ℝ) : ℂ) * Complex.I).im)
          (((c : ℂ) + (T : ℂ) * Complex.I).im)) := by
    simpa using continuousOn_perronIntegrand157_rect hx hσ0 hσc hT hζne
  have hdiff : ∀ p ∈ Set.Ioo (min (((σ0 : ℂ) + ((-T : ℝ) : ℂ) * Complex.I).re)
        (((c : ℂ) + (T : ℂ) * Complex.I).re))
        (max (((σ0 : ℂ) + ((-T : ℝ) : ℂ) * Complex.I).re)
        (((c : ℂ) + (T : ℂ) * Complex.I).re))
      ×ℂ Set.Ioo (min (((σ0 : ℂ) + ((-T : ℝ) : ℂ) * Complex.I).im)
        (((c : ℂ) + (T : ℂ) * Complex.I).im))
        (max (((σ0 : ℂ) + ((-T : ℝ) : ℂ) * Complex.I).im)
        (((c : ℂ) + (T : ℂ) * Complex.I).im)) \ {1},
      DifferentiableAt ℂ (perronIntegrand157 x) p := by
    intro p hp
    have hp1 : p ≠ 1 := by
      intro h
      exact hp.2 (Set.mem_singleton_iff.mpr h)
    have hmem := Complex.mem_reProdIm.mp hp.1
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero, zero_add] at hmem
    rw [min_eq_left hσc, max_eq_right hσc,
      min_eq_left (by linarith : -T ≤ T), max_eq_right (by linarith : -T ≤ T)] at hmem
    obtain ⟨hre, him⟩ := hmem
    rw [Set.mem_Ioo] at hre him
    have hp0 : p ≠ 0 := by
      intro h
      rw [h] at hre
      simp at hre
      linarith [hre.1]
    exact differentiableAt_perronIntegrand157 hx hp0 hp1
      (hζne p hre.1.le hre.2.le (abs_le.mpr ⟨by linarith [him.1], him.2.le⟩))
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    (perronIntegrand157 x) ((σ0 : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
    ((c : ℂ) + (T : ℂ) * Complex.I) {1} (Set.countable_singleton 1) hcont hdiff
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero, zero_add] at hrect
  have hEq : Complex.I • (∫ y in (-T)..T,
        perronIntegrand157 x ((c : ℂ) + (y : ℂ) * Complex.I))
      = Complex.I • (∫ y in (-T)..T,
        perronIntegrand157 x ((σ0 : ℂ) + (y : ℂ) * Complex.I))
        - (∫ u in σ0..c, perronIntegrand157 x ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
        + (∫ u in σ0..c, perronIntegrand157 x ((u : ℂ) + (T : ℂ) * Complex.I)) := by
    linear_combination hrect
  calc ‖∫ y in (-T)..T, perronIntegrand157 x ((c : ℂ) + (y : ℂ) * Complex.I)‖
      = ‖Complex.I • (∫ y in (-T)..T,
          perronIntegrand157 x ((c : ℂ) + (y : ℂ) * Complex.I))‖ := by
        rw [norm_smul, Complex.norm_I, one_mul]
    _ = ‖Complex.I • (∫ y in (-T)..T,
          perronIntegrand157 x ((σ0 : ℂ) + (y : ℂ) * Complex.I))
        - (∫ u in σ0..c, perronIntegrand157 x ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
        + (∫ u in σ0..c, perronIntegrand157 x ((u : ℂ) + (T : ℂ) * Complex.I))‖ := by
        rw [hEq]
    _ ≤ ‖Complex.I • (∫ y in (-T)..T,
          perronIntegrand157 x ((σ0 : ℂ) + (y : ℂ) * Complex.I))‖
        + ‖∫ u in σ0..c, perronIntegrand157 x ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖
        + ‖∫ u in σ0..c, perronIntegrand157 x ((u : ℂ) + (T : ℂ) * Complex.I)‖ := by
        have step1 := norm_add_le
          (Complex.I • (∫ y in (-T)..T,
            perronIntegrand157 x ((σ0 : ℂ) + (y : ℂ) * Complex.I))
            - (∫ u in σ0..c, perronIntegrand157 x ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)))
          (∫ u in σ0..c, perronIntegrand157 x ((u : ℂ) + (T : ℂ) * Complex.I))
        have step2 : ‖Complex.I • (∫ y in (-T)..T,
              perronIntegrand157 x ((σ0 : ℂ) + (y : ℂ) * Complex.I))
            - (∫ u in σ0..c, perronIntegrand157 x ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))‖
            ≤ ‖Complex.I • (∫ y in (-T)..T,
              perronIntegrand157 x ((σ0 : ℂ) + (y : ℂ) * Complex.I))‖
              + ‖∫ u in σ0..c, perronIntegrand157 x ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ := by
          calc ‖Complex.I • (∫ y in (-T)..T,
                perronIntegrand157 x ((σ0 : ℂ) + (y : ℂ) * Complex.I))
              - (∫ u in σ0..c, perronIntegrand157 x ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))‖
              = ‖Complex.I • (∫ y in (-T)..T,
                perronIntegrand157 x ((σ0 : ℂ) + (y : ℂ) * Complex.I))
                + (-(∫ u in σ0..c, perronIntegrand157 x ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)))‖ := by
                rw [sub_eq_add_neg]
            _ ≤ ‖Complex.I • (∫ y in (-T)..T,
                perronIntegrand157 x ((σ0 : ℂ) + (y : ℂ) * Complex.I))‖
                + ‖(-(∫ u in σ0..c, perronIntegrand157 x ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)))‖ :=
                norm_add_le _ _
            _ = ‖Complex.I • (∫ y in (-T)..T,
                perronIntegrand157 x ((σ0 : ℂ) + (y : ℂ) * Complex.I))‖
                + ‖∫ u in σ0..c, perronIntegrand157 x ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ := by
                rw [norm_neg]
        linarith [step1, step2]
    _ = ‖∫ y in (-T)..T, perronIntegrand157 x ((σ0 : ℂ) + (y : ℂ) * Complex.I)‖
        + ‖∫ u in σ0..c, perronIntegrand157 x ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖
        + ‖∫ u in σ0..c, perronIntegrand157 x ((u : ℂ) + (T : ℂ) * Complex.I)‖ := by
        rw [norm_smul, Complex.norm_I, one_mul]

/-- **Named hypothesis (missing Mathlib input): lower bound for
`ζ` on the Phase 156 shifted contour.** There are `K > 0`, `A ≥ 0`
such that for every `s` with `1 - width157 Cd (Im s) ≤ Re s ≤ 2`,
`ζ(s) ≠ 0` and `‖invZeta s‖ ≤ K·(4+log(|Im s|+2))^A`. Classically
this follows from the zero-free region plus Borel–Carathéodory
applied to `log ζ` (Mathlib has `Complex.borelCaratheodory` but no
holomorphic-log lower-bound API for `ζ` in a strip; see header).
For `|Im s| < 2` this also covers the compact piece of the shifted
contour, where Phase 156 gives no information. -/
def ZetaInvBoundHyp157 (Cd A K : ℝ) : Prop :=
  ∀ s : ℂ, 1 - width157 Cd s.im ≤ s.re → s.re ≤ 2 →
    riemannZeta s ≠ 0 ∧ ‖invZeta s‖ ≤ K * (4 + Real.log (|s.im| + 2)) ^ A

/-- **Named hypothesis (missing Mathlib input): truncated Perron
formula for `μ`.** There is `Cp ≥ 0` such that for all `N ≥ 3`,
`T ≥ 2`, with `c = 1 + 1/log N`,
`M(N) = (1/2π)∫_{-T}^{T} (N^{c+it}/((c+it)ζ(c+it))) dt + O(N·log N/T)`
with the stated explicit error `Cp·N·(1+log N)/T`. Mathlib has no
Perron formula at all (search evidence in the header); the
`N·log N/T` error shape is the classical truncated-Perron error
(the factor `log N` comes from `ζ(c) ≍ log N` at `c = 1+1/log N`). -/
def PerronHyp157 (Cp : ℝ) : Prop :=
  ∀ (N : ℕ) (T : ℝ), 3 ≤ N → 2 ≤ T →
    ‖(mertensReal N : ℂ)
      - (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ y in (-T)..T,
          perronIntegrand157 (N : ℝ)
            (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖
      ≤ Cp * (N : ℝ) * (1 + Real.log (N : ℝ)) / T

/-- The explicit three-term error expression produced by the
contour shift at height `T`: Perron truncation
`Cp·N·(1+log N)/T`, shifted vertical segment
`(1/2π)·2T·N^{1-δ(T)}·K_T/(1-δ(T))`, and the two horizontal
segments `(1/2π)·4·e·N·K_T/T`, where `δ(T) = delta157 Cd T` and
`K_T = K·(4+log(T+2))^A`. -/
noncomputable def contourErr157 (Cd A K Cp : ℝ) (N : ℕ) (T : ℝ) : ℝ :=
  Cp * (N : ℝ) * (1 + Real.log (N : ℝ)) / T
    + (2 * Real.pi)⁻¹ * ((2 * T)
        * ((N : ℝ) ^ (1 - delta157 Cd T) * (K * (4 + Real.log (T + 2)) ^ A)
          / (1 - delta157 Cd T))
        + 4 * (Real.exp 1 * (N : ℝ) * (K * (4 + Real.log (T + 2)) ^ A) / T))

/-- **Conditional contour-shift assembly (tier B):** under
`ZetaInvBoundHyp157 Cd A K` and `PerronHyp157 Cp`,
`|M(N)| ≤ contourErr157 Cd A K Cp N T` for all `N ≥ 3`, `T ≥ 2`.
The proof is the rectangle identity above plus the segment bounds;
the only unproved inputs are the two named hypotheses. Note the
obstruction theorem `contourErr157_ge` below: this bound never
became `o(N)`, because the Phase 156 width `δ(T) ≍ T^{-5/4}` is too
narrow for the Perron truncation error — no rate is claimed. -/
theorem mertensReal_abs_le_contourErr157 {Cd A K Cp : ℝ} (hCd : 1 ≤ Cd)
    (hA : 0 ≤ A) (hK : 0 < K) (_hCp : 0 ≤ Cp)
    (hζ : ZetaInvBoundHyp157 Cd A K) (hP : PerronHyp157 Cp)
    {N : ℕ} (hN : 3 ≤ N) {T : ℝ} (hT : 2 ≤ T) :
    |mertensReal N| ≤ contourErr157 Cd A K Cp N T := by
  have hCdpos : 0 < Cd := lt_of_lt_of_le zero_lt_one hCd
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have h3 : (0 : ℝ) < 3 := by norm_num
    have h3N : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hN3r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith [hN3r]
  have hexp28 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
  have hlogN1 : (1 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.le_log_iff_exp_le hNpos).mpr (by linarith [hexp28, hN3r])
  have hlogNpos : (0 : ℝ) < Real.log (N : ℝ) := by linarith [hlogN1]
  have hc1 : (1 : ℝ) < 1 + 1 / Real.log (N : ℝ) := by
    have h : (0 : ℝ) < 1 / Real.log (N : ℝ) := by positivity
    linarith
  have hc2 : 1 + 1 / Real.log (N : ℝ) ≤ 2 := by
    have h1log : (1 : ℝ) / Real.log (N : ℝ) ≤ 1 := by
      rw [div_le_one hlogNpos]
      exact hlogN1
    linarith
  have hδle : delta157 Cd T ≤ 1 / 4 := delta157_le_quarter hCd hT
  have hδpos : 0 < delta157 Cd T := width157_pos hCdpos
  have hσ0ge : (3 : ℝ) / 4 ≤ 1 - delta157 Cd T := by linarith [hδle]
  have hσ0pos : (0 : ℝ) < 1 - delta157 Cd T := by linarith [hσ0ge]
  have hσcle : 1 - delta157 Cd T ≤ 1 + 1 / Real.log (N : ℝ) := by linarith [hc1, hσ0ge]
  have hKTnn : (0 : ℝ) ≤ K * (4 + Real.log (T + 2)) ^ A := by
    have hlognn : (0 : ℝ) ≤ Real.log (T + 2) :=
      Real.log_nonneg (by linarith)
    positivity
  -- Rectangle facts from the named lower-bound hypothesis.
  have hrectfacts : ∀ s : ℂ, 1 - delta157 Cd T ≤ s.re →
      s.re ≤ 1 + 1 / Real.log (N : ℝ) → |s.im| ≤ T →
      riemannZeta s ≠ 0 ∧ ‖invZeta s‖ ≤ K * (4 + Real.log (T + 2)) ^ A := by
    intro s hre1 hre2 him
    have hmono : delta157 Cd T ≤ width157 Cd s.im :=
      delta157_le_width157 hCdpos (by linarith) him
    have hge : 1 - width157 Cd s.im ≤ s.re := by linarith [hmono, hre1]
    obtain ⟨hzne, hbound⟩ := hζ s hge (by linarith [hre2, hc2])
    refine ⟨hzne, hbound.trans ?_⟩
    have hlogle : Real.log (|s.im| + 2) ≤ Real.log (T + 2) :=
      Real.log_le_log (by linarith [abs_nonneg s.im]) (by linarith [him])
    have hbase1 : (0 : ℝ) ≤ 4 + Real.log (|s.im| + 2) := by
      have h := Real.log_nonneg (show (1 : ℝ) ≤ |s.im| + 2 by linarith [abs_nonneg s.im])
      linarith
    have hbase2 : 4 + Real.log (|s.im| + 2) ≤ 4 + Real.log (T + 2) := by linarith [hlogle]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hbase1 hbase2 hA) hK.le
  -- Rectangle contour identity.
  have hrectnorm := norm_integral_perronIntegrand157_c_le (x := (N : ℝ))
    (σ0 := 1 - delta157 Cd T) (c := 1 + 1 / Real.log (N : ℝ)) (T := T)
    hNpos hσ0pos hσcle (by linarith)
    (fun s h1 h2 h3 => (hrectfacts s h1 h2 h3).1)
  -- Vertical segment bound.
  have hvert := norm_integral_perronIntegrand157_vertical_le (x := (N : ℝ))
    (σ0 := 1 - delta157 Cd T) (T := T) (K := K * (4 + Real.log (T + 2)) ^ A)
    hNpos hσ0pos (by linarith) hKTnn (fun y hy => by
      have h := (hrectfacts (((1 - delta157 Cd T : ℝ) : ℂ) + (y : ℂ) * Complex.I)
        (by simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
          Complex.ofReal_im, neg_zero, add_zero]; exact le_rfl)
        (by simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
          Complex.ofReal_im, neg_zero, add_zero]; exact hσcle)
        (by simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
          Complex.ofReal_re, zero_add]; exact hy))
      exact h.2)
  -- Horizontal segment bounds, converted with `N^{1+1/log N} = e·N`.
  have hNcval : (N : ℝ) ^ (1 + 1 / Real.log (N : ℝ)) = Real.exp 1 * (N : ℝ) := by
    have hNpow : (N : ℝ) ^ ((1 : ℝ) / Real.log (N : ℝ)) = Real.exp 1 := by
      rw [Real.rpow_def_of_pos hNpos, mul_one_div_cancel hlogNpos.ne']
    rw [Real.rpow_add hNpos, Real.rpow_one, hNpow, mul_comm]
  have hHbound : ∀ t0 : ℝ, |t0| = T →
      ‖∫ u in (1 - delta157 Cd T)..(1 + 1 / Real.log (N : ℝ)),
        perronIntegrand157 (N : ℝ) ((u : ℂ) + (t0 : ℂ) * Complex.I)‖
        ≤ 2 * (Real.exp 1 * (N : ℝ) * (K * (4 + Real.log (T + 2)) ^ A) / T) := by
    intro t0 ht0
    have h := norm_integral_perronIntegrand157_horizontal_le (x := (N : ℝ))
      (σ0 := 1 - delta157 Cd T) (c := 1 + 1 / Real.log (N : ℝ)) (T := T) (t0 := t0)
      (K := K * (4 + Real.log (T + 2)) ^ A)
      hN1 hσcle (by linarith) ht0 hKTnn (fun u hu => by
        have h := (hrectfacts ((u : ℂ) + (t0 : ℂ) * Complex.I)
          (by simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
            Complex.ofReal_im, neg_zero, add_zero]; exact hu.1)
          (by simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
            Complex.ofReal_im, neg_zero, add_zero]; exact hu.2)
          (by simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
            Complex.ofReal_re, zero_add]; exact le_of_eq ht0))
        exact h.2)
    rw [hNcval] at h
    refine h.trans ?_
    have hlen : (1 + 1 / Real.log (N : ℝ)) - (1 - delta157 Cd T) ≤ 2 := by
      linarith [hc2, hσ0ge]
    have hnn : (0 : ℝ) ≤ Real.exp 1 * (N : ℝ) * (K * (4 + Real.log (T + 2)) ^ A) / T := by
      positivity
    calc ((1 + 1 / Real.log (N : ℝ)) - (1 - delta157 Cd T))
          * (Real.exp 1 * (N : ℝ) * (K * (4 + Real.log (T + 2)) ^ A) / T)
        ≤ 2 * (Real.exp 1 * (N : ℝ) * (K * (4 + Real.log (T + 2)) ^ A) / T) :=
          mul_le_mul_of_nonneg_right hlen hnn
      _ = 2 * (Real.exp 1 * (N : ℝ) * (K * (4 + Real.log (T + 2)) ^ A) / T) := rfl
  have hhlow := hHbound (-T) (by rw [abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ T)])
  have hhigh := hHbound T (abs_of_nonneg (by linarith : (0 : ℝ) ≤ T))
  -- Perron input and triangle inequality.
  have hPerron := hP N T hN hT
  have hnormP : ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ y in (-T)..T,
        perronIntegrand157 (N : ℝ)
          (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖
      = (2 * Real.pi)⁻¹ * ‖∫ y in (-T)..T,
        perronIntegrand157 (N : ℝ)
          (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)]
  have hMnorm : ‖(mertensReal N : ℂ)‖
      ≤ (2 * Real.pi)⁻¹ * ‖∫ y in (-T)..T,
          perronIntegrand157 (N : ℝ)
            (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖
        + Cp * (N : ℝ) * (1 + Real.log (N : ℝ)) / T := by
    calc ‖(mertensReal N : ℂ)‖
        = ‖((mertensReal N : ℂ) - (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ y in (-T)..T,
            perronIntegrand157 (N : ℝ)
              (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I))
          + (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ y in (-T)..T,
            perronIntegrand157 (N : ℝ)
              (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖(mertensReal N : ℂ) - (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ y in (-T)..T,
            perronIntegrand157 (N : ℝ)
              (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖
          + ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ y in (-T)..T,
            perronIntegrand157 (N : ℝ)
              (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖ :=
          norm_add_le _ _
      _ ≤ Cp * (N : ℝ) * (1 + Real.log (N : ℝ)) / T
          + (2 * Real.pi)⁻¹ * ‖∫ y in (-T)..T,
            perronIntegrand157 (N : ℝ)
              (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖ := by
          rw [hnormP]
          exact add_le_add hPerron le_rfl
      _ = (2 * Real.pi)⁻¹ * ‖∫ y in (-T)..T,
            perronIntegrand157 (N : ℝ)
              (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖
          + Cp * (N : ℝ) * (1 + Real.log (N : ℝ)) / T := by ring
  have hMabs : ‖(mertensReal N : ℂ)‖ = |mertensReal N| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [contourErr157]
  rw [← hMabs]
  have hπnn : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
  have hscale1 := mul_le_mul_of_nonneg_left hrectnorm hπnn
  have hscaleV := mul_le_mul_of_nonneg_left hvert hπnn
  have hscaleHl := mul_le_mul_of_nonneg_left hhlow hπnn
  have hscaleHh := mul_le_mul_of_nonneg_left hhigh hπnn
  linarith [hMnorm, hscale1, hscaleV, hscaleHl, hscaleHh]

/-- **Obstruction (unconditional):** the three-term bound
`contourErr157` is always `≥ min(Cp, c(K))·N·(log N)^{1/5}`, where
`c(K) = (2π)⁻¹·2K/e`. Indeed, if `T ≤ (log N)^{4/5}` the Perron
truncation term `Cp·N·(1+log N)/T` alone is
`≥ Cp·N·(log N)^{1/5}`; if `T ≥ (log N)^{4/5}` then
`delta157 Cd T ≤ 1/log N` (the Phase 156 width at such heights),
so `N^{1-δ(T)} ≥ N/e` and the shifted vertical term alone is
`≥ c(K)·N·(log N)^{4/5} ≥ c(K)·N·(log N)^{1/5}`. Hence the
contour-shift bound of `mertensReal_abs_le_contourErr157` cannot
be made `o(N)` — let alone `O(N·exp(-c·(log N)^α))` — at any
height `T`, because the Phase 156 width `≍ T^{-5/4}` is too
narrow. This is a statement about the bound, not about `M(N)`
(which satisfies `M(N) = o(N)` by Phase 149 and `|M(N)| ≤ N`
trivially). -/
theorem contourErr157_ge {Cd A K Cp : ℝ} (hCd : 1 ≤ Cd) (hA : 0 ≤ A)
    (hK : 0 < K) (hCp : 0 < Cp) {N : ℕ} (hN : 3 ≤ N)
    (hlog1 : 1 ≤ Real.log (N : ℝ))
    (hT0 : 2 ≤ (Real.log (N : ℝ)) ^ ((4 : ℝ) / 5)) {T : ℝ} (hT : 2 ≤ T) :
    min Cp ((2 * Real.pi)⁻¹ * 2 * K / Real.exp 1) * (N : ℝ)
        * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 5)
      ≤ contourErr157 Cd A K Cp N T := by
  have hCdpos : 0 < Cd := lt_of_lt_of_le zero_lt_one hCd
  have hN3r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith [hN3r]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith [hN3r]
  have hLpos : (0 : ℝ) < Real.log (N : ℝ) := by linarith [hlog1]
  have hLnn : (0 : ℝ) ≤ Real.log (N : ℝ) := hLpos.le
  have hδle : delta157 Cd T ≤ 1 / 4 := delta157_le_quarter hCd hT
  have hδpos : 0 < delta157 Cd T := width157_pos hCdpos
  have hσ0pos : (0 : ℝ) < 1 - delta157 Cd T := by linarith [hδle, hδpos]
  have hσ0le1 : 1 - delta157 Cd T ≤ 1 := by linarith [hδpos.le]
  have hTpos : (0 : ℝ) < T := by linarith [hT]
  have hKTnn : (0 : ℝ) ≤ K * (4 + Real.log (T + 2)) ^ A := by
    have hlognn : (0 : ℝ) ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
    positivity
  have hcvertnn : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ * 2 * K / Real.exp 1 := by
    apply div_nonneg _ (Real.exp_pos 1).le
    have h1 : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
    exact mul_nonneg (mul_nonneg h1 (by norm_num)) hK.le
  -- The two summand lower bounds against the full expression.
  have hVnn : (0 : ℝ) ≤ (2 * T) * ((N : ℝ) ^ (1 - delta157 Cd T)
      * (K * (4 + Real.log (T + 2)) ^ A) / (1 - delta157 Cd T)) :=
    mul_nonneg (by linarith [hT]) (div_nonneg
      (mul_nonneg (Real.rpow_nonneg hNpos.le _) hKTnn) hσ0pos.le)
  have hHnn : (0 : ℝ) ≤ Real.exp 1 * (N : ℝ) * (K * (4 + Real.log (T + 2)) ^ A) / T := by
    apply div_nonneg _ hTpos.le
    exact mul_nonneg (mul_nonneg (Real.exp_pos 1).le hNpos.le) hKTnn
  have hPnn : (0 : ℝ) ≤ Cp * (N : ℝ) * (1 + Real.log (N : ℝ)) / T := by
    apply div_nonneg _ hTpos.le
    exact mul_nonneg (mul_nonneg hCp.le hNpos.le) (by linarith [hLnn])
  have hπnn : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
  have hErrP : Cp * (N : ℝ) * (1 + Real.log (N : ℝ)) / T
      ≤ contourErr157 Cd A K Cp N T := by
    rw [contourErr157]
    have hnn : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ * ((2 * T) * ((N : ℝ) ^ (1 - delta157 Cd T)
        * (K * (4 + Real.log (T + 2)) ^ A) / (1 - delta157 Cd T))
        + 4 * (Real.exp 1 * (N : ℝ) * (K * (4 + Real.log (T + 2)) ^ A) / T)) :=
      mul_nonneg hπnn (add_nonneg hVnn (mul_nonneg (by norm_num) hHnn))
    linarith [hnn]
  have hErrV : (2 * Real.pi)⁻¹ * ((2 * T) * ((N : ℝ) ^ (1 - delta157 Cd T)
        * (K * (4 + Real.log (T + 2)) ^ A) / (1 - delta157 Cd T)))
      ≤ contourErr157 Cd A K Cp N T := by
    rw [contourErr157]
    have hnn1 : (0 : ℝ) ≤ Cp * (N : ℝ) * (1 + Real.log (N : ℝ)) / T := hPnn
    have hnn2 : (0 : ℝ) ≤ (2 * Real.pi)⁻¹
        * (4 * (Real.exp 1 * (N : ℝ) * (K * (4 + Real.log (T + 2)) ^ A) / T)) :=
      mul_nonneg hπnn (mul_nonneg (by norm_num) hHnn)
    have hdist : (2 * Real.pi)⁻¹ * ((2 * T) * ((N : ℝ) ^ (1 - delta157 Cd T)
          * (K * (4 + Real.log (T + 2)) ^ A) / (1 - delta157 Cd T))
          + 4 * (Real.exp 1 * (N : ℝ) * (K * (4 + Real.log (T + 2)) ^ A) / T))
        = (2 * Real.pi)⁻¹ * ((2 * T) * ((N : ℝ) ^ (1 - delta157 Cd T)
          * (K * (4 + Real.log (T + 2)) ^ A) / (1 - delta157 Cd T)))
          + (2 * Real.pi)⁻¹ * (4 * (Real.exp 1 * (N : ℝ)
            * (K * (4 + Real.log (T + 2)) ^ A) / T)) := by ring
    linarith [hnn1, hnn2, hdist]
  -- Balance point `T0 = (log N)^{4/5}`.
  set T0 : ℝ := (Real.log (N : ℝ)) ^ ((4 : ℝ) / 5) with hT0def
  have hT0pos : 0 < T0 := by linarith [hT0]
  rcases le_total T T0 with hTle | hTge
  · -- Case `T ≤ T0`: Perron term alone.
    have hdiv1 : Real.log (N : ℝ) / T ≤ (1 + Real.log (N : ℝ)) / T := by
      gcongr
      linarith [hLnn]
    have hdiv2 : Real.log (N : ℝ) / T0 ≤ Real.log (N : ℝ) / T :=
      div_le_div₀ hLnn le_rfl hTpos hTle
    have hprod : T0 * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 5) = Real.log (N : ℝ) := by
      rw [hT0def, ← Real.rpow_add hLpos]
      norm_num
    have hdiv3 : Real.log (N : ℝ) / T0 = (Real.log (N : ℝ)) ^ ((1 : ℝ) / 5) := by
      rw [div_eq_iff hT0pos.ne', mul_comm]
      exact hprod.symm
    have hterm : min Cp ((2 * Real.pi)⁻¹ * 2 * K / Real.exp 1) * (N : ℝ)
          * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 5)
        ≤ Cp * (N : ℝ) * (1 + Real.log (N : ℝ)) / T := by
      have hdivb : (Real.log (N : ℝ)) ^ ((1 : ℝ) / 5)
          ≤ (1 + Real.log (N : ℝ)) / T :=
        hdiv3.ge.trans (hdiv2.trans hdiv1)
      have h1 : min Cp ((2 * Real.pi)⁻¹ * 2 * K / Real.exp 1) * (N : ℝ)
          ≤ Cp * (N : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hNpos.le
      have h2 := mul_le_mul h1 hdivb (Real.rpow_nonneg hLnn _)
        (mul_nonneg hCp.le hNpos.le)
      refine h2.trans_eq ?_
      ring
    exact hterm.trans hErrP
  · -- Case `T ≥ T0`: vertical term alone, using `δ(T) ≤ 1/log N`.
    have hδT_le : delta157 Cd T ≤ delta157 Cd T0 :=
      delta157_le_width157 hCdpos hTpos.le
        (by rw [abs_of_nonneg hT0pos.le]; exact hTge)
    have hT0abs : |T0| = T0 := abs_of_nonneg hT0pos.le
    have hDge : (T0 + 3) ^ ((5 : ℝ) / 16) ≤ D157 Cd T0 := by
      rw [D157, hT0abs]
      have hrpnn : (0 : ℝ) ≤ (T0 + 3) ^ ((5 : ℝ) / 16) :=
        Real.rpow_nonneg (by linarith [hT0]) _
      have hfac1 : (1 : ℝ) ≤ 4 + Real.log (T0 + 3) := by
        have h := Real.log_nonneg (show (1 : ℝ) ≤ T0 + 3 by linarith [hT0])
        linarith
      calc (T0 + 3) ^ ((5 : ℝ) / 16)
          = 1 * ((T0 + 3) ^ ((5 : ℝ) / 16) * 1) := by ring
        _ ≤ Cd * (((T0 + 3) ^ ((5 : ℝ) / 16)) * (4 + Real.log (T0 + 3))) :=
            mul_le_mul hCd (mul_le_mul_of_nonneg_left hfac1 hrpnn)
              (mul_nonneg hrpnn zero_le_one) (le_trans zero_le_one hCd)
    have hD4ge : (T0 + 3) ^ ((5 : ℝ) / 4) ≤ (D157 Cd T0) ^ 4 := by
      have heq : (T0 + 3) ^ ((5 : ℝ) / 4) = ((T0 + 3) ^ ((5 : ℝ) / 16)) ^ 4 := by
        rw [← Real.rpow_natCast ((T0 + 3) ^ ((5 : ℝ) / 16)) 4,
          ← Real.rpow_mul (by linarith [hT0] : (0 : ℝ) ≤ T0 + 3)]
        congr 1
        norm_num
      rw [heq]
      exact pow_le_pow_left₀ (Real.rpow_nonneg (by linarith [hT0]) _) hDge 4
    have hT0pow : T0 ^ ((5 : ℝ) / 4) = Real.log (N : ℝ) := by
      rw [hT0def, ← Real.rpow_mul hLnn,
        show (4 : ℝ) / 5 * (5 / 4) = 1 by norm_num, Real.rpow_one]
    have hD4geL : Real.log (N : ℝ) ≤ (D157 Cd T0) ^ 4 := by
      have h := Real.rpow_le_rpow hT0pos.le (show T0 ≤ T0 + 3 by linarith)
        (by norm_num : (0 : ℝ) ≤ 5 / 4)
      rw [hT0pow] at h
      exact h.trans hD4ge
    have hlogT0ge1 : (1 : ℝ) ≤ Real.log (T0 + 2) := by
      rw [Real.le_log_iff_exp_le (by linarith [hT0] : (0 : ℝ) < T0 + 2)]
      have hexp28 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
      linarith [hexp28, hT0]
    have hDenomgeL : Real.log (N : ℝ)
        ≤ 1536 * Real.log (|T0| + 2) * (D157 Cd T0) ^ 4 := by
      rw [hT0abs]
      have hfactor : (1 : ℝ) ≤ 1536 * Real.log (T0 + 2) :=
        calc (1 : ℝ) = 1 * 1 := by norm_num
          _ ≤ 1536 * Real.log (T0 + 2) :=
              mul_le_mul (by norm_num) hlogT0ge1 zero_le_one (by norm_num)
      calc Real.log (N : ℝ) ≤ (D157 Cd T0) ^ 4 := hD4geL
        _ = 1 * (D157 Cd T0) ^ 4 := by ring
        _ ≤ (1536 * Real.log (T0 + 2)) * (D157 Cd T0) ^ 4 :=
            mul_le_mul_of_nonneg_right hfactor (by positivity)
        _ = 1536 * Real.log (T0 + 2) * (D157 Cd T0) ^ 4 := by ring
    have hδT0_le : delta157 Cd T0 ≤ 1 / Real.log (N : ℝ) := by
      rw [delta157, width157]
      exact one_div_le_one_div_of_le hLpos hDenomgeL
    have hδT_le_inv : delta157 Cd T ≤ 1 / Real.log (N : ℝ) :=
      hδT_le.trans hδT0_le
    have hNpowδ_le : (N : ℝ) ^ delta157 Cd T ≤ Real.exp 1 := by
      have h1 : (N : ℝ) ^ delta157 Cd T ≤ (N : ℝ) ^ (1 / Real.log (N : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hN1 hδT_le_inv
      have h2 : (N : ℝ) ^ (1 / Real.log (N : ℝ)) = Real.exp 1 := by
        rw [show (1 : ℝ) / Real.log (N : ℝ) = 1 / Real.log (N : ℝ) from rfl,
          Real.rpow_def_of_pos hNpos, mul_one_div_cancel hLpos.ne']
      rwa [h2] at h1
    have hNσ0_ge : (N : ℝ) / Real.exp 1 ≤ (N : ℝ) ^ (1 - delta157 Cd T) := by
      have hstep : (N : ℝ) / Real.exp 1 ≤ (N : ℝ) / (N : ℝ) ^ delta157 Cd T :=
        div_le_div₀ hNpos.le le_rfl (Real.rpow_pos_of_pos hNpos _) hNpowδ_le
      refine hstep.trans_eq ?_
      rw [Real.rpow_sub hNpos, Real.rpow_one]
    have hKT_ge : K ≤ K * (4 + Real.log (T + 2)) ^ A := by
      have hfac : (1 : ℝ) ≤ (4 + Real.log (T + 2)) ^ A := by
        have hlognn : (0 : ℝ) ≤ Real.log (T + 2) :=
          Real.log_nonneg (by linarith [hT])
        exact Real.one_le_rpow (by linarith [hlognn]) hA
      calc K = K * 1 := (mul_one K).symm
        _ ≤ K * (4 + Real.log (T + 2)) ^ A :=
            mul_le_mul_of_nonneg_left hfac hK.le
    have hfrac_ge : ((N : ℝ) / Real.exp 1) * K
        ≤ ((N : ℝ) ^ (1 - delta157 Cd T) * (K * (4 + Real.log (T + 2)) ^ A))
          / (1 - delta157 Cd T) := by
      have hnum : ((N : ℝ) / Real.exp 1) * K
          ≤ (N : ℝ) ^ (1 - delta157 Cd T) * (K * (4 + Real.log (T + 2)) ^ A) :=
        mul_le_mul hNσ0_ge hKT_ge hK.le (Real.rpow_nonneg hNpos.le _)
      have hdiv := div_le_div₀ (mul_nonneg (Real.rpow_nonneg hNpos.le _) hKTnn)
        hnum hσ0pos hσ0le1
      rwa [div_one] at hdiv
    have hVert_ge : ((2 * Real.pi)⁻¹ * 2 * K / Real.exp 1) * T * (N : ℝ)
        ≤ (2 * Real.pi)⁻¹ * ((2 * T) * ((N : ℝ) ^ (1 - delta157 Cd T)
          * (K * (4 + Real.log (T + 2)) ^ A) / (1 - delta157 Cd T))) := by
      have hstep1 : (2 * T) * (((N : ℝ) / Real.exp 1) * K)
          ≤ (2 * T) * (((N : ℝ) ^ (1 - delta157 Cd T)
            * (K * (4 + Real.log (T + 2)) ^ A)) / (1 - delta157 Cd T)) :=
        mul_le_mul_of_nonneg_left hfrac_ge (by linarith [hT])
      have hstep2 := mul_le_mul_of_nonneg_left hstep1 hπnn
      refine le_trans ?_ hstep2
      have heq : ((2 * Real.pi)⁻¹ * 2 * K / Real.exp 1) * T * (N : ℝ)
          = (2 * Real.pi)⁻¹ * ((2 * T) * (((N : ℝ) / Real.exp 1) * K)) := by
        field_simp
      rw [heq]
    have hterm : min Cp ((2 * Real.pi)⁻¹ * 2 * K / Real.exp 1) * (N : ℝ)
          * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 5)
        ≤ ((2 * Real.pi)⁻¹ * 2 * K / Real.exp 1) * T * (N : ℝ) := by
      have hrpowle : (Real.log (N : ℝ)) ^ ((1 : ℝ) / 5)
          ≤ (Real.log (N : ℝ)) ^ ((4 : ℝ) / 5) :=
        Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
      rw [← hT0def] at hrpowle
      have hcNnn : (0 : ℝ) ≤ ((2 * Real.pi)⁻¹ * 2 * K / Real.exp 1) * (N : ℝ) :=
        mul_nonneg hcvertnn hNpos.le
      have step1 : min Cp ((2 * Real.pi)⁻¹ * 2 * K / Real.exp 1) * (N : ℝ)
            * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 5)
          ≤ ((2 * Real.pi)⁻¹ * 2 * K / Real.exp 1) * (N : ℝ) * T0 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (min_le_right _ _) hNpos.le)
          hrpowle (Real.rpow_nonneg hLnn _) hcNnn
      have step2 : ((2 * Real.pi)⁻¹ * 2 * K / Real.exp 1) * (N : ℝ) * T0
          ≤ ((2 * Real.pi)⁻¹ * 2 * K / Real.exp 1) * (N : ℝ) * T :=
        mul_le_mul_of_nonneg_left hTge hcNnn
      have heq : ((2 * Real.pi)⁻¹ * 2 * K / Real.exp 1) * (N : ℝ) * T
          = ((2 * Real.pi)⁻¹ * 2 * K / Real.exp 1) * T * (N : ℝ) := by ring
      linarith [step1, step2, heq.le]
    exact (hterm.trans hVert_ge).trans hErrV

end ProofGen.Erdos479
