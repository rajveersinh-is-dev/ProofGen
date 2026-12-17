module

public import ProofGen.Erdos479.Phase181ZeroCount
public import ProofGen.Erdos479.Phase177SharpWidth
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.Analysis.Complex.HasPrimitives

/-!
# Wall 1 layer 2D (Phase 182): zero isolation and the log-derivative near a zero

## Goal

Near a zero `ρ = β + iγ` of `ζ` (`|γ| ≥ 2`, multiplicity `m`), the logarithmic
derivative splits as `ζ'/ζ = m/(z - ρ) + (ζ/(z-ρ)^m)'/(ζ/(z-ρ)^m)`. If the zero
is isolated in a disc of radius `h`, the second summand is holomorphic there and
can be bounded by Borel–Carathéodory, giving the principal-part lower bound
`Re(ζ'/ζ)(σ+it) ≥ 1/(σ-β) - K·log^2`.

## What is delivered

* `localZeroCount182 ρ h`: the number of zeros of the completed `Ξ`-function in
  `closedBall ρ h`, with multiplicity (sum of the divisor).
* `LocalZeroCountHyp182`: the named local-count input
  `count(ρ,h) ≤ C·h·log(|Im ρ| + h + 2)` for zeros in the strip.
* `zero_isolation_of_localZeroCount`: from that input, a zero of `ζ` in the
  strip with `|Im ρ| ≥ 2` is the *unique* zero in
  `closedBall ρ (c/log(|Im ρ| + 2))`.
* `norm_logDeriv_le_of_zeroFree`: the Borel–Carathéodory log-derivative
  bound for a zero-free analytic function `g` on a disc
  (`g c = 1`, `log ‖g‖ ≤ M` ⟹ `‖g'/g‖ ≤ 8M/R` on the radius `R/4` disc),
  with the analytic logarithm obtained from a primitive of `g'/g`
  (`DifferentiableOn.isExactOn_ball`).
* `LogDerivRegularPartHyp182`, `ZeroPrincipalPartHyp182 K`: the named
  regular-part input and the `log²`-error principal-part lower bound
  `Re(ζ'/ζ)(σ+it) ≥ 1/(σ-β) - K·log²(|t|+2)`.
* `exists_zeroPrincipalPart182_of_logDerivRegularPart`: the algebraic step
  from the regular-part input to the principal-part bound.

## Honest status

The local count is a named input, not proved here. Jensen's inequality on an
annulus `r < |z-ρ| < R` gives
`count(ρ,r)·log(R/r) ≤ log M - log ‖Ξ(ρ)‖`, so the `h·log` form requires both
an upper bound `M` for `‖Ξ‖` on the circle (available: `O(R log R)`) and a
matching *lower* bound for `‖Ξ‖` at the centre `ρ` (a zero of `Ξ`!) or at a
nearby non-zero point. That lower bound is exactly the missing piece; it is the
same obstruction recorded in Phase 177 (`ZeroPrincipalPartHyp177`).

The bridge from isolation + `norm_logDeriv_le_of_zeroFree` to
`LogDerivRegularPartHyp182` is not formalized: it needs the divisor/order
bookkeeping `ζ = (z-ρ)^m·g` with `g` zero-free on the disc (`m = 1` from
isolation) and the growth bound for `ζ` on that disc.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Metric
open scoped Topology

noncomputable section

/-! ## Analyticity of `Ξ` -/

theorem analyticOnNhd_riemannXi181 : AnalyticOnNhd ℂ riemannXi181 Set.univ :=
  differentiable_riemannXi181.differentiableOn.analyticOnNhd isOpen_univ

theorem meromorphicOn_riemannXi181 (U : Set ℂ) : MeromorphicOn riemannXi181 U :=
  (analyticOnNhd_riemannXi181.mono (Set.subset_univ U)).meromorphicOn

/-! ## The local zero count and the named input -/

/-- Number of zeros of `Ξ` in the closed disc `closedBall ρ h`, with
multiplicity: the sum of the divisor of `riemannXi181` over the disc. -/
noncomputable def localZeroCount182 (ρ : ℂ) (h : ℝ) : ℤ :=
  ∑ᶠ u, MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h) u

/-- **Named input (Phase 182, local zero count).** There is `C ≥ 0` such that
for every zero `ρ = β + iγ` of `ζ` in the critical strip with `|γ| ≥ 2` and
every radius `0 < h ≤ 1`, the number of zeros of `Ξ` in `closedBall ρ h`
(with multiplicity) is at most `C·h·log(|γ| + h + 2)`.

This is the local form of `N(T) ≪ T log T`. Derivation would use Jensen on the
annulus with centre `ρ`: `count·log(R/r) ≤ log M - log ‖Ξ(ρ)‖`; the centre is
a zero of `Ξ`, so `log ‖Ξ(ρ)‖ = -∞`, and one must move the centre to a nearby
non-zero point with a quantitative lower bound `‖Ξ‖ ≥ ...`, which is the
unresolved piece. -/
def LocalZeroCountHyp182 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : ℂ) (h : ℝ),
    riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 2 ≤ |ρ.im| →
    0 < h → h ≤ 1 →
    (localZeroCount182 ρ h : ℝ) ≤ C * h * Real.log (|ρ.im| + h + 2)

/-! ## The divisor at zeros -/

theorem divisor_riemannXi181_nonneg (U : Set ℂ) (u : ℂ) :
    0 ≤ MeromorphicOn.divisor riemannXi181 U u :=
  MeromorphicOn.AnalyticOnNhd.divisor_nonneg
    (analyticOnNhd_riemannXi181.mono (Set.subset_univ U)) u

theorem support_divisor_riemannXi181_finite {U : Set ℂ} (hU : IsCompact U) :
    (MeromorphicOn.divisor riemannXi181 U).support.Finite :=
  MeromorphicOn.divisor_support_finite_of_subset (meromorphicOn_riemannXi181 U) hU
    (subset_refl U)

/-- A zero of the entire function `Ξ` contributes at least `1` to the divisor. -/
theorem one_le_divisor_riemannXi181 {U : Set ℂ} {z : ℂ} (hz : z ∈ U)
    (hzero : riemannXi181 z = 0) :
    (1 : ℤ) ≤ MeromorphicOn.divisor riemannXi181 U z := by
  rw [MeromorphicOn.divisor_apply (meromorphicOn_riemannXi181 U) hz]
  have hz_an : AnalyticAt ℂ riemannXi181 z := differentiable_riemannXi181.analyticAt z
  have hpos : 0 < meromorphicOrderAt riemannXi181 z := by
    rw [← tendsto_zero_iff_meromorphicOrderAt_pos hz_an.meromorphicAt]
    simpa [hzero] using hz_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hne_top : meromorphicOrderAt riemannXi181 z ≠ ⊤ := by
    intro htop
    have h1 : riemannXi181 =ᶠ[𝓝[≠] z] 0 := meromorphicOrderAt_eq_top_iff.mp htop
    have h2 : riemannXi181 =ᶠ[𝓝 z] 0 :=
      (hz_an.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
        continuousAt_const).mp h1
    have hzero' : riemannXi181 2 = 0 :=
      analyticOnNhd_riemannXi181.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (Set.mem_univ z) h2 (Set.mem_univ 2)
    exact riemannXi181_two_ne_zero hzero'
  have hle : (1 : WithTop ℤ) ≤ meromorphicOrderAt riemannXi181 z := by
    rcases WithTop.ne_top_iff_exists.mp hne_top with ⟨n, hn⟩
    have hpos' : (0 : WithTop ℤ) < ↑n := by rw [hn]; exact hpos
    rw [← hn]
    have hn1 : (1 : ℤ) ≤ n := by
      have : (0 : ℤ) < n := by exact_mod_cast hpos'
      omega
    exact_mod_cast hn1
  exact WithTop.untop₀_le_untop₀ hne_top hle

/-- Two distinct zeros in a disc give at least `2` in the local count. -/
theorem two_le_localZeroCount182 {ρ ρ' : ℂ} {h : ℝ}
    (hρ : riemannXi181 ρ = 0) (hρ' : riemannXi181 ρ' = 0) (hne : ρ' ≠ ρ)
    (hρmem : ρ ∈ Metric.closedBall ρ h) (hρ'mem : ρ' ∈ Metric.closedBall ρ h) :
    2 ≤ localZeroCount182 ρ h := by
  have hDsupp : (MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h)).support.Finite :=
    support_divisor_riemannXi181_finite (isCompact_closedBall ρ h)
  have hDnonneg : ∀ u, 0 ≤ MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h) u :=
    divisor_riemannXi181_nonneg _
  have hDρ : (1 : ℤ) ≤ MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h) ρ :=
    one_le_divisor_riemannXi181 hρmem hρ
  have hDρ' : (1 : ℤ) ≤ MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h) ρ' :=
    one_le_divisor_riemannXi181 hρ'mem hρ'
  have hsum : localZeroCount182 ρ h
      = ∑ u ∈ hDsupp.toFinset, MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h) u := by
    rw [localZeroCount182]
    exact finsum_eq_sum_of_support_subset _ (fun u hu => hDsupp.mem_toFinset.mpr hu)
  have hmemρ : ρ ∈ hDsupp.toFinset := hDsupp.mem_toFinset.mpr (by
    rw [Function.mem_support]
    exact ne_of_gt (by linarith [hDρ] : (0 : ℤ) < MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h) ρ))
  have hmemρ' : ρ' ∈ hDsupp.toFinset := hDsupp.mem_toFinset.mpr (by
    rw [Function.mem_support]
    exact ne_of_gt (by linarith [hDρ'] : (0 : ℤ) < MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h) ρ'))
  have hsub : ({ρ, ρ'} : Finset ℂ) ⊆ hDsupp.toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hmemρ
    · exact hmemρ'
  have hpair : (∑ u ∈ ({ρ, ρ'} : Finset ℂ), MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h) u)
      = MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h) ρ
        + MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h) ρ' := by
    rw [Finset.sum_insert (by simp [Ne.symm hne]), Finset.sum_singleton]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun x _ _ => hDnonneg x)
  rw [hpair] at hle
  rw [hsum]
  linarith

/-! ## Isolation from the local count -/

/-- **Zero isolation (Phase 182).** From the named local count input, every
zero `ρ` of `ζ` in the critical strip with `|Im ρ| ≥ 2` is isolated: there is
`c > 0` such that `closedBall ρ (c/log(|Im ρ| + 2))` contains no other zero of
`ζ` with `|Im| ≥ 2`. -/
theorem zero_isolation_of_localZeroCount (h : LocalZeroCountHyp182) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (ρ ρ' : ℂ),
      riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 2 ≤ |ρ.im| →
      riemannZeta ρ' = 0 → 2 ≤ |ρ'.im| →
      ρ' ∈ Metric.closedBall ρ (c / Real.log (|ρ.im| + 2)) → ρ' = ρ := by
  obtain ⟨C, hC0, hC⟩ := h
  refine ⟨1 / (2 * (C + 1)), by positivity, ?_, ?_⟩
  · rw [div_le_one (by positivity)]
    linarith
  intro ρ ρ' hρ hρre0 hρre1 hρim hρ' hρ'im hmem
  by_contra hne
  set L : ℝ := Real.log (|ρ.im| + 2) with hLdef
  have h4 : 4 ≤ |ρ.im| + 2 := by linarith
  have hLpos : 0 < L := by rw [hLdef]; exact Real.log_pos (by linarith)
  have hL1 : 1 ≤ L := by
    rw [hLdef]
    have h := Real.log_le_log (by norm_num) h4
    rw [Real.log_four_eq] at h
    nlinarith [Real.log_two_gt_d9]
  set hh : ℝ := (1 / (2 * (C + 1))) / L with hhhdef
  have hhpos : 0 < hh := by rw [hhhdef]; exact div_pos (by positivity) hLpos
  have hh1 : hh ≤ 1 := by
    rw [hhhdef, div_le_one hLpos]
    calc 1 / (2 * (C + 1)) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
      _ ≤ L := hL1
  have hcount := hC ρ hh hρ hρre0 hρre1 hρim hhpos hh1
  have hlogT : Real.log (|ρ.im| + hh + 2) ≤ 2 * L := by
    have h1 : |ρ.im| + hh + 2 ≤ 2 * (|ρ.im| + 2) := by
      nlinarith [hρim, hh1]
    have h2 := Real.log_le_log (by linarith) h1
    have h3 : Real.log (2 * (|ρ.im| + 2)) = Real.log 2 + L := by
      rw [Real.log_mul (by norm_num) (by linarith), hLdef]
    have h4' : Real.log 2 ≤ L := by
      rw [hLdef]
      exact Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hbound : C * hh * Real.log (|ρ.im| + hh + 2) ≤ C * (1 / (2 * (C + 1))) * 2 := by
    calc C * hh * Real.log (|ρ.im| + hh + 2)
        ≤ C * hh * (2 * L) := by
          apply mul_le_mul_of_nonneg_left hlogT
          positivity
      _ = C * (1 / (2 * (C + 1))) * 2 := by
          rw [hhhdef]
          field_simp
  have hlt : C * (1 / (2 * (C + 1))) * 2 < 1 := by
    have hC1 : (0 : ℝ) < C + 1 := by linarith
    rw [show C * (1 / (2 * (C + 1))) * 2 = C / (C + 1) by field_simp]
    rw [div_lt_one hC1]
    linarith
  have hcount' : (localZeroCount182 ρ hh : ℝ) < 1 :=
    lt_of_le_of_lt (le_trans hcount hbound) hlt
  have hcount'' : localZeroCount182 ρ hh ≤ 0 := by
    have h1 : localZeroCount182 ρ hh < (1 : ℤ) := by exact_mod_cast hcount'
    omega
  have hρxi : riemannXi181 ρ = 0 := (riemannXi181_zero_iff hρre0 hρre1).mpr hρ
  have hρ're1 : ρ'.re < 1 := by
    by_contra hge
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hρ'
  have hρ're0 : 0 < ρ'.re := by
    by_contra hle
    obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos (not_lt.mp hle)).mp hρ'
    have h0 : ρ'.im = 0 := by rw [hn]; simp
    rw [h0] at hρ'im
    norm_num at hρ'im
  have hρ'xi : riemannXi181 ρ' = 0 := (riemannXi181_zero_iff hρ're0 hρ're1).mpr hρ'
  have htwo := two_le_localZeroCount182 hρxi hρ'xi hne
    (Metric.mem_closedBall_self hhpos.le) hmem
  linarith

/-! ## Borel–Carathéodory bound for the log-derivative of a zero-free function -/

/-- **Log-derivative bound on a zero-free disc.** Let `g` be analytic and
zero-free on `ball c R`, normalized to `g c = 1`, and suppose
`log ‖g‖ ≤ M` on that disc (`M > 0`). Then
`‖logDeriv g z‖ ≤ 8M/R` for `z ∈ ball c (R/4)`.

Proof: `g'/g` is holomorphic on the disc, hence has a primitive `F`
(`DifferentiableOn.isExactOn_ball`); `(g/exp F)' = 0`, so `exp F = g`
(using `g c = 1`). Then `Re F = log ‖g‖ ≤ M`, and Borel–Carathéodory
(`norm_deriv_le_of_borelCaratheodory`, Phase 177) applied to
`w ↦ F(c+w) - F(c)` bounds `F' = g'/g` on the radius `R/4` disc. -/
theorem norm_logDeriv_le_of_zeroFree {g : ℂ → ℂ} {c : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 < M) (hg : DifferentiableOn ℂ g (Metric.ball c R))
    (hg_ne : ∀ z ∈ Metric.ball c R, g z ≠ 0) (hg_c : g c = 1)
    (hg_bound : ∀ z ∈ Metric.ball c R, Real.log ‖g z‖ ≤ M) :
    ∀ z ∈ Metric.ball c (R / 4), ‖logDeriv g z‖ ≤ 8 * M / R := by
  have hcmem : c ∈ Metric.ball c R := Metric.mem_ball_self hR
  -- a primitive of `g'/g` on the disc
  have hld : DifferentiableOn ℂ (fun z => deriv g z / g z) (Metric.ball c R) := by
    refine DifferentiableOn.div (hg.deriv Metric.isOpen_ball) hg ?_
    intro z hz
    exact hg_ne z hz
  obtain ⟨F, hFc, hF⟩ := DifferentiableOn.isExactOn_ball hld |>.with_val_at c 0
  -- `exp ∘ F = g` on the disc
  have hlog : ∀ z ∈ Metric.ball c R, Complex.exp (F z) = g z := by
    have hderiv0 : ∀ z ∈ Metric.ball c R,
        deriv (fun w => g w / Complex.exp (F w)) z = 0 := by
      intro z hz
      have hFz : HasDerivAt F (deriv g z / g z) z := hF z hz
      have hgz : HasDerivAt g (deriv g z) z :=
        (hg.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
      have hexp : HasDerivAt (fun w => Complex.exp (F w))
          (Complex.exp (F z) * (deriv g z / g z)) z := hFz.cexp
      have hquot := hgz.div hexp (Complex.exp_ne_zero (F z))
      have hquot' : deriv (fun w => g w / Complex.exp (F w)) z
          = (deriv g z * Complex.exp (F z)
              - g z * (Complex.exp (F z) * (deriv g z / g z))) / Complex.exp (F z) ^ 2 :=
        hquot.deriv
      rw [hquot']
      have hgz0 : g z ≠ 0 := hg_ne z hz
      have hexp0 : Complex.exp (F z) ≠ 0 := Complex.exp_ne_zero (F z)
      field_simp
      ring
    have hdiff : DifferentiableOn ℂ (fun w => g w / Complex.exp (F w)) (Metric.ball c R) := by
      refine DifferentiableOn.div hg ?_ ?_
      · exact fun w hw => (hF w hw).differentiableAt.differentiableWithinAt.cexp
      · intro w _
        exact Complex.exp_ne_zero (F w)
    obtain ⟨a, ha⟩ := Metric.isOpen_ball.exists_is_const_of_deriv_eq_zero
      (convex_ball c R).isPreconnected hdiff hderiv0
    have hac : a = 1 := by
      have h1 := ha c hcmem
      rw [hFc, hg_c] at h1
      simpa using h1.symm
    intro z hz
    have h1 := ha z hz
    rw [hac] at h1
    have h2 : g z = Complex.exp (F z) := (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp h1
    exact h2.symm
  -- `Re F = log ‖g‖`
  have hFre : ∀ z ∈ Metric.ball c R, (F z).re = Real.log ‖g z‖ := by
    intro z hz
    have h1 : ‖Complex.exp (F z)‖ = ‖g z‖ := by rw [hlog z hz]
    rw [Complex.norm_exp] at h1
    have h2 : Real.log (Real.exp (F z).re) = Real.log ‖g z‖ := by rw [h1]
    rwa [Real.log_exp] at h2
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hzR : z ∈ Metric.ball c R := by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith
  have hw : z - c ∈ Metric.ball 0 (R / 4) := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hz
  have hf_diff : DifferentiableOn ℂ (fun w => F (c + w)) (Metric.ball 0 R) := by
    intro w hw
    have hcw : c + w ∈ Metric.ball c R := by
      rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
      simpa using hw
    have h1 : DifferentiableAt ℂ (fun w : ℂ => c + w) w := by fun_prop
    exact ((hF (c + w) hcw).differentiableAt.comp w h1).differentiableWithinAt
  have hf_maps : Set.MapsTo (fun w => F (c + w)) (Metric.ball 0 R) {z | z.re ≤ M} := by
    intro w hw
    have hcw : c + w ∈ Metric.ball c R := by
      rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
      simpa using hw
    simp only [Set.mem_ofPred_eq]
    rw [hFre (c + w) hcw]
    exact hg_bound (c + w) hcw
  have hf_zero : (fun w => F (c + w)) 0 = 0 := by simpa using hFc
  have hBC := norm_deriv_le_of_borelCaratheodory hM hf_diff hf_maps hR hf_zero hw
  have hderiv : deriv (fun w => F (c + w)) (z - c) = logDeriv g z := by
    have h1 : DifferentiableAt ℂ (fun w : ℂ => c + w) (z - c) := by fun_prop
    have h2d : DifferentiableAt ℂ F (c + (z - c)) := by
      rw [show c + (z - c) = z by ring]
      exact (hF z hzR).differentiableAt
    have hcomp := deriv_comp (z - c) h2d h1
    have hder1 : deriv (fun w : ℂ => c + w) (z - c) = 1 := by simp
    have hFz' : deriv F (c + (z - c)) = deriv g z / g z := by
      rw [show c + (z - c) = z by ring]
      exact (hF z hzR).deriv
    rw [hder1, mul_one, hFz'] at hcomp
    rw [show (fun w => F (c + w)) = (F ∘ fun w : ℂ => c + w) from rfl, hcomp, logDeriv_apply]
  rwa [hderiv] at hBC

/-! ## The principal part at a zero -/

/-- **Named input (Phase 182, regular part at a zero).** There is `K ≥ 0` such
that for every zero `ρ = β + iγ` of `ζ` in the critical strip with `|γ| ≥ 2`
and every `s = σ + iγ` with `β < σ ≤ 2`, the regular part of the logarithmic
derivative at the zero is `O(log²)`:
`‖ζ'/ζ(s) - 1/(s-ρ)‖ ≤ K·(log(|γ|+2))²`.

This is what `norm_logDeriv_le_of_zeroFree` is meant to feed once the zero `ρ`
is isolated: on `closedBall ρ h`, `ζ = (z-ρ)^m·g` with `g` analytic and
zero-free, and `g'/g = ζ'/ζ - m/(z-ρ)` is bounded by `O(log²)`. The missing
step is the divisor/order bookkeeping (`m = 1` from isolation) plus the growth
bound for `ζ` on the disc. -/
def LogDerivRegularPartHyp182 : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (ρ s : ℂ),
    riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 2 ≤ |ρ.im| →
    s.im = ρ.im → ρ.re < s.re → s.re ≤ 2 →
    ‖logDeriv riemannZeta s - 1 / (s - ρ)‖
      ≤ K * (Real.log (|ρ.im| + 2)) ^ 2

/-- Principal-part lower bound for `ζ'/ζ` at a zero, with a `log²` error:
`Re(ζ'/ζ)(σ+it) ≥ 1/(σ-β) - K·(log(|t|+2))²`. This is the `log²`-error
analogue of Phase 177's `ZeroPrincipalPartHyp177`. -/
def ZeroPrincipalPartHyp182 (K : ℝ) : Prop :=
  ∀ (β t σ : ℝ), 2 ≤ |t| →
    riemannZeta ((β : ℂ) + Complex.I * (t : ℂ)) = 0 → β < 1 → β < σ → σ ≤ 2 →
    (deriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))
      / riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))).re
      ≥ 1 / (σ - β) - K * (Real.log (|t| + 2)) ^ 2

/-- **Principal part from the regular part.** The algebraic step: if the
regular part of `ζ'/ζ` at each zero is `O(log²)`, then the real part has the
principal-part lower bound `1/(σ-β) - O(log²)`. -/
theorem exists_zeroPrincipalPart182_of_logDerivRegularPart
    (h : LogDerivRegularPartHyp182) :
    ∃ K : ℝ, 0 ≤ K ∧ ZeroPrincipalPartHyp182 K := by
  obtain ⟨K, hK0, hK⟩ := h
  refine ⟨K, hK0, ?_⟩
  intro β t σ ht hzero hβ1 hβσ hσ2
  set ρ : ℂ := (β : ℂ) + Complex.I * (t : ℂ) with hρdef
  set s : ℂ := (σ : ℂ) + Complex.I * (t : ℂ) with hsdef
  have hρre : ρ.re = β := by simp [hρdef]
  have hρim : ρ.im = t := by simp [hρdef]
  have hsre : s.re = σ := by simp [hsdef]
  have hsim : s.im = ρ.im := by simp [hsdef, hρdef]
  have hβ0 : 0 < β := by
    by_contra hle
    have hle' : ρ.re ≤ 0 := by rw [hρre]; exact not_lt.mp hle
    obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos hle').mp hzero
    have him : t = 0 := by
      have := congrArg Complex.im hn
      simpa [hρdef] using this
    rw [him] at ht
    norm_num at ht
  have hbound := hK ρ s hzero (by rw [hρre]; exact hβ0) (by rw [hρre]; exact hβ1)
    (by rw [hρim]; exact ht) hsim (by rw [hρre, hsre]; exact hβσ)
    (by rw [hsre]; exact hσ2)
  rw [hρim] at hbound
  have hsub : s - ρ = ((σ - β : ℝ) : ℂ) := by
    rw [hsdef, hρdef]
    push_cast
    ring
  have hspos : 0 < σ - β := by linarith
  have hinv : (1 / (s - ρ)).re = 1 / (σ - β) := by
    have hreal : (1 : ℂ) / ((σ - β : ℝ) : ℂ) = ((1 / (σ - β) : ℝ) : ℂ) := by
      rw [one_div, one_div, ← Complex.ofReal_inv]
    rw [hsub, hreal, Complex.ofReal_re]
  have hre : (logDeriv riemannZeta s).re
      ≥ 1 / (σ - β) - K * (Real.log (|t| + 2)) ^ 2 := by
    have h1 : (logDeriv riemannZeta s).re
        ≥ (1 / (s - ρ)).re - ‖logDeriv riemannZeta s - 1 / (s - ρ)‖ := by
      have h2 : -‖logDeriv riemannZeta s - 1 / (s - ρ)‖
          ≤ (logDeriv riemannZeta s - 1 / (s - ρ)).re :=
        (abs_le.mp (Complex.abs_re_le_norm _)).1
      have h3 : (logDeriv riemannZeta s).re
          = (logDeriv riemannZeta s - 1 / (s - ρ)).re + (1 / (s - ρ)).re := by
        rw [Complex.sub_re]
        ring
      rw [h3]
      linarith
    rw [hinv] at h1
    linarith [hbound]
  rw [logDeriv_apply, hsdef] at hre
  exact hre

end

end ProofGen.Erdos479
