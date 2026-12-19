module

public import ProofGen.Erdos479.Phase182Isolation
public import ProofGen.Erdos479.Phase191CircleSelection
public import ProofGen.Erdos479.Phase192XiFactor

/-!
# Wall 1 (Phase 337): a zero-free disc on a selected circle

Phase 191 selects, for every sufficiently large `R`, a radius
`r ∈ [R, 2R]` such that every point `z` on the circle `‖z‖ = r` is at
distance at least `ε(R) = 1/(8 R log(R+2))` from every nontrivial zero
of `ζ` (`exists_circle_avoiding_zeros_dist191`).  Phase 182 defines the
multiplicity-aware local count `localZeroCount182 z h` of zeros of the
completed `Ξ`-function in the closed disc `closedBall z h`.

This file combines the two:

* `riemannXi181_eq_zero_of_divisor_ne_zero`: a nonzero value of the
  divisor of `Ξ` at a point of a set `U` forces `Ξ` to vanish there
  (the divisor of an analytic function is a nonnegative order);
* `localZeroCount182_eq_zero_of_forall_ne_zero`: a disc containing no
  zero of `Ξ` has local count `0`;
* `exists_zeroFreeDisc191`: on the selected circle, every disc of
  radius `h < ε(R)` is zero-free, i.e. `localZeroCount182 z h = 0`.

The argument is the reverse triangle inequality: for `u` in the disc,
`‖u - ρ‖ ≥ ‖z - ρ‖ - ‖u - z‖ ≥ ε(R) - h > 0` for every zero `ρ`, so `u`
cannot be a zero.

## Scope

This is a zero-free disc **away** from the zeros.  It does **not**
provide a local count *at* a zero, does not advance
`LocalZeroCountHyp184`, and proves no infinitude of anything.
Erdős 479 remains **OPEN**.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Complex Filter Metric
open scoped Topology

noncomputable section

/-! ## 1. The divisor vanishes away from zeros -/

/-- If the divisor of `Ξ` is nonzero at a point `u` of `U`, then `Ξ u = 0`.

Indeed the divisor of an analytic function is nonnegative, so a nonzero
value is positive; a positive order means `Ξ` tends to `0` at `u`, hence
by continuity `Ξ u = 0`. -/
theorem riemannXi181_eq_zero_of_divisor_ne_zero {U : Set ℂ} {u : ℂ}
    (hu : u ∈ U) (hd : MeromorphicOn.divisor riemannXi181 U u ≠ 0) :
    riemannXi181 u = 0 := by
  have hnn : 0 ≤ MeromorphicOn.divisor riemannXi181 U u :=
    divisor_riemannXi181_nonneg U u
  have hpos : 0 < MeromorphicOn.divisor riemannXi181 U u :=
    lt_of_le_of_ne hnn (Ne.symm hd)
  rw [MeromorphicOn.divisor_apply (meromorphicOn_riemannXi181 U) hu] at hpos
  have hord : 0 < meromorphicOrderAt riemannXi181 u := by
    have h0 : 0 ≤ meromorphicOrderAt riemannXi181 u :=
      WithTop.untop₀_nonneg.mp hpos.le
    have hne : meromorphicOrderAt riemannXi181 u ≠ 0 := by
      intro hzero
      rw [hzero] at hpos
      simp at hpos
    exact lt_of_le_of_ne h0 (Ne.symm hne)
  have htend : Tendsto riemannXi181 (𝓝[≠] u) (𝓝 0) :=
    tendsto_zero_of_meromorphicOrderAt_pos hord
  have han : AnalyticAt ℂ riemannXi181 u := differentiable_riemannXi181.analyticAt u
  have hcont' : Tendsto riemannXi181 (𝓝[≠] u) (𝓝 (riemannXi181 u)) :=
    han.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique hcont' htend

/-! ## 2. A zero-free disc has local count zero -/

/-- If `Ξ` has no zero in `closedBall z h`, then `localZeroCount182 z h = 0`.

The divisor is supported on the disc and is nonnegative; if it were
nonzero at some `u` in the disc, `Ξ u` would be zero. -/
theorem localZeroCount182_eq_zero_of_forall_ne_zero {z : ℂ} {h : ℝ}
    (hzero : ∀ u ∈ Metric.closedBall z h, riemannXi181 u ≠ 0) :
    localZeroCount182 z h = 0 := by
  have hdiv : ∀ u, MeromorphicOn.divisor riemannXi181 (Metric.closedBall z h) u = 0 := by
    intro u
    by_cases hu : u ∈ Metric.closedBall z h
    · by_contra hne
      exact hzero u hu (riemannXi181_eq_zero_of_divisor_ne_zero hu hne)
    · rw [MeromorphicOn.divisor_def]
      simp [hu]
  rw [localZeroCount182]
  have hfun :
      (fun u => MeromorphicOn.divisor riemannXi181 (Metric.closedBall z h) u) =
        fun _ => (0 : ℤ) :=
    funext hdiv
  rw [hfun]
  simp

/-! ## 3. The zero-free disc on the selected circle -/

/-- **Zero-free disc.** There is `R0` such that for every `R ≥ R0` there is
`r ∈ [R, 2R]` with: for every `z` on the circle `‖z‖ = r` and every
`h < ε(R) = 1/(8 R log(R+2))`, the disc `closedBall z h` contains no zero of
`Ξ` (with multiplicity), i.e. `localZeroCount182 z h = 0`. -/
theorem exists_zeroFreeDisc191 :
    ∃ R0 : ℝ, ∀ R : ℝ, R0 ≤ R → ∃ r ∈ Set.Icc R (2 * R),
      ∀ (z : ℂ) (h : ℝ), ‖z‖ = r → 0 ≤ h → h < epsilon191 R →
        localZeroCount182 z h = 0 := by
  obtain ⟨R0, hR0⟩ := exists_circle_avoiding_zeros_dist191
  refine ⟨R0, fun R hR => ?_⟩
  obtain ⟨r, hr, hdist⟩ := hR0 R hR
  refine ⟨r, hr, fun z h hz _hh0 hhε => ?_⟩
  refine localZeroCount182_eq_zero_of_forall_ne_zero ?_
  intro u hu huzero
  have huZero : NontrivialZero189 u :=
    (riemannXi181_eq_zero_iff_nontrivialZero189 u).mp huzero
  have hdist' : epsilon191 R ≤ ‖z - u‖ := hdist z ⟨u, huZero⟩ hz
  have hzu : ‖z - u‖ ≤ h := by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hu
    exact hu
  linarith

end

end ProofGen.Erdos479
