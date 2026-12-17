module

public import ProofGen.Erdos479.Phase183PartialFractions

/-!
# Wall-1 isolation repair (Phase 184): a multiplicity-aware local zero count

## Why the Phase 182 input had to change

`LocalZeroCountHyp182` bounds the zero count in `closedBall ρ h` by
`C·h·log(|Im ρ| + h + 2)`. At a zero `ρ` of multiplicity `m(ρ) ≥ 1` the count is
at least `m(ρ) ≥ 1` for every `h > 0`, while the bound tends to `0` as `h → 0`;
the input is inconsistent (`not_localZeroCountHyp182_of_exists_zero`, Phase 183).
The repair is to carry the multiplicity of the centre zero:
`count(ρ,h) ≤ m(ρ) + C·h·log(...)`. With this form a second zero `ρ' ≠ ρ` in the
disc forces `count ≥ m(ρ) + 1`, which is a contradiction for small `h`.

## What is delivered

* `LocalZeroCountHyp184` : the corrected named input.
* `order_le_localZeroCount182`, `add_divisor_le_localZeroCount182`,
  `order_add_one_le_localZeroCount182` : the divisor bookkeeping (the centre
  contributes its multiplicity, a second zero one more).
* `zero_isolation_of_localZeroCount184` : the repaired isolation theorem.
* `exists_localZeroCount182_le_closedBall` : the honest consequence of the
  Phase 181 disc count, `count(ρ,h) ≤ C·(‖ρ‖+3)·log(‖ρ‖+3)` for `h ≤ 1`.
* `localZeroCount182_eq_order_of_isolation` : if `ρ` is the only zero in
  `closedBall ρ r` (and the disc lies in the critical strip), then for `h ≤ r`
  the local count equals the multiplicity exactly.
* `ZeroPrincipalPartNear182` and
  `exists_zeroPrincipalPartNear182_of_localZeroCount184` : the principal-part
  lower bound `Re(ζ'/ζ)(z) ≥ 1/(σ-β) - 4K·log²(|Im ρ|+2)` for `σ - β ≤ r/2`,
  assembled from `LocalZeroCountHyp184` and `LeftLogDerivHyp182`.

## Honest status

The disc count `N(T) ≪ T log T` does **not** yield `LocalZeroCountHyp184`
(see the docstring of `exists_localZeroCount182_le_closedBall`): it bounds the
total number of zeros up to height `T`, not the excess over the multiplicity of
a single zero at distance `≤ h`.

The full `ZeroPrincipalPart182 K` quantifies over all `σ ≤ 2`, while the
Cauchy chain controls only `σ - β ≤ r/2` with `r ≲ 1/log T`; the range
`σ - β ≫ 1/log T` needs a lower bound for `|ζ|` away from the zero, which is not
available here. The near form is what is proved (`ZeroPrincipalPartNear182`).
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Metric
open scoped Topology

noncomputable section

/-! ## 1. The corrected local count input -/

/-- **Named input (Phase 184, multiplicity-aware local zero count).** There is
`C ≥ 0` such that for every zero `ρ = β + iγ` of `ζ` in the critical strip with
`|γ| ≥ 2` and every radius `0 < h ≤ 1`, the number of zeros of `Ξ` in
`closedBall ρ h` (with multiplicity) is at most the multiplicity `m(ρ)` of `ρ`
plus `C·h·log(|γ| + h + 2)`.

This is the consistent replacement for `LocalZeroCountHyp182`, which is refuted
by the centre zero alone. It says that the *other* zeros (with multiplicity) in
a disc of radius `h` around `ρ` are `O(h log T)`; the centre's own multiplicity
is carried exactly. -/
def LocalZeroCountHyp184 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : ℂ) (h : ℝ),
    riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 2 ≤ |ρ.im| →
    0 < h → h ≤ 1 →
    (localZeroCount182 ρ h : ℝ) ≤
      ((meromorphicOrderAt riemannZeta ρ).untop₀ : ℝ)
        + C * h * Real.log (|ρ.im| + h + 2)

/-! ## 2. Divisor bookkeeping at zeros -/

/-- **Two zeros in a disc: the count dominates the sum of their multiplicities.**
This is `two_le_localZeroCount182` with the sharp right-hand side. -/
theorem add_divisor_le_localZeroCount182 {ρ ρ' : ℂ} {h : ℝ}
    (hρ : riemannXi181 ρ = 0) (hρ' : riemannXi181 ρ' = 0) (hne : ρ' ≠ ρ)
    (hρmem : ρ ∈ Metric.closedBall ρ h) (hρ'mem : ρ' ∈ Metric.closedBall ρ h) :
    MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h) ρ
        + MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h) ρ'
      ≤ localZeroCount182 ρ h := by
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
    exact ne_of_gt (by linarith [hDρ] : (0 : ℤ) <
      MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h) ρ))
  have hmemρ' : ρ' ∈ hDsupp.toFinset := hDsupp.mem_toFinset.mpr (by
    rw [Function.mem_support]
    exact ne_of_gt (by linarith [hDρ'] : (0 : ℤ) <
      MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h) ρ'))
  have hsub : ({ρ, ρ'} : Finset ℂ) ⊆ hDsupp.toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hmemρ
    · exact hmemρ'
  have hpair : (∑ u ∈ ({ρ, ρ'} : Finset ℂ),
        MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h) u)
      = MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h) ρ
        + MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h) ρ' := by
    rw [Finset.sum_insert (by simp [Ne.symm hne]), Finset.sum_singleton]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun x _ _ => hDnonneg x)
  rw [hpair] at hle
  rw [hsum]
  exact hle

/-- **A second zero gives multiplicity plus one.** If `ρ` is a zero of `ζ` in
the critical strip and `ρ' ≠ ρ` is another zero of `Ξ` in `closedBall ρ h`, then
`m(ρ) + 1 ≤ count(ρ,h)`. -/
theorem order_add_one_le_localZeroCount182 {ρ ρ' : ℂ} {h : ℝ}
    (hρ : riemannZeta ρ = 0) (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1)
    (hρ'xi : riemannXi181 ρ' = 0) (hne : ρ' ≠ ρ)
    (hρmem : ρ ∈ Metric.closedBall ρ h) (hρ'mem : ρ' ∈ Metric.closedBall ρ h) :
    (meromorphicOrderAt riemannZeta ρ).untop₀ + 1 ≤ localZeroCount182 ρ h := by
  have hρxi : riemannXi181 ρ = 0 := (riemannXi181_zero_iff hρ0 hρ1).mpr hρ
  have hsum := add_divisor_le_localZeroCount182 hρxi hρ'xi hne hρmem hρ'mem
  have hDρ : MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h) ρ
      = (meromorphicOrderAt riemannZeta ρ).untop₀ := by
    rw [MeromorphicOn.divisor_apply (meromorphicOn_riemannXi181 _) hρmem,
      meromorphicOrderAt_riemannXi181_eq_riemannZeta hρ0 hρ1]
  have hDρ' : (1 : ℤ) ≤ MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h) ρ' :=
    one_le_divisor_riemannXi181 hρ'mem hρ'xi
  linarith

/-- **The centre contributes its multiplicity.** For a zero `ρ` of `ζ` in the
critical strip and every `h ≥ 0`, `m(ρ) ≤ count(ρ,h)`. In particular the
corrected input `count ≤ m + C·h·log(...)` is not refuted by the centre zero:
it only constrains the other zeros. -/
theorem order_le_localZeroCount182 {ρ : ℂ} {h : ℝ} (hh : 0 ≤ h)
    (hρ : riemannZeta ρ = 0) (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1) :
    (meromorphicOrderAt riemannZeta ρ).untop₀ ≤ localZeroCount182 ρ h := by
  have hDsupp : (MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h)).support.Finite :=
    support_divisor_riemannXi181_finite (isCompact_closedBall ρ h)
  have hsum : localZeroCount182 ρ h
      = ∑ u ∈ hDsupp.toFinset, MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h) u := by
    rw [localZeroCount182]
    exact finsum_eq_sum_of_support_subset _ (fun u hu => hDsupp.mem_toFinset.mpr hu)
  have hDρ : MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h) ρ
      = (meromorphicOrderAt riemannZeta ρ).untop₀ := by
    rw [MeromorphicOn.divisor_apply (meromorphicOn_riemannXi181 _) (Metric.mem_closedBall_self hh),
      meromorphicOrderAt_riemannXi181_eq_riemannZeta hρ0 hρ1]
  have hm1 : (1 : ℤ) ≤ (meromorphicOrderAt riemannZeta ρ).untop₀ :=
    one_le_untop₀_meromorphicOrderAt_riemannZeta hρ
  have hmem : ρ ∈ hDsupp.toFinset := hDsupp.mem_toFinset.mpr (by
    rw [Function.mem_support, hDρ]
    linarith)
  have hsingle := Finset.single_le_sum
    (f := fun u => MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h) u)
    (fun _ _ => divisor_riemannXi181_nonneg _ _) hmem
  rw [hsum]
  rw [hDρ] at hsingle
  exact hsingle

/-! ## 3. Isolation repaired -/

/-- **Zero isolation (Phase 184, multiplicity-aware).** From the corrected
local count input, every zero `ρ` of `ζ` in the critical strip with
`|Im ρ| ≥ 2` is isolated: there is `c > 0` such that
`closedBall ρ (c/log(|Im ρ| + 2))` contains no other zero of `ζ` with
`|Im| ≥ 2`.

Proof: if `ρ' ≠ ρ` were another zero in the disc, then
`count ≥ m(ρ) + 1` (`order_add_one_le_localZeroCount182`), while the input
gives `count ≤ m(ρ) + C·h·log(|γ| + h + 2) < m(ρ) + 1` for
`h ≤ (1/(2(C+1)))/log(|γ|+2)` (the same radius as Phase 182). -/
theorem zero_isolation_of_localZeroCount184 (h : LocalZeroCountHyp184) :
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
  have hcount2 : ((meromorphicOrderAt riemannZeta ρ).untop₀ : ℝ) + 1
      ≤ (localZeroCount182 ρ hh : ℝ) := by
    have h1 : (meromorphicOrderAt riemannZeta ρ).untop₀ + 1 ≤ localZeroCount182 ρ hh :=
      order_add_one_le_localZeroCount182 hρ hρre0 hρre1 hρ'xi hne
        (Metric.mem_closedBall_self hhpos.le) hmem
    exact_mod_cast h1
  linarith

/-! ## 4. The disc count: what `N(T) ≪ T log T` does and does not give

The Jensen count of Phase 181 bounds the total divisor mass in `closedBall 2 R`
by `O(R log R)`. Since `closedBall ρ h ⊆ closedBall 2 (‖ρ‖+3)` for `h ≤ 1`, it
bounds the local count around `ρ` by `O((‖ρ‖+3)·log(‖ρ‖+3)) = O(T log T)`.

This is strictly weaker than `LocalZeroCountHyp184`:

* It is a bound on the *whole* disc of radius `‖ρ‖+3`, not on the tiny disc of
  radius `h`; all zeros up to height `~T` could a priori cluster in
  `closedBall ρ h`, and the disc count cannot rule that out.
* It does not isolate the multiplicity `m(ρ)`: the right-hand side is
  `O(T log T)`, while the corrected input needs the *excess* over `m(ρ)` to be
  `O(h log T)`. The Jensen inequality on an annulus around `ρ` reads
  `count(ρ,r)·log(R/r) ≤ log M - log‖Ξ(ρ)‖`; at the centre `ρ` (a zero of `Ξ`)
  the right-hand side is `+∞`, so the inequality carries no information, and
  moving the centre to a nearby non-zero point loses exactly the multiplicity
  information that `LocalZeroCountHyp184` keeps.
* Consequently the disc count can prove isolation of *distinct* zeros only
  through a global argument, not the local `m + C·h·log` form; the remaining
  gap is a lower bound for `‖Ξ‖` near `ρ`, the same obstruction recorded in
  Phases 177 and 182. -/

/-- **Disc-count consequence.** For `h ≤ 1`, the local zero count at any `ρ` is
bounded by the Phase 181 Jensen count on `closedBall 2 (‖ρ‖+3)`, hence by
`C·(‖ρ‖+3)·log(‖ρ‖+3)`. -/
theorem exists_localZeroCount182_le_closedBall :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : ℂ) (h : ℝ), h ≤ 1 →
      (localZeroCount182 ρ h : ℝ) ≤ C * (‖ρ‖ + 3) * Real.log (‖ρ‖ + 3) := by
  obtain ⟨C, hC0, hC⟩ := exists_sum_divisor_riemannXi181_le
  refine ⟨5 * (Real.log 5 + 1) * C, by positivity, fun ρ h hh1 => ?_⟩
  set R : ℝ := ‖ρ‖ + 3 with hRdef
  have hR3 : 3 ≤ R := by rw [hRdef]; linarith [norm_nonneg ρ]
  have hRpos : 0 < R := by linarith
  -- inclusion of the small disc in the Jensen disc
  have hsub : Metric.closedBall ρ h ⊆ Metric.closedBall (2 : ℂ) R := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
    have h1 : ‖u - 2‖ ≤ ‖u - ρ‖ + ‖ρ - 2‖ := by
      rw [show u - 2 = (u - ρ) + (ρ - 2) by ring]
      exact norm_add_le _ _
    have h2 : ‖ρ - 2‖ ≤ ‖ρ‖ + 2 := by
      calc ‖ρ - 2‖ ≤ ‖ρ‖ + ‖(2 : ℂ)‖ := norm_sub_le _ _
        _ = ‖ρ‖ + 2 := by norm_num
    rw [hRdef]
    linarith
  set D : ℂ → ℤ := ⇑(MeromorphicOn.divisor riemannXi181 (Metric.closedBall (2 : ℂ) R)) with hDdef
  set D' : ℂ → ℤ := ⇑(MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h)) with hD'def
  have hDfin : D.support.Finite := by
    rw [hDdef]
    exact support_divisor_riemannXi181_finite (isCompact_closedBall (2 : ℂ) R)
  -- the support of the small divisor sits in the support of the big one
  have hD'ne : ∀ u, D' u ≠ 0 → u ∈ D.support := by
    intro u hu
    have hu_mem : u ∈ Metric.closedBall ρ h :=
      (MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h)).supportWithinDomain
        (Function.mem_support.mpr hu)
    have hu_big : u ∈ Metric.closedBall (2 : ℂ) R := hsub hu_mem
    have h1 : D' u = (meromorphicOrderAt riemannXi181 u).untop₀ := by
      rw [hD'def]
      exact MeromorphicOn.divisor_apply (meromorphicOn_riemannXi181 _) hu_mem
    have h2 : D u = (meromorphicOrderAt riemannXi181 u).untop₀ := by
      rw [hDdef]
      exact MeromorphicOn.divisor_apply (meromorphicOn_riemannXi181 _) hu_big
    rw [Function.mem_support, h2, ← h1]
    exact hu
  have hsum' : localZeroCount182 ρ h = ∑ u ∈ hDfin.toFinset, D' u := by
    rw [localZeroCount182, hD'def]
    exact finsum_eq_sum_of_support_subset D' (fun u hu => hDfin.mem_toFinset.mpr (hD'ne u hu))
  have hsumD : ∑ u ∈ hDfin.toFinset, D u = ∑ᶠ u, D u :=
    (finsum_eq_sum_of_support_subset D (fun u hu => hDfin.mem_toFinset.mpr hu)).symm
  have hle : ∑ u ∈ hDfin.toFinset, D' u ≤ ∑ u ∈ hDfin.toFinset, D u := by
    apply Finset.sum_le_sum
    intro u _
    by_cases hu' : u ∈ Metric.closedBall ρ h
    · rw [hD'def, hDdef]
      rw [MeromorphicOn.divisor_apply (meromorphicOn_riemannXi181 _) hu',
        MeromorphicOn.divisor_apply (meromorphicOn_riemannXi181 _) (hsub hu')]
    · have h0 : D' u = 0 := by
        rw [hD'def, MeromorphicOn.divisor_def]
        simp [hu']
      rw [h0]
      exact divisor_riemannXi181_nonneg _ u
  have hdisc : ∑ᶠ u, D u ≤ C * (2 * R + 4) * Real.log (2 * R + 4) := by
    rw [hDdef]
    exact hC R hR3
  -- arithmetic: `C·(2R+4)·log(2R+4) ≤ 5(log 5+1)·C·R·log R`
  have hlogR1 : 1 ≤ Real.log R := by
    rw [hRdef]
    rw [Real.le_log_iff_exp_le (by linarith [norm_nonneg ρ])]
    linarith [Real.exp_one_lt_d9, norm_nonneg ρ]
  have harg : 2 * R + 4 ≤ 5 * R := by
    rw [hRdef]
    linarith [norm_nonneg ρ]
  have hlog_le : Real.log (2 * R + 4) ≤ (Real.log 5 + 1) * Real.log R := by
    have h1 : Real.log (2 * R + 4) ≤ Real.log (5 * R) :=
      Real.log_le_log (by linarith) harg
    have h2 : Real.log (5 * R) = Real.log 5 + Real.log R :=
      Real.log_mul (by norm_num) (by linarith)
    have h3 : Real.log 5 + Real.log R ≤ (Real.log 5 + 1) * Real.log R := by
      nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 5)]
    linarith
  have harith : C * (2 * R + 4) * Real.log (2 * R + 4)
      ≤ 5 * (Real.log 5 + 1) * C * R * Real.log R := by
    have hlog_nonneg : 0 ≤ Real.log (2 * R + 4) := Real.log_nonneg (by linarith)
    have hb : (0 : ℝ) ≤ C * (5 * R) := mul_nonneg hC0 (by linarith)
    calc C * (2 * R + 4) * Real.log (2 * R + 4)
        ≤ C * (5 * R) * ((Real.log 5 + 1) * Real.log R) := by
          apply mul_le_mul _ hlog_le hlog_nonneg hb
          exact mul_le_mul_of_nonneg_left harg hC0
      _ = 5 * (Real.log 5 + 1) * C * R * Real.log R := by ring
  have hfinal : (localZeroCount182 ρ h : ℝ)
      ≤ 5 * (Real.log 5 + 1) * C * R * Real.log R := by
    have h1 : localZeroCount182 ρ h ≤ ∑ᶠ u, D u := by
      rw [hsum', ← hsumD]
      exact hle
    have h2 : (localZeroCount182 ρ h : ℝ) ≤ ((∑ᶠ u, D u : ℤ) : ℝ) := by
      exact_mod_cast h1
    have h3 : ((∑ᶠ u, D u : ℤ) : ℝ) ≤ C * (2 * R + 4) * Real.log (2 * R + 4) := by
      exact_mod_cast hdisc
    linarith
  rw [hRdef] at hfinal
  exact hfinal

/-! ## 5. The count equals the multiplicity under isolation -/

/-- **Count equals multiplicity under isolation.** If `ρ` is a zero of `ζ` in
the critical strip, `closedBall ρ r` stays in the strip, and `ρ` is the only
zero of `ζ` in `closedBall ρ r`, then for every `0 ≤ h ≤ r` the local zero count
`count(ρ,h)` equals the multiplicity `m(ρ)` exactly: the divisor in the disc is
supported at `ρ` with value `m(ρ)`. -/
theorem localZeroCount182_eq_order_of_isolation {ρ : ℂ} {h r : ℝ}
    (hρ : riemannZeta ρ = 0) (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1)
    (hh : 0 ≤ h) (hhr : h ≤ r)
    (hrsub : Metric.closedBall ρ r ⊆ {s : ℂ | 0 < s.re ∧ s.re < 1})
    (hiso : ∀ w : ℂ, w ∈ Metric.closedBall ρ r → riemannZeta w = 0 → w = ρ) :
    localZeroCount182 ρ h = (meromorphicOrderAt riemannZeta ρ).untop₀ := by
  have hDfin : (MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h)).support.Finite :=
    support_divisor_riemannXi181_finite (isCompact_closedBall ρ h)
  have hsum : localZeroCount182 ρ h
      = ∑ u ∈ hDfin.toFinset,
          MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h) u := by
    rw [localZeroCount182]
    exact finsum_eq_sum_of_support_subset _ (fun u hu => hDfin.mem_toFinset.mpr hu)
  -- every point of the support is `ρ`
  have hsupp : ∀ u, MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h) u ≠ 0 → u = ρ := by
    intro u hu
    have hu_mem : u ∈ Metric.closedBall ρ h :=
      (MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h)).supportWithinDomain
        (Function.mem_support.mpr hu)
    have hu_r : u ∈ Metric.closedBall ρ r := Metric.closedBall_subset_closedBall hhr hu_mem
    have hD_eq : MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h) u
        = (meromorphicOrderAt riemannXi181 u).untop₀ :=
      MeromorphicOn.divisor_apply (meromorphicOn_riemannXi181 _) hu_mem
    have hzan : AnalyticAt ℂ riemannXi181 u := differentiable_riemannXi181.analyticAt u
    have hord_ne : meromorphicOrderAt riemannXi181 u ≠ 0 := by
      intro h0
      exact hu (by rw [hD_eq, h0]; simp)
    have han_ne : analyticOrderAt riemannXi181 u ≠ 0 := by
      intro h0
      exact hord_ne (by rw [hzan.meromorphicOrderAt_eq, h0]; simp)
    have hzero : riemannXi181 u = 0 := apply_eq_zero_of_analyticOrderAt_ne_zero han_ne
    have hstrip := hrsub hu_r
    have hzeta : riemannZeta u = 0 := (riemannXi181_zero_iff hstrip.1 hstrip.2).mp hzero
    exact hiso u hu_r hzeta
  have hρmem : ρ ∈ Metric.closedBall ρ h := Metric.mem_closedBall_self hh
  have hρsupp : MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h) ρ ≠ 0 := by
    intro h0
    have h1 : (meromorphicOrderAt riemannZeta ρ).untop₀ ≠ 0 :=
      ne_of_gt (one_le_untop₀_meromorphicOrderAt_riemannZeta hρ)
    have h2 : MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h) ρ
        = (meromorphicOrderAt riemannZeta ρ).untop₀ := by
      rw [MeromorphicOn.divisor_apply (meromorphicOn_riemannXi181 _) hρmem,
        meromorphicOrderAt_riemannXi181_eq_riemannZeta hρ0 hρ1]
    rw [h2] at h0
    exact h1 h0
  have hsingle : (∑ u ∈ hDfin.toFinset,
        MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h) u)
      = MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h) ρ := by
    apply Finset.sum_eq_single_of_mem
    · exact hDfin.mem_toFinset.mpr (Function.mem_support.mpr hρsupp)
    · intro u _ hne
      by_contra h0
      exact hne (hsupp u h0)
  rw [hsum, hsingle, MeromorphicOn.divisor_apply (meromorphicOn_riemannXi181 _) hρmem,
    meromorphicOrderAt_riemannXi181_eq_riemannZeta hρ0 hρ1]

/-! ## 6. Principal part near a zero with the repaired isolation -/

/-- **Principal part in a right-neighbourhood of `ρ`.** For every
`z = σ + i·Im ρ` with `Re ρ < σ` and `σ - Re ρ ≤ r/2`,
`Re(ζ'/ζ)(z) ≥ 1/(σ - Re ρ) - K·log²(|Im ρ| + 2)`.

This is the range of the Cauchy chain of Phase 183; the full
`ZeroPrincipalPart182` also asks for the far range `σ - Re ρ ≫ 1/log T`, where
the kernel `(u-z)⁻¹` is not controlled. -/
def ZeroPrincipalPartNear182 (K : ℝ) (ρ : ℂ) (r : ℝ) : Prop :=
  ∀ z : ℂ, z.im = ρ.im → ρ.re < z.re → z.re - ρ.re ≤ r / 2 →
    (logDeriv riemannZeta z).re
      ≥ 1 / (z.re - ρ.re) - K * (Real.log (|ρ.im| + 2)) ^ 2

/-- **Principal part near a zero from the repaired isolation** (tier A). Under
`LocalZeroCountHyp184` and `LeftLogDerivHyp182 c K`, every zero `ρ` of `ζ` in
the strip with `2 < |Im ρ|` and `1/2 - c < Re ρ` has a radius `r > 0`
(`r ≤ 2`) such that

  `Re(ζ'/ζ)(z) ≥ 1/(Re z - Re ρ) - 4K·log²(|Im ρ|+2)` for `z.im = ρ.im`,
  `Re ρ < Re z`, `Re z - Re ρ ≤ r/2`.

The radius is `r = min{2, c₀/(2 log), Re ρ/4, (1-Re ρ)/4, (|Im ρ|-2)/2,
‖1-ρ‖/2, Re ρ-(1/2-c), 1-Re ρ}` where `c₀` is the isolation constant of
`zero_isolation_of_localZeroCount184`. -/
theorem exists_zeroPrincipalPartNear182_of_localZeroCount184
    (hcount : LocalZeroCountHyp184) {c K : ℝ}
    (hleft : LeftLogDerivHyp182 c K) (hK : 0 ≤ K) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ (ρ : ℂ),
      riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 2 < |ρ.im| →
      1 / 2 - c < ρ.re →
      ∃ r : ℝ, 0 < r ∧ r ≤ 2 ∧ ZeroPrincipalPartNear182 K' ρ r := by
  obtain ⟨c₀, hc₀, - , hiso⟩ := zero_isolation_of_localZeroCount184 hcount
  refine ⟨4 * K, mul_nonneg (by norm_num) hK, fun ρ hρ hρ0 hρ1 hρim hρhalf => ?_⟩
  set L : ℝ := Real.log (|ρ.im| + 2) with hLdef
  have hLpos : 0 < L := by
    rw [hLdef]
    exact Real.log_pos (by linarith [abs_nonneg ρ.im])
  -- a finite list of positive upper bounds for the radius
  let S : Finset ℝ := {2, c₀ / (2 * L), ρ.re / 4, (1 - ρ.re) / 4, (|ρ.im| - 2) / 2,
    ‖(1 : ℂ) - ρ‖ / 2, ρ.re - (1 / 2 - c), 1 - ρ.re}
  have hS : S.Nonempty := ⟨2, by simp [S]⟩
  let r : ℝ := S.min' hS
  have hr_le : ∀ x ∈ S, r ≤ x := fun x hx => Finset.min'_le S x hx
  have hr_pos : 0 < r := by
    show (0 : ℝ) < S.min' hS
    rw [Finset.lt_min'_iff]
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · exact div_pos hc₀ (by positivity)
    · linarith
    · linarith
    · linarith
    · have hne : (1 : ℂ) - ρ ≠ 0 := by
        intro h0
        have h1 : ρ = 1 := (sub_eq_zero.mp h0).symm
        rw [h1] at hρ1
        simp at hρ1
      exact div_pos (norm_pos_iff.mpr hne) (by norm_num)
    · linarith
    · linarith
  have hr2 : r ≤ 2 := hr_le 2 (by simp [S])
  have hriso : 2 * r ≤ c₀ / L := by
    have h1 : r ≤ c₀ / (2 * L) := hr_le _ (by simp [S])
    calc 2 * r ≤ 2 * (c₀ / (2 * L)) := by linarith
      _ = c₀ / L := by
          field_simp
  have hrre : 2 * r ≤ ρ.re / 2 := by
    have h1 : r ≤ ρ.re / 4 := hr_le _ (by simp [S])
    linarith
  have hr1 : 2 * r ≤ (1 - ρ.re) / 2 := by
    have h1 : r ≤ (1 - ρ.re) / 4 := hr_le _ (by simp [S])
    linarith
  have hrim : 2 * r ≤ |ρ.im| - 2 := by
    have h1 : r ≤ (|ρ.im| - 2) / 2 := hr_le _ (by simp [S])
    linarith
  have hrdist : 2 * r ≤ ‖(1 : ℂ) - ρ‖ := by
    have h1 : r ≤ ‖(1 : ℂ) - ρ‖ / 2 := hr_le _ (by simp [S])
    linarith
  have hrlo : r ≤ ρ.re - (1 / 2 - c) := hr_le _ (by simp [S])
  have hrhi : r ≤ 1 - ρ.re := hr_le _ (by simp [S])
  refine ⟨r, hr_pos, hr2, ?_⟩
  intro z hzim hzre hzd
  have hzρ : z ≠ ρ := by
    intro h
    rw [h] at hzre
    exact lt_irrefl _ hzre
  -- isolation at radius `2r`
  have hiso' : ∀ w : ℂ, w ∈ Metric.closedBall ρ (2 * r) → riemannZeta w = 0 → w = ρ := by
    intro w hw hw0
    have hd : ‖w - ρ‖ ≤ 2 * r := by
      have h := Metric.mem_closedBall.mp hw
      rwa [dist_eq_norm] at h
    have him : 2 ≤ |w.im| := by
      have h1 : |ρ.im| - ‖w - ρ‖ ≤ |w.im| := by
        have h2 : |ρ.im| - |w.im| ≤ |ρ.im - w.im| := abs_sub_abs_le_abs_sub _ _
        have h3 : |ρ.im - w.im| = |(w - ρ).im| := by
          rw [Complex.sub_im, abs_sub_comm]
        have h4 : |(w - ρ).im| ≤ ‖w - ρ‖ := Complex.abs_im_le_norm _
        linarith
      linarith
    have hmem : w ∈ Metric.closedBall ρ (c₀ / L) :=
      Metric.closedBall_subset_closedBall hriso hw
    exact hiso ρ w hρ hρ0 hρ1 hρim.le hw0 him hmem
  have h1_not : (1 : ℂ) ∉ Metric.ball ρ (2 * r) := by
    intro hmem
    have hd : ‖(1 : ℂ) - ρ‖ < 2 * r := by
      have h := Metric.mem_ball.mp hmem
      rwa [dist_eq_norm] at h
    linarith
  have hlo : ∀ w : ℂ, ‖w - ρ‖ = r → 1 / 2 - c ≤ w.re := by
    intro w hw
    have h1 : ρ.re - ‖w - ρ‖ ≤ w.re := by
      have h2 := Complex.abs_re_le_norm (w - ρ)
      have h3 : (w - ρ).re = w.re - ρ.re := by simp
      have h4 := (abs_le.mp h2).1
      linarith
    rw [hw] at h1
    linarith
  have hhi : ∀ w : ℂ, ‖w - ρ‖ = r → w.re ≤ 1 := by
    intro w hw
    have h1 : w.re ≤ ρ.re + ‖w - ρ‖ := by
      have h2 := Complex.re_le_norm (w - ρ)
      have h3 : (w - ρ).re = w.re - ρ.re := by simp
      linarith [norm_nonneg (w - ρ)]
    rw [hw] at h1
    linarith
  have hIm : ∀ w : ℂ, ‖w - ρ‖ = r → 2 ≤ |w.im| := by
    intro w hw
    have h1 : |ρ.im| - ‖w - ρ‖ ≤ |w.im| := by
      have h2 : |ρ.im| - |w.im| ≤ |ρ.im - w.im| := abs_sub_abs_le_abs_sub _ _
      have h3 : |ρ.im - w.im| = |(w - ρ).im| := by
        rw [Complex.sub_im, abs_sub_comm]
      have h4 : |(w - ρ).im| ≤ ‖w - ρ‖ := Complex.abs_im_le_norm _
      linarith
    rw [hw] at h1
    have h2 : 2 ≤ |ρ.im| - r := by
      have h3 : r ≤ (|ρ.im| - 2) / 2 := hr_le _ (by simp [S])
      linarith
    linarith
  exact re_logDeriv_zeta_ge_principal_part_near_of_isolation hleft hK hr_pos hr2 hρ
    hρim.le hzρ hzim hzre hzd h1_not hiso' hlo hhi hIm

end

end ProofGen.Erdos479

