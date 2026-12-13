module

public import ProofGen.Erdos479.Phase197LogSqZFR
public import ProofGen.Erdos479.Phase185SharpAssembly

/-!
# Phase 219: the `K·log` principal part, the `B·log` third slot, and unconditional `SharpWidth173`

## Verdict on the round-1 claim

**Holds in two-slot form; false if read as “log-principal part alone”.**

* The `K·log²` in Phase 196 is a final relaxation, not intrinsic. In
  `exists_zeroPrincipalPartHyp182Restricted196`
  (`ProofGen/Erdos479/Phase196PrincipalPart.lean:217–441`) the internally proved
  error is `‖a‖ + 2 + (1/2)·C_d·log(|t|+2)`: the digamma term is bounded by
  `C_d·log(|t|+2)` (lines 349–368, `hψ`), `|1/z|, |1/(z-1)| ≤ 1` (lines
  369–390), `Re a ≥ -‖a‖` (lines 391–393), and `hψre` at lines 415–418. Only
  then do `hLsq` (line 421) and `hKL2` (lines 422–436) weaken
  `‖a‖ + 2 + (1/2)·C_d·L ≤ (‖a‖+2+C_d)·L²`, using `1 ≤ L := log(|t|+2)`
  (`hL`, lines 337–339). The same inequality at `L` (not `L²`) closes the
  identical `linarith` at lines 437–440. Hence
  `exists_zeroPrincipalPartLog219` below: the `K·log` restricted principal
  part at `σ ∈ [1,2]`, unconditionally, with the same `K = ‖a‖+2+C_d`.

* The sharp assembly does **not** consume the principal part alone. Both
  `riemannZeta_ne_zero_of_zeroPrincipalPart183`
  (`ProofGen/Erdos479/Phase183ZeroPrincipal.lean:223–230`) and
  `exists_sharpWidth185_of_principalPart185`
  (`ProofGen/Erdos479/Phase185SharpAssembly.lean:306–313`) take
  `ReLogDerivBound183 B` (`Phase183ZeroPrincipal.lean:202–206`) as a separate
  hypothesis, at the third slot `σ+2it`. Phase 183 proves why it cannot be
  dropped: with only `Re(-ζ'/ζ)(σ+2it) ≤ Re(-ζ'/ζ)(σ)` from the Dirichlet
  series, the 3-4-1 assembly is critical (`4L/(δ+δ₁) ≤ 4L/δ + C` always
  holds), see `Phase183ZeroPrincipal.lean:41–63` and
  `four_div_le_four_div_add` (lines 185–190). So “unconditional `SharpWidth173`
  from the `K·log` principal part alone” is false as an assembly statement.

* But the third slot has the *same* internal `log` bound and the *same*
  `log²` relaxation. In `exists_neg_logDeriv_zeta_two_mul_le197`
  (`ProofGen/Erdos479/Phase197LogSqZFR.lean:61–218`) the digamma bound is
  `‖ψ(s/2)‖ ≤ C_d·log(|t|+2)` (lines 128–143) and the elementary terms are
  `‖a‖+2`; only `hLsq` (line 196) and `hCL2` (lines 197–211) weaken to
  `log²`. Moreover the proof only uses `Re(s/2) = σ/2 ∈ [1/2, 1]`, i.e.
  `σ ≤ 2`, although the statement restricts to `σ ≤ 3/2` (line 62) for the
  Phase 197 assembly's choice of `σ`. Hence
  `exists_reLogDerivBound183_219` below: `ReLogDerivBound183 B` holds
  unconditionally at `σ ≤ 2`, with `B·log(|t|+2)`.

* One quantifier fix is needed. `PrincipalPartAt185`
  (`Phase185SharpAssembly.lean:174–180`) does not assume `1 ≤ σ`, while the
  Phase 196 argument drops the other zero summands as nonnegative only for
  `σ ≥ 1` (Phase 196, lines 286–303; for `σ < 1` a second zero at the same
  height defeats the bound, Phase 196 header lines 43–52). The assembly only
  evaluates the principal part at `σ = 1 + δ/L > 1`
  (`Phase185SharpAssembly.lean:221,258`). So this file uses
  `PrincipalPartAt219`, i.e. `PrincipalPartAt185` with `1 ≤ σ` added, and
  re-runs the Phase 185 assembly at that quantifier. The Phase 184
  near-principal-part route (strip cap, `Phase185SharpAssembly.lean:22–32`)
  is bypassed entirely: at `σ ≥ 1` no isolation radius is needed.

## What is proved (tier A)

* `ZeroPrincipalPartLog219 K`: `Re(ζ'/ζ)(σ+it) ≥ 1/(σ-β) - K·log(|t|+2)` for
  `2 ≤ |t|`, `ζ(β+it) = 0`, `β < 1`, `β < σ`, `1 ≤ σ ≤ 2`.
* `exists_zeroPrincipalPartLog219`: such a `K ≥ 0` exists unconditionally
  (Phase 196 proof with the final `hKL2` step replaced by its `log` form).
* `exists_reLogDerivBound183_219`: some `B ≥ 0` satisfies
  `ReLogDerivBound183 B` unconditionally (Phase 197 proof at `σ ≤ 2`, final
  `hCL2` step replaced by its `log` form).
* `exists_sharpWidth219_of_principalPart219`: the Phase 185 assembly at
  `PrincipalPartAt219`, with exactly the remaining named input
  `ReLogDerivBound183 B` (plus the already-unconditional `σ`-slot bound).
* `exists_sharpWidth173_unconditional219` (headline): there is `c₂ > 0` with
  `SharpWidth173 c₂` (`Phase178PsiRateSharp.lean:93–95`), unconditionally.

No incomplete-proof or compiler-trust escapes are used.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter
open scoped Topology

noncomputable section

/-! ## 1. The `K·log` principal part (`σ ≥ 1` restriction made explicit) -/

/-- **Log principal part (Phase 219).** For every zero `ρ = β+it` of `ζ` with
`|t| ≥ 2`, `β < 1`, and every `σ ∈ [1,2]` with `β < σ`,

`Re(ζ'/ζ)(σ+it) ≥ 1/(σ-β) - K·log(|t|+2)`.

This is Phase 196's `ZeroPrincipalPartHyp182Restricted196` with the final
`log²` relaxation (`Phase196PrincipalPart.lean:421–436`) removed. -/
def ZeroPrincipalPartLog219 (K : ℝ) : Prop :=
  ∀ (β t σ : ℝ), 2 ≤ |t| →
    riemannZeta ((β : ℂ) + Complex.I * (t : ℂ)) = 0 → β < 1 → β < σ →
    1 ≤ σ → σ ≤ 2 →
    (deriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))
      / riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))).re
      ≥ 1 / (σ - β) - K * Real.log (|t| + 2)

/-- **Principal part at `log` (Phase 196 proof, tier A):** there is `K ≥ 0`
with `ZeroPrincipalPartLog219 K`, unconditionally. The proof is Phase 196's
verbatim until the final arithmetic, where `hKL2` (the `log²` weakening) is
replaced by `hKL`: `‖a‖ + 2 + (1/2)·C_d·L ≤ (‖a‖+2+C_d)·L` for `L ≥ 1`. -/
theorem exists_zeroPrincipalPartLog219 :
    ∃ K : ℝ, 0 ≤ K ∧ ZeroPrincipalPartLog219 K := by
  obtain ⟨a, b, hab⟩ := exists_affine_exp_mul_riemannProductWeighted194
  obtain ⟨Cd, hCd0, hCd⟩ := exists_norm_digamma_le_log_of_half_le_re196
  refine ⟨‖a‖ + 2 + Cd, by positivity, ?_⟩
  intro β t σ ht hzero hβ1 hβσ hσ1 hσ2
  set ρ₀ : ℂ := (β : ℂ) + Complex.I * (t : ℂ) with hρ₀
  set z : ℂ := (σ : ℂ) + Complex.I * (t : ℂ) with hz
  have hρ₀re : ρ₀.re = β := by rw [hρ₀]; simp
  have hρ₀im : ρ₀.im = t := by rw [hρ₀]; simp
  have hzre : z.re = σ := by rw [hz]; simp
  have hzim : z.im = t := by rw [hz]; simp
  have ht0 : t ≠ 0 := by
    intro h
    have h2 : (2 : ℝ) ≤ 0 := by
      have h3 : (2 : ℝ) ≤ |t| := ht
      rw [h] at h3
      simpa using h3
    linarith
  have hβ0 : 0 < β := by
    by_contra hle
    have hle' : ρ₀.re ≤ 0 := by rw [hρ₀re]; linarith
    obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos hle').mp hzero
    have him : t = 0 := by
      have h := congrArg Complex.im hn
      simpa [hρ₀] using h
    exact ht0 him
  have hmem : NontrivialZero189 ρ₀ :=
    ⟨by rw [hρ₀re]; exact hβ0, by rw [hρ₀re]; exact hβ1, hzero⟩
  let ρ1 : Zero190 := ⟨ρ₀, hmem⟩
  have hρ1coe : (ρ1 : ℂ) = ρ₀ := rfl
  have hz0 : z ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    rw [hzre] at h'
    simp at h'
    linarith
  have hz1 : z ≠ 1 := by
    intro h
    have h' := congrArg Complex.im h
    rw [hzim] at h'
    simp at h'
    exact ht0 h'
  have hzz : riemannZeta z ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by rw [hzre]; exact hσ1)
  have hmain := logDeriv_riemannZeta_eq_principal195 hab hz0 hz1 hzz ρ1
  set f : Zero190 → ℂ :=
    fun ρ => (weight190 ρ : ℂ) * (1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ)) with hf
  have hfsum : Summable f := summable_logDeriv_weight195 z
  have hsingle : Summable (fun ρ : Zero190 => if ρ = ρ1 then f ρ else 0) := by
    have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional Zero190)
      (s := ({ρ1} : Finset Zero190))
      (f := fun ρ : Zero190 => if ρ = ρ1 then f ρ else 0) (fun b hb => by
        rw [Finset.mem_singleton] at hb
        exact ite_eq_right (by tauto))
    exact h.summable
  have hite : Summable (fun ρ : Zero190 => if ρ = ρ1 then 0 else f ρ) := by
    have h1 : Summable (fun ρ : Zero190 => f ρ - (if ρ = ρ1 then f ρ else 0)) :=
      hfsum.sub hsingle
    have h2 : (fun ρ : Zero190 => f ρ - (if ρ = ρ1 then f ρ else 0))
        = fun ρ => if ρ = ρ1 then 0 else f ρ := by
      funext ρ
      by_cases h : ρ = ρ1 <;> simp [h]
    rwa [h2] at h1
  have hsplit := hfsum.tsum_eq_add_tsum_ite ρ1
  have hrest : 0 ≤ (∑' ρ : Zero190, if ρ = ρ1 then 0 else f ρ).re := by
    rw [Complex.re_tsum hite]
    apply tsum_nonneg
    intro ρ
    by_cases hρ : ρ = ρ1
    · simp [hρ]
    · simp only [hρ, ↓reduceIte]
      rw [hf]
      simp only
      rw [zeroSummand_re196]
      apply mul_nonneg (by positivity)
      have h1 : (ρ : ℂ).re < 1 := ρ.2.2.1
      have h0 : 0 < (ρ : ℂ).re := ρ.2.1
      have hpos1 : 0 ≤ (σ - (ρ : ℂ).re) / ‖z - (ρ : ℂ)‖ ^ 2 :=
        div_nonneg (by linarith) (by positivity)
      have hpos2 : 0 ≤ (ρ : ℂ).re / ‖(ρ : ℂ)‖ ^ 2 := div_nonneg h0.le (by positivity)
      rw [hzre]
      linarith
  have hprincipal : 1 / (σ - β) ≤ (f ρ1).re := by
    have hw1 : (1 : ℝ) ≤ (weight190 ρ1 : ℝ) := by
      exact_mod_cast one_le_weight190 ρ1
    have hre : (f ρ1).re = (weight190 ρ1 : ℝ) *
        ((z.re - (ρ1 : ℂ).re) / ‖z - (ρ1 : ℂ)‖ ^ 2 + (ρ1 : ℂ).re / ‖(ρ1 : ℂ)‖ ^ 2) := by
      rw [hf]
      simp only
      exact zeroSummand_re196 _
    rw [hre]
    have hzρre : z.re - (ρ1 : ℂ).re = σ - β := by rw [hzre, hρ1coe, hρ₀re]
    have hzρnorm : ‖z - (ρ1 : ℂ)‖ = σ - β := by
      have h : z - (ρ1 : ℂ) = ((σ - β : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [hzre, hρ1coe, hρ₀re]
        · simp [hzim, hρ1coe, hρ₀im]
      rw [h, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith : (0 : ℝ) < σ - β)]
    have h1 : (z.re - (ρ1 : ℂ).re) / ‖z - (ρ1 : ℂ)‖ ^ 2 = 1 / (σ - β) := by
      rw [hzρre, hzρnorm]
      field_simp
    have h2 : 0 ≤ (ρ1 : ℂ).re / ‖(ρ1 : ℂ)‖ ^ 2 := by
      rw [hρ1coe, hρ₀re]
      exact div_nonneg hβ0.le (by positivity)
    have hpos : 0 ≤ 1 / (σ - β) := by
      apply div_nonneg zero_le_one
      linarith
    calc 1 / (σ - β) = 1 * (1 / (σ - β)) := (one_mul _).symm
      _ ≤ (weight190 ρ1 : ℝ) *
            ((z.re - (ρ1 : ℂ).re) / ‖z - (ρ1 : ℂ)‖ ^ 2 + (ρ1 : ℂ).re / ‖(ρ1 : ℂ)‖ ^ 2) := by
          apply mul_le_mul hw1 _ hpos (by positivity)
          linarith
  have hL : 1 ≤ Real.log (|t| + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith [abs_nonneg t])]
    linarith [Real.exp_one_lt_d9, abs_nonneg t]
  have hL0 : 0 ≤ Real.log (|t| + 2) := by linarith
  have hhalf_re : (z / 2).re = z.re / 2 := by
    rw [Complex.div_re]
    norm_num
    ring
  have hhalf_im : (z / 2).im = z.im / 2 := by
    rw [Complex.div_im]
    norm_num
    ring
  have hψ : ‖Complex.digamma (z / 2)‖ ≤ Cd * Real.log (|t| + 2) := by
    have hw1 : (1 : ℝ) / 2 ≤ (z / 2).re := by
      rw [hhalf_re, hzre]
      linarith
    have hw2 : (z / 2).re ≤ 1 := by
      rw [hhalf_re, hzre]
      linarith
    have hwim : 1 ≤ |(z / 2).im| := by
      rw [hhalf_im, hzim, abs_div]
      norm_num
      linarith
    have h := hCd (z / 2) hw1 hw2 hwim
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_left _ hCd0
    apply Real.log_le_log (by positivity)
    have h2 : |(z / 2).im| = |t| / 2 := by
      rw [hhalf_im, hzim, abs_div]
      norm_num
    rw [h2]
    linarith
  have hzInv : (1 / z).re ≤ 1 := by
    have h1 : (1 / z).re ≤ ‖1 / z‖ := Complex.re_le_norm _
    have h2 : ‖1 / z‖ = 1 / ‖z‖ := by rw [norm_div, norm_one]
    have h3 : (2 : ℝ) ≤ ‖z‖ := by
      calc (2 : ℝ) ≤ |t| := ht
        _ = |z.im| := by rw [hzim]
        _ ≤ ‖z‖ := Complex.abs_im_le_norm _
    have h4 : 1 / ‖z‖ ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  have hz1Inv : (1 / (z - 1)).re ≤ 1 := by
    have h1 : (1 / (z - 1)).re ≤ ‖1 / (z - 1)‖ := Complex.re_le_norm _
    have h2 : ‖1 / (z - 1)‖ = 1 / ‖z - 1‖ := by rw [norm_div, norm_one]
    have h3 : (2 : ℝ) ≤ ‖z - 1‖ := by
      calc (2 : ℝ) ≤ |t| := ht
        _ = |(z - 1).im| := by simp [hzim]
        _ ≤ ‖z - 1‖ := Complex.abs_im_le_norm _
    have h4 : 1 / ‖z - 1‖ ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  have ha : -‖a‖ ≤ a.re := by
    have h := (abs_le.mp (Complex.abs_re_le_norm a)).1
    linarith
  have hπ : 0 ≤ (Complex.log (Real.pi : ℂ)).re := by
    rw [Complex.log_ofReal_re]
    exact Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hmain' : logDeriv riemannZeta z =
      f ρ1 + (a + (∑' ρ : Zero190, if ρ = ρ1 then 0 else f ρ)
        - 1 / z - 1 / (z - 1) - ((1 / 2 : ℝ) : ℂ) * Complex.digamma (z / 2)
        + ((1 / 2 : ℝ) : ℂ) * Complex.log (Real.pi : ℂ)) := by
    rw [hmain]
    push_cast
    ring
  have hdecomp : (logDeriv riemannZeta z).re
      = (f ρ1).re + (∑' ρ : Zero190, if ρ = ρ1 then 0 else f ρ).re + a.re
        - (1 / z).re - (1 / (z - 1)).re
        - (1 / 2 : ℝ) * (Complex.digamma (z / 2)).re
        + (1 / 2 : ℝ) * (Complex.log (Real.pi : ℂ)).re := by
    rw [hmain']
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hψre : -(1 / 2 : ℝ) * (Complex.digamma (z / 2)).re
      ≥ -(1 / 2 : ℝ) * (Cd * Real.log (|t| + 2)) := by
    have h := (abs_le.mp (Complex.abs_re_le_norm (Complex.digamma (z / 2)))).2
    nlinarith
  have hπ2 : 0 ≤ (1 / 2 : ℝ) * (Complex.log (Real.pi : ℂ)).re :=
    mul_nonneg (by norm_num) hπ
  -- The internal `log` bound (Phase 196's `hKL2` with `log²` removed):
  -- `‖a‖ + 2 + (1/2)·C_d·L ≤ (‖a‖+2+C_d)·L` for `L ≥ 1`.
  have hKL : ‖a‖ + 2 + (1 / 2) * Cd * Real.log (|t| + 2)
      ≤ (‖a‖ + 2 + Cd) * Real.log (|t| + 2) := by
    have h1 : ‖a‖ ≤ ‖a‖ * Real.log (|t| + 2) := by
      calc ‖a‖ = ‖a‖ * 1 := (mul_one _).symm
        _ ≤ ‖a‖ * Real.log (|t| + 2) :=
            mul_le_mul_of_nonneg_left hL (norm_nonneg a)
    have h2 : (2 : ℝ) ≤ 2 * Real.log (|t| + 2) := by linarith
    have h3 : (1 / 2) * Cd * Real.log (|t| + 2)
        ≤ Cd * Real.log (|t| + 2) := by
      have h5 : (0 : ℝ) ≤ Cd * Real.log (|t| + 2) := mul_nonneg hCd0 hL0
      nlinarith
    have heq : (‖a‖ + 2 + Cd) * Real.log (|t| + 2)
        = ‖a‖ * Real.log (|t| + 2) + 2 * Real.log (|t| + 2)
          + Cd * Real.log (|t| + 2) := by ring
    rw [heq]
    linarith
  have hgoal : 1 / (σ - β) - (‖a‖ + 2 + Cd) * Real.log (|t| + 2)
      ≤ (logDeriv riemannZeta z).re := by
    rw [hdecomp]
    linarith [hprincipal, hrest, ha, hzInv, hz1Inv, hψre, hπ2, hKL]
  rwa [logDeriv_apply] at hgoal

/-! ## 2. The third slot at `log`: `ReLogDerivBound183` unconditionally -/

/-- **Third slot at `log` (Phase 197 proof, tier A):** some `B ≥ 0` satisfies
`ReLogDerivBound183 B`, unconditionally. This is Phase 197's
`exists_neg_logDeriv_zeta_two_mul_le197` with two changes: the range widened
to `σ ≤ 2` (the range of `ReLogDerivBound183`; the digamma input needs only
`σ/2 ∈ [1/2,1]`) and the final `hCL2` step replaced by its `log` form. -/
theorem exists_reLogDerivBound183_219 :
    ∃ B : ℝ, 0 ≤ B ∧ ReLogDerivBound183 B := by
  obtain ⟨a, b, hab⟩ := exists_affine_exp_mul_riemannProductWeighted194
  obtain ⟨Cd, hCd0, hCd⟩ := exists_norm_digamma_le_log_of_half_le_re196
  refine ⟨‖a‖ + 2 + Cd, by positivity, ?_⟩
  intro σ t hσ1 hσ2 ht
  set s : ℂ := (σ : ℂ) + 2 * Complex.I * (t : ℂ) with hs
  have hsre : s.re = σ := by rw [hs]; simp
  have hsim : s.im = 2 * t := by rw [hs]; simp
  have ht0 : t ≠ 0 := by
    intro h
    have h2 : (2 : ℝ) ≤ 0 := by
      have h3 : (2 : ℝ) ≤ |t| := ht
      rw [h] at h3
      simpa using h3
    linarith
  have hs0 : s ≠ 0 := by
    intro h
    have h' := congrArg Complex.im h
    rw [hsim] at h'
    simp only [Complex.zero_im] at h'
    rcases mul_eq_zero.mp h' with h2 | h2
    · norm_num at h2
    · exact ht0 h2
  have hs1 : s ≠ 1 := by
    intro h
    have h' := congrArg Complex.im h
    rw [hsim] at h'
    simp only [Complex.one_im] at h'
    rcases mul_eq_zero.mp h' with h2 | h2
    · norm_num at h2
    · exact ht0 h2
  have hz : riemannZeta s ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by rw [hsre]; linarith)
  have hmain := logDeriv_riemannZeta_eq195 hab hs0 hs1 hz
  have hfsum : Summable (fun ρ : Zero190 =>
      (weight190 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))) :=
    summable_logDeriv_weight195 s
  have hrest : 0 ≤ (∑' ρ : Zero190,
      (weight190 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))).re := by
    rw [Complex.re_tsum hfsum]
    apply tsum_nonneg
    intro ρ
    rw [zeroSummand_re196]
    apply mul_nonneg (by positivity)
    have h1 : (ρ : ℂ).re < 1 := ρ.2.2.1
    have h0 : 0 < (ρ : ℂ).re := ρ.2.1
    have hpos1 : 0 ≤ (s.re - (ρ : ℂ).re) / ‖s - (ρ : ℂ)‖ ^ 2 :=
      div_nonneg (by linarith [hsre]) (by positivity)
    have hpos2 : 0 ≤ (ρ : ℂ).re / ‖(ρ : ℂ)‖ ^ 2 := div_nonneg h0.le (by positivity)
    linarith
  have hL : 1 ≤ Real.log (|t| + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith [abs_nonneg t])]
    linarith [Real.exp_one_lt_d9, abs_nonneg t]
  have hL0 : 0 ≤ Real.log (|t| + 2) := by linarith
  have hhalf_re : (s / 2).re = s.re / 2 := by
    rw [Complex.div_re]
    norm_num
    ring
  have hhalf_im : (s / 2).im = s.im / 2 := by
    rw [Complex.div_im]
    norm_num
    ring
  have hψ : ‖Complex.digamma (s / 2)‖ ≤ Cd * Real.log (|t| + 2) := by
    have hw1 : (1 : ℝ) / 2 ≤ (s / 2).re := by
      rw [hhalf_re, hsre]
      linarith
    have hw2 : (s / 2).re ≤ 1 := by
      rw [hhalf_re, hsre]
      linarith
    have hwim : 1 ≤ |(s / 2).im| := by
      rw [hhalf_im, hsim, abs_div]
      norm_num
      linarith
    have h := hCd (s / 2) hw1 hw2 hwim
    have h2 : |(s / 2).im| = |t| := by
      rw [hhalf_im, hsim, abs_div]
      norm_num
    rwa [h2] at h
  have hzInv : (1 / s).re ≤ 1 := by
    have h1 : (1 / s).re ≤ ‖1 / s‖ := Complex.re_le_norm _
    have h2 : ‖1 / s‖ = 1 / ‖s‖ := by rw [norm_div, norm_one]
    have h3 : (2 : ℝ) ≤ ‖s‖ := by
      have h2t : (2 : ℝ) ≤ |s.im| := by
        rw [hsim, abs_mul]
        norm_num
        linarith
      exact h2t.trans (Complex.abs_im_le_norm s)
    have h4 : 1 / ‖s‖ ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  have hz1Inv : (1 / (s - 1)).re ≤ 1 := by
    have h1 : (1 / (s - 1)).re ≤ ‖1 / (s - 1)‖ := Complex.re_le_norm _
    have h2 : ‖1 / (s - 1)‖ = 1 / ‖s - 1‖ := by rw [norm_div, norm_one]
    have h3 : (2 : ℝ) ≤ ‖s - 1‖ := by
      have h2t : (2 : ℝ) ≤ |(s - 1).im| := by
        rw [Complex.sub_im, Complex.one_im, sub_zero, hsim, abs_mul]
        norm_num
        linarith
      exact h2t.trans (Complex.abs_im_le_norm _)
    have h4 : 1 / ‖s - 1‖ ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  have ha : -‖a‖ ≤ a.re := by
    have h := (abs_le.mp (Complex.abs_re_le_norm a)).1
    linarith
  have hπ : 0 ≤ (Complex.log (Real.pi : ℂ)).re := by
    rw [Complex.log_ofReal_re]
    exact Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hdecomp : (logDeriv riemannZeta s).re
      = a.re + (∑' ρ : Zero190,
          (weight190 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))).re
        - (1 / s).re - (1 / (s - 1)).re
        - (1 / 2 : ℝ) * (Complex.digamma (s / 2)).re
        + (1 / 2 : ℝ) * (Complex.log (Real.pi : ℂ)).re := by
    rw [hmain]
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [h12]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hψre : -(1 / 2 : ℝ) * (Complex.digamma (s / 2)).re
      ≥ -(1 / 2 : ℝ) * (Cd * Real.log (|t| + 2)) := by
    have h := (abs_le.mp (Complex.abs_re_le_norm (Complex.digamma (s / 2)))).2
    nlinarith [h, hψ]
  have hπ2 : 0 ≤ (1 / 2 : ℝ) * (Complex.log (Real.pi : ℂ)).re :=
    mul_nonneg (by norm_num) hπ
  -- The internal `log` bound (Phase 197's `hCL2` with `log²` removed).
  have hBlog : ‖a‖ + 2 + (1 / 2) * Cd * Real.log (|t| + 2)
      ≤ (‖a‖ + 2 + Cd) * Real.log (|t| + 2) := by
    have h1 : ‖a‖ ≤ ‖a‖ * Real.log (|t| + 2) := by
      calc ‖a‖ = ‖a‖ * 1 := (mul_one _).symm
        _ ≤ ‖a‖ * Real.log (|t| + 2) :=
            mul_le_mul_of_nonneg_left hL (norm_nonneg a)
    have h2 : (2 : ℝ) ≤ 2 * Real.log (|t| + 2) := by linarith
    have h3 : (1 / 2) * Cd * Real.log (|t| + 2)
        ≤ Cd * Real.log (|t| + 2) := by
      have h5 : (0 : ℝ) ≤ Cd * Real.log (|t| + 2) := mul_nonneg hCd0 hL0
      nlinarith
    have heq : (‖a‖ + 2 + Cd) * Real.log (|t| + 2)
        = ‖a‖ * Real.log (|t| + 2) + 2 * Real.log (|t| + 2)
          + Cd * Real.log (|t| + 2) := by ring
    rw [heq]
    linarith
  have hgoal : -((‖a‖ + 2 + Cd) * Real.log (|t| + 2))
      ≤ (logDeriv riemannZeta s).re := by
    rw [hdecomp]
    nlinarith [hrest, ha, hzInv, hz1Inv, hψre, hπ2, hBlog]
  rw [logDeriv_apply] at hgoal
  rw [Complex.neg_re]
  linarith

/-! ## 3. The restricted quantifier the assembly consumes, with `1 ≤ σ` -/

/-- **The restricted principal-part input, with the `1 ≤ σ` fix (Phase 219).**
`PrincipalPartAt185` (`Phase185SharpAssembly.lean:174–180`) with the
hypothesis `1 ≤ σ` added: the Phase 196 argument (dropping the other zero
summands as nonnegative) is valid only for `σ ≥ 1`, and the assembly only
ever evaluates at `σ = 1 + δ/L > 1`. -/
def PrincipalPartAt219 (K : ℝ) : Prop :=
  ∀ (β t σ : ℝ), 2 ≤ |t| →
    riemannZeta ((β : ℂ) + Complex.I * (t : ℂ)) = 0 → β < 1 → β < σ →
    1 ≤ σ → σ ≤ 2 → σ - 1 ≤ 1 / (2 * Real.log (|t| + 2)) →
    (deriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))
      / riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))).re
      ≥ 1 / (σ - β) - K * Real.log (|t| + 2)

/-- `ZeroPrincipalPartLog219 K` gives `PrincipalPartAt219 K` (the
`σ - 1 ≤ 1/(2·log)` hypothesis is simply not needed). -/
theorem principalPartAt219_of_log219 {K : ℝ} (h : ZeroPrincipalPartLog219 K) :
    PrincipalPartAt219 K :=
  fun β t σ ht hz hβ hβσ hσ1 hσ2 _ => h β t σ ht hz hβ hβσ hσ1 hσ2

/-! ## 4. Sharp assembly at `PrincipalPartAt219` -/

/-- **Sharp zero-free region (Phase 219 assembly).** Assume
`PrincipalPartAt219 K`, `ReLogDerivBound183 B` (the separate third-slot
input — see the header: the `K·log` principal part alone does not close
the 3-4-1 assembly), and the unconditional `σ`-term bound with constant
`C₁`. Then `ζ(s) ≠ 0` for `|Im s| ≥ 2` and
`Re s ≥ 1 - delta177 C₁ K B / (6·log(|Im s|+2))`. The proof is Phase 185's
`riemannZeta_ne_zero_of_principalPartAt185` with the `1 ≤ σ` available at
the single evaluation point `σ = 1 + δ/L`. -/
theorem riemannZeta_ne_zero_of_principalPartAt219
    {B K C₁ : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) (hC₁ : 0 ≤ C₁)
    (hZ : PrincipalPartAt219 K) (hRT : ReLogDerivBound183 B)
    (hClog : ∀ σ : ℝ, 1 < σ → σ ≤ 3 / 2 →
      (-(deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ))).re ≤ 1 / (σ - 1) + C₁)
    {s : ℂ} (ht : 2 ≤ |s.im|)
    (hreg : 1 - delta177 C₁ K B / 6 / Real.log (|s.im| + 2) ≤ s.re) :
    riemannZeta s ≠ 0 := by
  rcases lt_or_ge s.re 1 with hlt | hge
  · intro hz
    set β : ℝ := s.re with hβdef
    set t : ℝ := s.im with htdef
    set L : ℝ := Real.log (|t| + 2) with hLdef
    have hβlt : β < 1 := by rw [hβdef]; exact hlt
    have ht' : 2 ≤ |t| := by rw [htdef]; exact ht
    have hL1 : 1 < L := by
      rw [hLdef]
      rw [Real.lt_log_iff_exp_lt (by linarith [ht'] : (0 : ℝ) < |t| + 2)]
      have h1 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
      linarith
    have hLpos : (0 : ℝ) < L := by linarith
    set δ : ℝ := delta177 C₁ K B with hδdef
    have hδpos : 0 < δ := delta177_pos hC₁ hK hB
    have hδhalf : δ ≤ 1 / 2 := delta177_le_half C₁ K B
    have hδ27 : (3 * C₁ + 4 * K + 2 * B) * δ < 3 / 7 := delta177_mul_lt hC₁ hK hB
    set σ : ℝ := 1 + δ / L with hσdef
    have hσ1 : 1 < σ := by
      have : 0 < δ / L := div_pos hδpos hLpos
      rw [hσdef]; linarith
    have hσ32 : σ ≤ 3 / 2 := by
      have hdiv : δ / L ≤ 1 / 2 := by
        rw [div_le_iff₀ hLpos]
        nlinarith [hδhalf, hL1.le]
      rw [hσdef]; linarith
    have hσ2 : σ ≤ 2 := by linarith
    have hη : 0 ≤ 1 - β := by linarith
    have hreg' : 1 - δ / (6 * L) ≤ β := by
      have e : δ / 6 / Real.log (|s.im| + 2) = δ / (6 * L) := by
        rw [hLdef, htdef]
        field_simp
      rw [hδdef] at hreg
      rwa [e] at hreg
    have hηsmall : 1 - β ≤ δ / (6 * L) := by linarith
    have hδ₁ : 0 ≤ (1 - β) * L := mul_nonneg hη hLpos.le
    have h6 : 6 * ((1 - β) * L) ≤ δ := by
      have h := mul_le_mul_of_nonneg_right hηsmall hLpos.le
      have e : δ / (6 * L) * L = δ / 6 := by field_simp
      rw [e] at h
      nlinarith
    have hs_eq : s = (β : ℂ) + Complex.I * (t : ℂ) := by
      rw [hβdef, htdef, mul_comm Complex.I (((s.im : ℝ)) : ℂ)]
      exact (Complex.re_add_im s).symm
    have hzβ : riemannZeta ((β : ℂ) + Complex.I * (t : ℂ)) = 0 := by
      rw [← hs_eq]; exact hz
    have hβσ : β < σ := by rw [hσdef]; linarith
    have hadd := additive_three_four_one hσ1 t
    have hA' : (-(deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ))).re
        ≤ 1 / (σ - 1) + C₁ := hClog σ hσ1 hσ32
    have hσm1 : σ - 1 = δ / L := by rw [hσdef]; ring
    have hB' : (-(deriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))
          / riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ)))).re
        ≤ -(1 / (σ - β)) + K * L := by
      have hZ' := hZ β t σ ht' hzβ hβlt hβσ hσ1.le hσ2 (by
        rw [hσm1, ← hLdef]
        have h2 : δ / L ≤ (1 / 2) / L := by gcongr
        have h3 : (1 : ℝ) / 2 / L = 1 / (2 * L) := by ring
        linarith)
      rw [← hLdef] at hZ'
      have h1 : -(deriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))
          / riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))).re
          ≤ -(1 / (σ - β) - K * L) := by linarith
      have h2 : -(1 / (σ - β) - K * L) = -(1 / (σ - β)) + K * L := by ring
      rw [Complex.neg_re]
      linarith
    have hC' : (-(deriv riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))
          / riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ)))).re ≤ B * L := by
      have h := hRT σ t hσ1 hσ2 ht'
      rwa [← hLdef] at h
    have hcomb : 4 * (1 / (σ - β)) ≤ 3 * (1 / (σ - 1) + C₁)
        + 4 * (K * L) + B * L := by
      nlinarith [hadd, hA', hB', hC']
    have hσmβ : σ - β = (δ + (1 - β) * L) / L := by
      rw [hσdef]; field_simp; ring
    have hCL : (3 * C₁ + 4 * K * L + B * L) * δ < (3 / 7) * L := by
      have h1 : (3 * C₁ + 4 * K * L + B * L) * δ
          ≤ ((3 * C₁ + 4 * K + 2 * B) * δ) * L := by
        nlinarith [hL1.le, mul_nonneg hC₁ hδpos.le, mul_nonneg hK hδpos.le,
          mul_nonneg hB hδpos.le]
      have h2 : ((3 * C₁ + 4 * K + 2 * B) * δ) * L < (3 / 7) * L :=
        mul_lt_mul_of_pos_right hδ27 hLpos
      linarith
    have hfinal : 4 * L / (δ + (1 - β) * L)
        ≤ 3 * L / δ + (3 * C₁ + 4 * K * L + B * L) := by
      have h2 : 4 * (1 / (σ - β))
          ≤ 3 * (1 / (σ - 1)) + (3 * C₁ + 4 * K * L + B * L) := by
        linarith [hcomb]
      rw [hσm1, hσmβ] at h2
      have e1 : (1 : ℝ) / ((δ + (1 - β) * L) / L) = L / (δ + (1 - β) * L) := by
        field_simp
      have e2 : (1 : ℝ) / (δ / L) = L / δ := by field_simp
      rw [e1, e2] at h2
      calc 4 * L / (δ + (1 - β) * L) = 4 * (L / (δ + (1 - β) * L)) := by ring
        _ ≤ 3 * (L / δ) + (3 * C₁ + 4 * K * L + B * L) := h2
        _ = 3 * L / δ + (3 * C₁ + 4 * K * L + B * L) := by ring
    exact four_div_lt_three_div_add hδpos hδ₁ h6 hL1.le hCL hfinal
  · exact riemannZeta_ne_zero_of_one_le_re hge

/-- **Sharp width from `PrincipalPartAt219` with the third-slot input named**
(tier A assembly, conditional form): with `ReLogDerivBound183 B` there is
`c₂ > 0` with the exact Phase 178 quantifiers `SharpWidth173 c₂`. The
remaining named input is exactly `ReLogDerivBound183 B`. -/
theorem exists_sharpWidth219_of_principalPart219 {K B : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hRT : ReLogDerivBound183 B) (hZ : PrincipalPartAt219 K) :
    ∃ c2 : ℝ, 0 < c2 ∧ SharpWidth173 c2 := by
  obtain ⟨C₁, hC₁, hClog⟩ := exists_neg_logDeriv_zeta_le
  have hδpos : 0 < delta177 C₁ K B := delta177_pos hC₁ hK hB
  refine ⟨delta177 C₁ K B / 6, div_pos hδpos (by norm_num),
    div_pos hδpos (by norm_num), ?_⟩
  intro s ht hreg
  exact riemannZeta_ne_zero_of_principalPartAt219 hB hK hC₁ hZ hRT hClog ht hreg

/-- **Unconditional sharp width (Phase 219 headline, tier A):** there is
`c₂ > 0` with `SharpWidth173 c₂`, i.e. `ζ s ≠ 0` for `|Im s| ≥ 2` and
`Re s ≥ 1 - c₂/log(|Im s|+2)`. Both `O(log)` inputs are proved above by
removing the final `log ≤ log²` relaxations in Phase 196 (principal part)
and Phase 197 (third slot); no named hypothesis remains. -/
theorem exists_sharpWidth173_unconditional219 :
    ∃ c2 : ℝ, 0 < c2 ∧ SharpWidth173 c2 := by
  obtain ⟨K, hK0, hK⟩ := exists_zeroPrincipalPartLog219
  obtain ⟨B, hB0, hB⟩ := exists_reLogDerivBound183_219
  exact exists_sharpWidth219_of_principalPart219 hB0 hK0 hB
    (principalPartAt219_of_log219 hK)

end

end ProofGen.Erdos479
