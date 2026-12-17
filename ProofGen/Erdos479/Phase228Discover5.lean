module

public import ProofGen.Erdos479.Phase219LogPrincipal
public import ProofGen.Erdos479.Phase78Nonvanishing
public import ProofGen.Erdos479.Phase79Continuation
public import ProofGen.Erdos479.Phase221DedekindRate
public import ProofGen.Erdos479.Phase222Dedekind

/-!
# Erdős Problem 479: Phase 228 (discovery 5) — replaying the Phase 219 sharp-width proof for `ζ_K`:
# the Dedekind 3-4-1 inequality (Tier A) and the exact replay plan

## What Phase 219 actually consumes (Riemann `ζ`)

`exists_sharpWidth173_unconditional219` (`Phase219LogPrincipal.lean:650`) is
assembled from exactly these inputs:

| # | Input for `ζ` | Tree location |
|---|---|---|
| Z1 | Jensen zero count `N(T) ≪ T log T` for the entire `Ξ` (`riemannXi181`) | `Phase181ZeroCount.lean:119` (`exists_sum_divisor_riemannXi181_le`, via Mathlib `AnalyticOnNhd.sum_divisor_le`) |
| Z2 | Hadamard product with affine exponential factor `Ξ = e^{az+b}·P_w` | `Phase194XiAffine.lean:687` (`exists_affine_exp_mul_riemannProductWeighted194`), built from Phase 192 factorisation + Phase 193 order bound |
| Z3 | Partial fractions `ζ'/ζ = a + Σ_ρ w(ρ)(1/(z-ρ)+1/ρ) - 1/z - 1/(z-1) - (1/2)ψ(z/2) + (1/2)log π` | `Phase195ZetaLogDeriv.lean:194` (`logDeriv_riemannZeta_eq195`), principal-term form `:334`, summability `:277` |
| Z4 | Principal part at a zero, `K·log` error, `σ ∈ [1,2]` | `Phase219LogPrincipal.lean:112` (`exists_zeroPrincipalPartLog219`, Phase 196 proof with the `log²` step removed) |
| Z5 | Third slot `Re(-ζ'/ζ)(σ+2it) ≤ B·log(|t|+2)` | `Phase219LogPrincipal.lean:339` (`exists_reLogDerivBound183_219`, Phase 197 proof) |
| Z6 | `σ`-term `-ζ'/ζ(σ) ≤ 1/(σ-1) + C₁` on `(1,3/2]` | `Phase177SharpWidth.lean:322` (`exists_neg_logDeriv_zeta_le`, compactness of `ζ₁'/ζ₁`) |
| Z7 | Additive (log-derivative) 3-4-1 | `Phase177SharpWidth.lean:207` (`additive_three_four_one`) |
| Z8 | Assembly + arithmetic (`delta177`, `four_div_lt_three_div_add`) | `Phase219LogPrincipal.lean:524,635` (Phase 185/177 arithmetic) |

The Perron/`ψ` continuation (Phases 178–179/199–200) is *downstream* of
`SharpWidth173`, not an input to Phase 219.

## Status of Z1–Z8 for a Dedekind zeta `ζ_K` (`K` any number field)

| # | Needed for `ζ_K` | Status in tree |
|---|---|---|
| K1 | Completed `Ξ_K` entire + functional equation (gamma factors `Γ_ℝ^{r₁}Γ_ℂ^{r₂}`, conductor `√|discr K|`) | **ABSENT.** No `completedDedekindZeta` in Mathlib or tree; audit `Phase223UniformDedekind.lean:140-156` (§5, items (1)–(4)). What exists is only the one-sided continuation `zetaExtension K κ` to `Re s > θ_K = 1-1/d_K` (`Phase79Continuation.lean:320,423`), from ideal counting (`Phase90IdealCounting.lean:363`, proved per field with existential `κ_K, C_K`). |
| K2 | Jensen zero count `N_K(T) ≪ T log(|discr K|·T^{d_K})` for `Ξ_K` | **ABSENT.** Phase 181 is `riemannXi181` only; `Phase223UniformDedekind.lean:147-153` records no zero-density/count for `ζ_K`. A count via Jensen would first need K1 (entire `Ξ_K` of order 1 + growth on circles). |
| K3 | Hadamard product for `Ξ_K` with affine exponential factor | **ABSENT** (same audit, `:144-145,152-153`). No Hadamard factorisation for any zeta function in Mathlib. |
| K4 | Partial fractions for `ζ_K'/ζ_K` over its zeros (analogue of Z3, with `r₁,r₂` gamma/digamma terms) | **ABSENT**: depends on K1–K3. (The *Dirichlet-series* identity `LSeries Λ_K = -ζ_K'/ζ_K` on `Re s > 1` does exist: `Phase77WienerIkehara.lean:971`, `zetaKLogDerivHyp_proved` — but that is the Euler-product identity on `Re s > 1`, not a zero-side partial-fraction decomposition.) |
| K5 | Principal part at a zero of the *continued* `ζ_K`, `K·log` error | **ABSENT**: depends on K4. Named here as `ZeroPrincipalPart228` (§3, Tier B). |
| K6 | Third slot for `ζ_K` | **ABSENT**: depends on K4. Named here as `ThirdSlot228` (§3, Tier B). |
| K7 | `σ`-term `-ζ_K'/ζ_K(σ) ≤ 1/(σ-1) + C₁(K)` on `(1,3/2]` | **PROVED HERE (§4, Tier A, per field):** `exists_sigmaTerm228`. The Riemann proof (Z6) replays with `ζ₁` replaced by the Phase 79 extension `H_K = zetaExtension K κ` (holomorphic on `Re s > θ_K`, `H_K(1)=κ≠0`, `H_K(σ)=(σ-1)ζ_K(σ)≠0` for `σ>1`), giving per-field `C₁(K)` by compactness on `[1,3/2]` (counting constants from `idealCountingHyp_proved`, Phase 90). No `ℓ`-uniform constant is claimed (`κ_K, C_K` are existential). |
| K8 | Additive 3-4-1 for `ζ_K` (log-derivative form, the form Z7/Phase 219 consumes) | **PROVED HERE (§2, Tier A):** `additive_three_four_one_dedekind228`. Ingredients all in tree: `zetaKLogDerivHyp_proved` (`Phase77WienerIkehara.lean:971`), `lseriesSummable_LambdaK` (`:795`), `LambdaK_nonneg` (`:64`), and the trig kernel `three_four_one_trig_nonneg` (`Phase177SharpWidth.lean:137`). |
| K8′ | Log/multiplicative 3-4-1 for `ζ_K`: `3·log‖ζ_K(σ)‖ + 4·log‖ζ_K(σ+it)‖ + log‖ζ_K(σ+2it)‖ ≥ 0` | **Already in tree** (Phase 78): `three_four_one_re_nonneg` (`Phase78Nonvanishing.lean:163`, for `Re LSeries (Λ_K/log)`) and product form `norm_dedekindZeta_product_ge_one` (`:218`). Restated here in `Complex.log`/`Real.log‖·‖` form as `three_four_one_log_dedekind228` (§2) for direct comparison with the task statement. **Warning:** K8′ alone only gives the weak `|t|^{-C}` width (Phase 177 header, lines 94–99); the sharp `1/log` assembly needs K8. |
| K9 | Assembly arithmetic (`delta177` etc.) | **PROVED HERE (§5, Tier B conditional):** `zetaExtension_ne_zero_of_principal_third228` + existential form `exists_sharpWidth_dedekind228_of_principal_third` — the Phase 219 arithmetic (`Phase219LogPrincipal.lean:524-629`) replayed verbatim, with K7/K8 supplied by §4/§2 and K5/K6 as the only named hypotheses. Conclusion is about `zetaExtension K κ` (see K10). |
| K10 | Statement integrity for the conclusion | **Caveat:** Mathlib's `NumberField.dedekindZeta K` is the `LSeries` of ideal counts, junk (`0`) outside `Re s > 1`. A `ζ_K` sharp-width statement must be about the continued function (`zetaExtension K κ`, or a future completed `Ξ_K`), *not* about `dedekindZeta K s ≠ 0` in the strip. All §2 identities are on `Re s > 1`, where the two agree (up to the factor `s-1`). |

## Exact replay plan (in dependency order)

1. **K1** Define `completedDedekindZeta K` (`Γ_ℝ^{r₁}Γ_ℂ^{r₂}·|discr|^{s/2}·ζ_K^{cont}(s)`),
   prove entireness (up to the trivial zeros / pole bookkeeping) and the functional
   equation `s ↔ 1-s`. *Absent; this is the foundational gap.* The Phase 79
   `zetaExtension` is the only continuation available and has no reflection.
2. **K2** Growth of `Ξ_K` on circles (`exp(O(r log r))` with `discr`-explicit
   constants) + Jensen (`AnalyticOnNhd.sum_divisor_le`, as in Phase 181) ⇒
   `N_K(T) ≪ T·log(|discr K|·T^{d_K})`.
3. **K3** Hadamard for order-1 `Ξ_K`: canonical product over nontrivial zeros
   (weighted as in Phase 191) times `exp(affine)`, via the Phase 192/193/194
   route (order bound from K2 + product lower bound on good circles).
4. **K4** Partial fractions: differentiate `log Ξ_K` and peel off the gamma
   factors (digamma terms with multiplicities `r₁, r₂`) and the pole at `s=1`
   (residue `κ_K`, term `1/(s-1)`), exactly as `Phase195ZetaLogDeriv.lean:194`
   does for `r₁=1, r₂=0`.
5. **K5** Principal part: isolate the zero `ρ₀=β+it`, drop the other zero
   summands as nonnegative for `σ ≥ 1` (same computation as
   `Phase219LogPrincipal.lean:177-225`, using `0 < Re ρ < 1` for nontrivial
   zeros — which for `ζ_K` comes from K1's functional equation + Euler product
   on `Re s > 1` + `dedekindZeta_ne_zero_of_one_lt_re`), bound the digamma
   terms by `O(log(|t|+2))` (`Phase185DigammaLog`-type input, generalised to
   `r₁, r₂` factors).
6. **K6** Third slot: same K4 identity at `σ+2it`, all zero summands
   nonnegative (Phase 219, lines 377–389 pattern).
7. **K7** `σ`-term per field from `zetaExtension` + compactness: **done here**
   (§4, `exists_sigmaTerm228`). Uniformity in `ℓ` for `K = ℚ(ζ_ℓ)`/`M4 ℓ k`
   is a separate, harder input (Phase 222 `UniformZetaInputs222D`, Phase 223
   §1–3: `κ_ℓ ≤ ℓ^P` is doubtful/not in tree).
8. **K8** 3-4-1: **done here** on `Re s > 1` (additive form, §2). No FE or
   continuation is needed because all three points have `Re = σ > 1`.
9. **K9** Assembly: **done here conditionally** (§5): K8+K7 substituted into
   the Phase 219 arithmetic (`delta177`, `four_div_lt_three_div_add`) ⇒ no
   zeros of the *continued* `ζ_K` for `|Im s| ≥ 2`,
   `Re s ≥ 1 - c_K/log(|Im s|+2)`, with `c_K > 0` per field, *assuming*
   K5+K6 (uniformity in `K` again needs K7-uniform).
10. **Downstream (not needed for the width):** a `ζ_K` Perron rectangle
    analogue of Phases 178–179 for `ψ_K` rates. The tree's Perron machinery is
    `riemannZeta`-specific (`perronIntegrand178`); for `ζ_K` only qualitative
    PIT exists (`Phase77WienerIkehara.lean` Wiener–Ikehara assembly).

**Conclusion (Tier C):** the sharp-width proof does *not* replay today for
`ζ_K`: steps K1–K6 are absent and are the exact blockers. Steps K7, K8 (both
forms) and K9-conditional are proved here; K5/K6 remain the sole named
hypotheses in the §5 assembly. For the abelian fields `K = ℚ(ζ_ℓ)` resp.
`ℚ(ω)` nothing extra is needed for K8 (it is proved for every number field,
§2 corollaries); K1–K6 for cyclotomic fields could alternatively be routed
through Artin `L`-functions (`ζ_K = ∏_χ L(s,χ)`), but no such factorisation
with `Ξ`-level analytic control is in tree either — Phase 226 proves only the
`Re s > 1` factorisation `ζ_{ℚ(ω)} = ζ·L(χ₃)`
(`dedekindZeta_three_factorization226` at `Phase226HeckeRate.lean:622`).

## Tiers

* **Tier A (proved here):** §2 — term real-part formula, per-term 3-4-1,
  additive log-derivative 3-4-1 for `zeta_K` (`additive_three_four_one_dedekind228`,
  general number field + cyclotomic corollaries), and the log form
  (`three_four_one_log_dedekind228`, re-derived from Phase 78); §4 — per-field
  `σ`-term bound (`exists_sigmaTerm228`, replay step K7).
* **Tier B (named, open):** §3 — `ZeroPrincipalPart228`, `ThirdSlot228`
  (the exact missing K5/K6 inputs); §5 — conditional sharp assembly
  (`exists_sharpWidth_dedekind228_of_principal_third`) from K5+K6, with
  K7/K8/K9-arithmetic discharged.
* **Tier C (analysis):** the replay plan above.

No `sorry`/`admit`/`native_decide`/custom axiom is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter
open scoped NumberField Topology

variable (K : Type*) [Field K] [NumberField K]

/-! ## 1. The `Λ_K` Dirichlet-series term (analogue of Phase 78 `term_LambdaKOverLog_re`) -/

/-- Real part of the `n`-th term of `LSeries Λ_K` at `s`, for `n ≥ 2`:
`(Λ_K n) · n^{-Re s} · cos((Im s)·log n)` (Phase 228). This is
`term_LambdaKOverLog_re` (`Phase78Nonvanishing.lean:83`) without the `1/log`
factor, i.e. with `Λ_K` in place of `Λ_K/log`. -/
theorem term_LambdaK_re228 {n : ℕ} (hn : 2 ≤ n) (s : ℂ) :
    (LSeries.term (fun m : ℕ => ((LambdaK K m : ℝ) : ℂ)) s n).re =
      (LambdaK K n) * ((n : ℝ) ^ (-s.re)) *
        Real.cos (s.im * Real.log (n : ℝ)) := by
  have hn0 : n ≠ 0 := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ)) : ℂ) := by
    rw [show ((n : ℕ) : ℂ) = (((n : ℕ) : ℝ) : ℂ) by norm_cast,
      ← Complex.ofReal_log (show (0 : ℝ) ≤ (n : ℝ) by positivity)]
  have h1 : ((n : ℂ) ^ (-s)) =
      Complex.exp (((Real.log (n : ℝ)) : ℂ) * (-s)) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn0), hlog]
  rw [LSeries.term_of_ne_zero hn0, div_eq_mul_inv,
    ← Complex.cpow_neg, h1]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [Complex.exp_re]
  have hre : (((Real.log (n : ℝ)) : ℂ) * (-s)).re = Real.log (n : ℝ) * (-s.re) := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      Complex.neg_im, zero_mul, sub_zero]
  have him : (((Real.log (n : ℝ)) : ℂ) * (-s)).im = -(Real.log (n : ℝ) * s.im) := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      Complex.neg_im, zero_mul, add_zero]
    ring
  rw [hre, him, Real.cos_neg, Real.rpow_def_of_pos hnR, mul_comm s.im (Real.log (n : ℝ))]
  ring

/-- Per-term 3-4-1 inequality for `Λ_K` (Phase 228): the combined real part is
`Λ_K(n)·n^{-σ}·(3 + 4cos θ + cos 2θ) ≥ 0`, with `Λ_K(n) ≥ 0`
(`LambdaK_nonneg`, `Phase77WienerIkehara.lean:64`) and
`3 + 4cos θ + cos 2θ = 2(1+cos θ)² ≥ 0` (`three_four_one_trig_nonneg`,
`Phase177SharpWidth.lean:137`). The `n = 0, 1` terms vanish
(`LambdaK_zero`, `LambdaK_one`). -/
theorem three_four_one_term_LambdaK228 {σ t : ℝ} (n : ℕ) :
    0 ≤ 3 * (LSeries.term (fun m : ℕ => ((LambdaK K m : ℝ) : ℂ)) (σ : ℂ) n).re +
      4 * (LSeries.term (fun m : ℕ => ((LambdaK K m : ℝ) : ℂ))
          ((σ : ℂ) + (t : ℂ) * Complex.I) n).re +
      (LSeries.term (fun m : ℕ => ((LambdaK K m : ℝ) : ℂ))
        ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) n).re := by
  by_cases hn2 : 2 ≤ n
  · have hA : 0 ≤ (LambdaK K n) * ((n : ℝ) ^ (-σ)) :=
      mul_nonneg (LambdaK_nonneg K n) (Real.rpow_nonneg (by positivity) _)
    have hre0 : ((σ : ℂ)).re = σ := Complex.ofReal_re σ
    have hre1 : (((σ : ℂ) + (t : ℂ) * Complex.I)).re = σ := by simp
    have hre2 : (((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re = σ := by simp
    have him0 : ((σ : ℂ)).im = 0 := Complex.ofReal_im σ
    have him1 : (((σ : ℂ) + (t : ℂ) * Complex.I)).im = t := by simp
    have him2 : (((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).im = 2 * t := by simp
    rw [term_LambdaK_re228 K hn2 (σ : ℂ),
      term_LambdaK_re228 K hn2 ((σ : ℂ) + (t : ℂ) * Complex.I),
      term_LambdaK_re228 K hn2 ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I),
      hre0, hre1, hre2, him0, him1, him2, zero_mul, Real.cos_zero]
    have htrig : 0 ≤ 3 + 4 * Real.cos (t * Real.log (n : ℝ)) +
        Real.cos (2 * t * Real.log (n : ℝ)) := by
      have h := three_four_one_trig_nonneg (t * Real.log (n : ℝ))
      have harg : 2 * t * Real.log (n : ℝ) = 2 * (t * Real.log (n : ℝ)) := by ring
      rwa [harg]
    have heq : 3 * ((LambdaK K n) * ((n : ℝ) ^ (-σ)) * 1) +
        4 * ((LambdaK K n) * ((n : ℝ) ^ (-σ)) *
          Real.cos (t * Real.log (n : ℝ))) +
        ((LambdaK K n) * ((n : ℝ) ^ (-σ)) *
          Real.cos (2 * t * Real.log (n : ℝ))) =
        ((LambdaK K n) * ((n : ℝ) ^ (-σ))) *
          (3 + 4 * Real.cos (t * Real.log (n : ℝ)) +
            Real.cos (2 * t * Real.log (n : ℝ))) := by ring
    rw [heq]
    exact mul_nonneg hA htrig
  · have hn01 : n = 0 ∨ n = 1 := by omega
    rcases hn01 with rfl | rfl
    · simp
    · have hf1 : ((LambdaK K 1 : ℝ) : ℂ) = 0 := by simp [LambdaK_one K]
      simp [hf1]

/-! ## 2. The Dedekind 3-4-1 inequalities (Tier A) -/

/-- **Additive (log-derivative) 3-4-1 for `ζ_K` (Phase 228, Tier A):** for
`σ > 1` and real `t`,
`0 ≤ 3·Re(-ζ_K'/ζ_K)(σ) + 4·Re(-ζ_K'/ζ_K)(σ+it) + Re(-ζ_K'/ζ_K)(σ+2it)`,
where `ζ_K = NumberField.dedekindZeta K` (on `Re s > 1` this is the ordinary
Dirichlet series; all three points satisfy `Re = σ > 1`).

This is the exact analogue of `additive_three_four_one`
(`Phase177SharpWidth.lean:207`, for `riemannZeta`) and is the form the
Phase 219 sharp assembly consumes. Proof: the logarithmic-derivative
identity `LSeries Λ_K = -ζ_K'/ζ_K` on `Re s > 1`
(`zetaKLogDerivHyp_proved`, `Phase77WienerIkehara.lean:971`), termwise
nonnegativity (`three_four_one_term_LambdaK228` above), and absolute
convergence (`lseriesSummable_LambdaK`, `Phase77WienerIkehara.lean:795`). -/
theorem additive_three_four_one_dedekind228 {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-(deriv (NumberField.dedekindZeta K) (σ : ℂ) /
          NumberField.dedekindZeta K (σ : ℂ))).re
      + 4 * (-(deriv (NumberField.dedekindZeta K)
          ((σ : ℂ) + (t : ℂ) * Complex.I) /
          NumberField.dedekindZeta K
          ((σ : ℂ) + (t : ℂ) * Complex.I))).re
      + (-(deriv (NumberField.dedekindZeta K)
          ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) /
          NumberField.dedekindZeta K
          ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I))).re := by
  have hs0 : 1 < ((σ : ℂ)).re := by simpa using hσ
  have hs1 : 1 < (((σ : ℂ) + (t : ℂ) * Complex.I)).re := by
    have hre1 : (((σ : ℂ) + (t : ℂ) * Complex.I)).re = σ := by simp
    rw [hre1]; exact hσ
  have hs2 : 1 < (((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re := by
    have hre2 : (((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re = σ := by simp
    rw [hre2]; exact hσ
  have hlog0 : LSeries (fun n : ℕ => ((LambdaK K n : ℝ) : ℂ)) (σ : ℂ) =
      -deriv (NumberField.dedekindZeta K) (σ : ℂ) /
        NumberField.dedekindZeta K (σ : ℂ) :=
    zetaKLogDerivHyp_proved K (σ : ℂ) hs0
  have hlog1 : LSeries (fun n : ℕ => ((LambdaK K n : ℝ) : ℂ))
        ((σ : ℂ) + (t : ℂ) * Complex.I) =
      -deriv (NumberField.dedekindZeta K)
        ((σ : ℂ) + (t : ℂ) * Complex.I) /
        NumberField.dedekindZeta K ((σ : ℂ) + (t : ℂ) * Complex.I) :=
    zetaKLogDerivHyp_proved K _ hs1
  have hlog2 : LSeries (fun n : ℕ => ((LambdaK K n : ℝ) : ℂ))
        ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) =
      -deriv (NumberField.dedekindZeta K)
        ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) /
        NumberField.dedekindZeta K ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) :=
    zetaKLogDerivHyp_proved K _ hs2
  simp only [← neg_div]
  rw [← hlog0, ← hlog1, ← hlog2]
  have hsum0 := lseriesSummable_LambdaK K hs0
  have hsum1 := lseriesSummable_LambdaK K hs1
  have hsum2 := lseriesSummable_LambdaK K hs2
  have hre0 : Summable (fun n : ℕ =>
      (LSeries.term (fun m : ℕ => ((LambdaK K m : ℝ) : ℂ)) (σ : ℂ) n).re) :=
    (Complex.hasSum_re hsum0.hasSum).summable
  have hre1 : Summable (fun n : ℕ =>
      (LSeries.term (fun m : ℕ => ((LambdaK K m : ℝ) : ℂ))
        ((σ : ℂ) + (t : ℂ) * Complex.I) n).re) :=
    (Complex.hasSum_re hsum1.hasSum).summable
  have hre2 : Summable (fun n : ℕ =>
      (LSeries.term (fun m : ℕ => ((LambdaK K m : ℝ) : ℂ))
        ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) n).re) :=
    (Complex.hasSum_re hsum2.hasSum).summable
  have hcomb : 3 * (LSeries (fun n : ℕ => ((LambdaK K n : ℝ) : ℂ)) (σ : ℂ)).re +
        4 * (LSeries (fun n : ℕ => ((LambdaK K n : ℝ) : ℂ))
          ((σ : ℂ) + (t : ℂ) * Complex.I)).re +
        (LSeries (fun n : ℕ => ((LambdaK K n : ℝ) : ℂ))
          ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re =
      ∑' n : ℕ, (3 * (LSeries.term (fun m : ℕ => ((LambdaK K m : ℝ) : ℂ)) (σ : ℂ) n).re +
        4 * (LSeries.term (fun m : ℕ => ((LambdaK K m : ℝ) : ℂ))
          ((σ : ℂ) + (t : ℂ) * Complex.I) n).re +
        (LSeries.term (fun m : ℕ => ((LambdaK K m : ℝ) : ℂ))
          ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) n).re) := by
    have e0 : (LSeries (fun n : ℕ => ((LambdaK K n : ℝ) : ℂ)) (σ : ℂ)).re =
        ∑' n : ℕ, (LSeries.term (fun m : ℕ => ((LambdaK K m : ℝ) : ℂ)) (σ : ℂ) n).re := by
      unfold LSeries
      exact Complex.re_tsum hsum0
    have e1 : (LSeries (fun n : ℕ => ((LambdaK K n : ℝ) : ℂ))
          ((σ : ℂ) + (t : ℂ) * Complex.I)).re =
        ∑' n : ℕ, (LSeries.term (fun m : ℕ => ((LambdaK K m : ℝ) : ℂ))
          ((σ : ℂ) + (t : ℂ) * Complex.I) n).re := by
      unfold LSeries
      exact Complex.re_tsum hsum1
    have e2 : (LSeries (fun n : ℕ => ((LambdaK K n : ℝ) : ℂ))
          ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re =
        ∑' n : ℕ, (LSeries.term (fun m : ℕ => ((LambdaK K m : ℝ) : ℂ))
          ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) n).re := by
      unfold LSeries
      exact Complex.re_tsum hsum2
    rw [e0, e1, e2, ← tsum_mul_left, ← tsum_mul_left,
      ← (hre0.mul_left 3).tsum_add (hre1.mul_left 4),
      ← ((hre0.mul_left 3).add (hre1.mul_left 4)).tsum_add hre2]
  rw [hcomb]
  exact tsum_nonneg fun n => three_four_one_term_LambdaK228 K n

/-- **Log form of 3-4-1 for `ζ_K` (Phase 228, Tier A restatement of Phase 78):**
for `σ > 1`,
`0 ≤ 3·log‖ζ_K(σ)‖ + 4·log‖ζ_K(σ+it)‖ + log‖ζ_K(σ+2it)‖`, i.e.
`3·Re(log ζ_K(σ)) + 4·Re(log ζ_K(σ+it)) + Re(log ζ_K(σ+2it)) ≥ 0` since
`(Complex.log z).re = Real.log ‖z‖` (`Complex.log_re`).

This is the inequality named in the Phase 228 task. It is *equivalent* to
Phase 78's product form `norm_dedekindZeta_product_ge_one`
(`Phase78Nonvanishing.lean:218`) on taking logarithms, and it follows here
from `three_four_one_re_nonneg` (`Phase78Nonvanishing.lean:163`, the
`Λ_K/log` series) via `ζ_K = exp(LSeries (Λ_K/log))`
(`exp_lseries_LambdaKOverLog_eq`, `Phase77WienerIkehara.lean:754`), so
`log‖ζ_K(s)‖ = Re LSeries (Λ_K/log) s`. Note again: this log form alone
does **not** give a `1/log` width (Phase 177 header); the additive form
`additive_three_four_one_dedekind228` above is the sharp one. -/
theorem three_four_one_log_dedekind228 {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (Complex.log (NumberField.dedekindZeta K (σ : ℂ))).re +
      4 * (Complex.log (NumberField.dedekindZeta K
          ((σ : ℂ) + (t : ℂ) * Complex.I))).re +
      (Complex.log (NumberField.dedekindZeta K
          ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I))).re := by
  have hs0 : 1 < ((σ : ℂ)).re := by simpa using hσ
  have hs1 : 1 < (((σ : ℂ) + (t : ℂ) * Complex.I)).re := by
    have hre1 : (((σ : ℂ) + (t : ℂ) * Complex.I)).re = σ := by simp
    rw [hre1]; exact hσ
  have hs2 : 1 < (((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re := by
    have hre2 : (((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re = σ := by simp
    rw [hre2]; exact hσ
  have e0 : (Complex.log (NumberField.dedekindZeta K (σ : ℂ))).re =
      (LSeries (LambdaKOverLog K) (σ : ℂ)).re := by
    rw [Complex.log_re, ← exp_lseries_LambdaKOverLog_eq K hs0, Complex.norm_exp,
      Real.log_exp]
  have e1 : (Complex.log (NumberField.dedekindZeta K
        ((σ : ℂ) + (t : ℂ) * Complex.I))).re =
      (LSeries (LambdaKOverLog K) ((σ : ℂ) + (t : ℂ) * Complex.I)).re := by
    rw [Complex.log_re, ← exp_lseries_LambdaKOverLog_eq K hs1, Complex.norm_exp,
      Real.log_exp]
  have e2 : (Complex.log (NumberField.dedekindZeta K
        ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I))).re =
      (LSeries (LambdaKOverLog K)
        ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re := by
    rw [Complex.log_re, ← exp_lseries_LambdaKOverLog_eq K hs2, Complex.norm_exp,
      Real.log_exp]
  rw [e0, e1, e2]
  exact three_four_one_re_nonneg K hσ (t := t)

/-- **Additive 3-4-1 for `ℚ(ω) = CyclotomicField 3 ℚ` (Phase 228 corollary):**
the Tier A inequality at `K₃`, the field of Phase 226's factorisation
`ζ_{K₃} = ζ·L(χ₃)` on `Re s > 1`. -/
theorem additive_three_four_one_three228 {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-(deriv (NumberField.dedekindZeta (CyclotomicField 3 ℚ)) (σ : ℂ) /
          NumberField.dedekindZeta (CyclotomicField 3 ℚ) (σ : ℂ))).re
      + 4 * (-(deriv (NumberField.dedekindZeta (CyclotomicField 3 ℚ))
          ((σ : ℂ) + (t : ℂ) * Complex.I) /
          NumberField.dedekindZeta (CyclotomicField 3 ℚ)
          ((σ : ℂ) + (t : ℂ) * Complex.I))).re
      + (-(deriv (NumberField.dedekindZeta (CyclotomicField 3 ℚ))
          ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) /
          NumberField.dedekindZeta (CyclotomicField 3 ℚ)
          ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I))).re :=
  additive_three_four_one_dedekind228 (CyclotomicField 3 ℚ) hσ t

/-- **Additive 3-4-1 for `ℚ(ζ_ℓ) = CyclotomicField ℓ ℚ` (Phase 228 corollary):**
for every `ℓ` (the instance is the cyclotomic number field). -/
theorem additive_three_four_one_cyclotomic228 (ℓ : ℕ) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-(deriv (NumberField.dedekindZeta (CyclotomicField ℓ ℚ)) (σ : ℂ) /
          NumberField.dedekindZeta (CyclotomicField ℓ ℚ) (σ : ℂ))).re
      + 4 * (-(deriv (NumberField.dedekindZeta (CyclotomicField ℓ ℚ))
          ((σ : ℂ) + (t : ℂ) * Complex.I) /
          NumberField.dedekindZeta (CyclotomicField ℓ ℚ)
          ((σ : ℂ) + (t : ℂ) * Complex.I))).re
      + (-(deriv (NumberField.dedekindZeta (CyclotomicField ℓ ℚ))
          ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) /
          NumberField.dedekindZeta (CyclotomicField ℓ ℚ)
          ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I))).re :=
  additive_three_four_one_dedekind228 (CyclotomicField ℓ ℚ) hσ t

/-! ## 3. Named missing inputs for the replay (Tier B, OPEN)

These are the exact K5/K6/K7-shaped statements the Phase 219 assembly would
consume for the *continued* `ζ_K`. The zero is a zero of `zetaExtension K κ`
(the Phase 79 continuation of `(s-1)ζ_K`), while the logarithmic derivative
is evaluated at `σ > 1`, where `dedekindZeta K` is the genuine Dirichlet
series (so `deriv (dedekindZeta K)` there agrees with the continuation).
No proof of either is claimed: K5/K6 need K1–K4 (completed `Ξ_K`, zero count,
Hadamard, partial fractions), all absent — see the header table. -/

/-- **Principal part for `ζ_K` (Phase 228; OPEN, named — replay step K5):**
at a zero `β+it` of the Phase 79 extension `zetaExtension K κ` with
`|t| ≥ 2`, `β < 1`, and `σ ∈ (1,2]` (note `1 < σ`, not `1 ≤ σ`: Mathlib's
`dedekindZeta` is an `LSeries`, differentiable only for `Re s > 1`),
`Re(ζ_K'/ζ_K)(σ+it) ≥ 1/(σ-β) - Kc·log(|t|+2)`. This is
`ZeroPrincipalPartLog219` (`Phase219LogPrincipal.lean:100`) with `ζ`
replaced by the continued `ζ_K`. -/
def ZeroPrincipalPart228 (κ Kc : ℝ) : Prop :=
  ∀ (β t σ : ℝ), 2 ≤ |t| →
    zetaExtension K κ ((β : ℂ) + (t : ℂ) * Complex.I) = 0 → β < 1 → β < σ →
    1 < σ → σ ≤ 2 →
    (deriv (NumberField.dedekindZeta K) ((σ : ℂ) + (t : ℂ) * Complex.I)
      / NumberField.dedekindZeta K ((σ : ℂ) + (t : ℂ) * Complex.I)).re
      ≥ 1 / (σ - β) - Kc * Real.log (|t| + 2)

/-- **Third slot for `ζ_K` (Phase 228; OPEN, named — replay step K6):**
`Re(-ζ_K'/ζ_K)(σ+2it) ≤ B·log(|t|+2)` for `1 < σ ≤ 2`, `|t| ≥ 2`. This is
`ReLogDerivBound183` (`Phase183ZeroPrincipal.lean:202`) for `ζ_K`. -/
def ThirdSlot228 (B : ℝ) : Prop :=
  ∀ (σ t : ℝ), 1 < σ → σ ≤ 2 → 2 ≤ |t| →
    (-(deriv (NumberField.dedekindZeta K)
        ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) /
        NumberField.dedekindZeta K
        ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I))).re
      ≤ B * Real.log (|t| + 2)

/-- **The `σ`-term shape for `ζ_K` (Phase 228; the assembly slot Z6/K7):**
there is `C₁ ≥ 0` (per field) with
`Re(-ζ_K'/ζ_K)(σ) ≤ 1/(σ-1) + C₁` for `1 < σ ≤ 3/2`. Existence per field is
proved in §4 (`exists_sigmaTerm228`, Phase 79 extension + compactness);
the shape is isolated here because the conditional assembly consumes it as
a hypothesis (exactly as Phase 219 consumes `hClog`). -/
def SigmaTerm228 : Prop :=
  ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 3 / 2 →
    (-(deriv (NumberField.dedekindZeta K) (σ : ℂ) /
      NumberField.dedekindZeta K (σ : ℂ))).re ≤ 1 / (σ - 1) + C₁

/-! ## 4. The `σ`-term for `ζ_K`, per field (Tier A, replay step K7)

The Riemann proof (`exists_neg_logDeriv_zeta_le`, Phase 177) writes
`ζ = (s-1)⁻¹·ζ₁` with `ζ₁` entire and nonvanishing on `[1,3/2]`, and bounds
`ζ₁'/ζ₁` by compactness. For `ζ_K` the same argument works with `ζ₁`
replaced by the Phase 79 extension `H_K = zetaExtension K κ` (from the
Phase 90 counting constants for this fixed `K`): `H_K` is holomorphic on
`Re s > θ_K`, `H_K(1) = κ ≠ 0`, and `H_K(σ) = (σ-1)ζ_K(σ) ≠ 0` for `σ > 1`,
so `H_K'/H_K` is continuous on the real interval `[1,3/2]` and bounded.
The constant is per-field (through `κ_K, C_K`); no uniformity in `K` is
claimed. -/

/-- **`σ`-term bound for `ζ_K` (Phase 228, Tier A, per field):**
`SigmaTerm228 K` holds for every number field `K`. -/
theorem exists_sigmaTerm228 : SigmaTerm228 K := by
  obtain ⟨κ, hκ, C, hC, hbound⟩ := idealCountingHyp_proved (K := K)
  set θ : ℝ := 1 - (Module.finrank ℚ K : ℝ)⁻¹ with hθdef
  have hdpos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast Module.finrank_pos
  have hθ : θ < 1 := by
    rw [hθdef]
    have := inv_pos.mpr hdpos
    linarith
  have hdiffU : DifferentiableOn ℂ (zetaExtension K κ) {s : ℂ | θ < s.re} :=
    fun s hs => (differentiableAt_zetaExtension K hC hbound hs).differentiableWithinAt
  have hopen : IsOpen {s : ℂ | θ < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hmaps : Set.MapsTo (fun σ : ℝ => ((σ : ℂ))) (Set.Icc 1 (3 / 2))
      {s : ℂ | θ < s.re} := by
    intro σ hσ
    simp only [Set.mem_ofPred_eq, Complex.ofReal_re]
    linarith [hθ, hσ.1]
  have hHne : ∀ σ : ℝ, σ ∈ Set.Icc (1 : ℝ) (3 / 2) →
      zetaExtension K κ ((σ : ℂ)) ≠ 0 := by
    intro σ hσ
    rcases eq_or_lt_of_le hσ.1 with h | h
    · -- σ = 1: `H (1 : ℂ) = κ ≠ 0`
      have hσ1 : σ = 1 := h.symm
      rw [hσ1]
      have h1 : zetaExtension K κ (1 : ℂ) = (κ : ℂ) := by simp [zetaExtension]
      rw [show ((1 : ℝ) : ℂ) = (1 : ℂ) by norm_cast, h1]
      exact_mod_cast hκ.ne'
    · have hs : 1 < ((σ : ℂ)).re := by simpa using h
      rw [zetaExtension_eq K hθ hκ.le hC hbound hs]
      apply mul_ne_zero _ (dedekindZeta_ne_zero_of_one_lt_re K hs)
      intro hh
      have hre := congrArg Complex.re hh
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at hre
      linarith
  have hcontDeriv : ContinuousOn
      (fun σ : ℝ => deriv (zetaExtension K κ) ((σ : ℂ))) (Set.Icc 1 (3 / 2)) :=
    (hdiffU.deriv hopen).continuousOn.comp Complex.continuous_ofReal.continuousOn hmaps
  have hcontH : ContinuousOn
      (fun σ : ℝ => zetaExtension K κ ((σ : ℂ))) (Set.Icc 1 (3 / 2)) :=
    hdiffU.continuousOn.comp Complex.continuous_ofReal.continuousOn hmaps
  have hcontHD : ContinuousOn
      (fun σ : ℝ => deriv (zetaExtension K κ) ((σ : ℂ)) /
        zetaExtension K κ ((σ : ℂ))) (Set.Icc 1 (3 / 2)) :=
    hcontDeriv.div hcontH hHne
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontHD
  refine ⟨max C₀ 0, le_max_right _ _, fun σ hσ hσ2 => ?_⟩
  have hs : 1 < ((σ : ℂ)).re := by simpa using hσ
  have hζdiff : DifferentiableAt ℂ (NumberField.dedekindZeta K) ((σ : ℂ)) :=
    differentiableAt_dedekindZeta K hs
  have hζne : NumberField.dedekindZeta K ((σ : ℂ)) ≠ 0 :=
    dedekindZeta_ne_zero_of_one_lt_re K hs
  have hσ1ne : ((σ : ℂ) - 1) ≠ 0 := by
    intro hh
    have hre := congrArg Complex.re hh
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  have hHσ : zetaExtension K κ ((σ : ℂ)) =
      ((σ : ℂ) - 1) * NumberField.dedekindZeta K ((σ : ℂ)) :=
    zetaExtension_eq K hθ hκ.le hC hbound hs
  have hderivH : deriv (zetaExtension K κ) ((σ : ℂ)) =
      NumberField.dedekindZeta K ((σ : ℂ)) +
        ((σ : ℂ) - 1) * deriv (NumberField.dedekindZeta K) ((σ : ℂ)) := by
    have hev : zetaExtension K κ =ᶠ[𝓝 ((σ : ℂ))]
        (fun z : ℂ => (z - 1) * NumberField.dedekindZeta K z) := by
      have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 ((σ : ℂ)) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
      filter_upwards [hmem] with z hz using zetaExtension_eq K hθ hκ.le hC hbound hz
    rw [hev.deriv_eq]
    have hmul := ((hasDerivAt_id' ((σ : ℂ))).sub_const (1 : ℂ)).mul hζdiff.hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => (z - 1) * NumberField.dedekindZeta K z)
        (NumberField.dedekindZeta K ((σ : ℂ)) +
          ((σ : ℂ) - 1) * deriv (NumberField.dedekindZeta K) ((σ : ℂ))) ((σ : ℂ)) := by
      have hfun : (fun z : ℂ => (z - 1) * NumberField.dedekindZeta K z) =
          (fun z : ℂ => z - 1) * NumberField.dedekindZeta K := rfl
      rw [hfun]
      simpa using hmul
    exact h2.deriv
  have heq : deriv (zetaExtension K κ) ((σ : ℂ)) / zetaExtension K κ ((σ : ℂ)) =
      ((σ : ℂ) - 1)⁻¹ +
        deriv (NumberField.dedekindZeta K) ((σ : ℂ)) /
          NumberField.dedekindZeta K ((σ : ℂ)) := by
    rw [hderivH, hHσ]
    field_simp
  have hre : (((σ : ℂ) - 1)⁻¹).re = 1 / (σ - 1) := by
    have hcast : ((σ : ℂ) - 1) = ((σ - 1 : ℝ) : ℂ) := by push_cast; ring
    have h2 : (((σ - 1 : ℝ) : ℂ))⁻¹ = (((σ - 1)⁻¹ : ℝ) : ℂ) :=
      (Complex.ofReal_inv _).symm
    rw [hcast, h2, Complex.ofReal_re, one_div]
  have hmain : (-(deriv (NumberField.dedekindZeta K) ((σ : ℂ)) /
        NumberField.dedekindZeta K ((σ : ℂ)))).re
      = 1 / (σ - 1) -
        (deriv (zetaExtension K κ) ((σ : ℂ)) /
          zetaExtension K κ ((σ : ℂ))).re := by
    have hsub : deriv (NumberField.dedekindZeta K) ((σ : ℂ)) /
          NumberField.dedekindZeta K ((σ : ℂ)) =
        deriv (zetaExtension K κ) ((σ : ℂ)) / zetaExtension K κ ((σ : ℂ)) -
          ((σ : ℂ) - 1)⁻¹ := by
      rw [heq]; ring
    rw [hsub, Complex.neg_re, Complex.sub_re, hre]
    ring
  have hmem : σ ∈ Set.Icc (1 : ℝ) (3 / 2) := ⟨hσ.le, hσ2⟩
  have hboundHD : ‖deriv (zetaExtension K κ) ((σ : ℂ)) /
      zetaExtension K κ ((σ : ℂ))‖ ≤ C₀ := hC₀ σ hmem
  have hre2 : -C₀ ≤ (deriv (zetaExtension K κ) ((σ : ℂ)) /
      zetaExtension K κ ((σ : ℂ))).re :=
    neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hboundHD)
  rw [hmain]
  have hle : -C₀ ≥ -(max C₀ 0) := by
    have := le_max_left C₀ 0
    linarith
  linarith

/-- **`σ`-term for `ℚ(ω)` (Phase 228 corollary of `exists_sigmaTerm228`).** -/
theorem exists_sigmaTerm_three228 :
    SigmaTerm228 (CyclotomicField 3 ℚ) :=
  exists_sigmaTerm228 (CyclotomicField 3 ℚ)

/-! ## 5. Conditional Dedekind sharp assembly (Tier B: arithmetic replayed,
K5/K6 named)

With K8 (`additive_three_four_one_dedekind228`, §2) and K7
(`exists_sigmaTerm228`, §4) now proved, the *only* remaining inputs for a
per-field `1/log` zero-free region for the continued `ζ_K` are K5
(`ZeroPrincipalPart228`) and K6 (`ThirdSlot228`), i.e. exactly the output
of a Hadamard product + partial fractions for a completed `Ξ_K` (absent,
§header). The theorem below formalises that conditional statement: the
Phase 219 assembly arithmetic (`Phase219LogPrincipal.lean:524-629`) replayed
verbatim, with conclusion about `zetaExtension K κ` (not the `LSeries`
`dedekindZeta K`, which is junk off `Re s > 1`). -/

/-- **Conditional sharp width for the continued `ζ_K` (Phase 228, Tier B):**
assume the Phase 79 counting package for `κ` (so `zetaExtension K κ` is a
right extension of `(s-1)ζ_K`), the principal part `ZeroPrincipalPart228`
(K5, OPEN), the third slot `ThirdSlot228` (K6, OPEN), and a `σ`-term bound
with constant `C₁` (supplied unconditionally per field by
`exists_sigmaTerm228`). Then `zetaExtension K κ s ≠ 0` for `|Im s| ≥ 2` and
`Re s ≥ 1 - delta177 C₁ Kc B / (6·log(|Im s|+2))`. The `Re s ≥ 1` case is
Phase 78/77 nonvanishing for the extension; the `Re s < 1` case is the
Phase 219 3-4-1 arithmetic with `additive_three_four_one_dedekind228`. -/
theorem zetaExtension_ne_zero_of_principal_third228
    {κ θ C Kc B C₁ : ℝ} (hθ : θ < 1) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → |(idealSummatory K x) - κ * x| ≤ C * x ^ θ)
    (hB : 0 ≤ B) (hKc : 0 ≤ Kc) (hC₁ : 0 ≤ C₁)
    (hZ : ZeroPrincipalPart228 K κ Kc) (hRT : ThirdSlot228 K B)
    (hClog : ∀ σ : ℝ, 1 < σ → σ ≤ 3 / 2 →
      (-(deriv (NumberField.dedekindZeta K) (σ : ℂ) /
        NumberField.dedekindZeta K (σ : ℂ))).re ≤ 1 / (σ - 1) + C₁)
    {s : ℂ} (ht : 2 ≤ |s.im|)
    (hreg : 1 - delta177 C₁ Kc B / 6 / Real.log (|s.im| + 2) ≤ s.re) :
    zetaExtension K κ s ≠ 0 := by
  have himne : s.im ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at ht
    norm_num at ht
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
    set δ : ℝ := delta177 C₁ Kc B with hδdef
    have hδpos : 0 < δ := delta177_pos hC₁ hKc hB
    have hδhalf : δ ≤ 1 / 2 := delta177_le_half C₁ Kc B
    have hδ27 : (3 * C₁ + 4 * Kc + 2 * B) * δ < 3 / 7 :=
      delta177_mul_lt hC₁ hKc hB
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
    have hs_eq : s = (β : ℂ) + (t : ℂ) * Complex.I := by
      rw [hβdef, htdef]
      exact (Complex.re_add_im s).symm
    have hzβ : zetaExtension K κ ((β : ℂ) + (t : ℂ) * Complex.I) = 0 := by
      rw [← hs_eq]; exact hz
    have hβσ : β < σ := by rw [hσdef]; linarith
    have hadd := additive_three_four_one_dedekind228 K hσ1 t
    have hA' : (-(deriv (NumberField.dedekindZeta K) (σ : ℂ) /
          NumberField.dedekindZeta K (σ : ℂ))).re
        ≤ 1 / (σ - 1) + C₁ := hClog σ hσ1 hσ32
    have hB' : (-(deriv (NumberField.dedekindZeta K)
          ((σ : ℂ) + (t : ℂ) * Complex.I) /
          NumberField.dedekindZeta K
          ((σ : ℂ) + (t : ℂ) * Complex.I))).re
        ≤ -(1 / (σ - β)) + Kc * L := by
      have hZ' := hZ β t σ ht' hzβ hβlt hβσ hσ1 hσ2
      rw [← hLdef] at hZ'
      have h1 : -(deriv (NumberField.dedekindZeta K)
            ((σ : ℂ) + (t : ℂ) * Complex.I) /
            NumberField.dedekindZeta K
            ((σ : ℂ) + (t : ℂ) * Complex.I)).re
          ≤ -(1 / (σ - β) - Kc * L) := by linarith
      rw [Complex.neg_re]
      linarith
    have hC' : (-(deriv (NumberField.dedekindZeta K)
          ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) /
          NumberField.dedekindZeta K
          ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I))).re ≤ B * L := by
      have h := hRT σ t hσ1 hσ2 ht'
      rwa [← hLdef] at h
    have hcomb : 4 * (1 / (σ - β)) ≤ 3 * (1 / (σ - 1) + C₁)
        + 4 * (Kc * L) + B * L := by
      nlinarith [hadd, hA', hB', hC']
    have hσm1 : σ - 1 = δ / L := by rw [hσdef]; ring
    have hσmβ : σ - β = (δ + (1 - β) * L) / L := by
      rw [hσdef]; field_simp; ring
    have hCL : (3 * C₁ + 4 * Kc * L + B * L) * δ < (3 / 7) * L := by
      have h1 : (3 * C₁ + 4 * Kc * L + B * L) * δ
          ≤ ((3 * C₁ + 4 * Kc + 2 * B) * δ) * L := by
        nlinarith [hL1.le, mul_nonneg hC₁ hδpos.le, mul_nonneg hKc hδpos.le,
          mul_nonneg hB hδpos.le]
      have h2 : ((3 * C₁ + 4 * Kc + 2 * B) * δ) * L < (3 / 7) * L :=
        mul_lt_mul_of_pos_right hδ27 hLpos
      linarith
    have hfinal : 4 * L / (δ + (1 - β) * L)
        ≤ 3 * L / δ + (3 * C₁ + 4 * Kc * L + B * L) := by
      have h2 : 4 * (1 / (σ - β))
          ≤ 3 * (1 / (σ - 1)) + (3 * C₁ + 4 * Kc * L + B * L) := by
        linarith [hcomb]
      rw [hσm1, hσmβ] at h2
      have e1 : (1 : ℝ) / ((δ + (1 - β) * L) / L) = L / (δ + (1 - β) * L) := by
        field_simp
      have e2 : (1 : ℝ) / (δ / L) = L / δ := by field_simp
      rw [e1, e2] at h2
      calc 4 * L / (δ + (1 - β) * L) = 4 * (L / (δ + (1 - β) * L)) := by ring
        _ ≤ 3 * (L / δ) + (3 * C₁ + 4 * Kc * L + B * L) := h2
        _ = 3 * L / δ + (3 * C₁ + 4 * Kc * L + B * L) := by ring
    exact four_div_lt_three_div_add hδpos hδ₁ h6 hL1.le hCL hfinal
  · have hHext := isZetaKRightExtension_of_bound K hθ hκ hC hbound
    rcases eq_or_lt_of_le hge with hre | hre
    · have hsform : s = 1 + (s.im : ℂ) * Complex.I := by
        apply Complex.ext
        · simp [← hre]
        · simp
      rw [hsform]
      exact ne_zero_of_isZetaKRightExtension K hHext himne
    · rw [zetaExtension_eq K hθ hκ.le hC hbound hre]
      apply mul_ne_zero _ (dedekindZeta_ne_zero_of_one_lt_re K hre)
      intro hh
      have hs1 : s = 1 := sub_eq_zero.mp hh
      have him := congrArg Complex.im hs1
      simp only [Complex.one_im] at him
      exact himne him

/-- **Existential conditional sharp width for the continued `ζ_K`
(Phase 228, Tier B):** given the counting package for `κ` and the two OPEN
inputs K5/K6 (`ZeroPrincipalPart228`, `ThirdSlot228` — the Hadamard/partial-
fractions output), there is `c > 0` with `zetaExtension K κ s ≠ 0` for
`|Im s| ≥ 2` and `Re s ≥ 1 - c/log(|Im s|+2)`. The `σ`-term constant is the
unconditional per-field one from `exists_sigmaTerm228`; no uniformity in
`K` is claimed. -/
theorem exists_sharpWidth_dedekind228_of_principal_third
    {κ θ C Kc B : ℝ} (hθ : θ < 1) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → |(idealSummatory K x) - κ * x| ≤ C * x ^ θ)
    (hB : 0 ≤ B) (hKc : 0 ≤ Kc)
    (hZ : ZeroPrincipalPart228 K κ Kc) (hRT : ThirdSlot228 K B) :
    ∃ c : ℝ, 0 < c ∧ ∀ {s : ℂ}, 2 ≤ |s.im| →
      1 - c / Real.log (|s.im| + 2) ≤ s.re → zetaExtension K κ s ≠ 0 := by
  obtain ⟨C₁, hC₁, hClog⟩ := exists_sigmaTerm228 K
  have hδpos : 0 < delta177 C₁ Kc B := delta177_pos hC₁ hKc hB
  refine ⟨delta177 C₁ Kc B / 6, div_pos hδpos (by norm_num), ?_⟩
  intro s ht hreg
  exact zetaExtension_ne_zero_of_principal_third228 K hθ hκ hC hbound hB hKc hC₁
    hZ hRT hClog ht hreg

end ProofGen.Erdos479
