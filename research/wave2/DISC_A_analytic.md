# DISC_A — Analytic machinery reuse (Wave 2, discoverer A)

**Lens:** analytic number theory, *new combinations of machinery already proved in the tree*.
This is a research memo, not a proof. Every claim is labelled
**proved (tree)** / **would be proved by this idea** / **evidence** / **conjecture**.
Class/difficulty follow the project convention (discovery class 1–5, 1 = paper-worthy;
problem difficulty 1–5). Erdős 479 is OPEN throughout.

**Scope read:** `AGENTS.md` (global + nested), `research/classification/PHASE_LEDGER.md`
(Phases 1–234), `research/wave1/DISC_1_analytic.md`, and the Lean sources
`Phase177SharpWidth`, `Phase178PsiRateSharp`, `Phase179PerronRect`, `Phase195ZetaLogDeriv`,
`Phase196PrincipalPart`, `Phase199PsiRateAssembly`, `Phase200SmallHeight`,
`Phase200PsiRateWired`, `Phase201CompactStrip`, `Phase219LogPrincipal`,
`Phase226HeckeRate`, `Phase230RelativePIT`, `Phase230PsiKPerron`, `Phase231LChi3Hadamard`,
`Phase231EtaHalf`, `Phase232StripL`, `Phase232XiChiHadamard`, `Phase232BoxesFine`,
`Phase234XiChiAffine`, `Phase234LChi3ZFR`, `Phase234PsiRate`, `Phase235HadamardRest`,
`Phase235HorizontalEdge`, `Phase235VerticalL1`, `Phase235LogDeriv177`, `Phase45Isolation`
(all under `ProofGen/Erdos479/`). `Phase236VerticalL1Assembly` / `Phase236LogDerivDist`
are owned by other agents and were **not** touched.

---

## 0. What changed since Wave 1, and the current status of the named inputs

### 0.1 New unconditional machinery (Phase 235, committed)

| # | Machinery | Exact statement | Location |
|---|---|---|---|
| V1 | `HadamardRest231` **proved** | the rest bound of the `Ξχ` partial fractions; `1/log` ZFR for `L(s,χ₃)` and for the continued `ζ_{ℚ(ω)}` now **unconditional** | `Phase235HadamardRest.lean:475`, consequences `:512`, `:521` |
| V2 | `Ξχ` partial fractions | `Ξχ'/Ξχ s = b + Σ'_ρ w(ρ)(1/(s−ρ)+1/ρ)` for `s` off the zeros | `Phase235HadamardRest.lean:279` |
| V3 | `PrincipalPartChi230` | now unconditional: `∃ Kc ≥ 0, PrincipalPartChi230 Kc` | `Phase235HadamardRest.lean:506` |
| V4 | good height for `ζ` | `∃ c₁ > 0, ∀ T ≥ 3, ∃ T' ∈ [T,2T], ∀ ρ : Zero190, c₁/log(T+2) ≤ \|T' − Im ρ\|` (from `N(T) ≪ T log T`) | `Phase235HorizontalEdge.lean:301` |
| V5 | zero-free disc at a good height | radius `r < c₁/log(T+2)` around every `σ+iT'`, `σ ∈ [1/2,2]` | `Phase235HorizontalEdge.lean:326`, `:370` |
| V6 | `HorizontalEdgeBoundGoodHeight235` | corrected horizontal-edge predicate; literal `HorizontalEdgeBound200` refuted (conditionally on zero existence) | `Phase235HorizontalEdge.lean:395`, refutation `:452`, normalisation `:409` |
| V7 | upper bound for `ζ` on the BC disc | `‖ζ z‖ ≤ C(‖z‖+2)^6` on `1/2 ≤ Re ≤ 3/2`, `\|Im\| ≥ 1` | `Phase235LogDeriv177.lean:115` |
| V8 | 3-4-1 lower bound at `1+δ` | `C·δ³/(10+log(\|T\|+2)) ≤ ‖ζ(1+δ+iT)‖⁴`, `0<δ≤1`, `\|T\|≥2` | `Phase235LogDeriv177.lean:170` |
| V9 | distance form | `LogDerivBoundDist235 r c A B` = `LogDerivBound177` + separation `r/log ≤ ‖s−ρ‖` from every zero | `Phase235LogDeriv177.lean:96` |
| V10 | vertical `L¹` ingredients | per-zero integral, Tonelli exchange, dominating summability, constants | `Phase235VerticalL1.lean:193,266,725,926,976` |

### 0.2 Named-input status

| Named input | Where | Status |
|---|---|---|
| `VerticalLogDerivBound199` | `Phase199PsiRateAssembly.lean:122` | literal form **false** on `(1,2]` (Phase 234 header); corrected form being assembled in **Phase 236** (other agents, out of scope) |
| `HorizontalEdgeBound200` | `Phase200PsiRateWired.lean:86` | **refuted** conditionally (`Phase235HorizontalEdge.lean:452`); corrected `HorizontalEdgeBoundGoodHeight235` open |
| `LogDerivBound177` | `Phase177SharpWidth.lean:392` | open; distance form `LogDerivBoundDist235` defined (`Phase235LogDeriv177.lean:96`), BC assembly **not** done |
| `SmallLogDerivHyp178` | `Phase178PsiRateSharp.lean:104` | open; no bridge to `SmallStripZeroFree200` exists |
| `SmallStripZeroFree200` (full-square analogue `CompactStripZeroFree201`) | `Phase200PsiRateWired.lean:77`, `Phase201CompactStrip.lean` | open for every `c0`; Phase 201 isolated the full square and recorded why its tools fail |
| `APDevSmallHyp172` | `Phase172RemainderSplit.lean:185` | open; G1 is the ψ-rate, G2/G3 the character-twisted AP part |

**The one-line state:** `ζ` has the sharp ZFR, the full Hadamard package and now a good-height
selection; `L(χ₃)` has the *complete* Hadamard package and a `1/log` ZFR; the ψ-rate assembly
needs exactly two more inputs (`VerticalLogDerivBoundCorrected`, being built in Phase 236, and
`SmallStripZeroFree200`), and the horizontal edge is (I argue below) closable from Phase 235's
own ingredients.

---

## 1. `SmallStripZeroFree200 c0` at an explicit tiny `c0` from 3-4-1 plus a mean-value step

**Class 2, difficulty 3.** (The underlying mathematics is classical de la Vallée Poussin; the
discovery is that the `|Im ρ₁| ≈ 14.13` numerics are *not* needed for the `c0` the assembly uses.)

**Machinery combined.**
`exists_riemannZeta_pow_four_lower_at_one_add235` (`Phase235LogDeriv177.lean:170`) and its
engine `one_le_norm_riemannZeta_product` (`Phase151ZeroFree.lean:431`),
`norm_riemannZeta_le_of_one_lt_re` (`Phase150MertensRate.lean:169`),
`riemannZeta_ne_zero_of_one_le_re` (Mathlib),
`SmallStripZeroFree200` (`Phase200PsiRateWired.lean:77`),
`Convex.norm_image_sub_le_of_norm_deriv_le` (Mathlib `Analysis/Calculus/MeanValue.lean`),
`IsCompact.exists_isMaxOn` + `continuousOn_norm` for the compact sup of `ζ₁` on a box.

**The precise new Lean statement (proposed).**

```lean
/-- Small-strip zero-freeness at an explicit positive width. -/
theorem exists_smallStripZeroFree200 :
    ∃ c0 : ℝ, 0 < c0 ∧ SmallStripZeroFree200 c0
```

**Why it is new relative to the record.** No phase in the ledger proves
`SmallStripZeroFree200` for any `c0`: `rg "SmallStripZeroFree200"` finds only the definition
and its consumers. Phase 201 (`Phase201CompactStrip.lean`, ledger row "201") attacked the full
`[1/2,2]×[-2,2]` square and recorded: *"the strip part … is zero-free in fact (the first zero is
at height ≈ 14.13), but proving that requires rigorous numerics"*. The Phase 200 docstring
says the same. Both statements are true for `c0` of order `1/2`; neither addresses the point
that the ψ-rate only needs **some** `c0 > 0`, and for arbitrarily small `c0` the classical
argument works with no numerics at all. The small-height ZFR
(`exists_riemannZeta_ne_zero_log_sq_small_height200`, `Phase200SmallHeight.lean:642`) covers
`|Im| ≥ 1/2` but degenerates as `|Im| → 2`; the argument below is uniform in `t` on the whole
compact set.

**Proof sketch.** Let `c0 = δ ∈ (0, 1/2]`, `s = σ + it` with `|t| ≤ 2`, `1 − δ ≤ σ`,
`s ≠ 1`. If `σ ≥ 1` use Mathlib. Otherwise `σ < 1`.

1. (3-4-1 at `σ₁ = 1+δ`, no `|Im| ≥ 2` needed.) By V8 at `T = t`, `|t| ≤ 2`:
   `‖ζ(1+δ+it)‖ ≥ C^{1/4} δ^{3/4}/(10 + log(|t|+2))^{1/4} ≥ C^{1/4} δ^{3/4}/(10 + log 4)^{1/4}`.
2. (Mean value with `ζ₁ = (s−1)ζ`, which is entire.) Let `M := sup { ‖ζ₁' z‖ : 1/2 ≤ Re z ≤ 3/2, |Im z| ≤ 5/2 }`,
   obtained from a sup bound of `ζ₁` on the box plus Cauchy's estimate (`M` is existential, so no
   constant bookkeeping). Since `ζ₁(1+δ+it) = (δ+it)ζ(1+δ+it)`:
   `‖ζ₁ s‖ ≥ ‖ζ₁(1+δ+it)‖ − M·(1+δ−σ) ≥ δ·‖ζ(1+δ+it)‖ − 2δ·M`.
3. Choose `δ` with `C^{1/4} δ^{3/4}/(10+log 4)^{1/4} > 2δ M`, i.e. `δ < C·(…)/(16 M⁴)`; then
   `‖ζ₁ s‖ > 0`, so `ζ s ≠ 0` (as `s ≠ 1`).

**Exact next Lean step.** New file `ProofGen/Erdos479/Phase237SmallStrip.lean` (imports
`Phase235LogDeriv177`, `Phase200PsiRateWired`, `Phase201CompactStrip`):

```lean
/-- Sup of `ζ₁'` on the compact box (Cauchy estimate from a sup of `ζ₁`). -/
theorem exists_norm_deriv_riemannZeta₁_le_box237 :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 3 / 2 → |z.im| ≤ 5 / 2 →
      ‖deriv riemannZeta₁ z‖ ≤ M

/-- Mean-value step on the vertical segment. -/
theorem norm_riemannZeta₁_lower237 {M δ σ t : ℝ} (hM : ∀ z ∈ …, ‖deriv riemannZeta₁ z‖ ≤ M)
    (hσ : 1 - δ ≤ σ) (hσ1 : σ ≤ 1 + δ) :
    δ * ‖riemannZeta (((1 + δ : ℝ) : ℂ) + Complex.I * (t : ℂ))‖ - 2 * δ * M
      ≤ ‖riemannZeta₁ (((σ : ℝ) : ℂ) + Complex.I * (t : ℂ))‖

theorem exists_smallStripZeroFree200 : ∃ c0 : ℝ, 0 < c0 ∧ SmallStripZeroFree200 c0
```

**Expected impact.** This is the third named input of `psiRate_of_named200`
(`Phase200PsiRateWired.lean:667`). Together with Idea 2 (horizontal edge) it leaves only
`VerticalLogDerivBoundCorrected235` (Phase 236) between the tree and an unconditional
`psiRate173` (`= PNT with rate X/log²X`).

**Honest risk.** Low on mathematics (every step is classical and each ingredient is in the
tree). Medium on Lean effort: the `ζ₁` sup on the box has to be extracted from the existing
strip bounds (`norm_riemannZeta_le_of_mem_three_quarter`, `norm_riemannZeta_le_of_mem_one_le`,
`norm_riemannZeta_le_of_eta_mem`) plus the pole estimate `‖ζ s‖ ≤ ‖s−1‖⁻¹ + C`, and the
`t = 0` line (where `s = 1` lies inside the segment) has to be handled by `ζ₁` being entire
(no zero at `s = 1` issue since we only need `ζ₁ s ≠ 0`; `ζ₁(1) = 1`).

**Backup route (evidence, class 4, difficulty 2):** fill the remaining `η`-box windows. Given
`exists_riemannZeta_ne_zero_log_sq_small_height200` and `riemannZeta_ne_zero_of_one_le_re`,
the uncovered part of `[1−c0,1]×[−2,2]` is only
`[1−c0, 1−c/log²]×[1/8,1/2]` (plus the symmetric piece); the box machinery of
Phases 204–218/232 (`eta_lower_certified_region231`, `Phase231EtaHalf.lean:449`) is proved and
needs only new per-box certificates.

---

## 2. One-step Borel–Carathéodory for `HorizontalEdgeBoundGoodHeight235`

**Class 1, difficulty 3–4.** (Closes the corrected horizontal-edge input with a *single* BC
step instead of the `O(log T)`-disc chain of Wave-1 Idea 1.)

**Machinery combined.**
`exists_good_height_ball235` (`Phase235HorizontalEdge.lean:370`),
`riemannZeta_ne_zero_on_ball235` (`:326`),
`exists_norm_riemannZeta_le_ball235` (`Phase235LogDeriv177.lean:115`),
`exists_riemannZeta_pow_four_lower_at_one_add235` (`:170`),
`norm_riemannZeta_le_of_one_lt_re` (`Phase150MertensRate.lean:169`),
`Complex.borelCaratheodory_zero` (Mathlib `Analysis/Complex/BorelCaratheodory.lean:86`),
Cauchy's estimate / `norm_deriv_le_of_borelCaratheodory`
(`Phase177SharpWidth.lean:681`, already proved and reusable verbatim).

**The precise new Lean statement (proposed).**

```lean
/-- BC with a lower bound at the centre: if `f` is holomorphic and zero-free on the disc
`‖z − z₀‖ < R`, `‖f z‖ ≤ A` there, and `L ≤ ‖f z₀‖`, then `‖logDeriv f z₀‖ ≤ 4·(log A − log L)/R`. -/
theorem norm_logDeriv_le_of_disc237 {f : ℂ → ℂ} {z₀ : ℂ} {R A L : ℝ}
    (hR : 0 < R) (hL : 0 < L)
    (hdiff : ∀ z, ‖z - z₀‖ < R → DifferentiableAt ℂ f z)
    (hne : ∀ z, ‖z - z₀‖ < R → f z ≠ 0)
    (hup : ∀ z, ‖z - z₀‖ < R → ‖f z‖ ≤ A)
    (hlow : L ≤ ‖f z₀‖) :
    ‖logDeriv f z₀‖ ≤ 4 * (Real.log A - Real.log L) / R

/-- The corrected horizontal-edge input, proved. -/
theorem exists_horizontalEdgeBoundGoodHeight235 :
    ∃ Ch : ℝ, HorizontalEdgeBoundGoodHeight235 Ch
```

**Why it is new relative to the record.** Wave-1 Idea 1 sketched BC but was never executed;
Phase 235 built exactly the two analytic ingredients (upper bound V7, lower bound V8) and the
disc selection (V4/V5) but explicitly left "tier B" (the BC estimate) open
(`Phase235HorizontalEdge.lean`, §"What is not done"). Nothing in the ledger does BC for `log ζ`.
The **new observation** is that the propagation chain collapses to *one step*: the left edge of
the Perron rectangle sits at `1 − min(c/(2log²T), c0)`, so the distance from the anchor
`Re = 1+δ` is `O(1/log²T)`, much smaller than the zero-free disc radius `c₁/log T`; BC never
has to cross a fixed distance.

**Proof sketch.** Fix `T ≥ 3`, the good height `T'` of V4, `R := goodHeightConst235/(2 log(T+2))`
(so discs of radius `R` are zero-free, V5), and `δ := min(c, c₁)/(8 log²(T+2))` with `c` the
sharp-width constant of `exists_sharpWidth173_unconditional219`.

1. *Anchor lower bound.* By V8 at `(δ, T')`: `‖ζ(1+δ+iT')‖ ≥ C^{1/4}δ^{3/4}/(10+log(T'+2))^{1/4}`,
   hence `L₀ := −log‖ζ(1+δ+iT')‖ ≤ 2 log log(T+2) + O(1)`.
2. *Upper bound on discs.* `A := sup{ ‖ζ z‖ : ‖z − z₀‖ < R } ≤ C·(T+5)^6` by V7 (all discs lie in
   `1/2 ≤ Re ≤ 3/2`, `|Im| ≥ 1`), so `log A = O(log T)`.
3. *One BC step.* For any `σ ∈ [1/2, 2]`, `z = σ+iT'` and `z₁ = 1+δ+iT'`: `‖z − z₁‖ ≤
   min(c/(2log²), c0) + δ < R/2` (for `c0` small, absolute arithmetic). Apply BC to
   `w ↦ log ζ(z₁+w) − log ζ(z₁)` on `|w| < R` and evaluate at `w = z−z₁`:
   `|log ζ z − log ζ z₁| ≤ 2M·‖w‖/(R−‖w‖) ≤ 2M` with `M ≤ log A + L₀ = O(log T)`. Hence
   `−log‖ζ z‖ ≤ O(log T)`.
4. *Derivative.* Apply BC again on the disc around `z` with centre bound `M_z = log A + O(log T)`,
   then Cauchy at radius `R/2`: `‖(log ζ)' z‖ = ‖ζ'/ζ z‖ ≤ 4M_z/R = O(log² T)`.
   (For `σ ≥ 1+δ` use the Dirichlet series: `‖ζ'/ζ(σ+it)‖ ≤ ΣΛ(n)n^{−σ} = −ζ'/ζ(σ) ≤
   1/(σ−1)+C ≤ 1/δ+C = O(log² T)`.)
5. `Ch` is the sum of the implicit constants; all of them are existential.

**Exact next Lean step.** New file `ProofGen/Erdos479/Phase237HorizontalEdgeBC.lean`
(imports `Phase235HorizontalEdge`, `Phase235LogDeriv177`, `Phase177SharpWidth`): state
`norm_logDeriv_le_of_disc237` first (pure Mathlib BC + Cauchy), then
`exists_horizontalEdgeBoundGoodHeight235`.

**Expected impact.** With Idea 1, `psiRate_of_named200` has no input left except the vertical
bound of Phase 236. It also makes the Wave-1 Idea 4 (sharp-width height optimisation,
`X·exp(−√(c log X))`) available.

**Honest risk.** Medium. The mathematics is complete, but the formalization of "sup of `ζ` on a
disc" and of the BC bookkeeping is a real Lean effort (though all constants are existential).
The one place that must be checked carefully is the `σ ≥ 1` range of
`HorizontalEdgeBoundGoodHeight235`, handled by step 4's Dirichlet-series bound.

---

## 3. Vertical `L¹` bound for `L(χ₃)` and the first quantitative Dedekind/Dirichlet rate

**Class 2, difficulty 4.**

**Machinery combined.**
`logDeriv_LFunction_chi3_eq231` (`Phase231LChi3Hadamard.lean:471`),
`logDeriv_XiChi_eq235` (`Phase235HadamardRest.lean:279`),
`integral_norm_inv_sub_add_inv_le235` (`Phase235VerticalL1.lean:193`, the per-zero
`t`-integral `∫ ‖1/(s−ρ)+1/ρ‖ dt ≤ 2log(2(T+|γ|)/d+2) + 2T/‖ρ‖` — the proof is uniform in `ρ`,
only its statement is `ρ : Zero190`),
`weightedPartialSum_one_div_norm_le234` (`Phase234XiChiAffine.lean:230`,
`Σ_{‖ρ‖≤K} w/‖ρ‖ ≪ log²K` under `StripBoundL231`),
`summable_weightDivNormSqChi232` (`Phase232XiChiHadamard.lean:1082`),
`stripBoundL231_proved232` (`Phase232StripL.lean:501`),
`exists_Lchi3_zfr_log_width235` (`Phase235HadamardRest.lean:512`),
`zetaExtension_three_eq230` (`Phase230RelativePIT.lean:787`),
`DirichletL3Rate226` / `DedekindPsiRate226` / `dedekindPsiRate_of_rates226`
(`Phase226HeckeRate.lean:664,681,692`).

**The precise new Lean statements (proposed).**

```lean
/-- `χ₃`-analogue of the corrected vertical `L¹` bound. -/
def VerticalLogDerivBoundChi237 (c Cv : ℝ) : Prop :=
  0 < c ∧ ∀ (σ₀ T : ℝ), 1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀ → σ₀ ≤ 1 → 3 ≤ T →
    (∀ t : ℝ, |t| ≤ T →
      DirichletCharacter.LFunction chi3Dir226 ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) →
    (∫ t in (-T)..T,
      ‖deriv (DirichletCharacter.LFunction chi3Dir226) ((σ₀ : ℂ) + (t : ℂ) * Complex.I)
        / DirichletCharacter.LFunction chi3Dir226 ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
      ≤ Cv * T * (Real.log (T + 2)) ^ 2

theorem exists_verticalLogDerivBoundChi237 :
    ∃ c Cv : ℝ, 0 < c ∧ 0 ≤ Cv ∧ VerticalLogDerivBoundChi237 c Cv

/-- Perron rate for the `χ₃`-twisted Chebyshev sum. -/
theorem DirichletL3Rate226_proved237 : DirichletL3Rate226

/-- Dedekind ψ-rate for `ℚ(ω)` (conditional only on the split-fiber identity). -/
theorem dedekindPsiRate226_of_psiRate237 (hR : psiRate173) (hId : SplitPsiIdentity226) :
    DedekindPsiRate226
```

**Why it is new relative to the record.** `DirichletL3Rate226` is named OPEN in Phase 226
(ledger row 226); no phase has a Perron/ψ-rate for any Dirichlet `L` (Phase 227APDensity
header says so explicitly). The `χ`-Hadamard package is complete only since Phases 233–235.
The χ first-moment sums (`firstMomentConst234`, `Phase234XiChiAffine.lean:369`) were built in
Phase 234 for the affine factorization and have never been used in a vertical `L¹` assembly.

**Proof sketch.** Exactly the Phase 235 `L1` pipeline with `Zero190 ↦ ZeroChi234`:
`L'/L` from `Ξχ'/Ξχ` (V2) via the Phase 231 bridge; Tonelli over the countable zero type
(`finite_norm_le234` for finiteness, `summable_zeroSummandChi232` for the dominating
summability, `summable_weightDivNormSqChi232` for the `1/‖ρ‖²` tail); per-zero integral by
`integral_norm_inv_sub_add_inv_le235` (generalised to `ρ : ℂ`); separation
`c/(2log²T) ≤ |σ₀ − Re ρ|` from the `L(χ₃)` ZFR; near-zero sums from
`weightedPartialSum_one_div_norm_le234` (`Σ w/‖ρ‖ ≪ log²T`), far tail from
`summable_weightDivNormSqChi232`. Total `≪ T log²T`. Then the Perron rectangle for
`−L'/L` (the kernel `kernel163` is field-independent, Phase 230 reused it) with the ZFR and
the edge integrals gives `DirichletL3Rate226`; `dedekindPsiRate_of_rates226` finishes.

**Exact next Lean step.** New file `ProofGen/Erdos479/Phase237LChi3Perron.lean`
(imports `Phase235HadamardRest`, `Phase235VerticalL1`, `Phase234XiChiAffine`,
`Phase230PsiKPerron`): first generalise `integral_norm_inv_sub_add_inv_le235` to `ρ : ℂ`,
then `integral_norm_zeroTermChi237` and `integral_tsum_norm_zeroTermChi237` by copying the
Phase 235 proofs with `ZeroChi234`.

**Expected impact.** The first quantitative prime theorem for a Dirichlet `L` in the tree,
and via the already-proved `dedekindPsiRate_of_rates226` the first Dedekind ψ-rate for
`ℚ(ω)`.

**Honest risk.** Medium. The zero-sum side is a mechanical port; the Perron rectangle for
`L` is the substantial new piece (the Phase 179/230 assembly is `ζ`/`ζ_K`-shaped and must be
specialised to the Dirichlet series `−L'/L`).

---

## 4. `ZKRect230` at `K = ℚ(ω)` reduced to two compact-strip inputs

**Class 2, difficulty 3.**

**Machinery combined.** `zetaExtension_three_eq230` (`Phase230RelativePIT.lean:787`),
`exists_sharpWidth173_unconditional219` (`Phase219LogPrincipal.lean:650`),
`exists_Lchi3_zfr_log_width235` (`Phase235HadamardRest.lean:512`),
`ZKRect230` (`Phase230PsiKPerron.lean:664`),
`riemannZeta_ne_zero_of_region231` (`Phase231EtaHalf.lean:464`) for the box
`[1,3/2]×[−2,2]`.

**The precise new Lean statement (proposed).**

```lean
/-- Zero-free rectangle for `ζ_{ℚ(ω)}` from the two `1/log` regions and two compact-strip
inputs. -/
theorem ZKRect_three237 {κ σ₀ c T : ℝ} (hθ : θ < 1) (hθ1 : θ < σ₀) (hκ : 0 ≤ κ)
    (hC : 0 ≤ C) (hbound : ∀ x : ℝ, 1 ≤ x →
      |(idealSummatory (CyclotomicField 3 ℚ) x) - κ * x| ≤ C * x ^ θ)
    (hsmallζ : SmallStripZeroFree200 c0)
    (hsmallχ : ∀ s : ℂ, |s.im| ≤ 2 → 1 - c0 ≤ s.re → s.re ≤ 2 →
      DirichletCharacter.LFunction chi3Dir226 s ≠ 0) :
    ZKRect230 (CyclotomicField 3 ℚ) κ σ₀ c T
```

**Why it is new relative to the record.** `ZKRect230` is the named obstruction of the
Dedekind Perron (`Phase230PsiKPerron.lean:664`, ledger row 230); the ledger says "the tree has
no zero-free strip for `ζ_K`". At `K = ℚ(ω)` the strip now *exists*: it is the intersection of
the `ζ` and `L(χ₃)` regions, both unconditional (219, 235), glued by the product identity
(230). The only gap is `|Im| ≤ 2`, i.e. the two compact strips.

**Proof sketch.** On `Re s > θ`, `zetaExtension = ζ₁(s)·L(s,χ₃)`. It is nonzero iff both
factors are. For `|Im s| ≥ 2`: `ζ₁` vanishes only at `1`, where `L(1,χ₃) ≠ 0`, and
`ζ`, `L` are nonzero by the two `1/log` regions. For `|Im s| ≤ 2`: the two compact inputs
(and the already-proved box region for `ζ` on `[1,3/2]×[−2,2]`).

**Exact next Lean step.** New file `Phase237ZKRect.lean` (imports `Phase235HadamardRest`,
`Phase230PsiKPerron`): prove
`zetaExtension_three_ne_zero_iff` and then the rectangle statement by case split
`|Im s| ≤ 2`.

**Expected impact.** Turns the named Dedekind obstruction into two smaller named inputs, one of
which is Idea 1.

---

## 5. `SmallLogDerivHyp178` from `SmallStripZeroFree200`

**Class 4, difficulty 2.**

**Machinery combined.** `SmallStripZeroFree200` (`Phase200PsiRateWired.lean:77`),
`SmallLogDerivHyp178` (`Phase178PsiRateSharp.lean:104`),
`riemannZeta_ne_zero_of_one_le_re` (Mathlib), the decomposition
`ζ'/ζ = −1/(s−1) + ζ₁'/ζ₁` (proved inside `Phase177SharpWidth.lean`, §`hsplit`).

**The precise new Lean statement (proposed).**

```lean
theorem exists_smallLogDerivHyp178_of_smallStrip {c0 : ℝ} (hc0 : 0 < c0)
    (h : SmallStripZeroFree200 c0) :
    ∃ Cpp Bs : ℝ, SmallLogDerivHyp178 Cpp Bs
```

**Why it is new relative to the record.** The two compact-strip inputs are kept side by side
(`SmallStripZeroFree200` for the Phase 200 route, `SmallLogDerivHyp178` for the Phase 178/179
route); no implication between them is in the tree.

**Proof sketch.** On `K = {s : |Im s| ≤ 2, 1/2 ≤ Re s ≤ 2, s ≠ 1}` the function `ζ₁'/ζ₁` is
continuous (ζ₁ entire, no zeros on `K`: for `Re ≥ 1` Mathlib, for `Re ∈ [1/2,1]` the input `h`,
and `ζ₁(1) = 1`). Compactness gives `Bs` with `‖ζ₁'/ζ₁‖ ≤ Bs` on `K`; `Cpp = 1`.

**Exact next Lean step.** New file `Phase237SmallBridge.lean`, with
`IsCompact.exists_bound` on `‖ζ₁'/ζ₁‖` over `K`.

---

## 6. The separation hypothesis of `LogDerivBoundDist235` is automatic from `SharpWidth173`

**Class 3, difficulty 2–3.**

**Machinery combined.** `SharpWidth173` (`Phase178PsiRateSharp.lean:93`),
`exists_sharpWidth173_unconditional219` (`Phase219LogPrincipal.lean:650`),
`LogDerivBoundDist235` (`Phase235LogDeriv177.lean:96`),
`LogDerivBound177` (`Phase177SharpWidth.lean:392`).

**The precise new Lean statement (proposed).**

```lean
/-- The sharp width supplies the zero separation of the distance form outside the compact
strip. -/
theorem separation_of_sharpWidth237 {c₂ : ℝ} (hZ : SharpWidth173 c₂) :
    ∃ r : ℝ, 0 < r ∧ ∀ s : ℂ, 3 ≤ |s.im| →
      1 - c₂ / (4 * Real.log (|s.im| + 2)) ≤ s.re →
      ∀ z : ℂ, riemannZeta z = 0 → r / Real.log (|s.im| + 2) ≤ ‖s - z‖

/-- Consequently the distance form and the literal form are equivalent on `|Im| ≥ 3`. -/
theorem logDerivBound177_iff_dist237 {c₂ c A B : ℝ} (hZ : SharpWidth173 c₂) :
    LogDerivBound177 c A B ↔
      LogDerivBoundDist235 (c₂ / 8) (min c (c₂ / 4)) A B
```

**Why it is new relative to the record.** `LogDerivBoundDist235` was introduced in Phase 235
with the remark that the separation is *necessary*; nobody observed it is *automatic* from the
already-proved sharp width. The ledger has no row for this.

**Proof sketch.** For a zero `z` with `|z.im| ≥ 2`: `z.re < 1 − c₂/log(|z.im|+2)`. If
`|z.im| ≥ |s.im|` then `s.re − z.re ≥ c₂/log(|z.im|+2) − c₂/(4log(|s.im|+2)) ≥ (3/4)c₂/log(|s.im|+2)`.
If `|z.im| < |s.im|`: if `|s.im| − |z.im| ≥ 1` the distance is `≥ 1 ≥ r/log`; otherwise
`log(|z.im|+2) ≥ log(|s.im|+1)` and the same estimate holds up to a factor 2. For
`|z.im| ≤ 2` the distance is `≥ |s.im| − 2 ≥ 1`.

**Exact next Lean step.** New file `Phase237LogDerivSeparation.lean`; the only input is
`hZ` and elementary real inequalities (`abs_im_le_norm`, `Real.log_le_log`).

---

## 7. `APDevSmallHyp172` split: the principal-character part is exactly `psiRate173`

**Class 2, difficulty 4.**

**Machinery combined.** `APDevSmallHyp172` (`Phase172RemainderSplit.lean:185`),
`apDev172` (`:123`), `levelCut172` (`:177`), `totient_two_mul_prime172` (`:226`),
`psiRate173` (`Phase173PsiRate.lean:97`), the conductor grouping of Phase 174 and the
two-sided π↔ψ conversion of Phase 176 (both used by `Phase172`'s G2/G3).

**The precise new Lean statement (proposed).**

```lean
/-- The genuinely character-twisted part of the small-level AP deviation
(the `j = 0` component removed). -/
def APDevNonprincipal172 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ (levelRange169 X).filter (fun ℓ => ℓ ≤ levelCut172 X),
        apDevNonprincipal172 X ℓ k) ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

theorem apDevSmall172_iff_psiRate_and_nonprincipal {k : ℤ} :
    APDevSmallHyp172 k ↔ psiRate173 ∧ APDevNonprincipal172 k
```

**Why it is new relative to the record.** Phase 172 split `KMNCharRemainder169` into AP and
Kummer parts (G1–G3); G1 is the ψ-rate but the AP sum is never decomposed by character. The
ledger row 172 says "three pinpointed gaps G1/G2/G3" without this decomposition.

**Proof sketch.** For each level `ℓ`, the AP count is a sum over `e | 2ℓ` of induced
principal/nonprincipal character sums (`apFinset169` is a union of residue classes mod `2ℓ`);
the principal component is `(X/φ(2ℓ))·(1 + (ψ(X)−X)/X)`-shaped, whose deviation is bounded by
`psiRate173` times the harmonic weight `Σ_{ℓ≤L} 1/(ℓ−1) ≪ log log X`. The nonprincipal part is
the remainder. (The `ℓ`-sum of `X/((ℓ−1)logX)·(ψ(X)−X)/X` terms is `O(X/log²X)` once
`|ψ(X)−X| ≤ CX/log²X`.)

**Exact next Lean step.** New file `Phase237APDevSplit.lean`: define `apDevNonprincipal172`
from the character decomposition of `apFinset169` (Phase 174's grouping lemmas), prove the
component bound `|APcount − X/((ℓ−1)logX)| ≤ |principalDev| + |nonprincipalSum|` per level.

**Honest risk.** Medium-high: it requires a formal character decomposition of the AP counts
(Phase 174 did an induced-character ψ identity, so the ingredients exist but the AP-count
version is new).

---

## 8. `SplitPsiIdentity226` from the Phase 45 fiber machinery

**Class 3, difficulty 3.**

**Machinery combined.** `psiK_eq_sum_fiber` (`Phase45Isolation.lean:157`),
`card_fiber_eq_of_split` (`:207`), the nonsplit-fiber vanishing (`:366`),
`SplitPsiIdentity226` (`Phase226HeckeRate.lean:675`).

**The precise new Lean statement (proposed).**

```lean
theorem splitPsiIdentity226_proved : SplitPsiIdentity226
-- ∀ X, psiK (CyclotomicField 3 ℚ) X = psiNat173 X + (psiChi3_226 X).re
```

**Why it is new relative to the record.** Phase 226 names it OPEN ("the proof is a
fiber-grouping argument … not formalized here"). Phase 45 already has the fiber sum and the
split/ramified pieces; only the `ℚ(ω)` classification (`p ≡ 1 mod 3` split, `p ≡ 2 mod 3`
inert, `3` ramified) and the identification of the inert contribution with the even powers of
`ψ_{χ₃}` are missing.

**Proof sketch.** Group `ψ_K` by rational primes: split `p` contributes `2Ψ_p`; inert `p`
contributes `2(Ψ_p at even powers)` because `χ₃(p) = −1` kills odd powers; `p = 3` the
ramified fiber. Summing gives `ψ + ψ_{χ₃}` (real part).

**Exact next step.** New file `Phase237SplitFiber.lean` (imports `Phase45Isolation`,
`Phase226HeckeRate`), proving the per-prime fiber identity for `K = ℚ(ω)` by cases on
`p % 3`.

---

## 9. Negative result: the Hadamard zero sum cannot close the horizontal edge

**Class 4, difficulty 2** (a documented obstruction; counts as a discovery per the project
convention because it closes a natural route).

**Machinery combined.** `logDeriv_riemannZeta_eq195` (`Phase195ZetaLogDeriv.lean:194`),
`weightedZeroCount234_le` (`Phase234PsiRate.lean:89`), `exists_good_height235`
(`Phase235HorizontalEdge.lean:301`), `weightedInvNormPartial234_le`
(`Phase234PsiRate.lean:259`).

**Claim (evidence, with an exact computation).** At a good height `T'`, the bound provable from
the zero sums alone is
`‖Σ_ρ w(ρ)(1/(s−ρ)+1/ρ)‖ ≤ O(T log² T)`, not `O(log² T)`:
the cumulative count `W(R) ≪ R log R` is compatible with all `≍ T log T` zeros sitting at
distance `c₁/log T` from `T'`, giving `Σ w/|T'−γ| ≈ T log T · log T / c₁`. Consequently the
Hadamard-sum route gives at most `X·log²T` on the horizontal edge after the Perron factor
`X/T`, which is not `o(X)`. **The Borel–Carathéodory route (Idea 2) or a local zero count is
genuinely required.** (Contrast: the vertical `L¹` bound tolerates the same bunching, because
each zero contributes only `2log(2T/d+2) ≍ log T` after integration, and `X^{σ₀}` supplies the
`X/T` slack.)

**Why it is new.** Phase 235 asserts the BC route is needed; this memo gives the quantitative
reason, which no file records.

---

## 10. Long shot: zero existence ⇒ unconditional refutation of two named inputs

**Class 1–2, difficulty 5.**

**Machinery combined.** `not_horizontalEdgeBound200_of_zero`
(`Phase235HorizontalEdge.lean:452`), the same local-factorization argument for
`LogDerivBound177`, `hardyZ_eq_zero_iff` / `continuous_hardyZ`
(Mathlib `NumberTheory/LSeries/HardyZ.lean`), the triple-grouped series `tripleSum232`
(`Phase232StripL.lean`), the chunked interval machinery (`Phase216BoxesA` … `Phase218BoxesD`).

**The precise new Lean statements (proposed).**

```lean
theorem exists_nontrivial_zero : ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1
theorem not_horizontalEdgeBound200_uncond : ∀ Ch : ℝ, ¬ HorizontalEdgeBound200 Ch
theorem not_logDerivBound177_uncond : ∀ c A B : ℝ, ¬ LogDerivBound177 c A B
```

**Why it is new.** No nontrivial zero of `ζ` is known to exist in the tree or Mathlib
(`Phase235HorizontalEdge.lean` header; `Phase195ZetaLogDeriv` same situation). Existence would
turn two "named inputs" into refuted ones and would also unlock many statements that
currently guard on zero existence.

**Two routes (conjecture).**
(a) *Interval sign change of `Z`.* `Z(0) = ζ(1/2) < 0` (because `ζ(1/2) = η(1/2)/(1−√2)` with
`η(1/2) > 0` by the alternating series). At `t ≈ 14.2` the first zero is known numerically; an
interval enclosure of `Z` at `t = 15` that is positive would give a zero by IVT. The
enclosure needs the triple-sum with `K ~ 10⁶` terms and a log table to `10⁶` (the existing
tables stop at 256), which is a large but mechanical computation.
(b) *Argument principle with the sharp ZFR.* On `[1−c0, 2]×[13,15]` the boundary is
zero-free by `exists_sharpWidth173_unconditional219` (for `σ ≥ 1−c0 ≥ 1−c/log 17`) and by
`riemannZeta_ne_zero_of_one_le_re`; the winding number is then computable from the argument
variation, which needs a quantitative `arg ζ` bound on the boundary (Stirling/Hadamard) that
the tree does not have.

**Honest assessment.** Route (a) is the only visible one; it is a multi-phase effort.

---

## 11. Minor glue: `η` conjugation symmetry doubles every box certificate

**Class 5, difficulty 1.**

`dirichletEta (conj s) = conj (dirichletEta s)` does not appear in the tree (grep for
`dirichletEta.*conj` is empty). Several boxes are stated only for positive `t`
(`eta_lower_certified_region232`, `Phase232BoxesFine.lean:1532`: `9/8 ≤ s.im`); with the
conjugation lemma every such certificate extends to `|s.im|`. `CertifiedRegion231` is already
`|t|`-symmetric, so the gain is confined to the 232/217/218D boxes.

```lean
theorem dirichletEta_conj (s : ℂ) : dirichletEta (starRingEnd ℂ s) = starRingEnd ℂ (dirichletEta s)
```

---

## 12. Follow-up: sharp-width height optimisation once Phase 236 lands

**Class 3, difficulty 2.**

With `VerticalLogDerivBoundCorrected235` at the **sharp** width
`σ₀(T) = 1 − c/(2log(T+2))` (the per-zero integral `2log(2T/d+2)` only needs `d ≥ c/(2log T)`,
which the sharp width supplies directly), the Phase 200 balance can be re-run with
`T(X) = exp(η√(log X))` (`sharpHeight178`, `eta178`, `Phase178PsiRateSharp.lean:76,79`) to give
`|ψ(X) − X| ≤ C·X·exp(−c'√(log X))`, strictly stronger than `psiRate173` and more robust for
every downstream absorption (Phase 172 tail, Phase 219 endpoint domination).

```lean
theorem psiRate_exp_sqrt237 {Cv Ch : ℝ} (hV : VerticalLogDerivBoundCorrectedSharp237 Cv)
    (hSmall : ∃ c0, 0 < c0 ∧ SmallStripZeroFree200 c0)
    (hH : HorizontalEdgeBoundGoodHeight235 Ch) :
    ∃ C c' X₀ : ℝ, 0 < c' ∧ ∀ X ≥ X₀,
      |psiNat173 X - (X : ℝ)| ≤ C * (X : ℝ) * Real.exp (-(c' * Real.sqrt (Real.log X)))
```

---

## Ranked summary

| Rank | Idea | Closes / weakens | Class | Difficulty | Effort | Confidence |
|---|---|---|---|---|---|---|
| 1 | Small strip at tiny `c0` (§1) | `SmallStripZeroFree200` | 2 | 3 | M | high |
| 2 | One-step BC horizontal edge (§2) | `HorizontalEdgeBoundGoodHeight235` | 1 | 3–4 | M/L | medium-high |
| 3 | χ vertical `L¹` + `L(χ₃)` Perron (§3) | `DirichletL3Rate226` | 2 | 4 | L | medium |
| 4 | `ZKRect230` at `ℚ(ω)` (§4) | `ZKRect230` | 2 | 3 | M | medium-high |
| 5 | `SmallLogDerivHyp178` from small strip (§5) | `SmallLogDerivHyp178` | 4 | 2 | S | high |
| 6 | Separation automatic (§6) | `LogDerivBoundDist235` | 3 | 2–3 | S | high |
| 7 | APDev principal split (§7) | `APDevSmallHyp172` | 2 | 4 | L | medium-low |
| 8 | `SplitPsiIdentity226` (§8) | `SplitPsiIdentity226` | 3 | 3 | M | medium |
| 9 | Zero-sum horizontal edge impossible (§9) | *negative* | 4 | 2 | S | high (as a negative) |
| 10 | Zero existence ⇒ refutations (§10) | `HorizontalEdgeBound200`, `LogDerivBound177` | 1–2 | 5 | XL | low |
| 11 | `η` conjugation (§11) | box coverage | 5 | 1 | S | high |
| 12 | Sharp-width height optimisation (§12) | strengthens `psiRate173` | 3 | 2 | S | high |

---

## Best three (why)

1. **§1 (small strip).** Every ingredient is in the tree and the argument is short. It removes
   the belief, recorded in two files, that `SmallStripZeroFree200` needs first-zero numerics:
   that is only true for `c0 ≳ 1/2`, while the ψ-rate needs any `c0 > 0`.
2. **§2 (one-step BC).** Phase 235 built precisely the upper bound, lower bound and zero-free
   discs; the only new point is that the propagation distance is `O(1/log²T)`, so one BC step
   replaces the `O(log T)`-disc chain. It closes the corrected horizontal-edge input.
3. **§3 (χ vertical `L¹`).** The natural Phase 235-style port using the complete `Ξχ` package
   and Phase 234's χ first moment; it produces the first quantitative Dirichlet/Dedekind rate.

If ideas §1 and §2 are both carried out, the only remaining input of
`psiRate_of_named200` is the vertical bound being completed in Phase 236.

---

## Deliberately not proposed (dead ends respected)

- Local zero count / pointwise `ζ'/ζ` by Jensen or winding kernels (`LocalZeroCountHyp184`,
  Phases 199, 202, 203, 184) — bypassed, not re-attempted (see §9 for the quantitative reason).
- `HorizontalEdgeBound200` as literally stated: **false** given a zero (§2 of Phase 235); the
  good-height form is the correct target.
- Contour at width exponent `β = 5/8` (Phase 173 obstruction) and the `log²`-width assembly
  (superseded by Phase 219's sharp width).
- `μ`-transfer from a Mertens power rate `κ < 3` (LEADS_OBSTRUCTIONS L8).
- `PerronHyp157` as stated (Phase 163 correction).
- The vertical `L¹` corrected bound itself: **Phase 236 is doing it** (other agents).
- Second-moment / Cauchy–Schwarz repairs of `SignedEquid` (Phases 138, 167, 168).
