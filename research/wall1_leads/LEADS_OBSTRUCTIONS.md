# LEADS FROM OBSTRUCTIONS / REFUTATIONS / CORRECTIONS

Branch `erdos-479-phase9`, HEAD at Phase 181 (Wall-1 assembly).
Mined from the final reports of Phases 157, 163, 167, 168, 169, 170, 173,
174, 175, 176, 177, 178, 179, 180, 181 and the `STATUS.md` "Key
Formalized Advances" entries tagged CORRECTION / REFUTED / blocked /
not claimed.

Every declaration name and `file:line` below was checked against the
source tree (grep / read). Mathlib names marked ✔ were checked with
`lean_local_search` through lean-lsp or by reading the vendored tree
(`.lake/packages/mathlib`). Nothing here is proved; it is a ranked map
of what the recorded obstructions leave on the table.

Scales: **Value** 1–5 (distance to closing a wall / headline), **Feas.**
1–5 (1 = new Mathlib-level theory, 5 = a few lemmas), **Rank = Value ×
Feasibility**.

---

## Ranked leads

Leads are grouped by theme for readability; the summary table at the end
is the strict Value × Feasibility ranking.

### L1. `APDevSmallHyp172` from the pieces that already exist (φ-weighted conversion)

**Claim.** `APDevSmallHyp172 k` follows from `BVChi166 2 C` (⟸
`UniformVaughanPieceMeanHyp166 K 2`) together with `psiRate173` (⟸
`psiRate_of_sharp179`), using the Phase 174 conductor grouping and a
φ-weighted version of the Phase 176 conversion. The earlier G1/G2/G3
blockers of `Phase172RemainderSplit.lean` (header §"Why Tier A is
blocked") are now all addressed except one graded-conversion lemma.

**Evidence.**
- `piAP_sub_main_le176` at `ProofGen/Erdos479/Phase176PiPsiConv.lean:503`
  concludes `≤ E/logX + E/log2 + 4X/log²X + 11√X`.
- The internal step `hmain` (`Phase176PiPsiConv.lean:568–578`) already
  proves `(1/φ)·∫₂^X dt/log²t ≤ 4X/log²X + 4√X` **by discarding the
  factor `1/φ ≤ 1`**. The sharper
  `(1/φ)·∫ ≤ (4X/log²X + 4√X)/φ` is exactly
  `mul_le_mul_of_nonneg_left (integral_log_sq_le176 hX2) (by positivity)`:
  the φ-dependence is present internally and only lost in the statement.
- `apDev172` (`Phase172RemainderSplit.lean:123`) weights by `ℓ⁻¹` and
  `(2ℓ)⁻¹` against the main term `X/((ℓ−1)logX) = X/(φ(2ℓ)logX)`
  (`totient_two_mul_prime172`, `:226`). With a `1/φ` on the `X/log²X`
  term, `Σ_ℓ ℓ⁻¹·X/((ℓ−1)log²X) = X/log²X·Σ_ℓ 1/(ℓ(ℓ−1)) = O(X/log²X)`
  (the harmonic sum converges).
- `psiAP_two_mul_prime_correction_norm_le174`
  (`Phase174ConductorGroup.lean:662`):
  `‖ψ(X;2ℓ,1) − φ(2ℓ)⁻¹ Σ_{d|2ℓ} Σ^*_{ψ mod d} ψ(X,ψ)‖ ≤ 3logX`;
  `psiAP_two_mul_prime_eq_grouped174` (`:649`).
- `psiRate173` (`Phase173PsiRate.lean:97`) supplies the principal term
  `|ψ(X)−X| ≤ C X/log²X`; `BVChi166` (`Phase166BV.lean:593`, via
  `bvChi166_of_uniformVaughanPieceMeanHyp166`, `:605`) supplies
  `Σ_{2≤q≤Q}Σ^*‖ψ(X,χ)‖/φ(q) ≤ C X/log²X` for `Q = levelCut172 X`.
- Trivial exception cost: `#E4'`/`#Ek'` are prime divisors of a fixed
  conductor; summed with weight `1/ℓ` this is `O(log²X) = o(X/log²X)`.
- Both `piAP_sub_main_le176` and the Phase 174 grouping are currently
  *unused*: their only references outside their own files are `Main.lean`
  documentation lines (1488, 1477). The assembly would be their first
  consumer.

**What is missing exactly.** `PsiAPDevBound175`
(`Phase175PiPsi.lean:66`) is *ungraded in n* (`∀ n ≤ X, |ψ(n;q,a) −
n/φ| ≤ E`), while `BVChi166` is stated at `X` only. Two honest fixes:
(a) redo `integral_abel_dev_le176` with a graded deviation
`E(n) = C n/log²n` (then `∫ E(t)/(t log²t) ≤ C∫dt/log⁴t`), which is
legitimate because `BVChi166` holds for *every* `n`; or (b) prove a
maximal (`sup_{n≤X}`) variant of `BVChi166`. Neither exists in the tree.

**Effort** S for the φ-weighted restatement; M for the full assembly.
**Value** 5, **Feas.** 4, **Rank 20.**
**Mathlib needed.** `mul_le_mul_of_nonneg_left`, `Finset.sum_le_sum`
(core); `DirichletCharacter.LFunction_ne_zero_of_one_le_re` ✔ is not
needed here. No new Mathlib theory.
**Worth a phase?** Yes — highest expected payoff: it retires a named wall
(`APDevSmallHyp172`) into already-named ones instead of a new one.

---

### L2. Cubic sums are over-strengthened: only `Re S₁` is needed

**Claim.** For `ℓ = 3`, `a = 4`, each `z = powResidueVal169 p 3 4`
satisfies `z³ = 1`; hence `S₄ = S₁`, `S₅ = S₂`, `S₂ = conj S₁`, so
`Σ_{j∈{1,2,4,5}} S_j = 4·Re S₁` is **real**. The proof of
`splitM4_three_ge170` only needs `|Re S₁| ≤ X/(100 log X)`, strictly
weaker than `CubicCharSumSmall170` (`Σ‖S_j‖ ≤ X/(25 logX)`, which is
`4‖S₁‖ ≤ X/(25 logX)`).

**Evidence.**
- `elemSplit_M4_three170` (`Phase170NotAvgCheb.lean:389`),
  `splitM4_three_ge170` (`:406`), `CubicCharSumSmall170` (`:457`),
  `ℓ3SplitLowerHyp170_of_cubic` (`:467`),
  `not_AveragedChebotarevHypFour_of_cubic170` (`:485`).
- `powResidueVal169_spec` (`Phase169AvgCheb.lean:282`): third component,
  `a = 4 → z^ℓ = 1`.
- `Complex.inv_eq_conj` ✔ (`Mathlib/Analysis/Complex/Basic.lean:359`):
  `‖z‖ = 1 → z⁻¹ = conj z`; with `z³ = 1`, `z² = z⁻¹`, so `z² = conj z`.

**What is missing exactly.** Only the arithmetic of the two lemmas
`S_{j+3} = S_j`, `S₂ = conj S₁`, and the re-derivation
`A/3 − (2/3)|Re S₁| ≥ 1/6 − 1/100`. The `Im S₁` part (a sextic phase
split) is then not part of the target at all.

**Effort** S. **Value** 3, **Feas.** 5, **Rank 15.**
**Mathlib needed.** `Complex.inv_eq_conj` ✔,
`Complex.mul_conj` ✔ (`Basic.lean:585`), `Complex.normSq`.
**Worth a phase?** Yes as a cheap correction; it also sharpens the open
statement to "count of `p` with `2` a cubic residue" (a Chebotarev density
for `ℚ(ζ₃, ∛2)`), which is the honest obstruction.

---

### L3. Kummer sums for `a = 4` collapse: `S_{j+ℓ} = S_j`, `S_{ℓ−j} = conj S_j`

**Claim.** In `kummerDev172`'s first sum (`a = 4`), every index residue
appears twice and conjugate-pairs cancel in the count: the sum equals
`4·Σ_{j=1}^{(ℓ−1)/2}‖S_j‖` (odd prime ℓ). Moreover the **signed** double
sum is exactly `2(ℓ·N₁ − N)` where `N₁ = #{p ∈ apFinset169 :
2 is an ℓ-th power residue mod p}`; i.e. the expansion only requires the
deviation `|N₁ − N/ℓ|`, not the full norm sum.

**Evidence.**
- `kummerDev172` (`Phase172RemainderSplit.lean:133`), first index set
  `((range (2ℓ)).erase 0).erase ℓ`;
  `KummerCharRemainder172` (`:160`).
- `kummerCharSum169` (`Phase169AvgCheb.lean:330`), `powResidueVal169_spec`
  (`:282`): `z^ℓ = 1` for `a = 4`; `z^{2ℓ} = 1` gives `|z| = 1`.
- Orthogonality over `μ_ℓ`: `Σ_{j=0}^{ℓ−1} S_j = ℓ·N₁`, so
  `2Σ_{j=1}^{ℓ−1}S_j = 2(ℓN₁ − N)`.

**What is missing exactly.** The norm hypothesis is strictly stronger than
the signed Chebotarev count. It does not unlock a proof (Chebotarev for
`ℚ(ζ_ℓ, 2^{1/ℓ})` is absent), but it removes the phase-split part of
the target.

**Effort** S. **Value** 3, **Feas.** 5, **Rank 15.**
**Mathlib needed.** `Finset.sum_congr`, root-of-unity orthogonality
(`Complex.isPrimitiveRoot_exp` ✔ used in `Phase169AvgCheb.lean:186`).
**Worth a phase?** Yes, batched with L2 as one "corrections" phase.

---

### L4. Exact `N(T)` corollary of the Phase 181 disc count

**Claim.** `exists_sum_divisor_riemannXi181_le` gives the disc count
`O(R log R)`; the actual `N(T) = #{zeros with |Im| ≤ T}` corollary (the
report's "next step") is immediate and is the input a Hadamard product
would consume. No gap/isolation claim is intended: this is a derived
corollary, not a new bound.

**Evidence.** `exists_sum_divisor_riemannXi181_le`
(`Phase181ZeroCount.lean:119`); strip zeros lie in `closedBall 2 (T+2)`
since `Re ∈ [0,1]`; `riemannXi181_zero_iff` (`:46`);
`riemannXi181_two_ne_zero` (`:59`).
**Effort** S. **Value** 3, **Feas.** 5, **Rank 15.**
**Mathlib needed.** `MeromorphicOn.divisor` and its support API;
`AnalyticOnNhd.sum_divisor_le` ✔ (`JensenFormula.lean:384`).
**Worth a phase?** Only as a sub-step of L5; it is a 1-file corollary.

---

### L5. Hadamard factorization of Ξ is the missing piece for the sharp zero-free region

**Claim.** `N(T) ≪ TlogT` (L4) supplies the convergence input
`Σ_ρ 1/|ρ|² < ∞` for the genus-1 canonical product of Ξ. A Weierstrass–
Hadamard product
`ξ(s) = e^{a+bs}·∏_ρ (1−s/ρ)e^{s/ρ}` gives the partial fraction of `ξ'/ξ`,
hence of `ζ'/ζ`, and therefore `ZeroPrincipalPartHyp177`: at a zero
`ρ₀ = β₀+it`,
`Re(ζ'/ζ)(σ+it) = −1/(σ−1) + Σ_ρ (σ−β)/|s−ρ|² + O(log) ≥ 1/(σ−β₀) − K log`,
because every zero term is `≥ 0` for `σ > 1`. That is exactly the
statement at `Phase177SharpWidth.lean:411`; it needs no local zero count.
The product does **not** by itself give `LogDerivBound177`: bounding
`|Σ_ρ 1/(s−ρ)|` needs a *window* count `N(t+u) − N(t−u) ≪ u log t`, which
the global disc count does not supply (Jensen cannot subtract far zeros).
That second bound becomes available only after the sharp ZFR is known, by
Borel–Carathéodory on a zero-free disc (see L5b).

**Evidence.**
- `ZeroPrincipalPartHyp177` (`Phase177SharpWidth.lean:411`) and
  `LogDerivBound177` (`:392`); the docstring at `:403–410` already says
  "Classically it comes from Hadamard factorization instead."
- `riemannZeta_ne_zero_of_logDeriv_zeroPrincipalPart177`
  (`Phase177SharpWidth.lean:497`), `exists_riemannZeta_ne_zero_sharp177`
  (`:660`).
- `exists_sum_divisor_riemannXi181_le` (`Phase181ZeroCount.lean:119`).
- Mathlib zero-set API that does exist: `riemannZetaZeros`,
  `isDiscrete_riemannZetaZeros`,
  `IsCompact.inter_riemannZetaZeros_finite`
  (`Mathlib/NumberTheory/LSeries/ZetaZeros.lean`).

**What is missing exactly.** Mathlib has Jensen's formula and Blaschke
factors (project `blaschke180`, `Phase180Jensen.lean`) but **no
Weierstrass factorization / canonical product theorem for entire
functions of finite order** (grep of the whole Mathlib tree: only
`StoneWeierstrass` and the elliptic `℘` function). Note also that the
Phase 181 disc count cannot by itself isolate zeros at scale `1/logT`:
Jensen centred at 2 gives only a global count, and a zero can be factored
out of an upper bound but never lower-bounded by one (Phase 180
`count_le_of_bound`, `Phase180ArgPrinciple.lean:613`, needs both
`‖f‖ ≥ c₀` and `‖f'‖ ≤ M` on the boundary). The product is what supplies
the missing lower bound.

**Effort** L. **Value** 5, **Feas.** 2, **Rank 10.**
**Mathlib needed.** Weierstrass factorization for order-≤1 entire
functions (absent); `AnalyticOnNhd.sum_divisor_le` ✔,
`MeromorphicOn.divisor`, `Complex.canonicalFactor` ✔ (used in
`Phase180Jensen.lean:47`).
**Worth a phase?** Yes, but it is a multi-phase Wall-1 investment: first
the product for order ≤ 1 (a real Mathlib contribution), then the
`ξ'/ξ` partial fraction.

---

### L5b. Sharp ZFR from `ZeroPrincipalPartHyp177` alone (drop `LogDerivBound177` from the ZFR route)

**Claim.** The classical 3-4-1 proof at `σ > 1` needs only the
principal-part inequality, not the log-derivative norm bound:
`additive_three_four_one` (σ>1) + `exists_neg_logDeriv_zeta_le` (real axis)
+ `ZeroPrincipalPartHyp177 K` (at the zero) give `SharpWidth173 c'` with
`c'` depending on `K, C₁`. Phase 177's BC assembly (`delta177` with both
`B` and `K`) is a different, more roundabout route.

**Evidence.**
- `three_four_one_trig_nonneg` (`Phase177SharpWidth.lean:137`),
  `additive_three_four_one` (`:207`), `exists_neg_logDeriv_zeta_le`
  (Phase 177 report).
- `ZeroPrincipalPartHyp177` (`Phase177SharpWidth.lean:411`); the current
  headline `riemannZeta_ne_zero_of_logDeriv_zeroPrincipalPart177`
  (`:497`) takes *both* `hLD` and `hZPP`; `delta177` (`:424`) uses
  `3C₁+4K+2B`.
- Sketch: at `σ = 1+δ`, `t = γ₀`, `0 ≤ 3(−ζ'/ζ)(σ) + 4Re(−ζ'/ζ)(σ+it) +
  Re(−ζ'/ζ)(σ+2it)`; the first and third terms are `≤ 1/δ + C₁`
  (Dirichlet series), the middle is `≤ −1/(σ−β₀) + Klog`; hence
  `1/(σ−β₀) ≤ 1/δ + C₁ + Klog`, so `β₀ ≤ 1 − c'/(log)` at `δ = c/log`.

**What is missing exactly.** Only the proof (M effort); all ingredients
exist. It makes `ZeroPrincipalPartHyp177` the single Wall-1 target and
makes L5 sufficient for the ZFR.

**Effort** M. **Value** 4, **Feas.** 4, **Rank 16.**
**Mathlib needed.** none new: real-analysis order lemmas plus the
project's existing `exists_neg_logDeriv_zeta_le`.
**Worth a phase?** Yes — cheapest path that turns the Hadamard target
(L5) into the sharp zero-free region.

---

### L6. Per-character Perron template: `ψ(X,χ)` and `M(X,χ)`

**Claim.** Phase 179's Λ-Perron machinery generalises from `−ζ'/ζ` to
`−L'/L(·,χ)` with Mathlib's existing L-series lemmas, giving Perron
inversion for `ψ(X,χ)` (and, with `1/L`, for `M(X,χ)` via the Phase 163
template). This is the analytic half of the AP ψ-rate that L1 needs for
the non-principal part.

**Evidence.** `Phase179PerronRect.lean`: `hasSum_lamC179`,
`perron_integral_eq_tsum179`, `perron_corrected179`,
`boundary_perronIntegrand179` (`:609`), `perronRectAux179` (`:823`).
Mathlib: `DirichletCharacter.LSeries_twist_vonMangoldt_eq` ✔
(`NumberTheory/LSeries/Dirichlet.lean:412`),
`DirichletCharacter.LSeriesSummable_twist_vonMangoldt` ✔ (`:405`),
`DirichletCharacter.deriv_LFunction_eq_deriv_LSeries` ✔
(`DirichletContinuation.lean`), `DirichletCharacter.LFunction_eq_LSeries` ✔,
`DirichletCharacter.LFunction_ne_zero_of_one_le_re` ✔
(`Nonvanishing.lean`), `Nat.tendsto_card_prime_modEq_mul_log_div_atTop` ✔
(`WeakPNT.lean`).

**What is missing exactly.** An L-zero-free region in a rectangle
(only Re ≥ 1 nonvanishing exists in Mathlib), i.e. a named
`SharpWidth`-style input for each `L(·,χ)`, plus the rectangle identity
for `X^s/s·(−L'/L)` (the pole at 1 has residue `X/φ` for the principal
character, none for non-principal). The inversion itself is reachable now.

**Effort** M (inversion + conditional rate) / L (zero-free input).
**Value** 4, **Feas.** 3, **Rank 12.**
**Worth a phase?** Yes: a phase proving `ψ(X,χ)` Perron inversion and a
conditional AP ψ-rate would convert the AP character input of L1 into a
named, reusable hypothesis.

---

### L7. Mertens-rate exponent `1/3` is not the optimum of the existing balance

**Claim.** `exists_contourErr159_le_div_log_rpow`
(`Phase159MertensRate2.lean:643`) fixes `T = (logN)^{4/3}`. The same
proved inputs at `T = (logN)^{40/29−o(1)}` give the bound
`N/(logN)^{11/29−o(1)}` (using `delta159_ge`, `:401`, exponent `29/40`);
using the sharper width exponent `5/8` inside the same bookkeeping the
optimum is `3/5−o(1)`. The exponent directly feeds
`exists_mertens_X0_exp_bound163` (`Phase164UniformBT.lean:472`) and hence
`mertensSum_norm_le_epsilon_fixed166` (`Phase166BV.lean:561`), where
`X₀(ε) ≲ exp((C/ε)^{1/κ})`.

**Evidence.** `delta159_ge` (`:401`), `delta159_mul_log_ge` (`:491`,
proved only at `T = L^{4/3}`), `exists_contourErr159_le_div_log_rpow`
(`:643`), `exists_mertensReal_abs_le_div_log_rpow_v3_corrected163`
(`Phase163Perron.lean:2652`), `exists_mertens_X0_exp_bound163`
(`Phase164UniformBT.lean:472`), `mertensSum_norm_le_epsilon_fixed166`
(`Phase166BV.lean:561`).

**What is missing exactly.** A general-`T` form of `delta159_mul_log_ge`
(one rpow computation) and a re-run of the squeeze at the new height;
nothing new about ζ.

**Effort** M. **Value** 3, **Feas.** 4, **Rank 12.**
**Mathlib needed.** `Real.rpow_mul`, `Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero`
✔ (used at `Phase159MertensRate2.lean:638`).
**Worth a phase?** Maybe: it is a pure win on a headline exponent, but it
does not move any wall (the μ-transfer needs `κ ≥ 3`, L8).

---

### L8. μ-transfer from Mertens needs exponent `κ ≥ 3`; what is missing exactly

**Claim.** The documented transfer
`∫₂^X log(X/t)/(t(logt)^κ)dt ≍ (logX)^{1−κ}` reaches the `(log)^{-2}`
ψ-rate only for `κ ≥ 3`. Phase 163 gives `κ = 1/3`. Alternatively, keeping
the exact Stirling main term `S(y) = ylogy − y + O(logy)` removes the
`κ`-loss but replaces it by asymptotics of `Σ_{e≤X} μ(e)/e` and
`Σ μ(e)loge/e` (the latter is not absolutely convergent: `ζ'/ζ²` has a
double pole at 1), i.e. a PNT-with-error input.

**Evidence.** `psiNat173_eq_sum_mu173` (`Phase173PsiRate.lean:1209`),
`lam_eq_sum_log_mul_mu173` (`:1178`), insufficiency documented at
`Phase173PsiRate.lean:51–63`; rate at `Phase163Perron.lean:2652`.
**Effort** L. **Value** 2, **Feas.** 3, **Rank 6.**
**Mathlib needed.** Stirling for `log ∏` (`Real.log_factorial`-style,
present); no new theory for the negative result.
**Worth a phase?** No on its own; record the `κ ≥ 3` requirement so the
`T`-height work (L7) is not oversold as closing the ψ-rate.

---

### L9. Compact piece `|Im| ≤ 2`: `SmallLogDerivHyp178` and `SmallImInvBoundHyp160`

**Claim.** The two named compact-piece inputs could in principle be
discharged by an explicit zero-free rectangle `Re ≥ 1/2`, `|Im| ≤ 2`
(first zero `|Im| ≈ 14`), but this needs verified numerical zero data that
does not exist in Mathlib.

**Evidence.** `SmallLogDerivHyp178` (`Phase178PsiRateSharp.lean:104`),
`SmallImInvBoundHyp160` (`Phase161MertensRate3.lean:72`);
`riemannZeta_ne_zero_of_one_le_re` ✔
(`Mathlib/NumberTheory/LSeries/Nonvanishing.lean:417`) is the only
strip/line non-vanishing in Mathlib; `riemannZetaZeros` and
`isDiscrete_riemannZetaZeros` ✔ give discreteness but no gap.
**Effort** L. **Value** 4, **Feas.** 2, **Rank 8.**
**Mathlib needed.** A verified zero-free rectangle (interval arithmetic /
Rouché on an explicit contour; `Phase180ArgPrinciple.count_le_of_bound`
is a starting point).
**Worth a phase?** Not yet: it removes one named input of three, and the
two others (L5) are deeper.

---

### L10. `UniformPsiMeanHyp164` is expected false; the corrected BT is not consumed

**Claim.** Phase 165's scale check says `UniformPsiMeanHyp164`
(`Phase164UniformBT.lean:130`) fails by a log factor, so the Phase 164
headline `uniformBT_prime_of_uniformPsiMeanHyp164Ex` (`:287`) is
(heuristically) vacuous; the scale-consistent `UniformPsiMeanHyp165Log`
(`Phase165PsiMean.lean:85`) with headline
`uniformBT_prime_of_uniformPsiMeanHyp165Log165_ex` (`:745`) has **no
downstream consumer**. This is a correction that was recorded but never
propagated.

**Evidence.** `Phase164UniformBT.lean:130`, `:239`, `:287`;
`Phase165PsiMean.lean:85`, `:745`; heuristic only (a rigorous lower bound
would be BDH-strength, and is not claimed).
**Effort** S. **Value** 2, **Feas.** 5, **Rank 10.**
**Mathlib needed.** none.
**Worth a phase?** Only as a labelling fix; no proof moves.

---

### L11. Corrected `AveragedChebotarev` never propagated to the old terminal masters

**Claim.** `AveragedChebotarevHypFour` (`Phase134AvgChebotarev.lean:67`)
is incompatible with the corrected main term
(`not_corrected_and_original169`, `Phase169AvgCheb.lean:1273`) and is
conditionally refuted (`not_AveragedChebotarevHypFour_of_ℓ3SplitLowerHyp170`,
`Phase170NotAvgCheb.lean:153`). Yet at least these theorems still take
it as a hypothesis: `Phase141AssemblyV2.lean:80,124,131,140,147,162`,
`Phase140Delta162.lean:554`, `Phase145DeltaParam.lean:880,900`,
`Phase146TerminalFam.lean:49,72,87`, `Phase147DeltaParam2.lean:998,1019,1040`,
`Phase168TerminalRepair.lean:651,668,679`. The live replacement is the
Phase 171 master (`A_infinite_of_KMNCharRemainder_SignedEquid_abc171`,
`Phase171CorrectedMaster.lean:156`) and `UBAveragedHypFour_of_corrected169`
(`Phase169AvgCheb.lean:932`).

The same pattern affects `SecondMomentHypFour`
(`Phase138SignedMoment.lean:134`): its terminal consumers
(`Phase141AssemblyV2.lean:81`, and the `k = 162`/parametric corollaries)
are vacuous *if* the good regime is eventual, with the corrected bound
`CorrectedSecondMomentBoundFour` (`Phase167SecondMoment.lean:175`)
explicitly not a terminal substitute (Phase 167/168 barrier C).

**What is missing exactly.** Cheap corrected variants at `k = 162`
(`Phase140`) and for the parametric families (`2·3^e`, `2^s·3`) by
replaying the Phase 171 argument; the coefficient audit is already done
(Phase 171). This is bookkeeping, not new mathematics: all variants remain
conditional.
**Effort** S. **Value** 1, **Feas.** 5, **Rank 5.**
**Mathlib needed.** none.
**Worth a phase?** No; do it inside another phase if the family spread
matters.

---

### L12. Literal `PerronRectHyp178` in the range `δ ≤ 1/2`

**Claim.** `perronRectAux179` (`Phase179PerronRect.lean:823`) proves the
`PerronRectHyp178` inequality only for heights with
`c'/log(T+2) ≤ 1/2`; the literal `PerronRectHyp178`
(`Phase178PsiRateSharp.lean:121`) for those heights is a restatement away.
The remaining range `δ > 1/2` genuinely needs ζ zero-free for
`Re < 1/2, |Im| < 2` (report Phase 179, blocker 1).
**Evidence.** `Phase178PsiRateSharp.lean:121`, `Phase179PerronRect.lean:823`,
`psiRate_of_sharp178` (`:1276`), `psiRate_of_sharp179`
(`Phase179PerronRect.lean:1007`).
**Effort** S–M. **Value** 1, **Feas.** 4, **Rank 4.**
**Worth a phase?** No; the live route already bypasses it.

---

### L13. `ZetaInvBoundHyp157` is now derivable from Phase 160 + Phase 161

**Claim.** `ZetaInvBoundHyp157` (`Phase157MertensRate.lean:524`) demands a
`1/ζ` bound on `1 − width157 ≤ Re ≤ 2`; `ZetaInvBoundHyp160`
(`Phase160StripLower.lean:544`, discharged for `|Im| ≥ 2`) plus
`SmallImInvBoundHyp160` (`Phase161MertensRate3.lean:72`, discharged for
`Re ≥ 1`) covers the same region with different constants, so Phase 157's
conditional assembly becomes Perron-only (and Perron is then corrected,
`perron_corrected163`). This is a superseded route, not a live wall.
**Evidence.** `mertensReal_abs_le_contourErr157` (`Phase157MertensRate.lean:565`),
`contourErr157_ge` (`:733`), `not_perronHyp157` (`Phase163Perron.lean:2292`).
**Effort** M. **Value** 1, **Feas.** 4, **Rank 4.**
**Worth a phase?** No; the unconditional rate already exists.

---

### L14. `conductorCoeff168` does not transfer to the Phase 174 G2 grouping (checked negative)

**Claim.** Phase 174's conductor grouping does **not** help the Phase 168
Q2 blocker. `conductorCoeff168` (`Phase168TerminalRepair.lean:607`) is
indexed by `d ∣ ord_p(4)` where `ord_p(4)` is the *p-dependent* conductor
of the Kummer character at `p`; the coefficient depends on `(d, A, q)`
jointly. Phase 174's grouping `Σ_{χ mod q} = Σ_{d|q} Σ^*_{ψ mod d}`
(`sum_eq_sum_primitive_of_lift174`, `Phase174ConductorGroup.lean:454`;
`sum_card_primitive_eq_totient174`, `:505`) is for a **fixed** level `q`,
so it cannot flatten a conductor that varies with `p`. The per-group
large-sieve application still pays `8(N+Q²)` per group
(`group_coeff_largeSieve_le`, `Phase138SignedMoment.lean:547`), which is
the recorded barrier (C).
**Effort** S to record. **Value** 0, **Feas.** 5, **Rank 0.**
**Worth a phase?** No. Keep as a recorded dead end to avoid re-attempting
it.

---

### L15. No mod-9 character decomposition for the cubic sums (checked negative)

**Claim.** No fixed-modulus (in particular mod-9) Dirichlet character can
decide cubic residuacity of 2 at `p ≡ 1 (mod 6)`: `2` is a cubic residue
mod 43 and a non-residue mod 7, both `≡ 7 (mod 9)`.
**Evidence.** `two_pow_fourteen_mod43_eq_one170`
(`Phase170NotAvgCheb.lean:493`), `two_pow_two_mod7_ne_one170` (`:503`).
**Effort** S. **Value** 0, **Feas.** 5, **Rank 0.**
**Worth a phase?** No; the only remaining route at `ℓ = 3` is cubic
reciprocity / Chebotarev for `ℚ(ζ₃, ∛2)` (Eisenstein integers absent from
Mathlib).

---

## Summary table

Sorted by Rank (Value × Feasibility):

| # | Rank | Lead | Value | Feas. | Effort | Phase? |
|---|------|------|-------|--------|--------|--------|
| L1 | **20** | `APDevSmallHyp172` from BV + ψ-rate + φ-weighted conversion | 5 | 4 | S–M | yes |
| L5b | **16** | Sharp ZFR from `ZeroPrincipalPartHyp177` alone | 4 | 4 | M | yes |
| L2 | 15 | Cubic: only `|Re S₁|` needed | 3 | 5 | S | yes (batch) |
| L3 | 15 | Kummer symmetries / signed count | 3 | 5 | S | yes (batch) |
| L4 | 15 | Exact `N(T)` corollary | 3 | 5 | S | as sub-step |
| L6 | 12 | Per-character Perron for `ψ(X,χ)`/`M(X,χ)` | 4 | 3 | M–L | yes |
| L7 | 12 | Mertens height re-optimization (`1/3` → `11/29`/`3/5`) | 3 | 4 | M | maybe |
| L5 | 10 | Hadamard factorization ⟹ `ZeroPrincipalPartHyp177` | 5 | 2 | L | yes (long) |
| L10 | 10 | `UniformPsiMeanHyp164` correction not propagated | 2 | 5 | S | no |
| L9 | 8 | Compact piece `|Im| ≤ 2` | 4 | 2 | L | not yet |
| L8 | 6 | μ-transfer needs `κ ≥ 3` | 2 | 3 | L | no |
| L11 | 5 | Corrected AC not propagated to old masters | 1 | 5 | S | no |
| L12 | 4 | Literal `PerronRectHyp178` for `δ ≤ 1/2` | 1 | 4 | S–M | no |
| L13 | 4 | `ZetaInvBoundHyp157` from 160+161 | 1 | 4 | M | no |
| L14 | 0 | `conductorCoeff168` vs G2: dead end | 0 | 5 | S | no |
| L15 | 0 | mod-9 cubic decomposition: dead end | 0 | 5 | S | no |

---

## Three-item shortlist

1. **L1 — `APDevSmallHyp172` from the existing package.** It is the only
   lead that retires a named terminal-adjacent wall using results already
   in the tree (Phase 166 BV, 174 G2, 176 conversion, 179 ψ-rate), with
   the φ-dependence already present inside `piAP_sub_main_le176`'s proof.
   The one genuinely missing lemma is the graded Abel deviation; the
   φ-weighted restatement can be done today.
2. **L5b — sharp ZFR from `ZeroPrincipalPartHyp177` alone.** All
   ingredients already exist (`additive_three_four_one`,
   `exists_neg_logDeriv_zeta_le`, `three_four_one_trig_nonneg`), so this is
   a pure-assembly phase that removes `LogDerivBound177` from the ZFR
   route and turns Wall 1 into the single target L5. Borel–Carathéodory on
   the resulting zero-free disc then recovers the log-derivative bound
   needed by the ψ-rate.
3. **L6 — per-character Perron for `ψ(X,χ)`.** It reuses Phase 179's
   kernel/rectangle machinery on top of Mathlib's
   `LSeries_twist_vonMangoldt_eq` / `deriv_LFunction_eq_deriv_LSeries`, and
   is the natural home for the non-principal part that L1 currently feeds
   through `BVChi166`.

Cheap batched extras: L2 + L3 + L4 fit in one short phase and correct
three open statements without new theory.
