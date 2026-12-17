# IDEA_D_meta — Meta-analysis of the project's own obstructions

**Lens:** cross-checking the obstruction/correction record (Phases 11–217) for
stale blockers, hidden equivalences, boundary constants, and untried
combinations. **Method:** every `PHASE*_FINAL_REPORT.md` from 128 onward read
in full (185–214 read individually; 128–184 read individually; 212, 215–217
have no final report — commit messages + Lean headers used instead), 11–127
skimmed by verdict extraction, plus `ProofGen/Erdos479/AGENTS.md`,
`erdos-479-research/STATUS.md`, `research/ROADMAP_Erdos479.md`,
`research/wall1_leads/{LEADS_OBSTRUCTIONS,LEADS_STRUCTURAL}.md`, and the Lean
headers/proofs of Phases 9, 21, 22, 166, 171, 177, 183, 185, 196, 197, 199,
200, 201, 202, 203 where a verdict depended on exact quantifiers.
`research/breakthrough/` did not exist before this file.

**Honesty / scope.** This is a research memo, not a proof. No Lean file was
edited and no build was run (markdown deliverable only). Every "re-check
passes" below means *the recorded proof text already establishes the stronger
statement modulo dropping a weakening step* — it still needs formalizing.
Computational checks mentioned are evidence, never proof. Erdős 479 remains
**OPEN**; no infinitude is claimed anywhere below.

**Documentation staleness warning (load-bearing).** `AGENTS.md` (Erdos479)
still cites the Phase 141 package (`AveragedChebotarevHypFour +
SecondMomentHypFour`) as the "terminal form" and Phase 184 as baseline;
`STATUS.md` stops at Phase 185; the roadmap's Wall-1 update stops at 184.
All three lag the tree by ~30 phases and cite at least two refuted packages
as live. Trust the phase reports + Lean headers, not these summaries.

---

## (i) Stale blockers — old verdicts whose blocker has since been discharged

| # | Old verdict | Phase | Now-available ingredient | Re-check verdict |
|---|---|---|---|---|
| S1 | "(log)²-width ZFR is the unconditional endpoint; sharp `1/log` width unproved (needs `LocalZeroCountHyp184`)" | 196/197 (endpoint stated), 199–203 (repeated) | The 196/197 proofs themselves bound the error by `‖a‖+2+½C_d·log(|t|+2)` (digamma **log** bound, Phase 188) and then weaken `log ≤ log²` (`hLsq`, `hKL2` in `Phase196PrincipalPart.lean`; same in 197 third slot). Assembly (`exists_sharpWidth185_of_principalPart185`, Phase 185) needs only the linear-error `PrincipalPartAt185` + `ReLogDerivBound183`. | **REOPEN — endpoint is stale.** Dropping the weakening gives `PrincipalPartAt185`-type bound with `K·log` and third slot `C·log`, hence `SharpWidth173 c'` unconditionally (modulo adding `1≤σ` to the 185 quantifier, which the assembly only ever evaluates at `σ=1+δ/log>1`). See Idea I1. Highest-value find in this memo. |
| S2 | "ψ-contour route closed: `T≫(logX)²` (Perron) vs `T≪(logX)^{8/5}` (vertical) incompatible" | 173 (`psiContourErr173_lower173`) | Width is no longer polynomial: (log)² width (197), and by S1 sharp `1/log` width. Phase 199 already rebalanced at (log)² width with `T=(logX)⁴`. | **Stale.** The obstruction is proved only at β=5/8 polynomial width; it is a route-bound, not a rate refutation (173 itself says so). Balance arithmetic must be redone at polylog width — 199 did it for (log)². |
| S3 | "Contour obstruction: `contourErr157 ≥ c·N(logN)^{1/5}` for every `T`; no Mertens rate" | 157 | β=5/8<1 discharged in 158 (`exists_riemannZeta_ne_zero_interp01_v2`), then 159/163 rate proved. | **Stale (already superseded in-tree).** Cited here because 157's "route closed" language still echoes in summaries. |
| S4 | "Log-derivative bound needs digamma asymptotics (Mathlib TODO: Gauss representation absent); third slot blocked" | 185 §2, 183 (L5b "miner sketch invalid; needs digamma log at reflected point") | Gauss representation + log bound proved: `exists_norm_digamma_le_log188` (186/188), extended to `½≤Re≤1` (196) and `|Im|≥1/4` (200). | **Discharged.** The exact input 183/185 named as missing now exists, and is precisely what makes S1 work. |
| S5 | "Sharp assembly blocked by strip cap `r≤(1−Reρ)/4` and quadratic `K'log²` error" | 185 (obstructions 1–2, both formalized) | 196 restricted principal part at `σ≥1` only: no isolation radius, no cap; all other zero terms dropped as nonnegative (`zeroSummand_re196`). | **Stale.** The obstructions are exact *for the Phase 184 near-principal-part*, which the 196 route bypasses entirely. 185's own assembly (`PrincipalPartAt185`) is the correct interface and is now feedable (S1). |
| S6 | "`LogDerivBound177` circular: polynomial `1/ζ` bound (Phase 160, exponent 15/32) forces polynomial loss `|t|^{15/32}`" | 177 BC analysis | Partial fractions (195) give `Re(ζ'/ζ)` pointwise on `Re>1` by dropping nonnegative zero terms — no `1/ζ` bound, no BC disc needed. 183 assembly needs only the **real-part** third slot `ReLogDerivBound183`, not the norm bound. | **Bypassed for the ZFR.** The *norm* bound `LogDerivBound177` is still open (needs local count, I6), but nothing in the sharp-width route needs it anymore. |
| S7 | "`LocalZeroCountHyp182` is inconsistent" (count = order at centre impossible for `w₀≥2`) | 182, corrected 184 | `LocalZeroCountHyp184` (multiplicity-aware: `count(ρ,h) ≤ m(ρ)+C·h·log(|Imρ|+h+2)`) + repair lemmas (`order_le_localZeroCount182`, `localZeroCount182_eq_order_of_isolation`). | **Repaired in-tree.** Any text citing the 182 form as the target is stale; 184 is the live statement (and still named/open — see S9). |
| S8 | "Isolation will follow from `N(T)≪TlogT`: zeros in disc radius `c/logT` number <1 for small `c`" | 181 recommendation | Jensen sandwich (203): the `R`-optimized Jensen bound is `≥ h·(c₀+c₁)` for every radius; global count cannot localize. | **Plan dead (proved obstruction, 203).** Do not retry "global count ⇒ isolation". |
| S9 | "Local count via Hadamard+Jensen gives error `O(T²K)`, radius-independent, cannot reach `h·logT`" | 199 (`localZeroCount184_not_from_jensen199`) | 203 sharpens tail to `exp(−O(TlogT))` (no distance factor at centre, affine upper side) — still linear in `T`. | **Verdict stands, strengthened, but scope narrowed:** it kills *pointwise* local count via Jensen. It does **not** kill ψ-rate, which needs only *integral* log-derivative bounds (I2). Summaries conflating the two overstate the blocker. |
| S10 | "First-moment route misses `LocalZeroCountHyp184` by exactly `logT`" (truncated first moment is `O(log²T)`, budget `O(logT)`) | 202 (`firstMoment_route_insufficient202`) | Pairing: the partial-fraction summand is `z/(ρ(z−ρ))`, absolutely summable over far zeros (`Σ|z|²/|ρ|³`-type decay), unlike `Σw/|ρ|` which diverges. The `O(log²T)` first moment (202) is *sufficient* for integral bounds. | **Pointwise verdict stands; integral consequence reversed.** 202's `log²` is enough for `∫‖ζ'/ζ‖≪Tlog²T` (I2) even though it fails for sup-norm winding counts. |
| S11 | Phase 162 headline: Mertens rate "under `PerronHyp157` only" | 162 | 163 refutes `PerronHyp157` for every `C_p` (`not_perronHyp157`, kernel jump `μ(N)/2` at `n=N`) and proves corrected Perron + unconditional rate. | **162 headline vacuous (163 correction record says so explicitly).** 157/159/161 conditional assemblies remain formally true but their `PerronHyp157` inputs are false; downstream must cite `perron_corrected163` (164 does). |
| S12 | Terminal package = `AveragedChebotarevHypFour + AbcPow10 + SecondMomentHypFour` | 141 (still cited in AGENTS.md) | 169: original AC main term incompatible with expansion (`not_corrected_and_original169`, ℓ=3: `1/6` vs `1/9`); 170: `¬AC` conditional; 167/168: SecondMoment/CS route fails in good regime (`×4` over budget, every `δ<1` budget fails). Live package = 171/172 (`KMNCharRemainder169` split + `SignedEquidHypFour` + `AbcPow10`, finite side). | **Dead package.** All 140/145/146/147 capstones consuming it are vacuous/misstated as stated; corrected ports exist for the two parametric families (183) and `k=162=2·3⁴` is subsumed by the `2·3^(2^s)` family. **Caveat:** 167's refutation is *conditional* on eventually-∀-good (`m_p≤1/2` eventual is open, 168) — "SecondMoment is false" must keep its conditional label; STATUS/AGENTS drop it. |
| S13 | "No quantitative Mertens input for central Type-II (Mathlib: only `|μ|≤1`, PNT has no rate, even `M(x)=o(x)` unformalized)" | 148 | 149: `M(x)=o(x)` via Wiener–Ikehara μ± splitting; 163: rate `|M(N)|≤C·N/(logN)^{1/3}` unconditional (`exists_mertensReal_abs_le_div_log_rpow_v3_corrected163`). | **Partially discharged.** ε-form Type-II (149) and explicit-`E(d)` forms (wall1 L08/SMALL) are now instantiable. The `κ≥3` needed for the μ-transfer ψ-rate (173/Phase173:51–63) is still open — but see S2: sharp width gives super-logarithmic contour rates directly, making the μ-transfer direction obsolete. |
| S14 | "Γ decay absent; three-lines needs whole-strip `BddAbove` (ζ unbounded); middle strip open" | 151 | 152: sharp Γ decay (`4e³(|Im|+2)⁴e^{−π|Im|/2}`); 153: η-series middle strip + `StripBoundHyp'` discharged; 154–156: localized/Gaussian-damped interpolation. | **Stale (discharged in-tree).** |
| S15 | "Sharp large sieve blocked on signed Hilbert inequality (absent from Mathlib); log loss intrinsic to absolute route" | 132 | 133: Abel-regularized cot bound ⇒ `largeSieve_prim_sharp` with absolute constant 8, no log. | **Stale (discharged in-tree).** |
| S16 | "Bang/Zsigmondy: base 4 even `a` only; base 2 general `n` needs `Φ_n(2)>n` (open); `Φ_n(2)≡1 mod n` route" | 139, 143 | 142: squareness trick ⇒ all `a`; 144: `Φ_n(2)>n` proved (and `Φ_n(2)≡1 mod n` refuted by `Φ₁₈(2)=57` — recorded). Zsigmondy complete all bases. | **Infrastructure discharged.** What does *not* follow (structural L15, still valid): `omegaFour>0` beyond the known `k=4^a∈{±2^i}` family — the argument needs `ord_q(2)=p−a` type control that fails once odd `m∣k`, `m>1`. |
| S17 | "APDevSmall needs BDH-strength averaging; per-level `X/log²X` residual × `Σ1/ℓ≍loglogX` cannot assemble" | 184 (loglog obstruction), structural L11 ("grouping circular: `−X` main of conductor-`2ℓ` group *is* the AP main term") | 174 grouping is exact; primitive count at `2ℓ` (odd ℓ) is **empty**: `#{prim mod d}` for `d∣2ℓ` sums to `φ(2ℓ)=ℓ−1` (`sum_card_primitive_eq_totient174`), with `#prim(1)=1`, `#prim(2)=0`, `#prim(ℓ)=ℓ−2`, forcing `#prim(2ℓ)=0` — there is no `−X` group. `BVLevelSum183`'s own docstring states the reduction to `BVChi166` at `Q=levelCut172` needs exactly this emptiness lemma. | **L11's circularity claim refuted as stated; 184's obstruction applies to uniform per-level bounds, not to the grouped swap.** Re-check in I3: `APDevSmall` modulo `BVChi166` (named) + ψ-rate + Abel-split. This is a genuine disagreement between the two wall1 miner files that later phases (183/184) partially resolved in favour of neither — see I3. |
| S18 | "Compact strip needs Turing/rigorous numerics; no interval arithmetic in Mathlib" | 201, 202 inventory | 204–205: from-scratch `RatInterval` core with certified `exp`, trig, π, log tables, complex η tail; 206–217: certified η boxes covering `[1,2]×[−2,2]` fully and most of `[1/2,1]×[−2,2]` except `|t|∈[3/4,2]` remnants; 218 (untracked, in progress) continues screening. | **Foundations discharged; blocker is now tail size at `σ=1/2`, not missing infrastructure.** The uniform tail `9/22` at `K=64,σ=1/2` exceeds `|η|` itself — box refinement alone cannot fix the worst strips (216B all-negative at `[5/4,2]`); larger `K` with correlated pairs is the lever (I4). |
| S19 | "(log)² width via 196/197 is the best unconditional ZFR; `ZeroPrincipalPartHyp182` full form false (two zeros same height)" | 196 honest limit | The falsity argument (σ<1, second zero at same height ⇒ `−1/(β′−σ)→−∞`) is correct for the *full* form, but the assembly never uses `σ<1`. | **Half-stale.** Full form correctly abandoned; restricted form is stronger than packaged (S1). |
| S20 | "Phase 141-era `UniformSplit⇒AveragedChebotarev`" and other consumed implications | 141 header (itself flags it false), 166 (`BV⇒AC` not implied: density/range/π-vs-ψ mismatch), 169 | Corrected mains (169) + `KMNCharRemainder169` assembly; coefficient audit (171: `UBAveragedHypFour` is `∀ε∃y₀` form, 169's `5/2` absorbed — **not** a blocker, already closed). | **Closed correctly in-tree.** Listed to prevent re-litigating the `5/2` "constant boundary": it was checked and discharged at 171. |

### Equivalences found (and which were actually formalized)

- **`EtaLowerBound203 ↔ CompactStripZeroFree201`**: only `⇒` is formalized
  (`compactStripZeroFree203_of_etaLower`, Phase 203; header argues
  equivalence via `η=(1−2^{1−s})ζ`, extra η-zeros at height `2π/log2≈9.06>2`).
  The reverse (zero-free on compact box ⇒ uniform `‖η‖≥c>0`, including
  `Re≥2` tail where `|η−1|≤Σ_{n≥2}n^{−2}<1/2`) is a compactness argument
  that is **not in Lean**. Formalizing the iff (Idea I4) matters because it
  lets *either* a zero-count/winding proof *or* η-enclosures feed the same node.
- **`CompactStripZeroFree201 ↔ half-strip`**: formalized iff (201:
  `compactStripZeroFree201_iff_halfStrip201`); `Re≥1` free from Mathlib,
  imaginary axis free (`riemannZeta_ne_zero_imaginary_axis201`).
- **`HrAll k ↔ valGcd k = 2^e`**: formalized (183, `hrAll_iff_valGcd_eq_pow_two`)
  — this was structural lead L02, now closed. Finite-side classification is complete.
- **`SignedEquidHypFour ↔ WeakSignedEquidFour168 (1/2)`**: formalized iff (168);
  any `c>0` suffices downstream (weak masters proved), so the sharp `1/2` in
  the definition is not a boundary constant that matters.
- **`LocalZeroCountHyp182` (inconsistent) → `LocalZeroCountHyp184`** (184 repair);
  `count = order` under isolation (`localZeroCount182_eq_order_of_isolation`).
- **Principal-part variants**: `ZeroPrincipalPartHyp177` (full, `σ>β`) ⊃
  `PrincipalPartAt185` (σ near 1, linear error) ⊃ consuming assemblies;
  `…Restricted196/200` (`1≤σ≤2`) is what is actually proved and is *stronger
  in error* than packaged (S1). The full 177 form remains named/open and is
  **not needed**.
- **`Original AC (134) ⊥ Corrected AC (169)`**: incompatibility proved
  (`not_corrected_and_original169`); `¬Original` only conditional (170, cubic sums).
- **`ReciprocalFourPrimeSupply ↔ ReciprocalTwoHypothesis`** for `k` not a
  power of 4 (Phase 9 iff) — base-4/base-2 supply are the same node.
- **`BVChi166` vs `BVLevelSum183`**: docstring-level reduction claimed (183),
  missing exactly primitive-emptiness at `2,2ℓ` — proposed formalization in I3.
- **`VerticalLogDerivBound199` vs `ZeroSumIntegralHyp198`**: 198's hyp is
  quantified over `σ₀∈[1/2,2]` uniformly and 198 itself shows the naive form
  false as `σ₀→1⁺` (pole of ζ at 1). 199 re-quantifies at `σ₀(T)=1−c/(2log²T)`
  with a zero-free-segment hypothesis. With sharp width (S1) the separation
  `σ₀(T)−β ≥ c/(2logT)` is uniform — the integral bound is the tractable form (I2).

### Constants at a boundary — which verdicts actually flip with one more idea?

- **`K·log²` packaging (196/197): FLIPS.** Proof gives `K·log`; width
  `(log)²→1/log`. This is the only constant in the record sitting exactly on
  a verdict boundary where the proof already crosses it (S1/I1).
- **`1/2` in `not_localForm203`: does NOT flip.** The `C'<1/2` threshold comes
  from the crude `log(|Imρ|+h+2)≤2log‖ρ‖` step; the actual Jensen numerator is
  `Θ(TlogT)`, so the true gap to the `h·logT` budget is a factor `~T`, not `2`.
  Optimizing constants/radius cannot close it (203 sandwich, both sides).
- **`T²K` (199) → `TlogT` (203): improved, verdict unchanged.** Same reason:
  linear-in-`T` vs logarithmic budget.
- **First-moment `log²` vs `log` (202): pointwise flips ×, integral survives.**
  The pairing `1/(z−ρ)+1/ρ=z/(ρ(z−ρ))` restores absolute convergence for far
  zeros; `log²` first moment + `N(T)≪TlogT` + separation gives
  `∫‖ζ'/ζ‖≪Tlog²T` (I2). The `logT` shortfall is an artifact of bounding
  `|Σ1/(z−ρ)|` absolutely without pairing.
- **Mertens exponent `κ=1/3` (163) vs `κ≥3` (μ-transfer) / `κ≥2` (Type-II saving):**
  re-optimizing `T(N)` inside the 163 balance only reaches `11/29`–`3/5`
  (wall1 L7, pure bookkeeping). Sharp width (S1) changes the contour rate
  class entirely (to `exp(−c√logx)`-type, as in 178's balance), but for
  `1/ζ` contour one needs a vertical *integral* bound on `‖1/ζ‖`, not just
  `‖ζ'/ζ‖` — same dyadic machinery as I2 with product lower bounds (193/195).
  Left as a corollary of I2, not a separate blocker.
- **`δ=6c`, `1/14` arithmetic (177/197):** scale-invariant — works verbatim
  with `L` in place of `L²` once S1 is applied (δ₁=(1−β)L≤c=δ/6). No new idea needed.
- **Phase 169 coefficient `5/2` vs Phase 134's `2`:** already audited closed
  (171: `∀ε` form absorbs it). Not a boundary.

---

## (ii) Ranked ideas

Ranking = (distance to closing a named wall) × (feasibility with in-tree
components). Effort: S = one short phase, M = one phase, L = multi-phase.

### I1. Sharp `1/log` width by dropping the `log≤log²` weakening in 196/197 — *repackaging, not new mathematics*
- **Description.** Reprove `ZeroPrincipalPart…Restricted` with error
  `K·log(|t|+2)` (the 196 proof verbatim until `hKL2`, then stop), third slot
  with `C·log` (197 proof verbatim), and rerun the 197 assembly with
  `σ=1+6c/L`, `δ₁=(1−β)L≤δ/6`, via the existing arithmetic core
  `four_div_lt_three_div_add` (177) — or feed `PrincipalPartAt185` (with
  `1≤σ` added) + `ReLogDerivBound183` into `exists_sharpWidth185_of_principalPart185`.
  Also repackage Phase 200 down to `|t|≥1/2` (constants absorb `log(5/2)>0`).
- **Why NEW.** No phase states the sharp width as proved; 199–203 all repeat
  "(log)² endpoint, sharp width conditional on local count". The local count
  is *not* needed for the Re-route (S5/S6). This contradicts the stated
  conclusion of Phases 196–203 while using their own proofs.
- **Impact.** Closes Wall-1's headline target (`SharpWidth173` unconditional).
  Unlocks 178/179 ψ-rate balance at `T=exp(η√logX)` and gives I2 its separation.
- **Effort.** S (one phase; proofs are copies with the final weakening removed).
- **Next Lean step.** New file importing `Phase196PrincipalPart`,
  `Phase197LogSqZFR`, `Phase185SharpAssembly`:
  `exists_zeroPrincipalPartHyp182Restricted_log` (copy 196, replace
  `(‖a‖+2+Cd)·log²` goal by `(‖a‖+2+Cd)·log`, delete `hLsq/hKL2` weakening),
  `exists_neg_logDeriv_zeta_two_mul_le_log` (same in 197),
  `exists_riemannZeta_ne_zero_sharp_width` (197 assembly with `L`).

### I2. ψ-rate (G1) via integral log-derivative bounds — vertical dyadic + averaged horizontal edge
- **Description.** Prove `VerticalLogDerivBound199`-type bound directly from
  partial fractions (195): split zeros at `|γ|≤2T` vs far. Far: paired term
  `|z/(ρ(z−ρ))|` dyadic sum `Σ_k T·k/2^k=O(T)`. Near: per-zero integral
  `≤2log(2T/sep)+2T/|ρ|` with `sep≥c/(2logT)` (sharp width, I1) summed via
  `N(2T)≪TlogT` (181/182) → `O(logT)` each, and first moment `O(log²T)` (202)
  for the `2T/|ρ|` part: total `O(Tlog²T)`. Swap sum/integral justified by
  `summable_norm_logDeriv_weight195` (198). Horizontal edge: **replace the
  pointwise `HorizontalEdgeBound200` by an averaged choice of height**:
  Fubini over `T'∈[T,2T]` gives `E[H(T')]≪δ·log²T`; pick `T'` with
  `H(T')≪logT` (sharp δ) — contour contribution `X^c·H/T'≪X/log²X` at
  `T'=exp(η√logX)`. Compact piece `|Im|≤1/2`: sharp width at `|t|≥1/2`
  (200 repackaged, I1) + η-boxes on `[1/2,1]×[−1/2,1/2]` remnants (I4, small region).
- **Why NEW.** 198/199/200 named the vertical integral and pointwise horizontal
  bound as blocked by local count. The blockers were stated for (a) uniform-in-`σ₀`
  quantification (false, 198's own correction) and (b) pointwise sup. Neither
  the paired far-zero decay nor the averaged-height choice is used anywhere.
- **Impact.** `psiRate173` unconditional ⇒ G1 closed ⇒ feeds I3. This is the
  principal-character half of APDevSmall.
- **Effort.** M–L (dyadic integral bookkeeping is the work; all inputs exist).
- **Next Lean step.** `integral_norm_logDeriv_le_of_σ0` for
  `σ₀=1−c/(2log(T+2))`: termwise bound via 195, dyadic split at `3T` using
  `exists_weightSum_div_norm_le202` + disc count lemma from 181;
  `exists_horizontal_integral_avg` (Fubini over height interval);
  then wire into `Phase200PsiRateWired` replacing `HorizontalEdgeBound200`
  by the averaged statement (contour at chosen `T'`).

### I3. APDevSmall from `BVChi166` + ψ-rate via grouping swap + Abel split (resolve miners' disagreement)
- **Description.** (1) Formalize primitive-emptiness: for odd prime `ℓ`,
  `#{χ mod 2ℓ primitive}=0` and `#{χ mod 2 primitive}=0`, from
  `sum_card_primitive_eq_totient174` + `#prim(p)=φ(p)−1` for prime `p`
  (counting; S17). (2) `BVLevelSum183` from `BVChi166 2 C` at
  `Q=levelCut172 X=√X/log³X`: grouped non-principal sum over `ℓ` swaps to a sum
  over conductors `d≤2Q` with weights `Σ_{ℓ:d|2ℓ}1/(ℓ(ℓ−1))≪1/d`-type —
  bounded by `primAbsSum166`. (3) Replace `GradedPsiAPDevHyp183` (`∀n≤X`) by a
  split Abel integral: for `t≤t₀(Q)` use trivial `θ`-deviation `≪t`
  (contribution `≪t₀≪X/log²X` after the `1/(tlog²t)` kernel), for `t>t₀` use
  endpoint BV+ψ-rate at every `t` (BVChi166 holds ∀t in range).
- **Why NEW.** Obstructions L1 (ERM: "1/φ discarded in a have") and L11
  (structural: "circular −X group") contradict each other; 183/184 landed on
  "conditional on two named inputs + BDH". The emptiness counting (1) kills
  L11's premise; the Abel split (3) removes the `∀n≤X` graded hypothesis that
  184 cited as blocker (a). Neither appears in the reports.
- **Impact.** `APDevSmallHyp172` modulo named `BVChi166` + I2's ψ-rate.
  Retires one of the three gaps (G1/G2/G3) in `Phase172RemainderSplit` header.
- **Effort.** M.
- **Next Lean step.** `card_primitive_two_mul_prime_eq_zero` (from
  `sum_card_primitive_eq_totient174` at `q=2ℓ`, plus prime-modulus primitive
  count); `BVLevelSum183_of_BVChi166` (swap sums over `apLevels183`);
  `integral_abel_dev_split` (split at `t₀`, trivial bound below via
  `thetaAP_le_psiAP`+Chebyshev, BV bound above).

### I4. Finish the compact strip: formalize `Eta⇐Compact` iff + certified boxes at large `K`
- **Description.** (a) Prove the reverse equivalence: `CompactStripZeroFree201 →
  EtaLowerBound203` by compactness on `[1/2,2]×[−2,2]` (η continuous, nonzero:
  ζ-zeros excluded by hypothesis, η-extra-zeros at height ≥9.06, `η(1)=log2≠0`)
  plus `Re≥2` pair bound `|η|≥1/2`. (b) Close remaining boxes
  `[1/2,1]×(|t|∈[3/4,2])` minus 215–217/218-certified ones: the bottleneck is
  the `σ=1/2` tail at `K=64` (`9/22` honest uniform tail ≫ `|η|`); use
  `K=512–2048` correlated pair enclosures (208: 14× narrower) with the
  1/16-log table extended to 1024 (214 method; 206 has quarter-width to 1024),
  screened by the exact-rational Fraction mirror (217/218 method) before
  kernel chunk certification (216 8×8 chunk method).
- **Why NEW.** The iff reverse is unformalized; box program so far only grows
  `K=64` boxes. Argument-principle alternative (winding of η on box boundary)
  was considered and rejected above: boundary `σ=1/2`, `t∈[3/4,2]` is exactly
  the uncertified edge, and η′/η enclosures there have the same tail problem —
  stated here to stop a wasted phase.
- **Impact.** Discharges `EtaLowerBound203`/`CompactStripZeroFree201`, hence
  `SmallLogDerivHyp178`/`SmallStripZeroFree200` compact inputs for I2/179.
- **Effort.** L (compute-heavy; 218 untracked files show the pipeline works).
- **Next Lean step.** `etaLowerBound203_of_compactStripZeroFree201`
  (compactness + `norm_dirichletEta_ge203` pieces); extend `logI214` to 1024
  (`Phase214LogTableFine` method, cap `⌊16log1024⌋=110`); screened `K=512`
  boxes in `[1/2,3/4]×[5/4,2]` first (216B all-negative zone).

### I5. Odd-k terminal via base-2 chain: the `Even k` hypothesis is removable in the anchor
- **Description.** `Even k` enters the master only through
  `solutionSet_infinite_of_tendsto_nuSumFour → reciprocalFour… → 2pq∈A(k)`
  (`Phase9ReciprocalOrders`: `2∣2^n−k` needs `Even k`). For a base-2 reciprocal
  pair `p∣2^q−k`, `q∣2^p−k` (`p≠q` odd primes), `pq∈A(k)` for **every** `k`:
  `2^{pq}=(2^q)^p≡k^p≡k (mod p)` by Fermat (`a^p≡a`), similarly mod `q`,
  CRT by coprimality. The base-2 signed chain already exists needing only
  `k≠1` (`solutionSet_infinite_of_tendsto_nuSumTwo`, Phase 22;
  `SignedEquidHypTwo`, `mainTwo`, `omegaTwo` in Phases 16–22). Missing for a
  full odd master: base-2 KMN remainder (fields `ℚ(ζ_ℓ,k^{1/ℓ})`, split iff
  `ℓ∣p−1∧k^{(p−1)/ℓ}=1` — the `Mk` one-step theory with `2ℓ→ℓ`), base-2
  `SectorSplit` δ-positivity, and `omegaTwo≥1` eventual modulo `AbcPow10`
  (generic abc, Phase 19 — base-independent statement).
- **Why NEW.** Every master since Phase 100 carries `Even k` without a recorded
  reason beyond the anchor; the base-2 track (Phases 16–28) was abandoned when
  the program pivoted to base 4, and no report compares the two anchors.
  Computational evidence (this memo's check): base-2 reciprocal pairs with
  `pq∈A(k)` found for `k=7` (`(11,157)`, `1727∈A(7)`) and `k=−3` (`(7,131)`).
- **Impact.** First odd-k architecture; odd k ≢ 0,±1 would follow from the same
  three named wall types (base-2 KMN remainder, `SignedEquidHypTwo`, `AbcPow10`)
  — strictly parallel work, no new wall types.
- **Effort.** L (parallel terminal build; anchor lemma itself is S).
- **Next Lean step.** `mem_A_of_reciprocalTwoPair` (`pq∈A(k)`, ∀k, via
  `ZMod.pow_card`/`pow_card_sub_one` FLT form already used in Phase 9 file);
  `reciprocalTwoPrimeSupply_implies_infinite` without `Even`
  (compare `anchored_reciprocal_two_implies_infinite`); then scope base-2
  split characterization by adapting `Phase128SplitChar` (`Mk` forms with `ℓ`).

### I6. Pointwise `LogDerivBound177` via S(T) rectangle + integral bounds (alternative to I2's contour)
- **Description.** Bound `S(T)=arg ζ(½+iT)`-type variation by integrating
  `ζ'/ζ` on `Re=1±δ` lines rectangularly: vertical integrals from I2
  (`O(Tlog²T)` at fixed σ — divide by length: average `O(log²T)`), horizontal
  pieces averaged as in I2. Gives unit-window zero count `≪log²T`, hence
  pointwise `‖ζ'/ζ(z)‖≤Σ_{near}1/|z−ρ|+O(log²)` with separation `c/logT`
  (I1): `≪log²T·(1/(c/logT))^{-1}`… precisely `≤ (window count)·logT + O(log²T)
  ≪ log³T`, i.e. `LogDerivBound177` with `A=3` (any A works for 179's ψ-rate;
  sharp width already secured by I1's Re-route, so `A≤1` is not needed again).
- **Why NEW.** 201/202 winding routes bound counts by `r·sup‖Σ‖` pointwise and
  miss by `logT`; the S(T) route bounds *averaged* counts first. 203's Jensen
  sandwich does not apply (no Jensen).
- **Impact.** Discharges `LogDerivBound177 c 3 B` ⇒ `psiRate_of_sharp179`
  alternative path (needs only `SmallLogDerivHyp178` compact piece, I4).
- **Effort.** M–L. Ranked below I2 because I2 reaches ψ-rate directly with
  less machinery; I6 is the fallback if horizontal averaging hits a
  quantifier snag.
- **Next Lean step.** `count_window_le_log_sq`: zeros with `|γ−T|≤1` bounded via
  rectangle argument principle (`Phase180ArgPrinciple` factored form) +
  I2 vertical integrals on `Re=1±1/logT`; `norm_logDeriv_le_log_cube` off zeros
  in `1−c/log≤Re≤2`.

### I7. Kummer remainder via signed count + per-ℓ GRH-Chebotarev with √X/log^A cutoff
- **Description.** Use wall1 L3 signed reformulation (proved-able in S effort):
  `Σ_{j∈(Z/2ℓ)×}S_j = 2(ℓN₁−N)` where `N₁=#{p:2 is ℓth-power residue}` — only
  the deviation `|N₁−N/ℓ|` matters, not `Σ‖S_j‖`. Then per-ℓ Chebotarev for
  the fixed field `M4 ℓ k` (degree/conductor theory in-tree, Phases 53–97)
  under a named GRH-for-`ζ_{M4ℓk}` input gives error `O(√X·log(ℓX))` per ℓ;
  sum over `ℓ≤√X/log^A` (the 172 levelCut range, not 169's `√XlogX`) is
  `≪X/log^A·√logX`… borderline; tail `ℓ>√XlogX` already discharged (129);
  intermediate range remains the honest gap (needs ℓ-averaging/Hooley).
- **Why NEW.** 169/172 keep `KummerCharRemainder172` as a norm-sum named
  hypothesis at the wide range; nobody has split it signed/per-ℓ/cutoff.
  L2/L3 corrections (only `Re S₁`, signed count) were mined at 182 but never
  propagated (still norm form in 172 file).
- **Impact.** Reduces terminal package: `KMNCharRemainder` → GRH-for-KMN-fields
  + averaging hypothesis in ℓ (standard-shaped, like 133's original gate).
  Does **not** close it unconditionally — stated honestly.
- **Effort.** L.
- **Next Lean step.** `kummerDev172_eq_signed` (L3 identity, `powResidueVal169_spec`
  + root-of-unity orthogonality); `splitM4_three_Re` (L2: `S₂=conj S₁` via
  `Complex.inv_eq_conj`); restate `KummerCharRemainder` in signed form.

### I8. `DeltaBasePosFour` for all `k` via local insertion at `r∣k`
- **Description.** Structural L05: `deltaSumOver_insert_prime` requires
  `D2InvAtPrime k r`, supplied only for `r∤k`. Prove the insertion formula at
  `r∣k` by redoing the four-state sum with `arithC_mul_*_prime` at `r∣k`
  (new `d2arith` casework). Evidence: Python mirror positive on all tested
  families (structural L05 table; min `1183/7200`).
- **Why NEW.** Miners flagged it; no phase attempted the `r∣k` local factor.
  Combined with 183's `HrAll` iff, finite side would hold for **all** HrAll `k`
  (incl. odd k for I5's base-2 δ-positivity analogue).
- **Impact.** Removes `DeltaBasePosFour` per-k/parametric restriction from every
  master. Does not touch the analytic walls.
- **Effort.** L (local formula is the core; assembly exists).
- **Next Lean step.** Compute `localFactorAtK r k` for `r∣k` in the Python
  mirror over `2^s3^e5^f` exponents ≤3 (extend `delta_check.py`), guess closed
  form, then `deltaSumOver_insert_prime_dvd`.

### I9. (Checked-negative / do-not-retry list, with reasons)
- **Pointwise local count via Jensen** (199/203): proved sandwich, linear-`T`
  numerator. Closed.
- **Winding count via first moment pointwise** (201/202): `logT` shortfall is
  real for sup-norm kernels. Closed (integral variant lives in I2/I6).
- **Conductor grouping for `conductorCoeff168`** (wall1 L14): grouping is
  fixed-modulus; coefficient is `(d,A,q)`-joint with `p`-dependent conductor.
  The 174 grouping does **not** transfer. Closed — but note I3 uses grouping
  in the *summed-over-ℓ* sense where it does transfer; do not conflate the two.
- **Mod-9/cubic character decomposition for ℓ=3 sums** (wall1 L15): proved
  impossible (2 is cubic residue mod 43, non-residue mod 7, both `≡7 mod 9`).
  Only cubic reciprocity/Chebotarev for `ℚ(ζ₃,∛2)` remains. Closed as stated.
- **Bang beyond `k=4^a`** (structural L15): closed for omega-positivity;
  `AbcPow10` (or base-2 analogue) remains the route.
- **μ-transfer Mertens→ψ-rate** (173): needs `κ≥3`; superseded by contour
  route (I2) once sharp width (I1) lands. Closed as a strategy.
- **Argument-principle compact strip from η′/η boundary enclosures**: same
  `σ=1/2` tail bottleneck as boxes (I4). Not easier. Closed as a shortcut.

### I10. Paley–Zygmund on raw `ν_p` via triple counting + conditional BT (speculative)
- **Description.** Bypass `SignedEquid` by bounding `Σ_p ν_p²` directly:
  `Σ_pν_p² = #{(p,q,q')}` — swap summation, conditions become APs for `p`
  modulo `lcm(ord_q,ord_q')`; for `q,q'≤X^{1/4}` use conditional BT (164) /
  PNT-AP; large `q,q'` by trivial counts. Then `#{ν_p>0} ≥ (Σν)²/Σν²`.
- **Why NEW / why ranked last.** 138/167/168 attacked the *character* second
  moment `W_X` and proved CS barriers for it; the raw triple count is the
  Phase 29/34/35 Q-side program, whose top-block verdicts ("CS dead in top
  regime", "blocked at every θ") likely also kill the large-`q` part.
  Recorded so the combination is checked once, against 29/34/35 explicitly,
  before any phase is spent.
- **Effort.** L if attempted. **Next step if attempted:** formalize the
  triple-count identity only, and test the large-`q` bound against
  `Phase34`'s `θ`-blocked computation before more work.

---

## (iii) Best three

1. **I1 — Sharp width repackaging (S effort, closes a headline wall).**
   The proofs of 196/197 already prove `K·log` bounds; dropping the final
   `log≤log²` weakening + rerunning the existing assembly yields
   `SharpWidth173` unconditionally. Every later phase's "sharp width
   conditional on local count" is downstream of this packaging choice.
   *First action:* copy-adapt 196/197 as in I1's Lean step; expect one phase.

2. **I2 — ψ-rate via integral (not pointwise) log-derivative bounds.**
   Vertical bound from paired partial fractions + dyadic `N(T)` + 202 first
   moment + I1 separation; horizontal edge by averaging over height and
   choosing a good `T'`. This discharges the exact inputs 199/200 named
   (`VerticalLogDerivBound199`, pointwise `HorizontalEdgeBound200` replaced),
   closing G1. *First action:* `integral_norm_logDeriv_le_of_σ0` dyadic lemma.

3. **I3 — APDevSmall assembly (BV swap + prim-emptiness + Abel split).**
   Resolves the L1-vs-L11 contradiction in favour of assemblability:
   `#prim(2ℓ)=0` removes the alleged circular `−X` group; `BVLevelSum183`
   follows from named `BVChi166` at `Q=levelCut`; Abel split removes the
   `∀n≤X` graded hypothesis. With I2, this closes all of G1/G2/G3 modulo the
   single named BV input. *First action:* `card_primitive_two_mul_prime_eq_zero`.

Runner-up: **I5** (odd-k anchor) — the `Even k` removal lemma itself is hours
of work and should be done regardless; the full odd master is L-effort parallel
construction. **I4** is already in progress (218 untracked) and should simply
continue with larger `K`.

---

## Appendix: discrepancies and reading notes

- **No `FINAL_REPORT` for 212, 215, 216, 217** (commit messages + Lean headers
  used); **218** exists only as untracked `Phase218BoxesC/D.lean` — treat as
  in-progress, not verified state. Phase 187/188: 187 has no report dir;
  188's content is inside Phase 186's report (`Phase188DigammaLogBound`).
- **`AGENTS.md`/`STATUS.md`/`ROADMAP` lag** (see warning at top): AGENTS cites
  dead Phase 141 package as terminal form; STATUS stops at 185; roadmap
  Wall-1 stops at 184. The `K_remaining` definition in STATUS (Phases 11–22
  vintage) predates the KMN/terminal architecture.
- **Conditional labels dropped in summaries:** 167's SecondMoment refutation
  and 168's CS barrier are conditional on eventually-∀-good; 170's `¬AC` is
  conditional on cubic sums. Phase reports state these correctly; STATUS
  compresses them. Keep the conditions.
- **170's L2/L3-style weakenings unpropagated:** wall1 leads L2 (only `Re S₁`)
  and L3 (signed Kummer count) were mined at Phase 182 and never applied to
  the 170/172 statements (folded into I7).
- **164's `UniformPsiMeanHyp164` is expected false** (165 scale check) and its
  corrected `…165Log` headline has no downstream consumer (wall1 L10) —
  labelling fix only; 166's BV route superseded it anyway.
- Phases 11–127 skim verdict pattern: G1–G4 failed throughout; construction
  routes (adjoin/self-log) proved to stall (126: "Adjoin `n·p` step exact but
  supply inflates `L` and stalls"); HTAD absolute form refuted (92/99,
  Parseval); PIT-via-counting discharged at 90 (`idealCountingHyp_proved`),
  making 44–46's continuation blocker stale — the modern walls are exactly
  the 171 package (`KMNCharRemainder` incl. Kummer, `SignedEquid`, `AbcPow10`)
  plus Wall-1 inputs above. Nothing in 11–127 contradicts the I1–I3 re-checks;
  the two miner files' disagreements are recorded in S17/I3/I9.
