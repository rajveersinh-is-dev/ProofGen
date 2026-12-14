# DISC_E_meta — Meta cross-check and strategic map of the Erdős 479 record (Phases 215–235)

**Lens:** META CROSS-CHECK. **Discovery class 3** (consolidation; several class-2
corrections and one class-2 strategic finding below). **Problem difficulty 4.**

**Method.** I read the four living summaries named in the brief
(`erdos-479-research/STATUS.md`, `ProofGen/Erdos479/AGENTS.md`,
`.opencode/skills/kummer-erdos479/SKILL.md`, `research/classification/PHASE_LEDGER.md`),
`research/ROADMAP_Erdos479.md`, the wave-1 meta memo
`research/wave1/DISC_5_meta.md`, the final reports of Phases 219, 220, 228, 229, 230,
231 and 235, the module headers of the 232–235 component files, the file inventory of
215–218, and the Lean sources that carry the terminal masters and the named hypotheses
(`Phase228Discover2.lean`, `Phase229Geo.lean`, `Phase230Consolidate.lean`,
`Phase230GeoConst.lean`, `Phase231CanonicalChain.lean`, `Phase231Harvest.lean`,
`Phase167SecondMoment.lean`, `Phase199PsiRateAssembly.lean`, `Phase200PsiRateWired.lean`,
`Phase203EtaLower.lean`, `Phase220Cubic.lean`, `Phase220SmallL.lean`,
`Phase225SignedAssembly.lean`, `Phase232PartialReHalf.lean`, `Phase232StripL.lean`,
`Phase234LChi3ZFR.lean`, `Phase234PsiRate.lean`, `Phase234XiChiAffine.lean`,
`Phase235HadamardRest.lean`, `Phase235HorizontalEdge.lean`,
`Phase235LogDeriv177.lean`, `Phase235OrbitKummer.lean`, `Phase235VerticalL1.lean`).

**Constraints honoured.** No `lake build` was run (brief constraint); build/audit
figures are quoted from the Phase 235 report and `STATUS.md`, not re-verified here.
No Lean file was edited. The two Phase 236 files owned by other agents
(`Phase236LogDerivDist.lean`, `Phase236VerticalL1Assembly.lean`) were not edited; I
deliberately did not open or analyse them, and recommendations below exclude the work
they are doing.

**Claim labels.** `[proved]` = backed by a kernel-checked theorem in the tree
(name and file:line given). `[evidence]` = documentary cross-check, computation, or
report claim I could verify only by reading. `[conjecture]` = strategic judgement of
mine. Erdős 479 remains **OPEN**; nothing here is a proof or a new Lean theorem.

---

## Headline

1. **[proved]** The current terminal package is *not* the Phase 141 package that
   several living summaries still advertise. The latest upstream-named master is
   `terminal_package231` (`Phase231CanonicalChain.lean:335`); the smallest sufficient
   master in the tree is the bundled-constant form
   `A_infinite_of_KummerSignedGeoConst230_weakSigned_PPowHyp219`
   (`Phase230GeoConst.lean:888`), consolidated as `terminal_package230_geoConst`
   (`Phase230Consolidate.lean:372`). Four analytic named inputs suffice:
   `APDevSmallHyp172`, `KummerSignedRemainderC231` (or its bundled
   `KummerSignedRemainderGeoConst230`), `WeakSignedEquidFour168`, `PPowHyp219`.
2. **[proved]** `AveragedChebotarevHypFour` is *refuted*, not merely open:
   `not_AveragedChebotarevHypFour_proved220` (`Phase220Cubic.lean:686`) for every
   `k ≠ 0`; `SecondMomentHypFour` is false in the good regime
   (`Phase167SecondMoment.lean:653`). Any summary listing them as targets is dead text.
3. **[proved]** `PrimeIdealTheoremHyp K` is a theorem for every number field
   (`primeIdealTheoremHyp_all220`, `Phase220SmallL.lean:151`), and
   `SectorSplitHypFour k` follows from `HrAll k + DeltaBasePosFour k`
   (`sectorSplitHypFour_of_finiteLevel219`, `Phase219SectorSplit.lean:132`, using the
   `∀`-PIT theorem at `:115`). The skill file's "PIT/continuation" gap is closed.
4. **[proved]** `HadamardRest231` is proved (`Phase235HadamardRest.lean:475`), as are
   `PartialReHalf231` (`Phase232PartialReHalf.lean:776`), `StripBoundL231`
   (`Phase232StripL.lean:501`), `HadamardXiChi231` (`Phase235HadamardRest.lean:501`)
   and `PrincipalPartChi230` (`:506`). The 231 report's remaining-input list is stale
   in 3 of its 8 entries (plus `HadamardRest231`, named separately in the same report).
5. **[evidence, correcting wave-1]** `eta_half_lower232`
   (`Phase232PartialReHalf.lean:781`) is stated for `|t| ≤ 2`, not `|t| ≥ 2` as
   `DISC_5_meta.md:46,74` says. This reverses the direction of the remaining
   compact-strip work: the critical line of the strip is now covered at `1/10`, and
   the missing part is the interior/boundary certificate for `EtaLowerBound203`.

---

## 0. Record snapshot

| Fact | Value | Source |
|---|---|---|
| Branch / HEAD | `erdos-479-phase9` / `072ab21` (Phase 235 continuation) | `git log` |
| Full build | exit 0, **19014 jobs**, 0 errors, 0 `sorry` warnings | `PHASE235_FINAL_REPORT.md:75`, `STATUS.md:8` (not re-run here) |
| Axiom audit | exit 0, **24754 declarations**, 0 non-standard | `PHASE235_FINAL_REPORT.md:76`, `STATUS.md:9` |
| Statement integrity | `Statement.lean` 0-byte diff | `PHASE235_FINAL_REPORT.md:77` |
| Conjecture | **OPEN** | `STATUS.md:5` |

Phase reports in the 215–235 window exist for 219–231 and 235 only; **212, 215–218
and 232–234 have no final report** in the tree (`[evidence]`: directory listing of
`research/`). For those I used commit messages and module headers, which is enough for
status, not for tier verdicts.

---

## (a) STALE: living-summary claims contradicted by the tree

Legend: **STALE** = superseded by a later proved result; **STALE-TEXT** = the sentence
is history rather than state; **WRONG** = the sentence states a mathematical status the
tree contradicts. `STATUS.md` is an append-only log: its header (lines 1–16) is
current, its body entries are history. I list the body separately from the header.

| # | Claim (file:line) | Tree fact (file:line) | Verdict |
|---|---|---|---|
| A1 | `AGENTS.md:5–7`: "Phases 68–127 committed … Roadmap execution resumed (Phase 128+)" | `STATUS.md:4`: "Latest Phase: **Phase 235** … Phases 9–235 committed"; `git log` HEAD `072ab21` | STALE-TEXT |
| A2 | `AGENTS.md:11–13`: "terminal form (Phase 141): AveragedChebotarevHypFour + AbcPow10 + SecondMomentHypFour" | `Phase230Consolidate.lean:347` (`terminal_package230`); `Phase220Cubic.lean:686` (`¬AveragedChebotarevHypFour`, proved); `Phase167SecondMoment.lean:653` (`SecondMomentHypFour` false in the good regime) | **WRONG** |
| A3 | `AGENTS.md:42–44`: "Next: miner lead L1 (graded Abel deviation) and L5b … Hadamard factorization for the remaining log-derivative bound" | `Phase235HadamardRest.lean:475` (`HadamardRest231` proved); `PHASE235_FINAL_REPORT.md:61–69` gives the actual remaining list | STALE |
| A4 | `AGENTS.md:157–160`: open-hypothesis list includes `SectorSplitHypFour`, `PrimeIdealTheoremHyp K` | `Phase220SmallL.lean:151` (`primeIdealTheoremHyp_all220`); `Phase219SectorSplit.lean:132` (+`:115`) derive `SectorSplitHypFour` from the finite side | **WRONG** for those two entries |
| A5 | `AGENTS.md:157`: lists `AbcPow10` among terminal open hypotheses | `Phase230Consolidate.lean:99–100`: "`AbcPow10` … retired upstream. It is no longer a hypothesis of any master below" | STALE-TEXT (the conjecture is open; it is not terminal) |
| A6 | `SKILL.md:3` (front-matter description): "the remaining gaps (odd product, 2-part G7/G8, PIT/continuation)" | `Phase86LevelResiduals.lean:1522` (`finrank_KMN_eq_arithComplete_final`); `Phase220SmallL.lean:151` (PIT) | **WRONG** |
| A7 | `SKILL.md:11–13`: "then PIT (Phase 44: deepest blocker — ζ_K continuation/nonvanishing absent from Mathlib)" | `ROADMAP_Erdos479.md:4` already says "ideal counting ⇒ PIT proved"; `Phase220SmallL.lean:151` | **WRONG** |
| A8 | `SKILL.md:115–119`: "Remaining … UniformSplitPrimeUpperHypFour … abc; HTADFour … Phase 124 weakened … to UniformSplitPlusOne + AbcPow10 + SignedEquidHypFour" | `Phase230Consolidate.lean:347`; `Phase231CanonicalChain.lean:335`; no Phase 220–235 file consumes `UniformSplit*` or `HTADFour` (`[evidence]`: grep over the Phase 220–235 sources) | STALE |
| A9 | `SKILL.md:120–121`: "ζ_K continuation / PIT (now: counting estimate)" | `Phase90IdealCounting.lean:363` (`idealCountingHyp_proved`); `Phase220SmallL.lean:151` | **WRONG** |
| A10 | `STATUS.md:5` (header): verdict parenthetical "(Phases 11–22: no G1–G4 milestone, no new fixed k solved)" | Current conditional coverage and package are far past this: `Phase231CanonicalChain.lean:335`, `Phase123` batch end | STALE-TEXT (the OPEN verdict itself is correct) |
| A11 | `STATUS.md:225`: "Terminal master: AveragedChebotarev + AbcPow10 + SecondMoment … weakest current package" | `Phase220Cubic.lean:686`; `Phase167SecondMoment.lean:653`; `Phase230Consolidate.lean:347` | **WRONG** (historical entry) |
| A12 | `STATUS.md:293`: "Erdős 479 OPEN on three named weak hypotheses" | `Phase230Consolidate.lean:347` (the package is now 4 analytic inputs + finite side) | STALE |
| A13 | `STATUS.md:296`: "UBAveraged needs averaged Chebotarev (open)" | `Phase220Cubic.lean:686` proves `¬AveragedChebotarevHypFour` | **WRONG** |
| A14 | `PHASE_LEDGER.md:1`: "Phase Ledger — … (Phases 1–234)" | `research/phase235/PHASE235_FINAL_REPORT.md` exists; `STATUS.md:4` | STALE (missing Phase 235 row) |
| A15 | `ROADMAP_Erdos479.md:3–9`: "State at planning time (HEAD `c77bc93`, post-Phase 127) … `UniformSplitPlusOneHypFour` + `AbcPow10` + `SignedEquidHypFour`" | `STATUS.md:4,8–9`; `Phase230Consolidate.lean:347` | STALE-TEXT (it is labelled as planning-time, so honest, but it is the file's first state statement) |
| A16 | `ROADMAP_Erdos479.md:166–170`: "Terminal reduction (Phase 141) needs AveragedChebotarevHypFour + AbcPow10 + SecondMomentHypFour" | `Phase220Cubic.lean:686`; `Phase167SecondMoment.lean:653`; `Phase230Consolidate.lean:347` | **WRONG** |
| A17 | `ROADMAP_Erdos479.md:194–201` (Track T): AveragedChebotarev, SecondMoment, AbcPow10 as the gates | Same refutations; `PPowHyp219` is the live replacement (`Phase219AbcReplace.lean:122`) | **WRONG** |
| A18 | `ROADMAP_Erdos479.md:219–220`: "Terminal package (Phase 171): KMNCharRemainder169 + SignedEquidHypFour + AbcPow10" | `Phase231CanonicalChain.lean:335`; `Phase230Consolidate.lean:372` | STALE |
| A19 | `research/wave1/DISC_5_meta.md:437`: "`STATUS.md:4` says 'Latest Phase 227'" | `STATUS.md:4`: Phase 235 | STALE (wave-1 snapshot) |

**Not stale:** the Phase 235 header block of `STATUS.md` (lines 4–16) matches the tree
on every item I checked (`HadamardRest231`, the conditional horizontal-edge refutation,
the vertical-L¹ ingredients, the LogDeriv177 gap) `[proved]`/`[evidence]`.

---

## (b) DEAD vs LIVE

### (b1) Still listed as live (or open) but dead / ill-posed

| Name | Status in tree | Still presented at | Verdict |
|---|---|---|---|
| `AveragedChebotarevHypFour` | **REFUTED**: `not_AveragedChebotarevHypFour_proved220` (`Phase220Cubic.lean:686`), `k ≠ 0` | `AGENTS.md:11`; `ROADMAP_Erdos479.md:166–167,195–197`; `STATUS.md:225,261,280` | dead |
| `SecondMomentHypFour` | **FALSE in the good regime**: `not_secondMomentHypFour_of_eventually_forall_good167` (`Phase167SecondMoment.lean:653`) | `AGENTS.md:12`; `ROADMAP_Erdos479.md:166–167,198–199`; `STATUS.md:225` | dead |
| `AbcPow10` (as a terminal input) | **RETIRED**: `Phase230Consolidate.lean:99–100`; survives only as `AbcPow10 → PPowHyp219` (`:325`) | `AGENTS.md:157`; `ROADMAP_Erdos479.md:7,167,200`; `STATUS.md:225,261` | dead as terminal; the conjecture itself is open |
| `UniformSplitPrimeUpperHypFour`, `UniformSplitPlusOneHypFour` | not consumed by any master after Phase 219 (`[evidence]`: no occurrence in the Phase 220–235 files) | `SKILL.md:115–118`; `ROADMAP_Erdos479.md:7` | superseded |
| `HTADFour` / `HTADTwo` | same: no late master consumes it | `AGENTS.md:158`; `SKILL.md:116` | superseded (alternative route) |
| `PerronHyp157` | **REFUTED** for every constant (`Phase163Perron.lean`; `PHASE163_FINAL_REPORT.md:3–5,22`); corrected Perron + unconditional Mertens rate live | `STATUS.md` history; `ROADMAP_Erdos479.md` earlier sections | dead |
| `LocalZeroCountHyp182` | **INCONSISTENT**: `¬ LocalZeroCountHyp182` (`Phase183PartialFractions.lean:404`); replacement `LocalZeroCountHyp184` (`Phase184IsolationRepair.lean:69`) | `ROADMAP_Erdos479.md:230–231` | dead |
| `DyadicChiSqHyp221`, `OffDiagChiSqHyp222` | **REFUTED**: `not_DyadicChiSqHyp221_of_225` (`Phase225SignedAssembly.lean:691`), `not_OffDiagChiSqHyp222_of_225` (`:698`) | `PHASE221_FINAL_REPORT.md:11`, `PHASE222_FINAL_REPORT.md:10,26` | dead; repaired `KChiSqOnly225`/`FourPartHyp225` live |
| `KummerReciprocityHyp223 ∧ SummedFixedModulusBVHyp223` | **JOINTLY REFUTED** via `Phase223Orthogonality.lean:599–601` + `Phase225SignedAssembly.lean:698` | inventory `Phase225SignedAssembly.lean:143–144` marks BV "Open; see above" | the *pair* is dead; neither conjunct alone is refuted |
| `CubicReciprocityZero227`, `CubicReciprocityOne227` | **FALSE as defined**: `not_CubicReciprocityZero227_228` (`Phase228Discover1.lean:191`), `not_CubicReciprocityOne227_228` (`:201`) | `PHASE227_FINAL_REPORT.md:10` | dead as defined; corrected `Zero228`/`One228` live |
| `HorizontalEdgeBound200` (literal) | **FALSE once a zero with `|Im| ≥ 3`, `Re ≥ 1/2` exists**: `not_horizontalEdgeBound200_of_zero` (`Phase235HorizontalEdge.lean`; refutation conditional on zero existence) | consumed at `Phase200PsiRateWired.lean:668,984`; `Phase227APDensity.lean:528` | ill-posed as stated; live form `HorizontalEdgeBoundGoodHeight235` (`Phase235HorizontalEdge.lean:395`) |
| `VerticalLogDerivBound199` (as quantified, `σ₀ ≤ 2`) | **FALSE on `(1,2]`**: `Phase234PsiRate.lean:41–48`; the definition is `Phase199PsiRateAssembly.lean:122–129` | consumed at `Phase226HeckeRate.lean:900`, `Phase227APDensity.lean:528` | ill-posed; corrected range `σ₀ ∈ [1/2,1)` is the Perron use (`Phase235VerticalL1.lean:20–23`), but **`VerticalLogDerivBoundCorrected235` is not defined anywhere in the tree** (`[evidence]`: grep finds only header mentions at `Phase235VerticalL1.lean:20,65`) |
| `LogDerivBound177` (literal, no separation) | **FALSE-looking near zeros**: `Phase235LogDeriv177.lean:16–28` (conditional refutation argument); live form `LogDerivBoundDist235` (`:96`) with separation | `AGENTS.md:44` | ill-posed as stated; distance form live |

### (b2) Listed as open / remaining but actually proved

| Name | Proved at | Still listed at |
|---|---|---|
| `PartialReHalf231` | `partialReHalf232` (`Phase232PartialReHalf.lean:776`) | `PHASE231_FINAL_REPORT.md:27` |
| `StripBoundL231` | `stripBoundL231_proved232` (`Phase232StripL.lean:501`) | `PHASE231_FINAL_REPORT.md:27` |
| `HadamardXiChi231` | `hadamardXiChi231_proved235` (`Phase235HadamardRest.lean:501`) | `PHASE231_FINAL_REPORT.md:27`; `Phase234LChi3ZFR.lean:40–49,57` |
| `HadamardRest231` | `hadamardRest231_proved235` (`Phase235HadamardRest.lean:475`) | `PHASE231_FINAL_REPORT.md:27`; `Phase234LChi3ZFR.lean:57` |
| `PrincipalPartChi230` | `exists_principalPartChi230_235` (`Phase235HadamardRest.lean:506`) | `PHASE230_FINAL_REPORT.md:29` |
| `PrimeIdealTheoremHyp K` | `primeIdealTheoremHyp_all220` (`Phase220SmallL.lean:151`) | `AGENTS.md:159` |
| `SectorSplitHypFour` (from finite side) | `sectorSplitHypFour_of_finiteLevel219` (`Phase219SectorSplit.lean:132`) | `AGENTS.md:158` |
| `XiChiAffineFactorization232` | `xiChiAffineFactorization232_proved234` (`Phase234XiChiAffine.lean:1547`) | `Phase234LChi3ZFR.lean:40–49` ("no claim about it is made") |

### (b3) Listed dead but the corrected form is live

| Corrected form | Where it lives | Why it matters |
|---|---|---|
| `CubicReciprocityZero228` / `One228` (with `Primary`) | named open after `Phase228Discover1.lean:212+` | dropped silently from `PHASE231_FINAL_REPORT.md:27`; the cubic-reciprocity branch is not actually closed |
| `KChiSqOnly225`, `FourPartHyp225`, `FourRepChiSq225` | `Phase225SignedAssembly.lean:315,325,990` | repaired centred forms replace the refuted 221/222 forms |
| `WeakK229`, `WeakFour230`, `FourChiSqLogFive230` | `Phase229WeakKummer.lean:231`; `Phase230WeakFour.lean:145,190` | the live Kummer inputs |
| `KummerSignedRemainderC231` | `Phase231CanonicalChain.lean:158` | canonical, choice-free; equivalent to `KummerSignedRemainder220` (`:241`) |
| `LogDerivBoundDist235` | `Phase235LogDeriv177.lean:96` | the honest replacement for the literal `LogDerivBound177` |
| `HorizontalEdgeBoundGoodHeight235` | `Phase235HorizontalEdge.lean:395` | the honest replacement for the literal `HorizontalEdgeBound200` |
| `PPowHyp219` | `Phase219AbcReplace.lean:122` | the live replacement for `AbcPow10` |
| `LocalZeroCountHyp184` | `Phase184IsolationRepair.lean:69` | the consistent replacement for 182 |

**Precision note `[proved]`:** `SummedFixedModulusBVHyp223` alone is *not* refuted;
only its conjunction with `KummerReciprocityHyp223` is (`Phase223Orthogonality.lean:599–601`
plus `Phase225SignedAssembly.lean:698`). The inventory label "Open" is therefore not
literally false, but the route through it has no live target.

---

## (c) Contradictions between phase reports and Lean sources

| # | Report side | Lean side | Which is right |
|---|---|---|---|
| C1 | `PHASE231_FINAL_REPORT.md:27` lists `PartialReHalf231`, `StripBoundL231`, `HadamardXiChi231`, `HadamardRest231` as remaining | `Phase232PartialReHalf.lean:776,781`; `Phase232StripL.lean:501`; `Phase235HadamardRest.lean:475,501` | Lean (232–235) |
| C2 | `Phase234LChi3ZFR.lean:40–49`: "the only unproved factorisation input … is the affine factorisation … A sibling phase targets the affine step; it is not imported here and no claim about it is made"; `:57`: "`HadamardRest231` itself (OPEN)" | `Phase234XiChiAffine.lean:1547` proves the affine step; `Phase235HadamardRest.lean:475` proves the rest bound | Lean; the 234 header predates integration |
| C3 | `PHASE230_FINAL_REPORT.md:29` lists `PrincipalPartChi230` among "Remaining named" | `Phase235HadamardRest.lean:506` (`exists_principalPartChi230_235`) | Lean (235) |
| C4 | `Phase232StitchZetaOmega.lean:11`: "The stitched `ζ_{ℚ(ω)}` theorem (§2, **Tier B conditional**)" | `Phase235HadamardRest.lean:521` (`exists_zetaOmega_ne_zero_log_width235`, unconditional) | Lean (235) |
| C5 | `PHASE235_FINAL_REPORT.md:83–84`: "the header describes a predicate `VerticalLogDerivBoundCorrected235` that is not yet defined"; the header `Phase235VerticalL1.lean:20` presents it as "The statement" | No `def VerticalLogDerivBoundCorrected235` exists (`[evidence]`: grep over `ProofGen/Erdos479`) | Report is right; the header should say "proposed statement, not yet defined" at line 20, not only at line 63 |
| C6 | `research/wave1/DISC_5_meta.md:46,74`: "`eta_half_lower232` (unconditional for `\|t\| ≥ 2`)" | `Phase232PartialReHalf.lean:781`: `(ht : \|t\| ≤ 2)` | Lean; the wave-1 memo has the inequality reversed. Consequence: the critical line of the compact strip is covered, not the complement |
| C7 | `research/wave1/DISC_5_meta.md:437`: "`STATUS.md:4` says 'Latest Phase 227'" | `STATUS.md:4`: Phase 235 | STATUS (the memo is a Phase-234 snapshot) |
| C8 | `PHASE162_FINAL_REPORT.md:3–4` headlines a Mertens rate under `PerronHyp157` | `PHASE163_FINAL_REPORT.md:3–5,22` proves `∀ Cp, ¬PerronHyp157 Cp`; the corrected rate is in `Phase163Perron.lean` | 163 (already recorded in the wave-1 memo, still worth keeping) |
| C9 | `PHASE134_FINAL_REPORT.md:8` main term `X/(ℓ²logX)` | `PHASE169_FINAL_REPORT.md:15` corrected mains `X/(ℓ(ℓ−1)logX)`, `X/(2ℓ(ℓ−1)logX)`; `not_corrected_and_original169` | 169 |
| C10 | `PHASE141_FINAL_REPORT.md:6–8` terminal package with `SecondMomentHypFour` | `Phase167SecondMoment.lean:653`; `Phase220Cubic.lean:686`; `Phase230Consolidate.lean:347` | 167/220/230 |

**Resolved, not current:** `PHASE235_FINAL_REPORT.md:54–59` records that the
`Phase235LogDeriv177` header originally claimed three tier-A theorems not in the file;
the current header (`:51–59`) says they are not done. Consistent now `[evidence]`.
**Still current:** C2, C4, C5, C6.

---

## (d) The minimal terminal package

All masters below conclude `(A k).Infinite` and are in the green build
(`[evidence]`: quoted from the Phase 235 report; not re-run here).

| Master | File:line | Explicit hypotheses | Analytic named inputs | Finite side separate? |
|---|---|---|---|---|
| `terminal_package230` | `Phase230Consolidate.lean:347` | 12 | `WeakK229`, `FourRepChiSq225`, `APDevSmallHyp172`, `WeakSignedEquidFour168`, `PPowHyp219` | yes (`HrAll`, `DeltaBasePosFour`) |
| `harvest231` | `Phase231Harvest.lean:197` | 12 | `WeakK229`, `FourChiSqLogFive230`, `APDevSmallHyp172`, `WeakSignedEquidFour168`, `PPowHyp219` | yes |
| `terminal_package231` | `Phase231CanonicalChain.lean:335` | 11 | `KummerSignedRemainderC231`, `APDevSmallHyp172`, `WeakSignedEquidFour168`, `PPowHyp219` | yes |
| `terminal_package230_geoConst` | `Phase230Consolidate.lean:372` | 9 | `APDevSmallHyp172`, `KummerSignedRemainderGeoConst229`, `WeakSignedEquidFour168`, `PPowHyp219` | no (bundled) |
| `A_infinite_of_KummerSignedGeoConst230_weakSigned_PPowHyp219` | `Phase230GeoConst.lean:888` | 9 | `APDevSmallHyp172`, `KummerSignedRemainderGeoConst230`, `WeakSignedEquidFour168`, `PPowHyp219` | no (bundled) |

**Exact hypotheses of `terminal_package231`** `[proved]`
(`Phase231CanonicalChain.lean:335–340`):

```
{hc : 0 < c} {k : ℤ}
(hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hkeven : Even k)
(hHr : HrAll k) (hDelta : DeltaBasePosFour k)
(hS : KummerSignedRemainderC231 k)
(hAP : APDevSmallHyp172 k) (hsigned : WeakSignedEquidFour168 k c)
(hppow : PPowHyp219 k)
: (A k).Infinite
```

**Verdict `[proved]`.** The smallest sufficient set of analytic named hypotheses on
the current tree is

> `{ APDevSmallHyp172 k, KummerSignedRemainderC231 k (or the bundled
> KummerSignedRemainderGeoConst230 k), WeakSignedEquidFour168 k c (c > 0),
> PPowHyp219 k }`

together with the elementary `k`-conditions `{k ≠ 0, k ≠ 1, k ≠ −1, Even k}` and, for
the upstream-named forms, the finite checks `{HrAll k, DeltaBasePosFour k}`.
The fewest-hypothesis exact theorem is
`A_infinite_of_KummerSignedGeoConst230_weakSigned_PPowHyp219`
(`Phase230GeoConst.lean:888`), consolidated as `terminal_package230_geoConst`
(`Phase230Consolidate.lean:372`); the honest upstream-named statement is
`terminal_package231` (`Phase231CanonicalChain.lean:335`).

**Caveats, in order of importance `[proved]`/`[evidence]`:**

1. **Minimality is not proved.** This is the smallest set in the *proved implication
   graph*, not a necessary set. No input is known to be necessary.
2. **The bundled form hides the finite side.** `KummerSignedRemainderGeoConst229/230`
   packages the FinPass margin `δ`; the finite side supplies it via
   `SectorSplitHypFour` (`Phase229Geo.lean:153–158`, `Phase230GeoConst.lean:133–138`;
   see also the master docstrings at `Phase229Geo.lean:667–679` and
   `Phase230GeoConst.lean:877–887`). Counting it as one hypothesis understates the
   package.
3. **`Even k` is load-bearing in every master.** No terminal master covers odd `k`;
   the base-2 architecture exists (`Phase229OddK.lean`) but has not been ported
   (see E8 below).
4. **None of the four inputs is discharged for general `k`**, and `PPowHyp219` is
   only known to follow from `AbcPow10` (`Phase230Consolidate.lean:325`).
5. **`KummerSignedRemainderC231` is equivalent, not proved**: `C231 ↔ 220 ↔ 220SM`
   (`Phase231CanonicalChain.lean:241,266`).

---

## (e) Next ten phase targets, ranked by expected progress

Phase 236 is already working on `LogDerivDist` and the vertical-L¹ assembly
(`Phase236LogDerivDist.lean`, `Phase236VerticalL1Assembly.lean`); those two items are
excluded here. The ranking is my judgement `[conjecture]`; the class/difficulty labels
follow the project convention (class 1–5 = worth of the proved result, difficulty 1–5 =
difficulty of the problem attacked).

### E1. `EtaLowerBound203` → `CompactStripZeroFree201` → `SmallStripZeroFree200`
- **Class 2 · difficulty 4.** Expected progress: high (feasibility), medium impact.
- **Files:** `ProofGen/Erdos479/Phase203EtaLower.lean`,
  `Phase206EtaBox.lean`, `Phase213KernelBoxes.lean`, `Phase232PartialReHalf.lean`,
  new `Phase237CompactStrip.lean`.
- **Aim:** `theorem etaLowerBound203_proved : EtaLowerBound203` (def at
  `Phase203EtaLower.lean:73`), then `compactStripZeroFree203_of_etaLower` (`:400`)
  and `SmallStripZeroFree200 c0` (`Phase200PsiRateWired.lean:77`).
- **Why now:** `eta_half_lower232` covers the critical line `|t| ≤ 2` at `1/10`
  (`Phase232PartialReHalf.lean:781`) and the boxes already certify parts of the
  interior; the remaining work is a validated-numerics certificate plus a minimum
  modulus argument, not a new idea. This removes one of the three ψ-rate inputs and
  the compact-strip caveat on the Wall-1 headline.

### E2. `APDevSmallHyp172` capstone
- **Class 2 · difficulty 5.** Expected progress: medium; terminal impact.
- **Files:** `Phase219APDevSmall.lean`, `Phase172RemainderSplit.lean`,
  `Phase200PsiRateWired.lean`, `Phase166BV.lean`, new `Phase237APDevAssembly.lean`.
- **Aim:** `theorem apDevSmallHyp172_proved : APDevSmallHyp172 k` (def at
  `Phase172RemainderSplit.lean:185`) from `BVChi166` + the ψ-rate package.
- **Why:** this is one of the four inputs of the minimal package. It becomes reachable
  once E1 and Phase 236 land and the horizontal edge is done (E3). It is the natural
  next terminal capstone after Phase 236.

### E3. `HorizontalEdgeBoundGoodHeight235`
- **Class 2/3 · difficulty 4.** Expected progress: high (feasibility), medium impact.
- **Files:** `ProofGen/Erdos479/Phase235HorizontalEdge.lean` (extend), new
  `Phase237HorizontalBC.lean`.
- **Aim:** `theorem horizontalEdgeBoundGoodHeight235_proved : HorizontalEdgeBoundGoodHeight235 Ch`
  for some `Ch > 0` (def at `Phase235HorizontalEdge.lean:395`).
- **Why:** the good-height selection is already proved (`exists_good_height235`);
  the missing content is the Borel–Carathéodory propagation from `|ζ(1+it)| ≥ c/log^B t`
  across `[1/2,1]`, for which the disc selection is now in place. It is a ψ-rate
  component.

### E4. Kummer `a = k` side: `WeakK229` (equivalently `SummedChiSqK229`)
- **Class 2 · difficulty 5.** Expected progress: low–medium; terminal impact.
- **Files:** `Phase229WeakKummer.lean`, `Phase227EqualValueK.lean`,
  `Phase235OrbitKummer.lean`, new `Phase237OrbitChiSq.lean`.
- **Aim:** `theorem weakK229_proved : WeakK229 k` (def `Phase229WeakKummer.lean:231`),
  via `UniformEquidK227` (`Phase227EqualValueK.lean:302`) or an orbit-level bound
  (E10).
- **Why:** one of the four inputs; the orbit invariance results of Phase 235 say the
  labelled χ² excess is a labelling artifact, which is the first real structural lead
  on this side.

### E5. Kummer `a = 4` side: `FourChiSqLogFive230`
- **Class 2 · difficulty 5.** Expected progress: low–medium; terminal impact.
- **Files:** `Phase230WeakFour.lean`, `Phase229WeakKummer.lean`
  (`UniformEquidFour229` at `:477`), new `Phase237FourOrbit.lean`.
- **Aim:** `theorem fourChiSqLogFive230_of_uniformEquidFour229 :
  UniformEquidFour229 k → FourChiSqLogFive230 k` (defs at
  `Phase230WeakFour.lean:190`, `Phase229WeakKummer.lean:477`).
- **Why:** the `a = 4` half of the Kummer input; the `X log X`-scale `WeakFour230`
  is strictly weaker than the master scale, so a uniform equidistribution bound at the
  right scale suffices.

### E6. Signed equidistribution: `WeakSignedEquidFour168`
- **Class 2 · difficulty 5.** Expected progress: low; terminal impact.
- **Files:** `Phase168TerminalRepair.lean`, `Phase22SignedEquid.lean`,
  `Phase138SignedMoment.lean`, new `Phase238SignedDirect.lean`.
- **Aim:** `theorem weakSignedEquidFour168_proved :
  ∃ c > 0, WeakSignedEquidFour168 k c` (def `Phase168TerminalRepair.lean:145`).
- **Why:** one of the four inputs. The Cauchy–Schwarz route is dead
  (`PHASE168`), so only the direct route is left; expected value is low without a
  new idea.

### E7. `PPowHyp219` (greatest prime factor of `4^p − k`)
- **Class 2 · difficulty 5.** Expected progress: low; terminal impact.
- **Files:** `Phase219AbcReplace.lean`, new `Phase238PPow.lean`.
- **Aim:** `theorem ppowHyp219_proved : PPowHyp219 k` (def
  `Phase219AbcReplace.lean:122`).
- **Why:** the live replacement for abc. The Phase 229 census found no failure at
  `p ≥ 11` (`[evidence]`, 157/181 k pass at every tested `p ≤ 5000`), so the statement
  is plausible, but a proof is Shorey–Tijdeman-strength unless a new structure appears.

### E8. Base-2 / odd-`k` terminal port
- **Class 2/3 · difficulty 4.** Expected progress: high (feasibility), broad impact.
- **Files:** new `ProofGen/Erdos479/Phase237Base2Terminal.lean`; imports
  `Phase229OddK.lean`, `Phase22SignedEquid.lean`, `Phase219AbcReplace.lean`.
- **Aim:** `theorem terminal_packageTwo {k : ℤ} (hodd : Odd k) … : (A k).Infinite`
  (proposed name) by replaying `terminal_package230` with `M2 ℓ` in place of `M4 ℓ`
  and `SignedEquidHypTwo` in place of the base-4 signed form.
- **Why:** every master carries `Even k`; the odd half of Erdős 479 has no terminal
  architecture. Phase 229 already built the base-2 split, Galois PIT, density and the
  reciprocal-pair anchor. This is the largest *coverage* gain per unit risk.

### E9. `ℓ = 3` exact rates: `APCountRate225 ∧ CubicCountRate225 ∧ HeckeThreeRate225`
- **Class 3 · difficulty 4.** Expected progress: medium; supports the Kummer wall.
- **Files:** `Phase225ThreeExact.lean`, `Phase227CubicPsiRate.lean`, new
  `Phase237ThreeRate.lean`.
- **Aim:** `theorem threeRate225_proved :
  APCountRate225 k ∧ CubicCountRate225 k ∧ HeckeThreeRate225 3` (defs at
  `Phase225ThreeExact.lean:621,632,801`), then the ℓ=3 signed term via
  `threeSignedFour225_le_of_countRates225` (`:642`).
- **Why:** the ℓ=3 signed term is already integrated exactly, but the three rates
  are open; only qualitative densities are proved (`apThree_tendsto225`,
  `Phase225ThreeExact.lean:460`; `tendsto_apFinset227`,
  `Phase227FourCubic.lean:379`). Rates at ℓ=3 are a finite-modulus problem, more
  tractable than the uniform-in-ℓ wall.

### E10. Orbit-level χ² bound
- **Class 3 · difficulty 4.** Expected progress: medium; supports E4/E5.
- **Files:** `Phase235OrbitKummer.lean` (extend), `Phase227EqualValueK.lean`.
- **Aim:** `theorem orbitPearson235_le_const : ∃ C, ∀ X ℓ, orbitPearson235 … ≤ C`
  (proposed name, extending `orbitPearson235_twist_eq235`), then
  `WeakK229` via the orbit decomposition.
- **Why:** Phase 235 proves the orbit statistic is twist-invariant and that
  `‖S_j‖² = 2l·χ² + N²` (`sum_norm_sq_eq_two_mul_chiSq_add_card_sq235`); a uniform
  orbit bound would give exactly the summed χ² input at the weak scale.

**Runner-up (not in the ten because it does not advance the main problem):**
`theorem not_recip_and_summedBV223 : ¬(KummerReciprocityHyp223 k ∧ SummedFixedModulusBVHyp223 k)`
(`k ≠ 0`) by composing `Phase223Orthogonality.lean:599–601` with
`Phase225SignedAssembly.lean:698`. Class 4/5, difficulty 2, one short file. It is
housekeeping that kills a misleading inventory label.
`ZKRect230` (zero-free rectangle for `ζ_K`, `Phase230PsiKPerron.lean:664`) is a
legitimate class-3/difficulty-4 target but ranks below E9 because PIT is already proved
(`Phase220SmallL.lean:151`), so its remaining value is an independent/uniform Perron
route rather than a terminal input.

---

## (f) Recommended edits to the living summaries (not applied)

I did not edit any of these files. The brief names four; I take the fifth to be
`research/ROADMAP_Erdos479.md`, the only other document that presents itself as current
state. If the intended fifth was `research/wave1/DISC_5_meta.md`, apply F5' instead of
F5.

### F1. `erdos-479-research/STATUS.md`
- **Line 5:** replace the parenthetical "(Phases 11–22: no G1–G4 milestone, no new
  fixed k solved)" with: "current terminal package `terminal_package231` /
  `A_infinite_of_KummerSignedGeoConst230_weakSigned_PPowHyp219`; 138 `k` values in
  master form plus parametric families; see Phases 230–231."
- **After line 9 (before the Phase 235 section):** insert a "Superseded names" block:
  `AveragedChebotarevHypFour` (refuted, `Phase220Cubic.lean:686`),
  `SecondMomentHypFour` (false in the good regime,
  `Phase167SecondMoment.lean:653`), `AbcPow10` (retired as terminal,
  `Phase230Consolidate.lean:99–100`), `UniformSplit*`/`HTADFour` (not terminal after
  219–231), `PerronHyp157`, `LocalZeroCountHyp182`, `DyadicChiSqHyp221`,
  `OffDiagChiSqHyp222`, `CubicReciprocityZero/One227`,
  `VerticalLogDerivBound199` (as quantified), `HorizontalEdgeBound200` (literal),
  `LogDerivBound177` (literal); each with its live replacement.
- **Line 5 or 6:** add the rule "Entries below are an append-only log; names in
  entries before Phase 230 may be superseded."
- **Lines 225, 261, 289, 293, 296, 306:** prefix with `[superseded]` rather than
  rewriting history (these are the entries that still say "AveragedChebotarev +
  AbcPow10 + SecondMoment" or "UBAveraged needs averaged Chebotarev (open)").
- **Line 4:** no change needed (already Phase 235).

### F2. `ProofGen/Erdos479/AGENTS.md`
- **Lines 5–7:** replace with "Branch `erdos-479-phase9`; Phases 9–235 committed,
  HEAD `072ab21` (Phase 235)."
- **Lines 11–13:** replace with "Erdős 479 **OPEN**. Current terminal package
  (Phase 230/231): `terminal_package231` (`Phase231CanonicalChain.lean:335`) and the
  bundled form `terminal_package230_geoConst` (`Phase230Consolidate.lean:372`):
  `APDevSmallHyp172 + KummerSignedRemainderC231 + WeakSignedEquidFour168 + PPowHyp219`
  (+ finite side `HrAll`, `DeltaBasePosFour`, `Even k`, `k ≠ 0,±1`) ⟹ `(A k).Infinite`."
- **Line 14 onward:** prepend "History through Phase 182; see STATUS.md for 183–235."
  to the long list, or move it to an appendix.
- **Lines 42–44:** replace with the Phase 235 remaining list: `LogDerivBoundDist235`
  BC assembly, corrected vertical L¹ summation + Perron assembly, good-height
  horizontal bound, `EtaLowerBound203`, then the four terminal inputs.
- **Lines 157–160:** delete `SectorSplitHypFour` and `PrimeIdealTheoremHyp K` from
  the open list; annotate `AbcPow10` "(open, but not terminal since Phase 230)";
  add "`AveragedChebotarevHypFour` is REFUTED (220); `SecondMomentHypFour` is FALSE in
  the good regime (167)".

### F3. `.opencode/skills/kummer-erdos479/SKILL.md`
- **Line 3:** replace "and the remaining gaps (odd product, 2-part G7/G8,
  PIT/continuation)" with "and the current terminal package (Kummer χ², APDev,
  signed equidistribution, PPow)".
- **Lines 11–13:** replace "then PIT (Phase 44: deepest blocker …)" with "PIT is
  proved (`primeIdealTheoremHyp_all220`, `Phase220SmallL.lean:151`)."
- **After line 111:** add spine entries for 219 (sharp width, `PPowHyp219`),
  220 (canonical signed remainder, `¬AveragedChebotarev`), 225 (χ² repair),
  228–230 (weakening and consolidation), 231 (canonical chain, harvest),
  232–235 (Xi-chi Hadamard / L strip / eta / HadamardRest).
- **Lines 113–121:** replace "Remaining" with the four live inputs plus finite side
  (as in F2), and add "Do not target: `AveragedChebotarevHypFour`,
  `SecondMomentHypFour`, `UniformSplit*`, `HTADFour`, `AbcPow10` (terminal),
  `PerronHyp157`, `LocalZeroCountHyp182`, `DyadicChiSqHyp221`,
  `OffDiagChiSqHyp222`."
- **Line 123:** keep (Phase 235 numbers are current).

### F4. `research/classification/PHASE_LEDGER.md`
- **Line 1:** "Phases 1–234" → "Phases 1–235".
- **After line 202 (Phase 234 row):** add
  "| 235 | `HadamardRest231` proved; orbit twist-invariance of χ²; good-height selection; corrected vertical L¹ ingredients; `LogDerivBound177` ingredients | 2 | 4 | Discharges the last Hadamard rest input and supplies ψ-rate components; nothing terminal. |"
- **Line 207:** unchanged (Phase 235 is class 2, so the class-1 counts stay).
- **Line 208–218 (top 10):** optional; Phase 235 does not displace a class-1 entry.

### F5. `research/ROADMAP_Erdos479.md`
- **Lines 3–9:** replace the planning-time state with "State at Phase 235: build
  19014 jobs, audit 24754 declarations; terminal package `terminal_package231`
  (or `terminal_package230_geoConst`); Erdős 479 OPEN."
- **Lines 166–170:** replace the Phase 141 terminal reduction with the Phase 230/231
  package and note that `AveragedChebotarevHypFour` and `SecondMomentHypFour` are
  refuted.
- **Lines 194–201 (Track T):** replace the three gates with the four live inputs
  `APDevSmallHyp172`, `KummerSignedRemainderC231`, `WeakSignedEquidFour168`,
  `PPowHyp219`.
- **Lines 219–220:** replace the Phase 171 terminal package with the Phase 230/231 one.
- **Lines 230–232:** update the named inputs: `LocalZeroCountHyp184`; note that the
  digamma log bound is proved (`exists_norm_digamma_le_log188`) and PIT is a theorem.
- **Lines 239–247:** qualify "Wall 1 OVERCOME": the `1/log` region is proved for
  `|Im| ≥ 2` (Phase 219) and the compact strip `|Im| < 2` is still open
  (`SmallStripZeroFree200`), which is exactly where `SmallLogDerivHyp178` lives.

### F5'. If the intended fifth summary is `research/wave1/DISC_5_meta.md`
- **Lines 46 and 74:** reverse the eta inequality: `eta_half_lower232` is for
  `|t| ≤ 2` (`Phase232PartialReHalf.lean:781`).
- **Line 437:** update "Latest Phase 227" to Phase 235.
- **M1/M2/M4:** mark M1 and M2 as partially implemented at Phase 235 (ingredients in
  `Phase235LogDeriv177.lean`, `Phase235VerticalL1.lean`) and re-scope M4 to the
  interior/boundary certificate `EtaLowerBound203`, since the critical line is now
  covered (`Phase232PartialReHalf.lean:781`).

---

## Appendix: reading notes and residual discrepancies

1. **No reports** exist for Phases 212, 215–218, 232–234. For 215–218 only the file
   inventory (`Phase215KernelBoxesFine.lean`, `Phase216BoxesA/B.lean`,
   `Phase217BoxesHighT.lean`, `Phase218BoxesC/D.lean`) is available; `Phase218BoxesC/D`
   are untracked in `git status` at the time of writing `[evidence]`.
2. **`research/phase235/` is untracked** (`git status` shows `?? research/phase235/`),
   so the Phase 235 report is a working-tree document, not a committed one. Same for
   `research/wave1/` and `research/wave2/`.
3. **`STATUS.md` is append-only.** Treat lines after the header as history; the
   wave-1 memo reached the same conclusion (`DISC_5_meta.md:437–439`).
4. **`ProofGen/Erdos479/AGENTS.md` is the most stale document** in the tree, as the
   wave-1 memo also found; the harness loads it as nested instructions, which makes
   staleness there more costly than in a research note.
5. **`PHASE_LEDGER.md` is one phase behind**; it was committed retroactively
   (`53ffa60`) immediately before Phase 235.
6. **The `1/log` ZFRs are classical-strength** (de la Vallée Poussin / Hadamard), not
   new mathematics; the formalization is the contribution (`PHASE235:85–86`).
7. **The two `HorizontalEdgeBound200`/`LogDerivBound177` refutations are conditional**
   on the existence of a nontrivial zero, which is not formalized in the tree
   (`Phase235HorizontalEdge.lean:39–44`, `Phase235LogDeriv177.lean:30–37`). Do not
   cite them as unconditional.
8. **The Kummer wall's honest state** is a supply of equivalent weak forms, not a
   proof: `WeakK229`, `WeakFour230`, `FourChiSqLogFive230`, `KummerSignedRemainderC231`
   are all open, and the equivalences are `[proved]` only as implications
   (`Phase231CanonicalChain.lean:241,266`; `Phase231Harvest.lean:22–33`).
9. **Erdős 479 remains OPEN.** No item in this memo proves any new `k`.
