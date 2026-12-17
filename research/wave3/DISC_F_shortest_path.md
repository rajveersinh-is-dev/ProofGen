# DISC_F — Shortest path to the terminal package, reassessed after the Wave-2 results

**Repo:** `C:\Users\davea\OneDrive\Desktop\ProofGen`, branch `erdos-479-phase9`,
HEAD `072ab21` plus the uncommitted green files.
**Baseline quoted from the brief (not re-run here):** full build green, 19014 jobs;
axiom audit 24754 declarations, 0 non-standard. No `lake build` was run in this memo
(provers are building).
**Status of the problem:** Erdős 479 is **OPEN**. This is a research memo, not a proof.

**Labels used throughout**

- `[proved]` — a kernel-checked theorem exists in the tree, cited as `name` (`file:line`).
- `[would be proved]` — an argument given here in full from `[proved]` lemmas; not formalized.
- `[evidence]` — computation, numerics or documentary cross-check only.
- `[conjecture]` / `[open]` — judgement, resp. a named open hypothesis.

**Classification** follows the project convention: discovery class 1–5
(1 = paper-worthy … 5 = glue), problem difficulty 1–5 (1 = easiest).

**Files read for this memo:** `research/wave2/DISC_A_analytic.md`,
`DISC_B_kummer.md`, `DISC_D_literature.md`, `DISC_E_meta.md`,
`research/wave2/computational/RESULTS.md`; the green files
`Phase236LogDerivDist`, `Phase236VerticalL1Assembly`, `Phase237SmallStrip`,
`Phase237OrbitWithin`, `Phase237RefuteFour`, `Phase237ZKRect`,
`Phase237HorizontalTierB`, and the three further untracked green files
`Phase237ChiVerticalL1`, `Phase237PsiRateCorrected`, `Phase237TwistNormalForm`;
the terminal package `Phase230Consolidate`, `Phase231CanonicalChain`,
`Phase230GeoConst`; plus `Phase200PsiRateWired`, `Phase183APDevSmall`,
`Phase219APDevSmall`, `Phase219LogPrincipal`, `Phase184IsolationRepair`,
`Phase185SharpAssembly`, `Phase225SignedAssembly`, `Phase229Geo`,
`Phase229WeakKummer`, `Phase230WeakFour`, `Phase226HeckeRate`.

---

## 0. What landed since Wave 2 (the new green files)

All of the following are untracked working-tree files (`git status`), green per the
brief. Headline declarations:

| File | Headline declaration | Content |
|---|---|---|
| `Phase237SmallStrip.lean` | `exists_smallStripZeroFree200_small237` (`:208`) | `∃ c0 > 0, SmallStripZeroFree200 c0` — the compact-strip input is **proved**, no first-zero numerics |
| `Phase236LogDerivDist.lean` | `exists_logDerivBoundDist236` (`:130`), `exists_logDerivBound177_largeIm` (`:527`) | `LogDerivBoundDist235 r c 2 B` for **every** `r > 0`; literal `LogDerivBound177` quantifiers for `|Im s| ≥ 3` |
| `Phase236VerticalL1Assembly.lean` | `exists_verticalLogDerivBoundCorrected236` (`:1138`) | `VerticalLogDerivBoundCorrected236 Cv` **proved** (band + `StripSeparation236`) |
| `Phase237HorizontalTierB.lean` | `exists_horizontalEdgeBoundNearOne237` (`:194`), `StripLogLowerGoodHeight237` (`:716`), `exists_horizontalEdgeBoundGoodHeight237_of_stripLogLower` (`:737`) | one-step BC; the horizontal edge is reduced to a single strip lower bound |
| `Phase237PsiRateCorrected.lean` | `EventuallySeparated237` (`:549`), `psiRate173_of_corrected237` (`:573`), `psiRate173_of_corrected237_smallStrip` (`:923`) | the Phase 200 balance re-run with the corrected predicates |
| `Phase237OrbitWithin.lean` | `chiSq221_eq_withinOrbit_add_orbitWeighted237` (`:243`), `chiRepFour225_eq_withinOrbitFour_add_orbitWeightedFour237` (`:305`), `kummerSignedRemainder220_of_orbit` (`:562`) | exact `χ² = within + orbit`; orbit-only terminal package |
| `Phase237TwistNormalForm.lean` | `orbitWeighted237_le_chiSq221` (`:233`) | orbit part is a lower bound of `χ²` over the twist class |
| `Phase237RefuteFour.lean` | `not_KChiSqOnly225_four237` (`:122`), `not_WeakK229_four237` (`:137`), `fourRepChiSq225_iff237` (`:204`) | the `χ²` cluster is **refuted at k = 4**; the `a = 4` half is `k`-independent |
| `Phase237ZKRect.lean` | `zKRect230_three237` (`:235`), `exists_zKRect230_three237_of_chiCompactStrip` (`:307`), `riemannZeta_ne_zero_half_line237` (`:327`) | `ZKRect230` at `ℚ(ω)`: unconditional for `Re ≥ 1`, reduced to `SmallStripLChi3ZeroFree237` |
| `Phase237ChiVerticalL1.lean` | `ChiVerticalLogDerivBoundCorrected237` (`:85`), `tsum_zeroTermBoundChi237_le` (`:824`) | the `L(χ₃)` analogue of the Phase 235/236 zero-sum: Tonelli exchange + arithmetic summation; **final named input not yet assembled** |

---

## 1. (a) Dependency analysis of the terminal package

### 1.1 The masters and their named inputs

| Master | File:line | Named analytic inputs | Finite side |
|---|---|---|---|
| `terminal_package231` (the current master) | `Phase231CanonicalChain.lean:335` | `KummerSignedRemainderC231`, `APDevSmallHyp172`, `WeakSignedEquidFour168`, `PPowHyp219` | separate (`HrAll`, `DeltaBasePosFour`, `Even k`, `k ≠ 0,±1`) |
| `terminal_package230` | `Phase230Consolidate.lean:347` | `WeakK229`, `FourRepChiSq225`, `APDevSmallHyp172`, `WeakSignedEquidFour168`, `PPowHyp219` | separate |
| `terminal_package230_geoConst` | `Phase230Consolidate.lean:372` | `APDevSmallHyp172`, `KummerSignedRemainderGeoConst229`, `WeakSignedEquidFour168`, `PPowHyp219` | bundled in the Kummer input |
| `A_infinite_of_KummerSignedGeoConst230_weakSigned_PPowHyp219` (fewest hypotheses) | `Phase230GeoConst.lean:888` | `APDevSmallHyp172`, `KummerSignedRemainderGeoConst230`, `WeakSignedEquidFour168`, `PPowHyp219` | bundled |

The master statements themselves are unchanged. What changed is the status of the
inputs underneath them.

### 1.2 Named inputs of the masters: dead / weakened / discharged

| Named hypothesis | Consumed by | Status after Wave 2 | Exact evidence |
|---|---|---|---|
| `KummerSignedRemainderC231` (`Phase231CanonicalChain.lean:158`) | M1 | **weakened**, not discharged | `C231 ⟺ KummerSignedRemainder220` (`KummerSignedRemainderC231_iff_220`, `:241`), `⟺ 220SM` (`:266`); new sufficient orbit pair, §1.4 |
| `APDevSmallHyp172` (`Phase172RemainderSplit.lean:185`) | M1–M4 | **weakened** (ψ-rate sub-chain now one wall), not discharged | §1.3 |
| `WeakSignedEquidFour168` (`Phase168TerminalRepair.lean:145`) | M1–M4 | **unchanged** | `⟺ SignedEquidHypFour` at `c = 1/2` (`signedEquidHypFour_iff_weakHalf168`, `:149`); no new reduction |
| `PPowHyp219` (`Phase219AbcReplace.lean:122`) | M1–M4 | **unchanged** for general `k` | `⟺` eventual `omegaFour`-positivity (`Phase230Consolidate.lean:306`), `⟺` `maxPrimeFac` shape (`:314`); `⟸ AbcPow10` (`:325`); proved for `k = ±2^i` (`PPowHyp219_two_pow`, `Phase219AbcReplace.lean:415`) |
| `WeakK229` (`Phase229WeakKummer.lean:231`) | M2 | **dead at k = 4**, open in general | `not_WeakK229_four237` (`Phase237RefuteFour.lean:137`) |
| `FourRepChiSq225` (`Phase225SignedAssembly.lean:325`) | M2 | **collapsed to one proposition for all k** | `fourRepChiSq225_iff237` (`Phase237RefuteFour.lean:204`) |
| `KummerSignedRemainderGeoConst229` (`Phase229Geo.lean:153`) | M3 | unchanged | fed by `Geo228` + `SectorSplitHypFour` (`geoConst229_of_sectorSplit_geo228`, `Phase229Geo.lean:186`) |
| `KummerSignedRemainderGeoConst230` (`Phase230GeoConst.lean:133`) | M4 | unchanged (sharp `c < δ/2`) | `geoConst230_of_sectorSplit_geo228` (`Phase230GeoConst.lean:826`) |
| `HrAll` (`Phase75Delta.lean:72`), `DeltaBasePosFour` (`:1940`) | M1, M2 | unchanged; discharged for 138 `k` + parametric families | e.g. `terminal_package230` corollaries at `k = 6, 10` |

### 1.3 The ψ-rate sub-chain (inside `APDevSmallHyp172`)

`APDevSmallHyp172` is assembled from the graded ψ/AP input and BV:

- `APDevSmallHyp172_of_graded183` (`Phase183APDevSmall.lean:786`):
  `GradedPsiAPDevHyp183 Cψ T` + `BVLevelSum183 CBV T` (`:764`) ⟹ `APDevSmallHyp172 k`.
- `graded_of_endpoint219_of_domination219` (`Phase219APDevSmall.lean:659`):
  `psiRate173` + `EndpointDomination219 primT219` (`:636`) ⟹ the graded bound,
  with `primT219 X ℓ = (Σ_{ψ prim mod ℓ} ‖ψ(X,ψ)‖)/(ℓ−1)` (`:233`).
- `BVLevelSum183` is fed by `BVChi166` (`Phase166BV.lean:593`), itself reduced to
  `UniformVaughanPieceMeanHyp166` (`:581`).

The three named inputs of the old ψ-rate (`psiRate_of_named200`, `Phase200PsiRateWired.lean:667`)
have these statuses:

| ψ-rate input | Status | Exact theorem |
|---|---|---|
| `VerticalLogDerivBound199` (`Phase199PsiRateAssembly.lean:122`) | **dead** (false on `(1,2]`, pole `1/(s−1)`) | replaced by `VerticalLogDerivBoundCorrected236` |
| `VerticalLogDerivBoundCorrected236` (`Phase236VerticalL1Assembly.lean:116`) | **discharged** | `exists_verticalLogDerivBoundCorrected236` (`:1138`) |
| `SmallStripZeroFree200` (`Phase200PsiRateWired.lean:77`) | **discharged** | `exists_smallStripZeroFree200_small237` (`Phase237SmallStrip.lean:208`) |
| `HorizontalEdgeBound200` (`Phase200PsiRateWired.lean:86`) | **dead** (false at the height of any zero, conditionally) | `not_horizontalEdgeBound200_of_zero` (Phase 235) |
| `HorizontalEdgeBoundGoodHeight235` (`Phase235HorizontalEdge.lean:395`) | **weakened** to one Prop | `exists_horizontalEdgeBoundGoodHeight237_of_stripLogLower` (`Phase237HorizontalTierB.lean:737`) with `StripLogLowerGoodHeight237` (`:716`); unconditional partial range `exists_horizontalEdgeBoundNearOne237` (`:194`) |
| `EventuallySeparated237` (`Phase237PsiRateCorrected.lean:549`) | **new, but closable** `[would be proved]`, §2.2 | from `exists_sharpWidth173_unconditional219` (`Phase219LogPrincipal.lean:650`) + `exists_smallStripZeroFree200_small237` |
| `LogDerivBound177` (`Phase177SharpWidth.lean:392`) | **partially proved** | `|Im| ≥ 3`: `exists_logDerivBound177_largeIm` (`Phase236LogDerivDist.lean:527`); distance form for every `r`: `exists_logDerivBoundDist236` (`:130`) |
| `SmallLogDerivHyp178` (`Phase178PsiRateSharp.lean:104`) | open; **not** reduced by the small strip | the box reaches `Re = 1/2`, the small strip only gives `Re ≥ 1 − c0` (see §4.4) |

The net `[proved]` statement is `psiRate173_of_corrected237_smallStrip`
(`Phase237PsiRateCorrected.lean:923`):

```
VerticalLogDerivBoundCorrected236 Cv  →  (proved, Phase236:1138)
SmallStripZeroFree200 c0              →  (proved, Phase237SmallStrip:208)
HorizontalEdgeBoundGoodHeight235 Ch   →  (⟸ StripLogLowerGoodHeight237, Phase237HorizontalTierB:737)
EventuallySeparated237               →  (closable, §2.2)
────────────────────────────────────────────────────────────
psiRate173
```

### 1.4 The Kummer sub-chain

- `KummerSignedRemainderC231 k ⟺ KummerSignedRemainder220 k` (`Phase231CanonicalChain.lean:241`),
  `⟺ KummerSignedRemainder220SM k` (`:266`).
- **New sufficient forms** `[proved]`:
  `OrbitKLogFive237 k ∧ OrbitFourLogFive237 k → KummerSignedRemainder220 k`
  (`kummerSignedRemainder220_of_orbit`, `Phase237OrbitWithin.lean:562`), with
  `OrbitKLogFive237` (`:481`) and `OrbitFourLogFive237` (`:488`) the summed orbit
  aggregates at the `X√X/(log X)^5` scale.
  Also `MixedWeak229 k → KummerSignedRemainder220 k`
  (`KummerSignedRemainder220_of_mixedWeak229`, `Phase229WeakKummer.lean:721`) and
  `KummerCharRemainder172 k → KummerSignedRemainder220 k`
  (`Phase220Canonical.lean:716`).
- **Exact splitting** `[proved]`: `χ² = withinOrbit + orbitWeighted`
  (`Phase237OrbitWithin.lean:243`; `a = 4` version `:305`), and
  `orbitWeighted ≤ χ²` on the whole twist class (`Phase237TwistNormalForm.lean:233`).
- **Dead at k = 4** `[proved]`: the nine named forms of §4.1.
- **`k`-independence of the `a = 4` half** `[proved]`: `fourRepChiSq225_iff237`
  (`Phase237RefuteFour.lean:204`), plus the analogous statements for
  `apCardFour228`, `centeredRepFour228`, `SummedChiRepFour229`, `WeakFour229`,
  `UniformEquidFour229` (`:208–:266`).

---

## 2. (b) The shortest remaining chain to `(A k).Infinite`

### 2.1 The graph

Using the current master M1 (`terminal_package231`, `Phase231CanonicalChain.lean:335`):

```
(A k).Infinite
  ← M1  { KummerSignedRemainderC231 , APDevSmallHyp172 ,
          WeakSignedEquidFour168 , PPowHyp219 , finite side }
  ← C231 ⟺ 220 ⟸ OrbitKLogFive237 ∧ OrbitFourLogFive237      (Phase237OrbitWithin:562)
  ← APDevSmallHyp172 ⟸ GradedPsiAPDevHyp183 + BVLevelSum183   (Phase183APDevSmall:786)
  ← graded ⟸ psiRate173 + EndpointDomination219 primT219        (Phase219APDevSmall:659)
  ← psiRate173 ⟸ HorizontalEdgeBoundGoodHeight235 + EventuallySeparated237   (Phase237PsiRateCorrected:923)
  ← HorizontalEdgeBoundGoodHeight235 ⟸ StripLogLowerGoodHeight237           (Phase237HorizontalTierB:737)
  ← EventuallySeparated237                                        [closable, §2.2]
```

The alternative M4 (`Phase230GeoConst.lean:888`) has the fewest explicit hypotheses
(9) but its Kummer input `KummerSignedRemainderGeoConst230` is *downstream* of
`C231` (via `220 → Geo228 → GeoConst`), so it is the master with the **weakest
statement**, not the shortest proof chain. The shortest honest chain is M1.

### 2.2 The one new closure: `EventuallySeparated237` `[would be proved]`

`StripSeparation236 c σ₀ T` (`Phase236VerticalL1Assembly.lean:94`) demands
`c/(2 log²(T+2)) ≤ |σ₀ − Re ρ|` for every `ρ : Zero190` with `|Im ρ| ≤ 2T`, at
`σ₀ = sigma199 c T = 1 − c/(2 log²(T+2))`.

The Phase 237 header (`Phase237PsiRateCorrected.lean:58–75`) proves this is not
derivable from `hV`, `hSmall`, `hH` — but it omits the **sharp width**, which is a
`1/log` zero-free region, stronger than the `1/log²` region carried by
`VerticalLogDerivBoundCorrected236`:

- `SharpWidth173 c₂` (`Phase178PsiRateSharp.lean:93`), proved at
  `exists_sharpWidth173_unconditional219` (`Phase219LogPrincipal.lean:650`):
  `ζ s ≠ 0` for `|Im s| ≥ 2`, `Re s ≥ 1 − c₂/log(|Im s|+2)`.
- `SmallStripZeroFree200 c0` (`Phase237SmallStrip.lean:208`).

Fix `c > 0`, `T ≥ 3`, `L = log(T+2) ≥ 1`, `σ₀ = 1 − c/(2L²)`, and `ρ : Zero190`
with `|Im ρ| ≤ 2T`.

- If `|Im ρ| ≤ 2`: `Re ρ < 1 − c0`, so `σ₀ − Re ρ ≥ c0 − c/(2L²) ≥ c/(2L²)` once `L² ≥ c/c0`.
- If `|Im ρ| ≥ 2`: `Re ρ < 1 − c₂/log(|Im ρ|+2)`, and
  `log(|Im ρ|+2) ≤ log(2T+2) ≤ 2L` (`(2T+2) ≤ (T+2)²`), so
  `σ₀ − Re ρ ≥ c₂/(2L) − c/(2L²) ≥ c/(2L²)` once `c₂L ≥ 2c`.

In both cases `Re ρ < σ₀`, hence `|σ₀ − Re ρ| = σ₀ − Re ρ`. Taking
`T₀ = max 3 (exp (max (2c/c₂) (√(c/c0))))` proves
`theorem eventuallySeparated237 : EventuallySeparated237`.

Consequence: `psiRate173` is left with exactly **one** analytic wall,
`StripLogLowerGoodHeight237`, and then `APDevSmallHyp172` with two more inputs
(`BVLevelSum183`, `EndpointDomination219 primT219`).

### 2.3 Exact remaining named inputs and their strongest proved reductions

| # | Remaining named input | Exact def | Strongest proved reduction | Residual upstream |
|---|---|---|---|---|
| 1 | `StripLogLowerGoodHeight237` | `Phase237HorizontalTierB.lean:716` | `exists_horizontalEdgeBoundGoodHeight237_of_stripLogLower` (`:737`) gives `HorizontalEdgeBoundGoodHeight235`; unconditional partial range `exists_horizontalEdgeBoundNearOne237` (`:194`) covers `σ ≥ 1 − min(1/64, c₁/(64 log))` | needs a local zero count: `LocalZeroCountHyp184` (`Phase184IsolationRepair.lean:69`) is the only named route; `LocalZeroCountHyp182` refuted (`Phase183PartialFractions.lean:402`); Jensen alone cannot give 184 (`Phase199LocalCountAudit.lean:524`) |
| 2 | `BVLevelSum183 CBV T` | `Phase183APDevSmall.lean:764` | `bvChi166_of_uniformVaughanPieceMeanHyp166` (`Phase166BV.lean:605`): `UniformVaughanPieceMeanHyp166 K A → BVChi166 A (3√K)` | `UniformVaughanPieceMeanHyp166` (`Phase166BV.lean:581`, open); conductor grouping fact not formalized (`Phase183APDevSmall.lean:762`) |
| 3 | `EndpointDomination219 primT219` | `Phase219APDevSmall.lean:636` | `graded_of_endpoint219_of_domination219` (`:659`) consumes it; `primT219_nonneg_of_three_le` (`:236`) | no monotonicity of `primT219` in `X` is proved; not implied by `BVChi166` (`Phase219APDevSmall.lean:657`) |
| 4 | `OrbitKLogFive237 k` | `Phase237OrbitWithin.lean:481` | `KSignedRemainder221SC_of_orbitK237` (`:497`); implied by a `χ²` bound via `orbitWeighted237_le_chiSq221` (`Phase237TwistNormalForm.lean:233`) | `WeakK229`-type equidistribution; no uniform-in-ℓ bound |
| 5 | `OrbitFourLogFive237 k` | `Phase237OrbitWithin.lean:488` | `FourSignedRemainder221SC_of_orbitFour237` (`:531`); implied by `FourChiSqLogFive230` | same |
| 6 | `WeakSignedEquidFour168 k c` | `Phase168TerminalRepair.lean:145` | `signedEquidHypFour_iff_weakHalf168` (`:149`) | no reduction; the Cauchy–Schwarz route is dead (`PHASE168`) |
| 7 | `PPowHyp219 k` | `Phase219AbcReplace.lean:122` | `ppow219_of_abcPow10_230` (`Phase230Consolidate.lean:325`) from `AbcPow10` | Shorey–Tijdeman/Stewart-strength; census `[evidence]`: no admissible `p ≥ 11` fails for `|k| ≤ 1000`, `p ≤ 5000` (`RESULTS.md` §2) |

Plus the per-`k` finite side `{HrAll k, DeltaBasePosFour k, Even k, k ≠ 0, ±1}` for M1
(or bundled in M4).

**Count:** seven named open inputs on the shortest chain (`StripLogLower`,
`BVLevelSum`, `EndpointDomination`, the two orbit aggregates, `WeakSigned`, `PPow`)
plus the finite side, against the three ψ-rate inputs + Kummer pair + two untouched
walls at HEAD. The two walls with **zero** proved reduction are `WeakSignedEquidFour168`
and `PPowHyp219`; the Kummer input is two orbit aggregates; the ψ-rate is one wall.

---

## 3. (c) Ten ranked next targets

Ranking by expected progress = (impact on the terminal chain) × (probability of
success with the existing machinery). Class/difficulty on the project scale.

### 1. Close the separation side condition
**Class 2 · difficulty 2.** File: `ProofGen/Erdos479/Phase238Separation.lean` (new;
imports `Phase237PsiRateCorrected`, `Phase219LogPrincipal`, `Phase237SmallStrip`).

```lean
theorem eventuallySeparated237 : EventuallySeparated237
```

Proof is §2.2: sharp width (`Phase219LogPrincipal.lean:650`) + small strip
(`Phase237SmallStrip.lean:208`), elementary `log` arithmetic. Removes one of the two
remaining ψ-rate inputs; then `psiRate173_of_stripLogLower237` is immediate from
`Phase237HorizontalTierB.lean:737` and `Phase237PsiRateCorrected.lean:923`.

### 2. The `L(χ₃)` small strip
**Class 2 · difficulty 2.** File: `ProofGen/Erdos479/Phase238LChi3SmallStrip.lean`
(new; imports `Phase237ZKRect`, `Phase234LChi3ZFR`).

```lean
theorem exists_smallStripLChi3ZeroFree237 :
    ∃ c0 : ℝ, 0 < c0 ∧ SmallStripLChi3ZeroFree237 c0
```

`L(·,χ₃)` is entire, `C¹` on the compact box `[1/2,3/2]×[−5/2,5/2]` (Lipschitz
constant `K`), and `m = min ‖L‖ > 0` on `[1,3/2]×[−2,2]` (compactness +
`chi3Dir226_LFunction_ne_zero_of_one_le_re`). For `|Im| ≤ 2`, `1−c0 ≤ Re < 1`,
anchor at `Re = 1`: `‖L‖ ≥ m − K(1−Re) > 0` for `c0 = min (1/3) (m/(2K))`.
Exactly the template of `Phase237SmallStrip.lean:144–208`. Consequence:
`exists_zKRect230_three237_of_chiCompactStrip` (`Phase237ZKRect.lean:307`) becomes
unconditional, i.e. `ZKRect230` for `ℚ(ω)` is closed.

### 3. Orbit-only route is strictly weaker
**Class 3 · difficulty 2–3.** File: `ProofGen/Erdos479/Phase238OrbitWeak.lean` (new).

```lean
theorem orbitKLogFive237_of_weakK229 {k : ℤ} (hk : k ≠ 0) (h : WeakK229 k) :
    OrbitKLogFive237 k

theorem orbitFourLogFive237_of_fourChiSqLogFive230 {k : ℤ}
    (h : FourChiSqLogFive230 k) : OrbitFourLogFive237 k
```

`orbitWeighted ≤ χ²` (`Phase237TwistNormalForm.lean:233`; `a = 4` version from
`Phase237OrbitWithin.lean:305` and `withinOrbit ≥ 0` at `:352`), plus
`X log X ≤ X√X/(log X)^5` eventually for the `WeakK229` scale. Makes the orbit pair
the weakest sufficient Kummer input.

### 4. Full `LogDerivBound177`
**Class 3 · difficulty 2.** File: `ProofGen/Erdos479/Phase238LogDerivFull.lean` (new).

```lean
theorem exists_logDerivBound177_full :
    ∃ c A B : ℝ, 0 < c ∧ 0 < B ∧ LogDerivBound177 c A B
```

`exists_logDerivBoundDist236 r` for every `r` (`Phase236LogDerivDist.lean:130`) +
separation from sharp width and the small strip (same two estimates as §2.2) covers
`|Im s| ≥ 2`, the range `Phase236LogDerivDist.lean:527` leaves out. Closes a
longstanding named input on the Phase 178 route.

### 5. Finish the `χ₃` vertical `L¹`
**Class 2 · difficulty 4.** File: extend `ProofGen/Erdos479/Phase237ChiVerticalL1.lean`.

```lean
theorem exists_chiVerticalLogDerivBoundCorrected237 :
    ∃ Cv : ℝ, 0 ≤ Cv ∧ ChiVerticalLogDerivBoundCorrected237 Cv
```

The zero-sum side is done (`tsum_zeroTermBoundChi237_le`, `:824`; Tonelli exchange
`integral_tsum_norm_zeroTermChi237`, `:612`). Remaining: the integral-`tsum` step and
the Hadamard/Perron decomposition of `L'/L` from `logDeriv_XiChi_eq235`
(`Phase235HadamardRest.lean:279`), mirroring `Phase236VerticalL1Assembly.lean` §2–6.

### 6. The `χ₃` Perron rate
**Class 2 · difficulty 4.** File: `ProofGen/Erdos479/Phase238LChi3Perron.lean` (new).

```lean
theorem dirichletL3Rate226_proved : DirichletL3Rate226
```

`DirichletL3Rate226` (`Phase226HeckeRate.lean:664`): `‖ψ_{χ₃}(X)‖ ≤ C·X/(log X)²`.
Needs target 5 plus a Perron rectangle for `L` (the Phase 179/230 assembly is
`ζ`/`ζ_K`-shaped). Then `dedekindPsiRate_of_rates226` (`:692`) gives the Dedekind rate
from `psiRate173` + `SplitPsiIdentity226` (`:675`).

### 7. Strip lower bound from the local count
**Class 2 · difficulty 4.** File: `ProofGen/Erdos479/Phase238StripLower.lean` (new).

```lean
theorem stripLogLowerGoodHeight237_of_localZeroCount184
    (h : LocalZeroCountHyp184) : StripLogLowerGoodHeight237
```

Hadamard product of `ζ` at a good height + `h` in annuli `2^{-j-1} ≤ |s−ρ| ≤ 2^{-j}`
gives `Σ_ρ log‖s−ρ‖ ≥ −O(log T)`. This turns the last ψ-rate wall into the existing
named input 184 (open) instead of a new predicate. Risk: the multiplicity at the
nearest zero and the `log log` bookkeeping must be checked (Phase 199's audit is
about a different consumer, so its negative verdict does not immediately apply
`[conjecture]`).

### 8. The eta lower bound on the compact strip
**Class 2 · difficulty 4.** File: extend `ProofGen/Erdos479/Phase203EtaLower.lean`
(or new `Phase238CompactStrip.lean`).

```lean
theorem etaLowerBound203_proved : EtaLowerBound203
```

`EtaLowerBound203` (`Phase203EtaLower.lean:73`). Then
`compactStripZeroFree203_of_etaLower` (`:400`) gives `CompactStripZeroFree201` on
`|Im| ≤ 2`, `Re ∈ [1/2,2]`, closing the compact strip including the region
`Re ∈ [1/2, 1−c0]` that the small strip cannot reach. The critical line `|t| ≤ 2` is
already covered at `1/10` (`eta_half_lower232`, `Phase232PartialReHalf.lean:781`) and
the wave-2 screen `[evidence]` (`RESULTS.md` §4: every sampled cell has
`|η| ≥ 0.5887`) says all boxes are comfortable; the work is a validated certificate.

### 9. One `a = 4` proposition for all `k`: the `ℓ = 3` case
**Class 2 · difficulty 5.** File: `ProofGen/Erdos479/Phase238FourRepThree.lean` (new).

```lean
theorem fourRepChiSq225_three : FourRepChiSq225 (3 : ℤ)
```

By `fourRepChiSq225_iff237` this gives `FourRepChiSq225 k` for every `k ≠ 0`. The
exact `ℓ = 3` readout is available:
`chiRepFour225 = orbitWeightedFour + withinOrbitFour` with
`orbitWeightedFour_three237 X 3 k = (3/2)(N₁ − N/3)²` and
`withinOrbitFour_three237 X 3 k = (1/2)(cubeDiff225 X k)²`
(`Phase237OrbitWithin.lean:332,352`). Needs tight `ℓ = 3` cubic Adev/Diff bounds
(the rate inputs `CubicCountRate225`, `CubicAdevWeak229`, `CubicDiffWeak229` are
open; only qualitative densities are proved, e.g. `tendsto_cubeAdevSq_scaled228`,
`Phase228Discover3.lean:581`).

### 10. Eta conjugation symmetry (glue)
**Class 5 · difficulty 1.** File: `ProofGen/Erdos479/Phase238EtaConj.lean` (new).

```lean
theorem dirichletEta_conj (s : ℂ) :
    dirichletEta (starRingEnd ℂ s) = starRingEnd ℂ (dirichletEta s)
```

`dirichletEta` via `Complex.conj_tsum` / `Complex.conj_ofReal` of the alternating series.
No occurrence of `conj` with `dirichletEta` exists in the tree (grep is empty), and the
232/217/218D boxes are stated only for positive `t`, so this doubles every such
certificate to `|s.im|`. Cheap, certain, small impact.

**Runner-ups (not in the ten):** `bvLevelSum183_primT219`
(`∃ CBV ≥ 0, BVLevelSum183 CBV primT219` from `BVChi166 2 C` + the conductor grouping
of `Phase174ConductorGroup`, blocked only by the unformalized "no primitive chars mod
2 or 2ℓ", `Phase183APDevSmall.lean:762`); `KummerSignedRemainderGeoConst230_of_orbit237`
(orbit pair → `220` → `Geo228` → `GeoConst230` via `Phase230GeoConst.lean:826`, needs
`SectorSplitHypFour`); `not_recip_and_summedBV223` (housekeeping, class 4–5).

---

## 4. (d) New obstructions and dead routes

### 4.1 The `χ²` cluster dies at `k = 4` `[proved]`
`not_KChiSqOnly225_four237` (`Phase237RefuteFour.lean:122`) and the eight dependants
`not_WeakK229_four237` (`:137`), `not_SummedChiSqK229_four237` (`:140`),
`not_WeakKummerHyp228_four237` (`:143`), `not_EqualValueKHyp226_four237` (`:146`),
`not_UniformEquidK227_four237` (`:150`), `not_MixedWeak229_four237` (`:153`),
`not_MixedWeak230_four237` (`:156`), `not_SignedKummerInput225_four237` (`:159`).

Consequences:
- No proof of `WeakK229` (or of any of these) that is **uniform in `k`** can exist.
  Any such statement must exclude `k = 4`.
- `terminal_package230` (`Phase230Consolidate.lean:347`) is **vacuous at k = 4**
  (its hypotheses are unsatisfiable). `terminal_package231` is **not**: `C231 4` is
  not refuted, `PPowHyp219 4` is proved (`PPowHyp219_two_pow`, `Phase219AbcReplace.lean:415`).
  The honest terminal at `k = 4` therefore goes through the signed/orbit remainder,
  not through the `χ²` cluster.
- The refutation is a route-kill, not a conjecture-kill: `A(4)` is expected infinite
  `[evidence]` (census).

### 4.2 The `a = 4` half collapses to a single proposition `[proved]`
`fourRepChiSq225_iff237` (`Phase237RefuteFour.lean:204`) (plus the analogues for
`SummedChiRepFour229`, `WeakFour229`, `UniformEquidFour229`, `:240–:266`) says the
`a = 4` side no longer depends on `k`, because `E4' ℓ k ⊆ {2,ℓ}` and no AP prime is
`2` or `ℓ` (`apFinset169_eq_of_subset_pair237`, `:62`). This is double-edged: one
proof settles every `k`, and one refutation would kill every `k`.

### 4.3 The local-zero-count wall is now the single ψ-rate obstruction
`StripLogLowerGoodHeight237` (`Phase237HorizontalTierB.lean:716`) is the only
remaining input of `psiRate173` after §2.2. Its content is the classical
`log|ζ| ≫ −log T` on the strip, which the tree cannot prove because:
- `LocalZeroCountHyp182` is **refuted** (`Phase183PartialFractions.lean:404`);
- its replacement `LocalZeroCountHyp184` (`Phase184IsolationRepair.lean:69`) is open;
- the Jensen audit says Jensen's inequality alone cannot give 184
  (`Phase199LocalCountAudit.lean:524`);
- the global count `N(T) ≪ T log T` (Phase 181/182) is too weak for a *local* count,
  and the tree has no zero-density estimate in the `σ`-aspect (`[evidence]`,
  `DISC_D_literature.md` Wall (b)).
- the Hadamard zero-sum route cannot replace it: it yields `O(T log²T)`, not
  `O(log²T)`, at the point `[evidence]` (`DISC_A_analytic.md` §9).

Anything that proves a local zero count at `h ≍ 1/log T` (a zero-density-type
input) unblocks the ψ-rate.

### 4.4 The `SmallLogDerivHyp178` reduction from the small strip is not valid as stated
`DISC_A_analytic.md` §5 proposes `SmallStripZeroFree200 → SmallLogDerivHyp178`.
But `SmallLogDerivHyp178` (`Phase178PsiRateSharp.lean:104`) quantifies over
`1/2 ≤ Re s ≤ 2`, and `SmallStripZeroFree200 c0` only gives zero-freeness for
`Re s ≥ 1 − c0`. On `[1/2, 1−c0]` nothing is known except the critical line
`riemannZeta_ne_zero_half_line237` (`Phase237ZKRect.lean:327`). The Phase 178 route
therefore still needs the full compact strip (`CompactStripZeroFree201`), not just
the small strip. This is a correction to a Wave-2 claim, not to the tree.

### 4.5 The separation gap: closable, but not from the three inputs
The claim in `Phase237PsiRateCorrected.lean:58–75` that `EventuallySeparated237` is
not derivable is correct for `{hV, hSmall, hH}` (the `1/log²` region). It is
**superseded** when the sharp `1/log` width is allowed (§2.2). No obstruction here;
recorded so the header's statement is not misread as absolute.

### 4.6 The orbit-only route is a different, weaker input `[evidence]`
The computational screen (`RESULTS.md` §3) shows the labelled `χ²` grows like `N²`
while the normalized orbit Pearson stays `O(1)`, and the unnormalized orbit aggregate
grows linearly in `N`; at `a = 4` all mass sits on `μ_ℓ`, so the normalized orbit
Pearson is `≈ 1` per prime. The within-orbit part carries the labelled growth. The
orbit pair `OrbitKLogFive237 ∧ OrbitFourLogFive237` is therefore the plausible part
of the Kummer wall, but it is a genuinely different statement from the `χ²` cluster
(which is dead at `k = 4`): it bypasses `KChiSqOnly225` entirely through
`kummerSignedRemainder220_of_orbit` (`Phase237OrbitWithin.lean:562`).

### 4.7 The `χ₃` vertical `L¹` is not finished
`Phase237ChiVerticalL1.lean` proves the zero-sum side but **no final bound theorem**
(no `exists_chiVerticalLogDerivBoundCorrected237` in the tree). `DirichletL3Rate226`
stays open; the `ℚ(ω)` route is one assembly away, not closed.

### 4.8 The two untouched walls
`WeakSignedEquidFour168` and `PPowHyp219` have no new reduction. The census extended
`PPowHyp219` evidence to `|k| ≤ 1000`, `p ≤ 5000`: 127 fails, all at `p ∈ {3,5,7}`,
none at `p ≥ 11` (`RESULTS.md` §2) `[evidence]`. For `WeakSignedEquidFour168` the
Cauchy–Schwarz route is dead (`PHASE168`) and no direct route is in the tree.

---

## 5. Bottom line

1. `[proved]` The terminal masters are unchanged; the correction at `k = 4` kills the
   `χ²` cluster (9 named forms) but not `KummerSignedRemainderC231`, and the `a = 4`
   half is now one proposition for all `k`.
2. `[proved]` The ψ-rate's three named inputs are down to one: `VerticalLogDerivBoundCorrected236`
   and `SmallStripZeroFree200` are proved, `HorizontalEdgeBound200` is dead, and
   `HorizontalEdgeBoundGoodHeight235` is reduced to `StripLogLowerGoodHeight237`
   (`Phase237HorizontalTierB.lean:737`).
3. `[would be proved]` The separation side condition `EventuallySeparated237`
   is provable from the sharp width + the small strip; the Phase 237 header's
   independence claim only concerns the three inputs `hV`, `hSmall`, `hH`.
4. `[open]` Seven named inputs remain on the shortest chain:
   `StripLogLowerGoodHeight237`, `BVLevelSum183`, `EndpointDomination219 primT219`,
   `OrbitKLogFive237`, `OrbitFourLogFive237`, `WeakSignedEquidFour168`, `PPowHyp219`
   (+ finite side). The first is the single analytic wall; the last two have no
   reduction at all.
5. Erdős 479 remains **OPEN**; no infinitude is proved or claimed.
