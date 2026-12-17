# KUM_D_meta — Meta-analysis for the Kummer remainder

**Lens:** the project's own record (stale blockers, equivalences, round‑1 leads),
targeted at `KummerCharRemainder172 k` and its place in `KMNCharRemainder169`.
**Sources read:** `erdos-479-research/STATUS.md` (top updated to Phase 219),
`ProofGen/Erdos479/AGENTS.md`, `research/ROADMAP_Erdos479.md`,
`research/breakthrough/IDEA_{A,B,C,D,E}_*.md`, `research/wall1_leads/{LEADS_OBSTRUCTIONS,LEADS_STRUCTURAL}.md`,
all `PHASE*_FINAL_REPORT.md` for 128–134 and 160–219 (key ones read in full:
128, 129, 133, 134, 166, 169–174, 176, 183A, 184, 186, 194, 199, 200, 219; the
rest by verdict extraction), plus the Lean definitions in `Phase169AvgCheb.lean`,
`Phase172RemainderSplit.lean`, `Phase166BV.lean`, `Phase219AbcReplace.lean`,
`Phase219APDevSmall.lean`.

**Honesty / scope.** Research memo only; no Lean edited, no build run.
"Re-check passes" = the recorded proof text already gives the stronger statement
modulo a formalization step still to do. Computational items are evidence.
Erdős 479 is **OPEN**; no infinitude claimed.

**Documentation staleness (load-bearing).** `ProofGen/Erdos479/AGENTS.md`
still cites the **dead Phase 141 package**
(`AveragedChebotarevHypFour + AbcPow10 + SecondMomentHypFour`, baseline at
Phase 184, "Next: L1/L5b; Hadamard factorization missing") as current.
`STATUS.md`'s headline *is* updated to 219 (commit `54ea17a`), and the roadmap
has a 219 "Wall‑1 OVERCOME" addendum, but both bodies lag. **Trust phase
reports + Lean headers over all three summaries.** The live terminal package
as of 219 is:

```
KMNCharRemainder169 k  (= APDev part + KummerCharRemainder172 k, Phase 172 split)
  + SignedEquidHypFour k   (any c>0 weak form suffices, Phase 168)
  + PPowHyp219 k           (Phase 219 rewiring; AbcPow10 retired)
  + finite side (HrAll, DeltaBasePosFour, Even k, k≠0,±1)
⟹ (A k).Infinite        A_infinite_of_KMNCharRemainder_SignedEquid_PPowHyp219 (Phase219AbcReplace:281)
```

Exact Kummer target (`Phase172RemainderSplit.lean:133–163`):
`kummerDev172 X ℓ k = (2ℓ)⁻¹ Σ_{j∈((range 2ℓ)\{0})\{ℓ}} ‖kummerCharSum169 X ℓ 4 (E4'ℓk) j‖
 + (2ℓ)⁻¹ Σ_{j∈(range 2ℓ)\{0}} ‖kummerCharSum169 X ℓ k (Ek'ℓk) j‖`,
summed over `levelRange169 X` = prime `3 ≤ ℓ ≤ √X·logX`, bounded by
`C·X/(logX)²`. `KMNCharRemainder169` (`Phase169AvgCheb.lean:722`) is this plus
the two AP‑deviation terms `apDev172`; Phase 172 proves
`AP + Kummer ⟹ KMN169` and the small‑ℓ variant. Everything below is about
whether verdicts recorded against *that* statement (or its ancestors) survive.

---

## (i) Stale‑blocker table

| # | Old verdict (phase) | Now‑available ingredient | Re‑check verdict for Kummer |
|---|---|---|---|
| S1 | G1: no ψ‑rate, "Mathlib PNT no rate; tree Chebyshev ψ≤12X only" (172 header) | Sharp width **proved** 219 (`exists_sharpWidth173_unconditional219`); `psiRate_of_sharp179` (178/179) consumes it. Still named downstream: `VerticalLogDerivBound199`, pointwise `HorizontalEdgeBound200`, `SmallStripZeroFree200` (200 wired assembly) | **Half‑stale.** The *width* blocker is discharged; `psiRate173` itself is **not** yet unconditional. The live route is the integral/averaged‑height bound (IDEA_A2 / IDEA_D‑I2), not the 173 contour. Affects the AP half only — no direct Kummer discharge. |
| S2 | G2: conductor grouping induced↔primitive for `psiChi` mod 2ℓ absent (172) | **Closed** 174 (exact identity, `≤ω(q)logX` correction); emptiness of primitive groups at 2 and 2ℓ **proved 219** (`empty_primitive_two_mul_prime219`), `BVLevelSum183_of_BVChi166` same constant | **Discharged (AP half).** Does **not** transfer to Kummer: grouping is fixed‑modulus Dirichlet; Kummer coefficients are `(p,ℓ,a)`‑joint (169 blocker, L14 checked‑negative). |
| S3 | G3: two‑sided π↔ψ absent; Phase 135 one‑sided factor‑2 only (172, 174 assessment) | 175 components + **176 two‑sided conversion proved** (`piAP_sub_main_le176`, explicit constants); φ‑weighted sharpening inside 183 (`piAP_sub_main_le_phi176`) | **Discharged as a conversion.** Residual is the *graded/endpoint* form: 219 reduces it to named `EndpointDomination219` (integral BV swap absent). Not a Kummer issue, but it means "π‑vs‑ψ block" must not be cited against `KMNCharRemainder169` any more. |
| S4 | ψ‑contour route "closed": `T≫(logX)²` vs `T≪(logX)^{8/5}` incompatible (173) | (log)² width 197, sharp `1/log` width 219; 199 already rebalances | **Stale (route‑bound at β=5/8 only).** 173 itself says the rate is not disproved. Do not cite 173 against any ψ‑rate attempt at polylog width. |
| S5 | Sharp width blocked on digamma log asymptotics (Mathlib TODO) + third‑slot bound (183A, 185, 186) | Gauss representation + log bound **188** (`exists_norm_digamma_le_log188`, inside Phase 186 report); third slot at `O(log)` internally in 197, discharged at log in **219** (`exists_reLogDerivBound183_219`) | **Discharged.** This is exactly what makes S1/219 work. |
| S6 | Sharp width blocked on `LocalZeroCountHyp184 + LeftLogDerivHyp182` (184/185; 185 even proves `K'log²` defeats sharp) | Hadamard factorization of Ξ **194**, partial fractions **195**, σ≥1 principal part **196** (other‑zero terms dropped ≥0, no isolation), internal `O(log)` sharpened in **219** | **Bypassed for the ZFR.** `LeftLogDerivHyp182` (norm bound on `0<Re≤1`) and `LocalZeroCountHyp184` remain named/open as statements, but nothing in the sharp‑width route needs them. They are still live if one wants pointwise `LogDerivBound177` for `psiRate_of_sharp179` — the integral route (A2) avoids that too. |
| S7 | "N(T)≪TlogT ⇒ isolation at scale 1/logT" (181 recommendation) | Jensen sandwich obstruction **203** (radius‑optimized bound ≥ h·(c₀+c₁) ∀ radius) | **Plan dead, proved; now moot** (S6 bypass). Do not retry global‑count ⇒ isolation. |
| S8 | Large sieve sharp form blocked on signed Hilbert (absent from Mathlib); log loss intrinsic (132) | **133**: `largeSieve_prim_sharp`, C=8, no log | **Discharged in‑tree.** Scope warning: this is a fixed‑modulus Dirichlet mean. It feeds BV/AP (135/166) and *cannot* be applied to `kummerCharSum169` (169: "p‑dependent characters block Phase 133/131a fixed‑modulus tools" — **that half stands**). |
| S9 | Terminal package = Phase 141 (`AveragedChebotarevHypFour`134 + `AbcPow10` + `SecondMomentHypFour`) (141; still in AGENTS.md) | 169: corrected vs original mains incompatible ∀k (ℓ=3: 1/6 vs 1/9); 167: SecondMoment false in good regime (conditional on eventually‑∀‑good); 168: CS barrier ×4 | **Dead package.** Live = 171/172, rewired 219 to `PPowHyp219`. Any Kummer verdict phrased as "needed for AveragedChebotarevHypFour" is stale: proving the Kummer remainder proves the *corrected* statement and hence **¬Original** (169 assembly). |
| S10 | "BV does not imply AveragedChebotarev" (166: density mismatch, range, π‑vs‑ψ) | π‑vs‑ψ now 176; range: BV reaches `Q≤√X/(logX)^{A+1}` = exactly `levelCut172` for A=2, and 172 discharges the AP tail above the cut unconditionally | **Split verdict.** For the **AP half: stale** — `APDevSmall` is now assemblable modulo `BVChi166` + `psiRate173` + endpoint domination (219). For the **Kummer half: stands** — the Kummer cut *is* Chebotarev in `M4ℓk/Mkℓk`, not an AP density; BVChi166 (Dirichlet chars mod q) has no grip on `powResidueVal169` sums. |
| S11 | Cubic ℓ=3 sums blocked: no cubic reciprocity, "no finite modulus decides it" (170) | Still true for *fixed Dirichlet modulus* (mod‑9 impossibility **proved** 170: 2 is cubic residue mod 43, non‑residue mod 7, both ≡7 mod 9). But tree's own fixed‑field PIT (79+90: continuation from counting, `idealCountingHyp_proved` ∀K) was never wired to ℓ=3 — see K3 below | **Half‑stale.** The mod‑9 route is permanently dead; the *fixed‑field* PIT route for ℓ=3 was under‑used at 170 because the search was Mathlib‑only. Only `|Re S₁|` is needed (L2), and only at density strength `X/logX`, not `X/log²X`. |
| S12 | Structural L11: grouped AP sum is circular (conductor‑2ℓ group main `−X` is the AP main term) (wall miners, pre‑183) | Primitive count at 2ℓ for odd ℓ is **empty** (219; `sum_card_primitive_eq_totient174` + prime counts) — there is no −X group | **Refuted as stated (AP half).** Do not cite L11 against APDevSmall. Again, no transfer to Kummer (S2). |
| S13 | Phase 162 headline "Mertens rate under PerronHyp157 only"; 157/159/161 conditionals | 163 refutes `PerronHyp157` ∀Cₚ (jump μ(N)/2) and proves corrected Perron + unconditional rate κ=1/3 | **162 headline vacuous.** Downstream must cite `perron_corrected163`. (Background hygiene; not Kummer‑specific.) |
| S14 | Central Type‑II blocked: "no quantitative Mertens in Mathlib" (148) | 149 `M(x)=o(x)`, 163 rate | **Partially discharged.** κ≥3 needed for μ‑transfer ψ‑rate (173) still open but obsolete post‑sharp‑width. Central Type‑II at BV strength (`UniformVaughanPieceMeanHyp166`) still named — it is the AP‑half BV input, not a Kummer input. |
| S15 | "sharp 1/log width still NOT proved; (log)² is the unconditional endpoint" (199 §Wall‑1, 200 §Honest scope, repeated 201–203) | **219** (S5/S6) | **Superseded.** Any post‑219 text citing a local‑count wall for the *width* is stale. Note 200 also extended the region to `|Im|≥1/2` only at (log)² width; repackaging that extension at log (IDEA_D‑I1 tail) is unrecorded — check before citing. |
| S16 | "AbcPow10: no unconditional substitute known; keep named" (135 gate, roadmap Track T) | **219**: minimal `PPowHyp219` ("maxPrimeFac(4^p−k)>p eventually over admissible p", Shorey–Tijdeman shape) proved *exactly equivalent* to the consumed consequence L, master rewired; unconditional for `k=0,±2^i,±4^a` via Bang | **Statement‑level stale, proof‑level open.** abc‑strength is gone from the package; what remains is a classical greatest‑prime‑factor statement (IDEA_E‑E1: exact citation must be pinned — see §iv). |
| S17 | Hadamard / N(T) / first‑moment industry as prerequisite for everything (182–203) | Hadamard **194** done; `N(T)≪TlogT` **181**, exact `N(T)` 182; Jensen local‑count route **proved dead** 199/203 | Mixed: foundations discharged, local‑count‑via‑Jensen permanently closed, pointwise first‑moment misses by logT (202) stands *for sup‑norm counts*. None of these is on the Kummer critical path except as template for Dirichlet‑L transplant (K7). |

**Net effect on Kummer.** Of the blockers recorded against
`KummerCharRemainder172` at 169/172, the AP‑side blockers (G1 width, G2, G3)
are discharged or reduced to named BV/ψ‑rate inputs. The blockers that
*actually attach to the Kummer sum itself* — (a) `(p,ℓ,a)`‑joint coefficients
defeating fixed‑modulus sieve/BV tools (169); (b) range `ℓ≤√X·logX` with
fields of degree ~ℓ² and log‑discriminant ~ℓ·logℓ, so per‑ℓ GRH errors sum to
≫X (IDEA_A9); (c) no Chebotarev/reciprocity in Mathlib beyond quadratic (170) —
**all three stand unchanged**. Sharp width helps Kummer only indirectly:
it is the template for a Dirichlet‑L Hadamard/density transplant (AP half),
not an input about `ζ_{M4ℓk}`.

---

## Equivalences: what is proved, what is plausible, what is false

**Proved in‑tree (usable now):**

- `APDeviationHyp172 ∧ KummerCharRemainder172 ⟺ KMNCharRemainder169` up to
  constants: ⇒ is 172's assembly (definitional split `kmnSummand172_eq`);
  ⇐ is termwise (all summands ≥0) — one‑liner, apparently unformalized.
  `APDevSmallHyp172 ⇒ APDeviationHyp172` via the unconditional tail (172).
- `KMNCharRemainder169 ⇒ CorrectedAveragedChebotarev169` (169, via
  `abs_split_pair_le169` + exception bound). **Strict**: the corrected
  deviation is a *signed* count deviation; KMN bounds it by a sum of norms.
- `Corrected169 ∧ Original134` impossible ∀k (169); hence
  `KMN169 ⇒ ¬AveragedChebotarevHypFour`. Kummer is **not** equivalent to the
  old AveragedChebotarev — it refutes it. (170's unconditional‑modulo‑cubic
  `¬Original` is the ℓ=3 shadow of the same fact.)
- `SignedEquidHypFour ⟺ WeakSignedEquidFour168 (1/2)` (168 iff); any `c>0`
  weak form suffices downstream (168/171/219 weak masters). The `1/2` is not
  a boundary constant.
- `PPowHyp219 ⟺` eventual `omegaFour>0` (219, both directions, modulo
  automatic size side‑conditions) `⟺` `p < maxPrimeFac(4^p−k)` eventually
  (219 iff). `AbcPow10 ⇒ PPowHyp219` (via L); converse implausible — PPow is
  the exact consumption point, strictly weaker in shape.
- `UniformVaughanPieceMeanHyp166 K A ⇒ BVChi166 A (3√K)` (166). Converse as
  stated implausible (piecewise uniformity in `u,v` is stronger).
- `BVChi166 2 C ⇒ BVLevelSum183 C primT219`, same constant (219).
- `HrAll k ⟺ valGcd k = 2^e` (183) — finite side only.

**Plausible, unformalized (the easier direction is signed — see K2):**

- **Signed Kummer ⟺ Corrected (modulo AP part + exceptions).** For `a=4`,
  `z=powResidueVal169 p ℓ 4` satisfies `z^ℓ=1` (`powResidueVal169_spec`), so
  `S_{j+ℓ}=S_j`, `S_{ℓ−j}=conj S_j`, and μ_ℓ‑orthogonality gives
  `Σ_j S_j = ℓ·N₁ − N` where `N₁=#{p∈AP: 2 is ℓth‑power residue mod p}`.
  The M4 split deviation in `elemSplit_M4_complex169` is *exactly* this signed
  sum `(2ℓ)⁻¹ΣS_j` plus the principal/AP term. Hence the corrected deviation
  is controlled by `|signed sum|`, and norm‑form Kummer172 is strictly
  stronger than needed. For `a=k`, `z^{2ℓ}=1`, same orthogonality over μ_{2ℓ}
  gives the Mk split deviation. Formalizing
  "signed form + APDev ⟺ Corrected169" is S–M; it converts the target from
  `Σ‖S_j‖` to a Chebotarev count deviation `|N₁−N/ℓ|` where cancellation
  (per‑ℓ Chebotarev, Hooley averaging) is allowed. **This is the single most
  valuable equivalence not yet in Lean** (wall leads L2/L3 mined it at 182;
  never propagated to the 172 statement).
- **Kummer172 (norm) ⇒ Corrected169** is already the proved direction via
  KMN169. The reverse (corrected ⇒ norm) is false in general — norms destroy
  the cancellation that makes Chebotarev errors small.
- **`UniformVaughanPieceMeanHyp166` vs Kummer: no equivalence, and no useful
  implication either way.** BV controls Dirichlet characters mod q≤Q;
  Kummer sums are over p≤X of a character that depends on p itself. 166's
  verdict (density/range/π‑vs‑ψ mismatch) is about exactly this. Any
  "BV for Kummer fields" would be a restatement of Kummer‑strength
  Chebotarev, not a reduction.
- **`LeftLogDerivHyp182` vs Kummer: no equivalence.** LeftLogDeriv is a
  ζ‑only norm bound, bypassed for the ZFR (219) and unnecessary for the
  integral ψ‑rate route. Its analogue for `ζ_{M4ℓk}` (Hadamard + left bound
  + zero density in ℓ) is precisely the per‑ℓ Chebotarev package of K6 —
  a template, not an implication in‑tree.

---

## Round‑1 breakthrough leads touching Kummer: status

- **IDEA_A9 (analytic Idea 9): census first, then averaged explicit formula
  over ℓ; `Σ_j|S_j|²` second moment over ℓ checked and fails.** Status:
  census gate **still unrun** — no phase has evaluated
  `Σ_ℓ kummerDev172 X ℓ k / (X/log²X)` at any scale. The negative
  second‑moment‑over‑ℓ check (off‑diagonal main‑term size across different
  `𝔽_p, 𝔽_{p'}`) is recorded in A9 and should not be retried.
- **IDEA_B1 (composite‑log `n=A·P`, `P∣2^A−k`):** bypasses pair supply /
  `SignedEquid` for odd k; evidence is strong (IDEA_C: `4700063497∈A(3)`
  with `A=893=19·47`; new `k=33` hit). Status: criterion lemmas were
  proposed for a file `Phase205CompositeLog.lean` — that name is now taken
  by the η‑box program, so the proposal is stale in its file plan; the
  mathematics is untouched by any phase. Kummer‑irrelevant except as a
  SignedEquid substitute (see §iv).
- **IDEA_E2 (Hooley–LMS signed Möbius over all d∣ord_p(4)):** status:
  μ‑identity **not formalized**; the ℓ=3 coefficient canary (1/6 vs 1/9,
  169) is the agreed test. This is K5 below.
- IDEA_A1 = executed as Phase 219. IDEA_A5's empty‑primitive lemma =
  executed in 219. IDEA_A2/A3 (ψ‑rate integral/smoothed), A6 (Gallagher
  density ⇒ BV), D‑I2/I3 = the AP‑half programme, still open (K7–K9).
- IDEA_D‑I7 is the same signed+per‑ℓ‑GRH idea as K2+K6 here, written
  pre‑219; its "cutoff" arithmetic needs the disc‑growth computation of K6.

---

## (ii) Ranked ideas

Ranking = (distance to closing/weakening a named Kummer wall) × (feasibility
with in‑tree components). Effort S/M/L as in IDEA_D.

### K1. Census gate: is `KummerCharRemainder172` even true as stated? *(decides everything)*
- **Description.** Compute `R(X)=Σ_{ℓ∈levelRange169 X} kummerDev172 X ℓ k /
  (X/(logX)²)` for `k=6,10` (the capstone values) at `X≤10⁶`, exact
  `powResidueVal169` via discrete logs mod p. Also compute the signed
  analogue (K2's `|Σ_j S_j|`) side by side to measure the norm‑vs‑signed gap.
- **Why NEW.** A9 proposed this gate; no phase ran it. Phases 169–172 named
  the hypothesis without ever testing it numerically. If `R(X)` grows, the
  terminal master must be restated (signed form / cutoff) *before* any proof
  effort — a false‑statement trap of the 134/141 type.
- **Impact.** Decisive for target selection; S effort.
- **Next step.** Python script `research/kummer_hunt/kummer_census.py`
  (reuse `research/phase187/computational/census_pairs.py` q‑major BSGS
  pattern for discrete logs; `powResidueVal` needs a generator of `(ZMod p)ˣ`
  — fix smallest primitive root). Report `R(X)` and signed ratio at
  `X=10⁴,10⁵,10⁶`; publish no claim beyond the computed range.

### K2. Signed/Re reformulation of the Kummer remainder (propagate L2/L3; restate the target in the easier direction)
- **Description.** Prove: (i) for `a=4`, `S_{j+ℓ}=S_j`, `S_{ℓ−j}=conj S_j`
  (from `z^ℓ=1`, `‖z‖=1`, `Complex.inv_eq_conj`), hence the `a=4` norm sum is
  `4·Σ_{j≤(ℓ−1)/2}‖S_j‖` and its signed sum is `2(ℓN₁−N)`;
  (ii) for `a=k`, conjugate pairing `S_{2ℓ−j}=conj S_j`; (iii) define
  `KummerSigned172 k` (absolute values of the signed sums, same weights/range)
  and prove `KummerCharRemainder172 ⇒ KummerSigned172` (strict weakening),
  `KummerSigned172 + APDevSmallHyp172 ⇒ CorrectedAveragedChebotarev169`
  (via the exact identities `elemSplit_M4/Mk_complex169` + exception bound),
  and rewire a master variant `A_infinite_of_APDevSmall_KummerSigned_…`.
  At ℓ=3 this includes the undecided‑in‑Lean `|Re S₁|` form (L2).
- **Why NEW.** Mined at 182 (L2/L3, IDEA_D‑I7), never propagated: the 172
  statement is still in norm form. The tail consequence is structural and
  new in this form: norm‑form tail is *hopeless* (per‑ℓ trivial bound
  `kummerDev ≲ X/(2ℓ)+1`, summed `≫ X·loglog/logX`), whereas signed tail is
  AP‑like (`≲ X/(ℓ²logX)` per level once AP deviation is separated) and
  summable. The norm form may be unprovable‑as‑stated even if the signed
  form is true — K1 measures this.
- **Impact.** Replaces the terminal Kummer input by its provable‑shape
  version; makes Corrected169 the exact consumer. Effort **S–M**.
- **Next Lean step.** New file importing `Phase172RemainderSplit`,
  `Phase169AvgCheb`: `kummerCharSum_add_ell_4`, `kummerCharSum_conj_pair`,
  `sum_kummerCharSum_eq_signed169`, `def KummerSigned172`,
  `KummerSigned172_of_KummerCharRemainder172`,
  `CorrectedAveragedChebotarev169_of_KummerSigned_APDev` (adapt
  `abs_split_pair_le169`).

### K3. Fixed‑ℓ pilot via the tree's own PIT: ℓ=3 unconditionally (template + `¬Original` discharge)
- **Description.** `M4 3 k` is a *fixed* Galois extension. The tree proves
  PIT for every fixed field: `idealCountingHyp_proved` (90) ⇒ continuation
  (79) ⇒ `primeIdealTheoremHyp` (77/78), and 219 discharges the ∀‑PIT
  consumption pattern for `SectorSplit`. Bridge PIT ⇒
  `splitM4(3,k)(X) ~ X/(6·logX)` (degree 6, via Phase 128 split char +
  Phase 97 exception sets), hence `ℓ3SplitLowerHyp170 k` for all `k≠0`, hence
  `¬AveragedChebotarevHypFour k` **unconditionally** (170 assembly), with
  `CubicCharSumSmall170` replaced by its L2 `|Re S₁|` weakening where needed.
- **Why NEW.** 170 searched Mathlib for Frobenius/Chebotarev and found none;
  the tree's ζ_K‑PIT (no rate, but density‑strength is enough at fixed ℓ —
  the ℓ=3 threshold is `X/logX`‑scale, not `X/log²X`) was never wired to
  `splitPrimesLe (M4 3 k)`. IDEA_E‑E7's summation switch is the same target
  by another route; the PIT bridge is shorter if the 74/219 density lemmas
  specialize at `m=n=3`.
- **Impact.** First unconditional ℓ‑slice of the Kummer remainder; validates
  the bridge audit (which levels' PIT, which exception bookkeeping) that any
  per‑ℓ programme (K6) needs. Effort **M** (bridge audit first).
- **Next Lean step.** Audit `Phase219SectorSplit`'s
  `sectorSplitHypFour_of_finiteLevel219` and `Phase74` density lemmas for a
  single‑field specialization; then
  `splitM4_three_lower_of_PIT : ℓ3SplitLowerHyp170 k` (k≠0), via
  `mem_splitPrimesLe_M4_iff` (128) + `exceptionBoundHypFour'_proved` (97).

### K4. Kummer cutoff split with an honest tail obstruction (stop a wasted phase)
- **Description.** Attempt the AP‑style split `KummerSmall (ℓ≤levelCut172) +
  KummerTail`. Prove the tail obstruction in norm form: trivial per‑level
  bound gives `Σ_{cut<ℓ≤√XlogX} kummerDev ≳`-too‑big (upper bound
  `Σ X/(ℓlogX) ~ X·4loglogX/logX ≫ X/log²X`), so **norm‑form tail cannot be
  discharged by counting** — formalize as a recorded negative lemma
  (upper bound that exceeds budget, mirroring 173's style). In signed form
  (K2) the same split becomes the right shape: tail by AP summability,
  small‑ℓ by Chebotarev/averaging.
- **Why NEW.** 172's tail discharge is AP‑only; nobody recorded that the
  Kummer tail is structurally different (weights `(2ℓ)⁻¹` × `2ℓ` terms ×
  `APcount ~ X/(ℓlogX)`). Prevents repeating the 172 argument on the wrong sum.
- **Impact.** Medium (negative but decision‑relevant). Effort **S**.
- **Next Lean step.** `kummerDev172_le_APcount` (per‑level, via
  `‖kummerCharSum169‖ ≤ #(apFinset169)` + `apFinset169_card_le172`) and the
  summed comparison; statement of the obstruction with explicit constants.

### K5. Hooley–LMS signed Möbius reformulation over composite levels (E2)
- **Description.** Write the hit indicator for `(p,q)` via Möbius over
  `d∣ord_p(4)`: signed count in `ℚ(ζ_d,4^{1/d},k^{1/d})` with `μ(d)` weights,
  no absolute values, no equidistribution hypothesis. Define
  `HooleyRemainder k` and prove `HooleyRemainder ⇒ KummerSigned172` (K2) /
  `⇒ WeakSignedEquidFour168` for some `c>0`.
- **Why NEW.** 169's expansion is prime‑level norm sums; L2/L3 simplify signs
  *within* that frame. Keeping signs through the assembly (Hooley 1967;
  LMS character‑sum form, arXiv:1112.4816) is the published alternative to
  the CS/second‑moment frame that 167/168 proved cannot close.
- **Impact.** High if the μ‑identity formalizes cleanly: one standard‑shaped
  GRH‑strength package replaces two custom ones. Effort **M** (identity) /
  **L** (assembly).
- **Next Lean step.** Fixed‑`(p,q)` μ‑identity as Finset algebra over
  divisors of `ordFour p`; sanity‑check coefficients at `d_p=6` against
  169/170 (the 1/6‑vs‑1/9 canary) *before* any assembly.

### K6. Per‑ℓ GRH‑Chebotarev package with disc‑growth gate (paper computation first)
- **Description.** Named input: GRH for `ζ_{M4ℓk}`, `ζ_{Mkℓk}` (Grenié–Molteni
  explicit form, error `≪√X·log(disc_ℓ·X)` per level). Sum over
  `ℓ≤√X/(logX)^A`: with `[M4ℓk:ℚ]~ℓ(ℓ−1)` and `log disc_ℓ ~ ℓ·logℓ`
  (Phase 96/97 prime control gives the ramified primes; degree formula 86
  gives the size), naive sum is `≫X` — averaging in ℓ (Hooley, K5) is
  essential, exactly as in Bombieri–Vinogradov vs GRH‑per‑modulus.
- **Why NEW.** Nobody has done the disc‑growth arithmetic for the KMN family
  in‑tree; E5/D‑I7 both flag it as the gate. The deliverable of the first
  step is a *decision*: which cutoff `A` (if any) makes per‑ℓ GRH + trivial
  signed tail work, or a proof it cannot.
- **Impact.** Medium‑high (scopes the honest conditional theorem
  "GRH‑for‑KMN ⟹ KummerSigned"). Effort **S** (paper) / **L** (formalize).
- **Next Lean step.** Paper computation using `finrank_KMN_eq_arithComplete_final`
  (86) + `primeFactors_discr_M4/Mk_subset` (96): bound `log disc(M4ℓk) ≤
  C·ℓ²·logℓ`‑type, sum GM errors; only then a Lean statement
  `KummerSignedSmall_of_GRHK`. Do **not** formalize before the sum closes.

### K7. Dirichlet‑L Hadamard transplant ⇒ Gallagher density ⇒ `BVChi166` (closes the AP half, isolates Kummer)
- **Description.** Transplant 189–195/219 from ζ to `L(s,χ)` uniformly in χ
  (Mathlib has continuation + FE + Re≥1 nonvanishing), prove log‑free zero
  density via `largeSieve_prim_sharp` (133), conclude Bombieri's mean value
  ⇒ `BVChi166` — discharging `UniformVaughanPieceMeanHyp166`'s role by a
  disjoint route.
- **Why NEW.** All tree BV attempts are Vaughan‑based (135/136/148/149/165/166)
  and block at central Type‑II. Density route is classical (Davenport Ch.28,
  Iwaniec–Kowalski Ch.17) and untried in‑tree (IDEA_A6).
- **Impact.** With K8/K9, `APDevSmallHyp172` becomes unconditional and
  `KMNCharRemainder169` ≡ KummerSigned alone. Effort **L**.
- **Next Lean step.** Pilot: `exists_zeroCount_dirichlet_le` (Jensen for
  `L(·,χ)`, disc form mirroring `exists_sum_divisor_riemannXi181_le`), then
  `logFreeDensity_dirichlet` with `largeSieve_prim_sharp`.

### K8. ψ‑rate via integral log‑derivative bounds (close G1 for the AP half)
- **Description.** `VerticalLogDerivBound199` from regularized partial
  fractions (195) by dyadic shells + `N(T)` (181/182) + first moment (202) +
  sharp separation (219); horizontal edge by averaging over height
  `T'∈[T,2T]` and choosing a good one (191 circle‑selection pattern),
  replacing pointwise `HorizontalEdgeBound200`; compact piece from 200's
  `|Im|≥1/2` extension + η‑boxes. Then `psiRate_of_named200` fires.
- **Why NEW.** 198–203 attacked vertical/horizontal bounds via local counts
  and proved obstructions for *those* routes; the paired far‑zero decay
  `‖1/(z−ρ)+1/ρ‖≤‖z‖/(‖ρ‖‖z−ρ‖)` and averaged height are unused (IDEA_A2/D‑I2).
- **Impact.** `psiRate173` unconditional ⇒ G1 closed. Effort **M**.
- **Next Lean step.** `integral_norm_weighted_summand_le` (shell lemma) →
  `VerticalLogDerivBound199` at `σ₀(T)=1−c/(2logT)` (now with sharp `c/log`
  separation from 219) → good‑height variant of `psiRate_of_named200`.

### K9. Remove `EndpointDomination219`: integral‑form BV for the graded Abel step
- **Description.** 219 proves `BVLevelSum183` at the endpoint and the grouped
  ψ deviation, leaving graded assembly conditional on `EndpointDomination219`
  (endpoint bound at every `n≤X` does not follow from endpoint at `X`).
  Fix: apply `BVChi166` at *every* `t` (it is ∀X‑quantified) and integrate
  against the Abel kernel `1/(t·log²t)` directly — the integral swap 219
  names as absent. Trivial bound for `t≤t₀(Q)` (219's `thetaAP` pieces)
  closes the small‑t range.
- **Why NEW.** 183A/184 named the graded hypothesis and stopped; 219
  localized the exact missing swap. This is the last AP‑half lemma.
- **Impact.** `APDevSmallHyp172` from `psiRate173 + BVChi166` (no domination
  hyp). Effort **M**. Next Lean step: `integral_primT219_le` (Fubini over
  `t∈[2,X]`, `Σ_ℓ‖ψ(t,χ_ℓ)‖/φ` integrated) feeding `graded_of_endpoint219`'s
  replacement.

### K10. PPowHyp219 attack: pin Shorey–Tijdeman, census log‑primitive divisors
- **Description.** 219 already proved PPow is the exact minimal input.
  Attack it directly: (a) pin the exact classical GPF statement for
  `a^n−b` (bound shape, exceptions) from primary sources — IDEA_E‑E1 warns
  the "≫n log n" form must be verified, not recalled; (b) census:
  admissible `p≤10⁴`, `k∈{6,10,12,…}`, does `4^p−k` always have a
  log‑primitive divisor `q>p` (IDEA_B‑I5 q‑major method, no full factoring)?
  A single admissible `p` with no prime divisor `>p` refutes PPow for that k.
- **Why NEW.** The tree replaced abc by PPow but never tested PPow
  computationally nor pinned its literature status. Bang (139–144) covers
  only `k=4^a` (already‑known family; L15 stands).
- **Impact.** Determines whether the easiest terminal input (§iv) is a
  theorem to cite, a census‑supported conjecture, or false. Effort **S**
  (census) / **XL** (formalizing GPF from Mathlib‑absent linear‑forms‑in‑logs).
- **Next Lean step.** Census first (Python, evidence only); Lean statement
  `PPowHyp219_of_logPrimitive` (reduction, cf. IDEA_B‑I5) is cheap and
  already half‑done via `omegaFour_pos_of_prime_dvd_gt` (139).

### K11. Summation switch at fixed ℓ (E7), general ℓ version
- **Description.** `Σ_{p∈AP_ℓ} z_p^j`: swap to Σ over residue classes of the
  discrete log of 4 (resp. k) mod p. At fixed ℓ this is fixed‑field
  Chebotarev (K3); the switch itself (pure Finset double counting) is the
  reusable identity for K6's averaging.
- **Why NEW.** Tree attacks ℓ=3 only as obstruction (170). Effort **M**.
  Next step: double‑counting identity for fixed cubic χ, `k=6,10` numerics
  for the restricted main term (gate: `Σ_{p≤X,3∣d_p}1/φ(d_p)→∞` at feasible X
  — may fail; record honestly).

### K12. Almost‑all‑ℓ Chebotarev (PTBW) scoping — speculative, paper only
- **Description.** Pierce–Turnage‑Butterbaugh–Wood: effective Chebotarev for
  almost all fields in a family via family zero‑density, no GRH. If KMN
  fields fit, exceptional ℓ are absorbed by the `∀ε∃y₀` cutoff.
- **Why NEW / low rank.** Family density for KMN is unexplored; hypotheses
  (discriminant counting in ℓ) unchecked. Effort **XL**. Next step: scoping
  memo only — check PTBW family hypotheses against Phase 96/97 discr control
  before any Lean.

---

## (iv) Which terminal input is easiest now?

Three different metrics must not be conflated. Ranking on each:

| Input | As a statement (already weakened?) | Classical status | Formalization cost from Mathlib today |
|---|---|---|---|
| `PPowHyp219` | **Yes — minimal, iff‑proved** (219) | Greatest‑prime‑factor shape for `a^n−b`; classical theorem *shape* exists (Mahler/Shorey–Tijdeman/Stewart) but the exact `>p` form needs pinning (E1 gate). Decidable/falsifiable per p | XL (linear forms in logs absent) — but the *reduction* is done and families `±2^i,±4^a` are discharged |
| `SignedEquidHypFour` | Yes — any `c>0` weak form suffices (168) | GRH‑strength equidistribution of disc‑logs; numerics inconclusive (125/130: k=6 ratio 0.000 with main<5, k=10 ratio 0.6–1.0; main diverges like `(loglog)²`, so feasible X may never decide it) | L, via Hooley signed (K5) conditional on GRH‑package; CS routes proved dead (167/168) |
| `KummerCharRemainder172` | **No — still norm form**, strongest of the three as stated | Averaged Chebotarev in a degree‑growing family; no literature theorem in this exact form (Hooley‑type closest). Truth as stated untested (K1) | Largest: needs K2 restatement first, then K5/K6 averaging — research‑level |

**Verdict: attack `PPowHyp219` first, `SignedEquid` second, Kummer last.**
PPow is now a single‑sequence, per‑prime statement with an iff‑proved minimal
form, unconditional families done, and a decisive census (K10) available at S
cost; sharp width is irrelevant to it (it never needed ζ). SignedEquid is
second: already weakened to any `c>0`, and K5 (Hooley signed) is a concrete
conditional route — but its main term diverges too slowly for numerics to
ever confirm the shape. KummerCharRemainder172 *as stated* is the hardest of
the three and possibly false in norm form; after K2's signed restatement it
becomes the natural GRH‑package target (K6), but that is a multi‑phase
programme, not a next step. Caveat: if "easiest" means "shortest path to a
*conditional on GRH* discharge in Lean", SignedEquid‑via‑Hooley (K5) and
KummerSigned‑via‑K6 are comparable, while PPow's unconditional proof is the
deepest formalization — the ranking above is by closeness to a *decidable,
citable* statement, which is what the terminal package needs.

---

## (iii) Best three

1. **K2 — Signed/Re reformulation (propagate L2/L3).** S–M effort, converts
   the Kummer target into the shape its own identities produce (signed count
   deviations = Corrected169), makes the tail summable, and is a prerequisite
   for every other Kummer route. *First action:* `kummerCharSum_add_ell_4` +
   `KummerSigned172_of_KummerCharRemainder172`.
2. **K1 — Census gate (truth test) in parallel.** S effort, decides whether
   the norm form should be restated before anyone proves it — the lesson of
   Phases 134/141/162 is that untested named hypotheses waste phases.
   *First action:* `kummer_census.py` at `k=6,10`, `X≤10⁶`, norm vs signed.
3. **K3 — Fixed‑ℓ pilot via tree PIT (ℓ=3).** M effort, uses infrastructure
   already proved (90+79+219 pattern) at density strength where no rate is
   needed; discharges `¬Original` unconditionally and audits the exact
   PIT⇒split‑count bridge that K6 needs. *First action:* single‑field
   specialization audit of `sectorSplitHypFour_of_finiteLevel219`.

Runner‑up: **K9+K8** (endpoint‑domination removal + ψ‑rate integral) — together
they close the AP half unconditionally modulo `BVChi166`, leaving KummerSigned
as the sole Wall‑1 remainder; K10's census should run alongside K1 as the
cheapest terminal‑package experiment.

---

## Appendix: corrections to the summaries (for the next STATUS/AGENTS edit)

- AGENTS.md: replace Phase 141 package + Phase‑184 baseline with the 219
  package above; delete "Hadamard factorization missing" (194) and "sharp
  width conditional" (219); note `AbcPow10` retired in favour of `PPowHyp219`.
- 199/200 "sharp width not proved / local‑count wall" — superseded by 219;
  the named inputs that remain for `psiRate173` are `VerticalLogDerivBound199`,
  `HorizontalEdgeBound200` (pointwise — replaceable by averaged height, K8),
  `SmallStripZeroFree200`, plus `LogDerivBound177` on the 179 route.
- 166's "BV ⇏ AC" must be split: stale for AP half (219), standing for Kummer.
- 170's "cubic Chebotarev absent" must be split: fixed‑modulus route dead
  (proved), fixed‑field PIT route untested (K3).
- IDEA_B's proposed file names (`Phase205CompositeLog` etc.) collide with the
  actual 204–218 box programme; re‑scope before use.
