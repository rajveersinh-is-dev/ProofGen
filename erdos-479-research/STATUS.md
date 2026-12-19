# ProofGen — Erdős Problem 479 Status

- **Conjecture**: `ProofGen.Erdos479.Erdos479Statement` — the `∀ᵉ`-binder infinitude statement over `solutionSet k`; by `solutionSet_eq_A` this is infinitude of `{n > 0 : n ∣ 2^n - k}` for `k ≠ 1` (see `Statement.lean`).
- **Latest Phase**: **Phase 347** (`Phase347ChiStripLogLower.lean`: narrow-strip log-derivative bound; strip-log reduced to one input), wave K with Phases 309–346. Wave J was Phases 304–308; wave I Phases 297–303; wave H Phases 292–296; wave G Phases 289–291; wave F Phases 286–288. Waves A–E (Phases 273–285) are `3bf7c8e`/`51e6016`/`fbc030e`/`d812da0`/`0980d4a`; 286 `f295bf2`; 287–288 `70c73fd`; 289 `7e5a293`; 290 `702ae60`; 291 `ba8278e`; 292–293 `e58d1bd`; 294 `c82faaf`; 295 `31167a7`; 296 `5817f15`; 297 `8d37229`; 298 `e984e9f`; 299 `b6eab30`; 300 `2ebf254`; 301 `9f706c1`; 302 `ab33f10`; 303 `257da35`; 304–306 `4b97104`; 307–308 `aca5f5c`; 309–310 `0f101eb`; 311 `115e1fc`; 312 `282f1cc`; 313 `1c1c2ae`; 314 `1d946d9`; 315 `a4dada4`; 316 `433c785`; 317 `4943f6c`; 318 `d6eff02`; 319 `86bc9cf`; 320 `c143038`; 321 `269c4c5`; 322–324 `3810f34`; 325–327 `6314f33`; 328 `b4824fd`; 329 `2b4991f`; 330–334 `8a34614`; 335 `0f148e4`; 336–337 `4a9a7ad`; 338 `8e83e94`; 339 `f94d1e5`; 340 `003adc7`; 341 `b9e6987`; 342 `a1a2ac8`; 343 `430243c`; 344 `1953438`; 345 `d98a396`; 346 `f211d38`. Erdős loop ongoing. *(Header refreshed 2026-12-19.)*
- **Conjecture Verdict**: **OPEN on $K_{\mathrm{remaining}} = \mathbb Z \setminus (\{0, -1, 1\} \cup \{\pm 2^i : i \ge 1\})$** (no new fixed $k$ solved unconditionally).

## Phases 183–271 (condensed index)

Added 2026-12-18 (hygiene pass): per-phase detail for 183–271 lives in `research/phase<N>/` records and the root README module list; the dedicated `## Phase N` sections above cover up to Phase 238 for the waves programme. Titles below are taken from the phase commit subjects.

- Phase 183 (`Phase183APDevSmall.lean`, `Phase183FamilyPort.lean`, `Phase183HrAllIff.lean` …): indexes: baseline after Phase 183/184 (9348 jobs, 21175 declarations) Record: `research/phase183/`.
- Phase 184 (`Phase184IsolationRepair.lean`): roadmap: Wall-1 state update after Phase 184 Record: `research/phase184/`.
- Phase 185 (`Phase185DigammaLog.lean`, `Phase185SharpAssembly.lean`): sharp assembly attempt + digamma (tier C + B) Record: `research/phase185/`.
- Phase 186 (`Phase186GaussRep.lean`, `Phase186LocalUniform.lean`, `Phase186SeriesBound.lean`): digamma log bound proved (Stirling foundation) Record: `research/phase186/`.
- Phase 187 (`Phase187SquarefreeCriterion.lean`): squarefree criterion (tier A) + corrected census Record: `research/phase187/`.
- Phase 188 (`Phase188DigammaLogBound.lean`):  Record: `research/phase188/`.
- Phase 189 (`Phase189CanonicalProduct.lean`, `Phase189ZeroSum.lean`): Hadamard foundations (zero-sum + canonical product) Record: `research/phase189/`.
- Phase 190 (`Phase190EntireLog.lean`, `Phase190ProductLowerBound.lean`, `Phase190RiemannProduct.lean`): Hadamard chain (entire log, Riemann product, lower bound) Record: `research/phase190/`.
- Phase 191 (`Phase191CircleSelection.lean`, `Phase191OrderPoly.lean`, `Phase191WeightedProduct.lean`): Hadamard chain (weighted product, circle selection, order) Record: `research/phase191/`.
- Phase 192 (`Phase192OrderPolyLog.lean`, `Phase192XiFactor.lean`): Xi = exp(g) * weighted product + R log R order theorem Record: `research/phase192/`.
- Phase 193 (`Phase193DistFactor.lean`, `Phase193OrderPolyLogSq.lean`, `Phase193TailBound.lean`): sharp tail bound + R log^2 R order theorem Record: `research/phase193/`.
- Phase 194 (`Phase194XiAffine.lean`): Hadamard factorization of Xi (tier A) Record: `research/phase194/`.
- Phase 195 (`Phase195ZetaLogDeriv.lean`): partial fractions for zeta'/zeta (tier A) Record: `research/phase195/`.
- Phase 196 (`Phase196PrincipalPart.lean`): principal part with log^2, restricted (tier A) Record: `research/phase196/`.
- Phase 197 (`Phase197LogSqZFR.lean`): (log)^2-width zero-free region (tier A unconditional) Record: `research/phase197/`.
- Phase 198 (`Phase198VerticalIntegral.lean`): vertical integral components (tier C + named gap) Record: `research/phase198/`.
- Phase 199 (`Phase199LocalCountAudit.lean`, `Phase199PsiRateAssembly.lean`): psi-rate assembly (tier B) + local-count audit (obstruction) Record: `research/phase199/`.
- Phase 200 (`Phase200PsiRateWired.lean`, `Phase200SmallHeight.lean`): small-height ZFR + psi-rate wiring (tier A + B) Record: `research/phase200/`.
- Phase 201 (`Phase201CompactStrip.lean`, `Phase201ZeroRepulsion.lean`): compact strip + zero repulsion attempts (tier C each) Record: `research/phase201/`.
- Phase 202 (`Phase202FirstMoment.lean`, `Phase202IntervalProbe.lean`): first moment + interval probe (tier A + B) Record: `research/phase202/`.
- Phase 203 (`Phase203EtaLower.lean`, `Phase203LocalCountSharp.lean`): eta lower reduction + sharpened local count (tier C + A) Record: `research/phase203/`.
- Phase 204 (`Phase204EtaNumeric.lean`, `Phase204Interval.lean`): interval arithmetic foundation + real eta bounds (tier A) Record: `research/phase204/`.
- Phase 205 (`Phase205LogTail.lean`, `Phase205Trig.lean`): trig intervals + log/tail bounds (tier A) Record: `research/phase205/`.
- Phase 206 (`Phase206EtaBox.lean`, `Phase206LogGrid.lean`): log grid to 1024 + first certified eta box (tier A + B) Record: `research/phase206/`.
- Phase 207 (`Phase207MiddlePrep.lean`, `Phase207Tiling.lean`): right-rectangle eta bound + middle box (tier A + A) Record: `research/phase207/`.
- Phase 208 (`Phase208MiddleTiling.lean`, `Phase208PairTaylor.lean`): middle tiling + correlated pairs (tier A + A) Record: `research/phase208/`.
- Phase 209 (`Phase209LowerMid.lean`, `Phase209WideT.lean`): lower-middle + wider-t eta bounds (tier A + B) Record: `research/phase209/`.
- Phase 210 (`Phase210LargeKEnclosure.lean`, `Phase210ZoneBrackets.lean`): zone brackets in t in [1/2,2] + large-K boxes (tier B + B) Record: `research/phase210/`.
- Phase 211 (`Phase211ComputableLog.lean`, `Phase211TDependentZones.lean`): t-dependent zones + computable log table (tier B+C / A) Record: `research/phase211/`.
- Phase 212 (`Phase212LogTable128.lean`): computable log table to 128 (tier A) Record: `research/phase212/`.
- Phase 213 (`Phase213KernelBoxes.lean`, `Phase213ZoneCancel.lean`): zone cancellation + K=64 kernel boxes (tier A + B) Record: `research/phase213/`.
- Phase 214 (`Phase214LogTable256.lean`, `Phase214LogTableFine.lean`): fine log table 128 + coarse 256 (tier A + A) Record: `research/phase214/`.
- Phase 215 (`Phase215KernelBoxesFine.lean`): fine-table kernel boxes (tier B, 3 positive) Record: `research/phase215/`.
- Phase 216 (`Phase216BoxesA.lean`, `Phase216BoxesB.lean`): more kernel boxes (tier A + C) Record: `research/phase216/`.
- Phase 217 (`Phase217BoxesHighT.lean`): finer high-t boxes (tier A) Record: `research/phase217/`.
- Phase 218 (`Phase218BoxesC.lean`, `Phase218BoxesD.lean`): Phase 249 (wave 7): base-2 Kummer orbit 2D decomposition, sector/PPow instances; commit the imported Phase218 box modules Record: `research/phase218/`.
- Phase 219 (`Phase219APDevSmall.lean`, `Phase219AbcReplace.lean`, `Phase219LogPrincipal.lean` …): BREAKTHROUGH - unconditional sharp-width zero-free region Record: `research/phase219/`.
- Phase 220 (`Phase220Canonical.lean`, `Phase220Cubic.lean`, `Phase220Quadratic.lean` …): Kummer round 2 (canonical signed remainder, tier A + B) Record: `research/phase220/`.
- Phase 221 (`Phase221DedekindRate.lean`, `Phase221DyadicCS.lean`, `Phase221GroupedSum.lean` …): Kummer round 3 (named-input reduction, tier A + B) Record: `research/phase221/`.
- Phase 222 (`Phase222BDH.lean`, `Phase222ChiSq.lean`, `Phase222Dedekind.lean` …): Kummer round 4 (named-input attacks, tier A + B) Record: `research/phase222/`.
- Phase 223 (`Phase223Orthogonality.lean`, `Phase223Reciprocity.lean`, `Phase223SingleD.lean` …): Kummer round 5 (direct named-input attacks, tier A + B) Record: `research/phase223/`.
- Phase 224 (`Phase224CubicReciprocity.lean`, `Phase224HeckeUniform.lean`, `Phase224Shortcut2.lean` …): Kummer round 6 (reciprocity, Hecke uniformity, single-d, truth gate) Record: `research/phase224/`.
- Phase 225 (`Phase225ChiSqRepair.lean`, `Phase225EqualPair.lean`, `Phase225SignedAssembly.lean` …): Kummer round 7 (repaired chi^2, exact l=3, Type-II boxes, signed master) Record: `research/phase225/`.
- Phase 226 (`Phase226FourPart.lean`, `Phase226HeckeRate.lean`, `Phase226KChiSq.lean` …): Kummer round 8 (chi^2 reductions, Hecke audit, Eisenstein domain) Record: `research/phase226/`.
- Phase 227 (`Phase227APDensity.lean`, `Phase227CubicPsiRate.lean`, `Phase227CubicReciprocity.lean` …): Kummer round 9 (reciprocity progress, exact reductions) Record: `research/phase227/`.
- Phase 228 (`Phase228Discover1.lean`, `Phase228Discover2.lean`, `Phase228Discover3.lean` …): Kummer round 10 discovery hunt (weaker targets proved sufficient) Record: `research/phase228/`.
- Phase 229 (`Phase229DSq.lean`, `Phase229Geo.lean`, `Phase229OddK.lean` …): Kummer round 11 (weak targets, odd-k base-2, PPow census) Record: `research/phase229/`.
- Phase 230 (`Phase230Consolidate.lean`, `Phase230GeoConst.lean`, `Phase230PsiKPerron.lean` …): Kummer round 12 (consolidation, weak a=4, geo threshold, Dedekind Perron, relative PIT) Record: `research/phase230/`.
- Phase 231 (`Phase231CanonicalChain.lean`, `Phase231EtaHalf.lean`, `Phase231Harvest.lean` …): Kummer round 13 (canonical chain, harvest, L(chi3) Hadamard, finer log table, eta on the line) Record: `research/phase231/`.
- Phase 232 (`Phase232BoxesFine.lean`, `Phase232PartialReHalf.lean`, `Phase232StitchZetaOmega.lean` …): Phase 232 (cont): PartialReHalf proved, eta >= 1/10 on the critical line Record: `research/phase232/`.
- Phase 233 (`Phase233XiChiEntireLog.lean`, `Phase233bXiChiUncond.lean`): Xi-chi entire-log factorization, unconditional Record: `research/phase233/`.
- Phase 234 (`Phase234LChi3ZFR.lean`, `Phase234PsiRate.lean`, `Phase234XiChiAffine.lean`): Xi-chi affine factorization proved; L(chi3) and zeta_Q(omega) 1/log ZFR stitched Record: `research/phase234/`.
- Phase 235 (`Phase235HadamardRest.lean`, `Phase235HorizontalEdge.lean`, `Phase235LogDeriv177.lean` …): Phase 235 (cont): integrate HorizontalEdge, VerticalL1, LogDeriv177 Record: `research/phase235/`.
- Phase 236 (`Phase236LogDerivDist.lean`, `Phase236VerticalL1Assembly.lean`): Phase 236-237 (wave 2): corrected vertical L1, LogDerivBound177 largeIm, chi vertical L1, ZKRect at Q(omega) unconditional, orbit-within package, k=4 refutations Record: `research/phase236/`.
- Phase 237 (`Phase237AboveBand.lean`, `Phase237BVLevelSum.lean`, `Phase237ChiVerticalL1.lean` …): Phase 237-239 (wave 4b): above-band L1, psi1 general-c Mellin identity, psiRate173 from RectangleShift238 alone Record: `research/phase237/`.
- Phase 238 (`Phase238CompactStrip.lean`, `Phase238PsiOneRate.lean`, `Phase238VaughanTaoForm.lean` …): Phase 237-239 (wave 4b): above-band L1, psi1 general-c Mellin identity, psiRate173 from RectangleShift238 alone Record: `research/phase238/`.
- Phase 239 (`Phase239APDevSmallDirect.lean`, `Phase239BVTypeI.lean`, `Phase239K2MN.lean` …): Phase 237-239 (wave 4b): above-band L1, psi1 general-c Mellin identity, psiRate173 from RectangleShift238 alone Record: `research/phase239/`.
- Phase 240 (`Phase240K2MNArith.lean`, `Phase240K2MNDegree.lean`, `Phase240K2MNDensity.lean` …): Phase 239-247 (wave 4): APDevSmall direct assembly, odd-k tower complete (K2MN split/degree/arith/density/terminal), Dsum bound, eta full frontier, L(chi3) rate inputs Record: `research/phase240/`.
- Phase 241: numbering skip (documented, `research/phase241/PHASE241_NOTE.md`).
- Phase 242: numbering skip (documented, `research/phase242/PHASE242_NOTE.md`).
- Phase 243: numbering skip (documented, `research/phase243/PHASE243_NOTE.md`).
- Phase 244 (`Phase244SigmaCore.lean`): Phase 239-247 (wave 4): APDevSmall direct assembly, odd-k tower complete (K2MN split/degree/arith/density/terminal), Dsum bound, eta full frontier, L(chi3) rate inputs Record: `research/phase244/`.
- Phase 245: numbering skip (documented, `research/phase245/PHASE245_NOTE.md`).
- Phase 246 (`Phase246DsumPoly.lean`): Phase 239-247 (wave 4): APDevSmall direct assembly, odd-k tower complete (K2MN split/degree/arith/density/terminal), Dsum bound, eta full frontier, L(chi3) rate inputs Record: `research/phase246/`.
- Phase 247 (`Phase247EtaAssembly.lean`): Phase 239-247 (wave 4): APDevSmall direct assembly, odd-k tower complete (K2MN split/degree/arith/density/terminal), Dsum bound, eta full frontier, L(chi3) rate inputs Record: `research/phase247/`.
- Phase 248: numbering skip (documented, `research/phase248/PHASE248_NOTE.md`).
- Phase 249 (`Phase249Base2Instances.lean`, `Phase249EquivalentRefute.lean`, `Phase249KummerTwo.lean` …): psiRate173 UNCONDITIONAL - zero-free rectangle shift identity proved Record: `research/phase249/`.
- Phase 250 (`Phase250Base2ExcBound.lean`, `Phase250Kummer2DR3.lean`, `Phase250Orbit1D.lean` …): exact 2-D Kummer expansion (R3), Type II collapse to psi mean square + BV from AP second moment / max majority Record: `research/phase250/`.
- Phase 251 (`Phase251ChiStripLower.lean`, `Phase251GeoConstMargin.lean`, `Phase251M4Edge.lean` …): within-part twist minimum + exact excess form; k=4 signed reduction to one threshold (Bang half and main divergence unconditional) Record: `research/phase251/`.
- Phase 252 (`Phase252M4Factor.lean`, `Phase252OrbitSquareCube.lean`, `Phase252SignedThreshold.lean`): OrbitK refuted at ALL squares and cubes; M4 factor L1 assembly; signed k=4 finite check exact to p<=73 + size-bound no-go Record: `research/phase252/`.
- Phase 253 (`Phase253APRecip.lean`, `Phase253OrbitDensityZero.lean`): MainDivergesTwo (2^i) for ALL odd i (AP reciprocal divergence + CRT supply); Mk-degree refutations and exact l=3 within excess Record: `research/phase253/`.
- Phase 254 (`Phase254MainDivergesNeg.lean`, `Phase254MkInstances.lean`): [Mk 3 k] = 12 exact classification (iff sqfInt not in {1,-3} and not a cube) + k=6,10 instances; MainDivergesTwo ((-2)^i) for all i Record: `research/phase254/`.
- Phase 255 (`Phase255FullKummerTwo.lean`, `Phase255MainDivergesEven.lean`, `Phase255SignedLinearL2.lean` …): MainDivergesTwo (+-2^i) for ALL i via the p=3 mod 8 engine; MainDivergesFour (4^j); weighted primitive mass sharpens BV by sqrt 2 Record: `research/phase255/`.
- Phase 256 (`Phase256ChoiceFreeMin.lean`, `Phase256MersenneThinning.lean`): choice-free twist-pair minimum equivalent to the CF orbit pair; Mersenne residual mod-8/16/32 thinning with exact NO-GO and cyclotomic failure shape Record: `research/phase256/`.
- Phase 257 (`Phase257BadSetBudget.lean`, `Phase257MainDivergesFourPos.lean`, `Phase257Orbit3DOF.lean`): MainDivergesFour (2^i) for all i; signed bad-set-only budget with exact slack forms; exact 3-DOF orbit identity Record: `research/phase257/`.
- Phase 258 (`Phase258Base2FirstMoment.lean`, `Phase258MainDivergesFourNeg.lean`): MainDivergesFour (-2^i) for odd i and for 4 | i Record: `research/phase258/`.
- Phase 259 (`Phase259AnovaTwoWay.lean`, `Phase259MainDivergesFourQuartic.lean`, `Phase259OrbitLittleO.lean` …): Type-I removal unconditional (TypeIILevelSum <=> BVLevelSum); orbit epsilon-form at exponent 3 implies Geo228; signed slack-floor package Record: `research/phase259/`.
- Phase 260 (`Phase260Base2Covariance.lean`, `Phase260KummerDictionary.lean`, `Phase260TypeIISieve.lean`): base-2 covariance identity, Kummer/mu_l dictionary + sign-layer audit, sharpened Type-II sieve Record: `research/phase260/`.
- Phase 261 (`Phase261APLevelDev.lean`, `Phase261OrbitTwoWeighted.lean`, `Phase261SignedCharIdentity.lean`): signed character identity (exact wall form), orbit 3-DOF aggregate decomposition at k=3, AP-level deviation reduced exactly to the SW-range residual Record: `research/phase261/`.
- Phase 262 (`Phase262AxisLow.lean`, `Phase262InteractionBridge.lean`, `Phase262QuarticOne.lean`): interaction second-moment bridge (OrbitTwoLogFiveWeighted => InteractionRemainderTwo), axis AP-centre equivalence, quartic even-M NO-GO + a=-1 admissibility Record: `research/phase262/`.
- Phase 263 (`Phase263K2MNFour16.lean`, `Phase263KummerCharRep.lean`): KummerCharRep is NOT spec-derivable (partial exact cases proved); repaired base-2/169 axis dictionary with bounded delta correction Record: `research/phase263/`.
- Phase 264 (`Phase264AxisRight.lean`, `Phase264Base2Capstone.lean`, `Phase264QuarticDensity.lean`): base-2 capstone chain packaged, canonical axis identity, quartic density at M=1 and M=3 (QuarticAPAt 3, MainDivergesFour -4/-64) Record: `research/phase264/`.
- Phase 265 (`Phase265PiPsiSharp.lean`, `Phase265QuarticFive.lean`, `Phase265WithinMax.lean`): within twist maximum IsGreatest + collision identity + max NO-GO; quartic M=5 (MainDivergesFour -1024); corrected sharp Li-main-term conversion Record: `research/phase265/`.
- Phase 266 (`Phase266QuarticCore.lean`): MainDivergesFour (-2^i) for ALL i >= 1 (quartic core inclusion-exclusion, theta-density prod(1-1/(l-1))/16) Record: `research/phase266/`.
- Phase 267 (`Phase267RightCanon.lean`, `Phase267SignedTail.lean`, `Phase267UniformSplit.lean`): Phase 267-268: three-species split reduction, canonical orbit discrepancy, signed dyadic density chain, Mersenne restriction to m = 4 mod 8 Record: `research/phase267/`.
- Phase 268 (`Phase268MersenneRestrict.lean`): Phase 267-268: three-species split reduction, canonical orbit discrepancy, signed dyadic density chain, Mersenne restriction to m = 4 mod 8 Record: `research/phase268/`.
- Phase 269 (`Phase269MersenneTwoBang.lean`): imports back on the new layout; Mersenne two-Bang AP structure and mod-16 order dichotomy Record: `research/phase269/`.
- Phase 270 (`Phase270APSecMoment.lean`): Phase 270-271: exact AP Parseval split; psi-rate O(X/log^B X) UNCONDITIONAL for every B Record: `research/phase270/`.
- Phase 271 (`Phase271PsiRateGeneral.lean`): Phase 270-271: exact AP Parseval split; psi-rate O(X/log^B X) UNCONDITIONAL for every B Record: `research/phase271/`.
- Phase 273 (`Phase273MersenneWieferich.lean`): Mersenne V4: on the surviving class `m ≡ 4 (mod 8)` a barrier failure forces `m+1` to be a base-2 Wieferich prime of unbounded order (`WieferichTwo`). Record: `research/phase273/`.
- Phase 274 (`Phase274KummerOrderDescent.lean`): ℓ-part Kummer order-lattice core. M1.2 proved; M1.1/M1.3/M1.4 are FALSE as stated (counterexamples in the module header) and are proved here under their exact missing hypotheses (`¬ ℓ² ∣ p−1`, `¬ ℓ² ∣ q−1`). Record: `research/phase274/`.
- Phase 275 (`Phase275TwoAdicSplit.lean`): two-adic split. M2.1 (`ord_q(2) ∣ 2(p−1)`) and M2.2 (2-part of `ord_q(4)` on the `+` side equals that of `p−1`) proved; M2.3–M2.5 refuted as stated. Record: `research/phase275/`.
- Phase 276 (`Phase276SmallOrderCount.lean`): small-order count M3.1 `# {p ≤ X admissible : φ(ord_p 4) ≤ Y} ≤ 6Y³`. Record: `research/phase276/`.
- Phase 277 (`Phase277OrderCertificates.lean`): per-class primitive-prime certificates M4.1/M4.3 (`exists_hit_of_no_small_candidate`, `exists_hit_at_pred_with_order`), exact statements. Record: `research/phase277/`.
- Phase 278 (`Phase278ClassCountBudget.lean`): exact class-count form of the pointwise budget M5.1–M5.3 (`phi_mul_nu_sub_omega_eq_sum_classCount`, `badSetPointwise_one_iff_classCount`, `mainTerm_le_nuFour_of_classCount`). Record: `research/phase278/`.
- Phase 279 (`Phase279BadSetDensity.lean`): bad-set density M3.2 from `AvgOmega267` × M3.1, with the memo's `∀ Y` corrected to `1 ≤ Y`. Record: `research/phase279/`.
- Phase 280 (`Phase280CertificateCount.lean`): certificate sets inject into order witnesses M4.2 (`orderWitnessCountFour_ge_of_certificates`). Record: `research/phase280/`.
- Phase 281 (`Phase281UniformSplitBridge.lean`): the uniform split target is canonically the per-level character remainder `PerLevelKummerDevFour`; proved `uniformSplitPlusOne_of_perLevelKummerDevFour`. Record: `research/phase281/`.
- Phase 282 (`Phase282PerLevelNotSufficient.lean`): NO-GOs showing the crude per-level split-count and AP-count bounds cannot reach the Phase 124 target. Record: `research/phase282/`.
- Phase 283 (`Phase283APDevSmallCompose.lean`): `APSecMomentHyp` ⇒ `APDevSmallHyp172` composition (`apDevSmallHyp172_of_apSecMoment`), removing `BVLevelSum183` from the consumer signature. Record: `research/phase283/`.
- Phase 284 (`Phase284OrbitHRefuted.lean`): the ℓ²-centre `OrbitHRemainderTwo` is formally refuted at `k = 2^a` (`not_orbitHRemainderTwo_two_pow`); the H-centred object is absent from the tree. Record: `research/phase284/`.
- Phase 285 (`Phase285KummerTailXLog.lean`): first unconditional Kummer tail bound at `X/log X` (`sum_kummerDev_tail_le_X_log220`, C = 8) and the small-tranche trivial scale. Record: `research/phase285/`.
- Phase 286 (`Phase286MersenneMargin.lean`): **`MersenneMaxPrimeFacHyp` proved** (`mersenneMaxPrimeFacHyp_proved`): on the `m ≡ 4 (mod 8)` residual class the AP prime `3m/2+1` forces the margin `m/2+1 ≤ i` under failure, contradicting `m ≥ 2i+2`. Record: `research/phase286/`. This input is no longer open; Erdős 479 remains OPEN via the analytic PIT/abc-type inputs.
- Phase 287 (`Phase287DedekindNZRefuted.lean`): `DedekindNZ223` and `SmallTranche221` are refuted at `k = 1` (`not_dedekindNZ223_one`, `not_smallTranche221_one`) because the `Mk` main term `A/(2ℓ)` is Chebotarev-correct only at full Kummer degree `2ℓ`. Record: `research/phase287/`.
- Phase 288 (`Phase288MersenneDischarge.lean`): the Mersenne consumers are now unconditional: `MersenneAdmHyp i`, `PPowHypTwo (2^i)`, `PPowHypTwoTwoPowOdd`. Record: `research/phase288/`.
- Phase 289 (`Phase289SignedEquidInstances.lean`): the only known instances of the sharp signed-equidistribution wall, `SignedEquidHypFour 0`, `1`, `-1` (from the Phase 237 weak instances). Record: `research/phase289/`.
- Phase 290 (`Phase290APSecMomentDiagonal.lean`): the principal-character (diagonal) part of the AP second moment is bounded unconditionally at `X²/log⁴X` (`sum_principal_sq_div_totient_le_unconditional`), plus `∑_{q≤Q} 1/φ(q) ≤ (1+log Q)²`. The primitive mass remains the BDH wall. Record: `research/phase290/`.
- Phase 291 (`Phase291PerLevelException.lean`): two exception conjuncts of `PerLevelKummerDevFour` bounded on the BV range (`card_splitPrimesLe_inter_E4'_le`, `card_splitPrimesLe_inter_Ek'_le`) and the bounded-range signed Kummer lemma (`perLevelKummer_half_bounded`); the AP conjuncts (`APDevSmallHyp172`, conditional on `APSecMomentHyp`) and the unbounded Kummer remainder remain open. Record: `research/phase291/`.
- Phase 292 (`Phase292DedekindZetaCompare.lean`): `‖ζ_K(σ)‖ ≤ ζ(σ)^d` for `1 < σ` and `ζ_K(2) ≤ 2^{d_K}` (the comparison flagged at `Phase223UniformDedekind.lean:56`), plus `ZetaKContinuationHyp K`/`ZetaKNonvanishingHyp K` for every number field. Record: `research/phase292/`. Note `PrimeIdealTheoremHyp K` was already unconditional (`primeIdealTheoremHyp_all220`, `Phase220SmallL.lean:151`); the remaining K-side wall is uniform-in-`ℓ` split control.
- Phase 293 (`Phase293OrderWitnessThirteen.lean`): `¬ (φ(ordFour 13) : ℝ) ≤ orderWitnessCountFour 13`, a single-prime failure of the order-witness inequality (not a refutation of the eventual `OrderWitnessSupplyFour255`, which if true would refute `SignedFourTail252`). Record: `research/phase293/`.
- Phase 294 (`Phase294ClassNumberBound.lean`): explicit class-number bound `h_K ≤ (4^d·√|disc K|)²·2^d` via `idealSummatory K B ≤ B²·‖ζ_K(2)‖` and `ζ_K(2) ≤ 2^d`; closes the `ζ_K(2)` gap at `Phase223:56` but does not bound the regulator or the tube constant. Record: `research/phase294/`.
- Phase 295 (`Phase295BoundedLevelSplit.lean`): on any fixed bounded level range `ℓ ≤ L`, both split counts are `≤ C·X/(ℓ² log X) + 1` (`uniformSplitPlusOne_bounded_level`); this is the only provable special case of the uniform split wall, which over `ℓ ≤ √X·log X` remains OPEN. Record: `research/phase295/`.
- Phase 296 (`Phase296SectorSplitUncond.lean`): `sectorSplitHypFour_six_uncond : SectorSplitHypFour 6` and `sectorSplitHypFour_ten_uncond : SectorSplitHypFour 10`, obtained by discharging the `∀`-PIT hypothesis of the Phase 76 capstones with `primeIdealTheoremHyp_all220`. Record: `research/phase296/`.
- Phase 297 (`Phase297SplitDensityUncond.lean`): `tendsto_split_density_uncond`, split-prime density `#split(K,X)/π(X) → 1/[K:ℚ]` unconditional for Galois `K` by discharging PIT in `Phase45Isolation.lean:836`. Record: `research/phase297/`.
- Phase 298 (`Phase298SectorSplitGeneral.lean`): `sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond`, `SectorSplitHypFour k` for every `k` with `HrAll k` and `DeltaBasePosFour k` (generalizing Phase 296 from k = 6, 10). Record: `research/phase298/`.
- Phase 299 (`Phase299DeltaMulSq.lean`): the scout's square descent is **refuted** (`hrAll_mul_sq_iff_counterexample` at `9 = 1·3²`, `quarticArith_not_sq_invariant` at `4 = 1·2²`); the nearest true forms are proved: `hrAll_mul_sq_iff_of_no_odd_dvd`, `d2arith_mul_pow_four`, `deltaBasePosFour_of_mul_pow_four`. Record: `research/phase299/`.
- Phase 300 (`Phase300ClassCountSecondMoment.lean`): `nuFour_ge_of_classCount_secondMoment` (a defect bound `(φ−1)·φ·SM ≤ (1−c)²m²` gives `c·m ≤ ν`), `max265_bound_lt_required` (corrected to `0 ≤ c ≤ 1`), and `max265_bound_lt_required_needs_hc1` (the literal form is false): the only in-tree defect bound `D ≤ φ(φ−1)m²` can never meet the requirement for any `c ≥ 0`. Record: `research/phase300/`.
- Phase 301 (`Phase301DeltaDescents.lean`): `DeltaBasePosFour` and `SectorSplitHypFour` at odd `k = 3, 7, 9, 11, 13, 15` by fourth-power descent from the even instances (`deltaBasePosFour_of_mul_sixteen`). Concrete instances only. Record: `research/phase301/`.
- Phase 302 (`Phase302ExceptionEmpty.lean`): the `E4'`/`Ek'` exception terms of `PerLevelKummerDevFour` are empty on the full range: `2` and `ℓ` never split completely (`not_splitCompletely_M4_two/ell`, via inertia degree `orderOf (2 : ZMod ℓ) ≠ 1` and ramification index `ℓ−1 ≥ 2`), giving `card_splitPrimesLe_inter_E4'_eq_zero` (extra `hk : k ≠ 0`) and `card_splitPrimesLe_inter_Ek'_eq_zero_of_maxPrimeFac_lt`. This improves Phase 291's BV-range restriction for those two terms only. Record: `research/phase302/`.
- Phase 303 (`Phase303KMNConverse.lean`): `kmnCharRemainder169_implies_apDev_kummer172` (the corrected KMN route is exactly `APDeviationHyp172 ∧ KummerCharRemainder172`, closing the converse of `Phase172:196`) and `not_KMNCharRemainder169_four_pow` (refuted at `k = 4^a` via `KummerSignedRemainder220`, Phase 237). Record: `research/phase303/`.
- Phase 304 (`Phase304MkM4Split.lean`): `splitPrimesLe_Mk_four_eq_M4` (the Mk/M4 split sets agree at k = 4 outside the exception sets) and `mem_splitPrimesLe_Mk_iff_ratio_of_mem_M4` (conditional ratio criterion). Record: `research/phase304/`.
- Phase 305 (`Phase305PairAnchor.lean`): `H_pair_implies_H_anchor_pair` (bookkeeping; `H_anchor_pair` as defined at `WeakenedReductions.lean:669`). Record: `research/phase305/`.
- Phase 306 (`Phase306ExpFamAudit.lean`): `not_ExpFamAP_neg_two` (ExpFamAP is strictly stronger than the goal and fails at k = −2) and `NAPUnbounded_iff_unbounded_odd_mem_A` (NAPUnbounded carries no content beyond unbounded odd A k-elements; on odd k it is the goal). Record: `research/phase306/`.
- Phase 307 (`Phase307SignedObstructions.lean`): `totient_ordFour_le_half` (`φ(ord_p 4) ≤ (p−1)/2`, killing every `φ > c·p` route) and `charSecondMomentTermFour_four_seven_ne_zero` (exact χ² balance is not general: 1/4 at p = 7 vs 0 at p = 13). Record: `research/phase307/`.
- Phase 308 (`Phase308BadSetCensus.lean`): `badSetFour257_seventyThree`, the exact census `badSetFour257 73 = {3,5,13,17,31,43,73}` (finite, does not prove finiteness). Record: `research/phase308/`.
- Phase 309 (`Phase309DeltaMoreK.lean`): `SectorSplitHypFour` at `k = 5` and `17` (via `deltaBasePosFour_five/seventeen`, `hrAll_five309/seventeen309`) and `HrAll 72`; `DeltaBasePosFour 72` is obstructed (descent cutoff `yB ≥ 18 < 72`). Record: `research/phase309/`.
- Phase 310 (`Phase310KummerPaired.lean`): `sum_erase_four_eq_four_re_half`, the `a = 4` Kummer sum over `j ≠ 0, ℓ` equals `4·Re` of the half-range sum for `ℓ ≥ 3` (the briefed factor 2 was false). Record: `research/phase310/`.
- Phase 311 (`Phase311DeltaOddBatch.lean`): `SectorSplitHypFour` at `k = 19, 21, 23, 29, 31, 72`; `DeltaBasePosFour 72` now proved by extending the Phase 309 cutoff (`yB ≥ 18` to `max yB 72`) with positive local factors. `k = 25` skipped for delta (sqfInt = 1). Record: `research/phase311/`.
- Phase 312 (`Phase312DeltaOddBatchThree.lean`): `SectorSplitHypFour` at `k = 33, 35, 37, 39, 41` by square descent from `4k = 132, 140, 148, 156, 164`. `k = 25` obstructed (sqfInt = 1; direct sum has 2^18 terms) and documented. Record: `research/phase312/`.
- Phase 313 (`Phase313DeltaOddBatchFour.lean`): `SectorSplitHypFour` at `k = 43, 45, 47, 51, 53, 55, 57, 59, 61, 63, 65` (`deltaBasePosFour_of_mul_four_of_sqfInt_ne`). Record: `research/phase313/`.
- Phase 314 (`Phase314PsiMeanTypeII.lean`): `psiMeanSq166_two_of_typeII` (the ψ-mass at A = 2 follows from a Type-II Vaughan bound alone, since Type-I is at target scale) and `primMeanSq166_le_sum_inv_totient_ne_one`. Isolates the Type-II blocker; does not prove it. Record: `research/phase314/`.
- Phase 315 (`Phase315TypeIINoGo.lean`): machine-checked no-go certificate for the large-sieve route to Type-II: mass lower bound `X log²X/16 ≤ Σ‖II(1,1)n‖²` (eventually) and `boxRoute_shortfall238` at A = 2 gives `Q·log⁶X ≤ K/8` (on the BV range `√X·log³X ≤ K/8`). Record: `research/phase315/`.
- Phase 316 (`Phase316TypeIIHyperbola.lean`): `psiChiOf_mul_zetaR_eq_hyperbola224` (hyperbola split with the `d·k ≤ X` cut), `vaughanTypeII_eq_hyperbola224` (for `n ≤ X`), and `typeIIPieceL2Hyp238_of_hyperbolaHalf` (both halves at target with constant H give the piece at 4H). A decomposition only; neither half is bounded. Record: `research/phase316/`.
- Phase 317 (`Phase317DeltaEvenGaps.lean`): `SectorSplitHypFour` at even `k = 80` and `86` (with `HrAll` and `DeltaBasePosFour`; `80` via descent from `20`, `86` by exact base computation). Record: `research/phase317/`.
- Phase 318 (`Phase318DeltaEvenGapsTwo.lean`): `SectorSplitHypFour` at even `k = 142, 218, 266` (exact base sums positive; one-shot extension via `deltaSumOver_union_prod`). Record: `research/phase318/`.
- Phase 319 (`Phase319DeltaSquares.lean`): `SectorSplitHypFour` at the square-blocked `k = 25` and `49` (`sqfInt = 1`, so no square descent; base sums `29/50` and `709/1176` plus local-factor extension). Intermediate corrections: `arithC 49 14 7 = 1/1176`; swapped `quadDisc` values fixed. Record: `research/phase319/`.
- Phase 320 (`Phase320BadPrimeStructure.lean`): `ordFour_le_two_mul_omegaFour_sq_of_bad` (bad primes satisfy `ord_p(4) ≤ 2ω_p²`, hence `ω_p ≳ √log p`) and `not_ordFour_determines_bad` (ord 5 at good 11 and bad 31). Bounds ω from below, not the bad set. Record: `research/phase320/`.
- Phase 321 (`Phase321AdjoinBridge.lean`): `H_adjoin_of_AdjoinableHyp` (the named `AdjoinableHyp` route feeds the inline `H_adjoin` of the closing reduction) and `H_adjoin_three_at_one` (the n = 1 instance at k = 3, modulus 1). Only as strong as the open `AdjoinableHyp`. Record: `research/phase321/`.
- Phase 322 (`Phase322AbcInterface.lean`): `abcConjecture_of_explicit`/`abcPow10_of_explicit`: an explicit abc inequality `c ≤ abcConst n · rad^(1+1/(n+1))` (taken as hypothesis) implies `AbcConjecture`/`AbcPow10`. Interface only; abc remains OPEN. Record: `research/phase322/`.
- Phase 323 (`Phase323DeltaFiniteBase.lean`): `deltaBasePosFour_iff`, `DeltaBasePosFour k ↔ 0 < deltaSumOver k (insert 2 k.natAbs.primeFactors)` for `k ≠ 0` (cutoff-extension problem removed; residual is a finite per-k check). Record: `research/phase323/`.
- Phase 324 (`Phase324EkPrimeUniform.lean`): `card_splitPrimesLe_inter_Ek'_le_all`, the `Ek'` exception conjunct uniformly bounded with no BV range (constant `(2+ω(k))·maxPrimeFac(k)²`). Record: `research/phase324/`.
- Phase 325 (`Phase325ChiRepThree.lean`): `cubicChiThree226_of_fourCubicSum226` (the ℓ = 3 content of the summed `chiRep` hypothesis). Record: `research/phase325/`.
- Phase 326 (`Phase326SignedBudgetInterface.lean`): `exists_badSetBudget_of_tail252` and `weakSignedFour168_of_sq_le_slack259` (signed-budget interfaces). Record: `research/phase326/`.
- Phase 327 (`Phase327AdjoinStructure.lean`): `AdjoinableAboveHyp.mono`, `.of_adjoinableHyp`, `not_adjoinableAbove_three_one`, `not_adjoinableAbove_six_two`. Record: `research/phase327/`.
- Phase 328 (`Phase328MainSquareSharp.lean`): `signedEquidHypFour_of_mainSquareLinear_le_four` - `MainSquareLinearFour255` with constant `C ≤ 4` suffices for `SignedEquidHypFour 4` (sharper than the in-tree `1/(√C+1)` route needing `C ≤ 1`). Record: `research/phase328/`.
- Phase 329 (`Phase329KummerOrder.lean`): `orderOf_powResidueVal169_four_eq237` and `orbitCount235_powResidueVal169_eq_kummerChar237` - the order-fibre counts (hence the orbit statistic) agree for the opaque and explicit Kummer values at a = 4; the exact character value remains a NO-GO. Record: `research/phase329/`.
- Phase 330 (`Phase330KummerCS.lean`): `kummerDev172_le_sqrt_chiSq_add` (Kummer deviation ≤ √(repaired χ²) + √(a=k χ²), with a direct Cauchy–Schwarz for the sum of norms). Record: `research/phase330/`.
- Phase 331 (`Phase331PairSelfLoop.lean`): `self_loop_iff`, `self_loop_exponent_bdd`, `not_H_pair_neg_one` (the self-loop closure is provably bounded, a NO-GO for that route; `H_pair(−1)` refuted). Record: `research/phase331/`.
- Phase 332 (`Phase332CenteredSplit.lean`): `fourCenteredPairsHyp228_iff_three_and_rest237`. Record: `research/phase332/`.
- Phase 333 (`Phase333EdgeSeparation.lean`): `stripSeparation236_edge237` (edge separation for ζ when `4c₀ ≤ c` from SharpWidth173 + the compact strip). Record: `research/phase333/`.
- Phase 334 (`Phase334BandUniform.lean`): uniform-in-`c ≥ 1` vertical band L¹ log-derivative constants for ζ and `L(χ₃)`. Record: `research/phase334/`.
- Phase 335 (`Phase335KEdgeVertical.lean`): `exists_halfBand_verticalLogDerivBound_uniform237` (uniform half-band bound). `KEdgeVertical237` for all `c₀` is obstructed (edge separation only below the separation constants; arbitrary `κ`), needing a below-band L¹ bound / local zero count. Record: `research/phase335/`.
- Phase 336 (`Phase336OrbitTwoNoGo.lean`): `not_orbitTwoLogFiveWeighted_two_pow` (base-2 ℓ²-centre orbit route dead at 2^a; does not touch the unrefuted a = 4 wall). Record: `research/phase336/`.
- Phase 337 (`Phase337ZeroFreeDisc.lean`): `exists_zeroFreeDisc191` (zero-free disc of radius ~1/(T log T) on a selected circle; away from zeros, does not advance `LocalZeroCountHyp184`). Record: `research/phase337/`.
- Phase 338 (`Phase338KEdgeCorrected.lean`): `exists_edgeSeparation237`, `KEdgeVertical237_of_le_sep` (Ke = 2), `exists_KEdgeVertical237_capped` - the vertical edge bound for the specific counting constant and `c₀ ≤ c★`. The arbitrary-κ/all-`c₀` form remains OPEN. Record: `research/phase338/`.
- Phase 339 (`Phase339GoodHeightEdge.lean`): `KEdgeBoundGoodHeight237` predicate and `dedekindPsiRate226_of_edgeGoodHeight237` (+ `_auto`), reducing `DedekindPsiRate226` to a good-height edge bound; new χ good-height selection `exists_good_height_both339`. The predicate is OPEN. Record: `research/phase339/`.
- Phase 340 (`Phase340ChiDiscUpper.lean`): `exists_norm_LFunction_chi3_le_disc232` (`‖L(z,χ₃)‖ ≤ 3(‖z‖+2)^8` on `1/2 ≤ Re z ≤ 2`, `|Im z| ≥ 1`), one BC ingredient. Record: `research/phase340/`.
- Phase 341 (`Phase341ChiLeftLogDeriv.lean`): PARTIAL - `norm_logDeriv_le_of_ball_L251` (BC step) and `log_norm_LFunction_chi3_le_disc251` proved; `ChiLeftLogDerivSharp251` NOT proved (needs the local zero count). Record: `research/phase341/`.
- Phase 342 (`Phase342ChiDirectLower.lean`): `width159_pow_three_div_le_norm_LFunction_chi3_pow_four` (direct 3-4-1 lower bound for L(χ₃) on σ ≥ 1 + w, constant 96). Does not extend into the strip; `ChiNarrowStripLower251` remains OPEN. Record: `research/phase342/`.
- Phase 343 (`Phase343ChiOneValue.lean`): `norm_LFunction_chi3_le_log` (`‖L(s,χ₃)‖ ≤ 8 log(|Im s|+2)` for `1 < Re s ≤ 2`) and `exists_norm_LFunction_chi3_one_le_log` (the `Re = 1` value bound by continuity). One interpolation ingredient; does not prove `ChiNarrowStripLower251`. Record: `research/phase343/`.
- Phase 344 (`Phase344ChiInterp.lean`): `exists_norm_LFunction_chi3_le_rpow_interp232`, the three-lines interpolation bound `‖L(z,χ₃)‖ ≤ C(|Im z|+2)^((1−Re z)/2)(4+log)` on `0 ≤ Re z ≤ 1`. Does not prove `ChiNarrowStripLower251` (still needs the sharp derivative/width input). Record: `research/phase344/`.
- Phase 345 (`Phase345ChiDeriv.lean`): `exists_norm_deriv_LFunction_chi3_le_interp232` (`‖L'(w,χ₃)‖ ≤ C(|Im w|+3)^{5/32}(4+log)` on `3/4 ≤ Re w ≤ 5/4`), the derivative bound with the exact needed exponent. Record: `research/phase345/`.
- Phase 346 (`Phase346ChiNarrowStrip.lean`): `chiNarrowStripLower251 : ChiNarrowStripLower251` - the exact `width159` strip lower bound for `L(·,χ₃)`. With this, `ChiStripLogLower251` still needs only `ChiLeftLogDerivSharp251` (open, needs the local zero count). Record: `research/phase346/`.
- Phase 347 (`Phase347ChiStripLogLower.lean`): `exists_norm_logDeriv_LFunction_chi3_le_sq_of_good_height_narrow` (unconditional good-height log-derivative bound on the narrow strip) and `chiStripLogLower251_of_chiLeftLogDerivSharp251` (the strip log lower now reduces to ONE named input). The full good-height bound outside the narrow strip is obstructed (needs a strip lower bound / local zero count). Record: `research/phase347/`.
- Scout NO-GOs (wave I continuation, no artifact): AP conjuncts of `PerLevelKummerDevFour` require the BV primitive mass (same wall); signed `k = 4` cycle after two attempts: the tail is exactly `ω_p < φ(ord_p 4)` eventually, i.e. finiteness of the bad set, and subfamily/average/size-bound routes are blocked (`φ` can be `o(p/log p)` on Fermat factors); `H_adjoin`/`H_pair` are unproved for every remaining `k`; `M4` and `Mk` are incomparable in Lean and `KummerSignedRemainder220 4` is refuted; `PPowHyp219` gains no new `k`; `SignedEquidHypFour` is known only at `k = 0, ±1`.
- `[EVIDENCE, not proof]` Exact computational census of `mainTermFour 4 p` for all odd primes `p ≤ 199` (sympy, exact rationals, cross-validated against the proved bad set for `p ≤ 73`): bad primes beyond 73 include `97, 109, 113, 151` exactly and `127, 157` by lower bound, with `mainTerm` up to `15/8` at `p = 151`; `137, 181, 193` undecided (one unfactored cofactor each). This suggests `SignedFourTail252 P₀` is false, but it is finite-range computation and proves nothing. Erdős 479 remains OPEN.
- Scout NO-GOs (wave I, no artifact): `AvgOmega267`/`BadSetPointwise257` wall (class-number/ζ_K results do not connect; c = 1 is a wall, c < 1 only a possible Parseval reduction); split Brun–Titchmarsh extension (in-tree modulus only 2ℓ, no `φ(m) ≳ ℓ²` bridge; even `SelbergAPUpper227` is a factor ≈ ℓ too weak); elementary reading of `SignedEquidHypFour` refuted (exact balance fails at k = 4, p = 7, χ² = 1/4); `APSecMomentHyp` normalization matches `V(X,Q)` at `Q = √X/log³X`, so the full variance is in-range BDH and the primitive mass `PsiMeanSqHyp166` is the BV-strength wall.

## Verification Snapshot (Latest Run)
- `lake build`: **Exit `0`**, **`19,430` jobs** (single-threaded), zero errors, zero `sorry` warnings. *(Refreshed 2026-12-19 after Phase 347.)*
- `lake env lean erdos-479-research/formal/AxiomAudit.lean`: **Exit `0`**, **`27,881` audited declarations** (incl. Conjecture 84/199 headline theorems), foundational axioms only (`[propext, Classical.choice, Quot.sound]`), zero non-standard axioms. Env-wide check `lake env lean Tests/AxiomAudit.lean`: **Exit `0`**, "axiom audit passed: 28921 ProofGen theorems use only [propext, Classical.choice, Quot.sound]" (re-run 2026-12-18 after Phase 313).

## Phase 238 Key Formalized Advances (wave 3, from the literature accelerators)
1. **`LogDerivBound177` FULLY PROVED** (`exists_logDerivBound177_smallC238`): `|Im| ≥ 3` by the BC-only Song–Yao route (Phase 236) and `2 ≤ |Im| ≤ 3` by a compactness patch on the zero-free region; the `B` constant is non-explicit (documented).
2. **Vaughan Type-II L² from the sharp large sieve alone** (`vaughanTypeII_L2_238_proved`), and the chain `TypeI + TypeII → PsiMeanSqHyp166` with explicit constants; honest shortfall: the BV range still needs Type I at target scale (Siegel–Walfisz strength) and a coefficient ℓ² bound (`boxRoute_shortfall238`).
3. **General-m wild Kummer conductor bound L1** (`conductor_exponent_le_two_mul_valuation238`): binomial remainder estimate, Newton induction, Hasse–Arf upper numbering in the local ℚ_p model; remaining API named (`HasseArfIntegralityAtBreaks`, `UpperNumberingConductorMatch`).
4. **ψ₁ Mellin identity proved** (`mellinIdentity238`, in `Phase238PsiOneRate`): the ψ₁ kernel route has its first milestone; the rectangle shift and boundary estimates remain named.


## Phase 236-237 Key Formalized Advances (wave 2)
1. **Corrected vertical L¹ bound PROVED** (`exists_verticalLogDerivBoundCorrected236`, `Phase236VerticalL1Assembly.lean`): the Phase-199 named integral bound is ill-posed on `(1,2]`; the Perron-band form `σ₀ ∈ [1/2,1)` with separation is proved, including the Perron assembly and the zero-sum bound (`ZeroSumIntegralHyp198` discharged in the separated band).
2. **`LogDerivBound177` for `|Im s| ≥ 3`** (`exists_logDerivBound177_largeIm`, `Phase236LogDerivDist.lean`) from the sharp width; the distance form `LogDerivBoundDist235` is proved for every separation radius.
3. **`ZKRect230` at ℚ(ω) UNCONDITIONAL** (`exists_zKRect230_three237_uncond_zkr237`, `Phase237ZKRect.lean`): both compact-strip halves proved (L(χ₃) via Lipschitz/compactness); ζ half-line `ζ(1/2+it) ≠ 0` for `|t| ≤ 2`.
4. **χ vertical L¹ bound PROVED** (`exists_chiVerticalLogDerivBoundCorrected237`, `Phase237ChiVerticalL1.lean`): the `L(χ₃)` analogue of (1), Tonelli exchange + zero-sum + Perron assembly.
5. **Orbit-only Kummer terminal package** (`kummerSignedRemainder220_of_orbit`, `Phase237OrbitWithin.lean`): exact `χ² = withinOrbit + orbitWeighted` decomposition and `OrbitKLogFive237 ∧ OrbitFourLogFive237 ⇒ KummerSignedRemainder220` (strictly weaker than `FourRepChiSq225`).
6. **The χ² cluster dies at `k = 4`** (`Phase237RefuteFour.lean`): nine named hypotheses refuted at `k=4`, and the `a = 4` half collapses to one `k`-independent proposition.
7. **Corrected ψ-rate assembly** (`psiRate173_of_corrected237`, `Phase237PsiRateCorrected.lean`) from the proved corrected predicates; `EventuallySeparated237` remains an explicit extra input.
8. **Small strip at an explicit `c0`** (`exists_smallStripZeroFree200_small237`, `Phase237SmallStrip.lean`) and the horizontal-edge reduction `StripLogLowerGoodHeight237 → HorizontalEdgeBoundGoodHeight235` (`Phase237HorizontalTierB.lean`, local-zero-count wall documented).


## Phase 235 Key Formalized Advances
1. **`HadamardRest231` PROVED** from the unconditional Ξχ entire-log factorization (`logDeriv_tprod_eq_tsum` + the Phase 196 nonnegativity argument); `PrincipalPartChi230` derived; `L(χ₃)` and `ζ_{ℚ(ω)}` `1/log` zero-free regions unconditional (`exists_Lchi3_zfr_log_width235`, `exists_zetaOmega_ne_zero_log_width235`).
2. **Orbit invariance** (`Phase235OrbitKummer`): twist invariance of `χ²`, exact `‖S_j‖²` sum, raw-normalized floor cancellation, orbit Pearson statistics twist-invariant.
3. **Good-height selection** (`Phase235HorizontalEdge`, tier C): `exists_good_height235` from `N(T) ≪ T log T`; the literal `HorizontalEdgeBound200` is refuted at any zero with `|Im| ≥ 3`, `Re ≥ 1/2` (conditional: zero existence is not formalized); `HorizontalEdgeBoundGoodHeight235` is the corrected named predicate.
4. **Corrected vertical L¹ ingredients** (`Phase235VerticalL1`, tier B): per-zero integrals, weighted-sum comparisons, Tonelli exchange, zero-sum constants for the corrected `σ₀ ∈ [1/2,1)` form of `VerticalLogDerivBound199` (final summation + Perron assembly open).
5. **`LogDerivBound177` ingredients** (`Phase235LogDeriv177`): polynomial upper bound on the BC strip, 3-4-1 lower bound at `1+δ`; the BC assembly and the separation discharge are NOT done (documented in the file header).

## Phase 219 Key Formalized Advances (BREAKTHROUGH)
1. **Unconditional sharp-width zero-free region:** `exists_sharpWidth173_unconditional219 : ∃ c₂>0, SharpWidth173 c₂` — ζ(s) ≠ 0 for |Im s|≥2, Re s ≥ 1 − c₂/log(|Im s|+2). The Phase 196/197 internals were O(log) (relaxed to log² only at the end), so the principal part at K·log and the third-slot bound both close; the Phase 185 assembly then gives the region.
2. **abc replaced:** minimal `PPowHyp219` (maxPrimeFac(4^p−k)>p shape) exactly equivalent to the needed consequence; terminal master rewired off `AbcPow10`; Bang cases k=0,±2^i,±4^a unconditional.
3. **SectorSplitHypFour** from HrAll+DeltaBasePosFour with the ∀-PIT argument discharged (AP mod 12 proved insufficient).
4. APDevSmall: empty primitive chars mod 2/2ℓ, BV level sum from BVChi166, grouped ψ, uniform endpoint deviation (graded hypothesis still needs an endpoint domination).

## Phase 182 Key Formalized Advances
1. **Exact N(T)**: zeroCount182 with Ξ↔ζ order transfer, N(T)≤C(T+2)log(T+2), monotone.
2. **−ζ'/ζ toolkit**: right-half bound proved; exact FE identity; digamma polynomial bound; left half named (LeftLogDerivHyp182, needs ‖1/ζ‖ on 0<Re≤1); factored circle argument principle + count bound; zero ISOLATION from LocalZeroCountHyp182; BC log-derivative lemma for zero-free functions.
3. **Lead miners** (research/wall1_leads/, 32 leads): APDevSmall assemblable if graded Abel lemma proved; ZeroPrincipalPart-only sharp route (L5b); Hadamard factorization the deep missing piece.

## Phase 180/181 Key Formalized Advances
1. **Mathlib inventory**: Jensen formula EXISTS (AnalyticOnNhd.circleAverage_log_norm, sum_divisor_le); canonicalFactor Blaschke exists; no Hadamard/order theory, no Rouché/argument principle, no N(T).
2. **Foundations**: classical Jensen zero-list forms, Blaschke machinery, entire Ξ extension (literal Ξ discontinuous at 0,1 corrected), symmetry, strip zero correspondence, global growth, rectangle argument principle.
3. **Zero count**: N(T) ≪ T log T via Mathlib Jensen inequality (sum_divisor_le at radii R/2R).

## Phase 179 Key Formalized Advances
1. **Λ Perron inversion complete**: perron_corrected179 (jump Λ(X)/2, error 200X(1+logX)²/T) via Phase173 kernel.
2. **Rectangle identity**: X^s/s·(−ζ'/ζ) pole removed, residue X, Cauchy–Goursat; norm assembly.
3. **psiRate_of_sharp179**: ψ-rate from ONLY SharpWidth173 + LogDerivBound177 + SmallLogDerivHyp178. Literal PerronRect not derived (δ>1/2 gap; jump absorbed). Remaining walls: sharp width/logDeriv (Hadamard), BDH averaging, terminal hyps.

## Phase 178 Key Formalized Advances
1. **psiRate_of_sharp178**: ψ-rate O(X/log²X) under LogDerivBound177 + SharpWidth173 + SmallLogDerivHyp178 + PerronRectHyp178 (named).
2. **Balance proved**: T=exp(η√logX), η=min(c'/4,1/2); vertical/horizontal/Perron terms ≤CX/log²X; residue X at s=1.
3. Perron-rectangle derivation open (Phase 179). No unconditional claim.

## Phase 177 Key Formalized Advances
1. **3-4-1 in −ζ'/ζ form** from the Λ Dirichlet series + trig positivity (unconditional).
2. **BC+Cauchy bound**: ‖f'‖≤8M/R on R/4-disc; sharp ZFR `c'/log` conditional on LogDerivBound177 + ZeroPrincipalPartHyp177 (Hadamard principal part).
3. **Obstruction quantified**: polynomial 1/ζ forces polynomial log-derivative loss (circular). Unconditional sharp width NOT reached. Phase 178: ψ-rate from sharp package. No unconditional claim.

## Phase 176 Key Formalized Advances
1. **Two-sided conversion completed**: |π(X;q,a)−X/(φlogX)| ≤ E/logX+E/log2+4X/log²X+11√X under PsiAPDevBound175 (1≤q, 2≤X), explicit constants.
2. **Technical blockers fixed**: explicit split-integral identity, funext syntactic gluing.
3. APDevSmall still needs ψ-rate + residual handling. Phase 177: sharp ZFR attempt. No unconditional claim.

## Phase 175 Key Formalized Advances
1. **Exact AP Abel identity**: π(X;q,a)=θ/logX+∫₂^X θ(⌊t⌋)/(tlog²t)dt (Mathlib sum_mul_eq_sub_integral_mul₁).
2. **Prime-power correction**: ψ=θ+ppCorr exactly, 0≤ppCorr≤√X·logX; ∫1/(tlog²t)≤1/log2.
3. Main two-sided conversion NOT completed (technical: integral additivity, instance gluing) — Phase 176. Per-level residuals ℓ-independent (X/log sum) so APDevSmall needs ψ-rate too. No unconditional claim.

## Phase 174 Key Formalized Advances
1. **G2 CLOSED (general q)**: exact induced-character ψ identity with prime-power correction; ≤ω(q)logX bound; grouping Σ_{χ mod q}=Σ_{d∣q}Σ^* lift; Σ#prim=φ(q).
2. **q=2ℓ**: grouped ψ(X;2ℓ,1) exact with ≤3logX correction.
3. **G3 assessment**: one-sided π≤√X+2ψ/logX insufficient; needs AP-aware prime-power error + two-sided conversion (Phase 175). No unconditional claim.

## Phase 173 Key Formalized Advances
1. **Contour obstruction proved** at β=5/8: ∀T, ψ-contour error ≥c·X(logX)^{2/5} (Perron T≫(logX)² vs vertical T≪(logX)^{8/5}) — route closed, rate not disproved.
2. **μ-transfer identity** ψ(X)=Σ_{e≤X}μ(e)·Σ_{m≤X/e}log m proved; Stirling insufficiency (log)^{5/3} documented.
3. **Sharp-width route documented only (not formalized)**: under a hypothetical `1−c/log` zero-free region + ζ'/ζ polylog the ψ-rate would follow. G1 open. Phase 174: G2 conductor grouping. No unconditional claim.

## Phase 172 Key Formalized Advances
1. **Decomposition**: KMNCharRemainder169 = APDev + KummerCharRemainder172 (named), assemblies at both split levels.
2. **Unconditional tail**: ℓ>√X/(logX)³ AP deviation ≤X/(logX)² eventually.
3. Small-ℓ blocked at G1 ψ-rate / G2 conductor grouping / G3 π↔ψ (named APDevSmallHyp172). Phase 173: G1. No unconditional claim.


## Phase 171 Key Formalized Advances
1. **Corrected terminal master (tier A)**: KMNCharRemainder169 + SignedEquidHypFour + AbcPow10 + finite side ⟹ (A k).Infinite; weak variant + k=6,10 corollaries.
2. **Coefficient audit**: UBAveragedHypFour ∀ε-form absorbs Phase 169's 5/2 — no adjustment needed.
3. Live package replaces dead SecondMoment/Original-AC routes; all three hyps open. Phase 172: KMN remainder decomposition.

## Phase 170 Key Formalized Advances
1. **¬AveragedChebotarevHypFour ∀k** under named ℓ3SplitLowerHyp170 (ℓ=3 term, discrepancy 41/900·X/logX).
2. **Mod-6 AP lower bound unconditional** via Mathlib PNT-AP (Nat.tendsto_card_prime_modEq...).
3. Cubic sums reduced to CubicCharSumSmall170 (k≠0); blocked: no cubic reciprocity/Chebotarev in Mathlib (finite-modulus impossibility proved). Phase 171: corrected terminal master. No discharge claimed.

## Phase 169 Key Formalized Advances
1. **CORRECTION**: Phase 134 AveragedChebotarev main term X/(ℓ²logX) incompatible with expansion mains X/(ℓ(ℓ−1)logX) (M4), X/(2ℓ(ℓ−1)logX) (Mk); corrected ∧ original impossible ∀k (ℓ=3 discrepancy).
2. **Expansion components**: order-2ℓ split indicator, summed identities, deviation bounds.
3. **Remainder assembly**: KMNCharRemainder169 ⟹ corrected ⟹ UBAveragedHypFour (5/2); remainder ⟹ ¬Original. Phase 170: unconditional ¬Original via ℓ=3. No discharge claimed.

## Phase 168 Key Formalized Advances
1. **CS-repair refuted**: corrected bound exceeds CS budget ×4 in good regime (every δ<1 budget fails); weak-signed masters proved conditional (any c>0 suffices downstream, none proved).
2. **Direct components**: first-moment conductor regrouping; blocker conductorCoeff168 ((d,A,q)-dependence) pinpointed.
3. Eventually-∀-good open (167 refutation conditional). Phase 169: AveragedChebotarev direct. No unconditional claim.

## Phase 167 Key Formalized Advances
1. **Scale obstruction proved**: SecondMomentHypFour false in good regime (bound factor 4 below Parseval diagonal; φ_p≥2 for p>5 unconditional).
2. **Exact expansion + corrected bound**: diag/off-diag split (off-diag ≥0); W_X≤PairsSum−main (C=1) — not a terminal substitute (barrier (C)).
3. **Correction**: Phase 141 terminal headline via SecondMoment vacuous in good regime; live route = Phase 124 strong master (SignedEquid). Phase 168: SignedEquid direct / CS repair analysis.

## Phase 166 Key Formalized Advances
1. **Weighted primitive means unconditional**: exact √(Q·logX) loss vs BV isolated; three-piece Vaughan split.
2. **Conditional BVChi**: under UniformVaughanPieceMeanHyp166 (BV-strength, packages TypeI₂/TypeII/coprime/cutoff gaps).
3. **Downstream verdict**: AveragedChebotarev NOT implied by BV (density mismatch: Kummer cut is Chebotarev itself; range; π-vs-ψ). Phase 167: SecondMoment attack. No unconditional claim.

## Phase 165 Key Formalized Advances
1. **Prime kernel + single-modulus means**: kernel φ−1/−1/0; Parseval (X+q)Σ|a|²; TypeI₁/bilinear/Vaughan-core bounds.
2. **Scale check**: hyp164 expected false by log factor (typical φXlogX at q²≈X); corrected hyp165Log (log¹) defined, conditional BT with √log loss under it.
3. Saving TypeI₂/TypeII absent (BV/BDH strength). Phase 166: BV averaged assembly. No unconditional claim.

## Phase 164 Key Formalized Advances
1. **Conditional prime-modulus BT**: under UniformPsiMeanHyp164, π(X;q,a)≤C′X/(φ(q)logX) (q²≤X, φlogX≤√X).
2. **Unconditional subranges**: √φ·√log loss isolated; totient-bounded BT.
3. Tier A blocked pinpointed: averaged→single extraction loss ≫X/φ; sieve majorant absent; composite absent. Phase 165: hyp164 discharge. No unconditional claim.

## Phase 163 Key Formalized Advances
1. **CORRECTION**: PerronHyp157 false ∀Cp (kernel jump 1/2 at n=N); Phase 162 Perron-only headline vacuous as stated — downstream must use corrected163.
2. **Corrected truncated Perron proved** (jump μ(N)/2, constant 100) via kernel rectangle bounds + μ Dirichlet series.
3. **Unconditional Mertens rate**: |M(N)|≤C·N/(logN)^{1/3} (N≥N0), no hypotheses. Uniform BT next (Phase 164).

## Phase 162 Key Formalized Advances
1. **Transfer for T≥T0**: c₁/CG compactness + explicit δ(T)→0 ⟹ ‖G‖≥c₁/2 rectangle bound (|Im|<2).
2. **Perron-only Mertens rate**: |M(N)|≤C·N/(logN)^{1/3} under PerronHyp157 only.
3. Remaining: PerronHyp157 discharge (Phase 163); uniform BT gate. No unconditional claim.

## Phase 161 Key Formalized Advances
1. **Polynomial-K_T assembly**: KT161 balance at T=(logN)^{4/3} gives rate under PerronHyp157 + SmallImInvBoundHyp160.
2. **Re≥1 small-Im discharge**: G-compactness on [1,2]×[-2,2].
3. Remaining: σ<1 small-|Im| transfer (Phase 162, T≥T0) + PerronHyp157. No unconditional claim.

## Phase 160 Key Formalized Advances
1. **3-4-1 strip lower bound**: ‖ζ‖⁴≥width³/(196608·log) on [1−width159,2], |t|≥2 (ε=1 favourable ratio, fourth-power forms).
2. **Polynomial 1/ζ bound discharged**: ZetaInvBoundHyp160 with exponent 15/32, A'=4, K=96000·Cd2³.
3. Remaining: |Im|<2 piece + PerronHyp157 for unconditional-except-Perron rate (Phase 161). No unconditional claim.

## Phase 159 Key Formalized Advances
1. **Contour balance at β=5/8**: T(N)=(logN)^{4/3} makes all error terms O(N/(logN)^{1/3}).
2. **Conditional Mertens rate**: |M(N)|≤C·N/(logN)^{1/3} (N≥N0) under ZetaInvBoundHyp159 + PerronHyp157.
3. Remaining named: strip 1/ζ bound (Phase 160 BC target), truncated Perron. No unconditional claim.

## Phase 158 Key Formalized Advances
1. **Exact 3/2 boundary + interpolation v2**: θ(σ)=(1−σ)/2 on [0,1] (1/8 on [3/4,1]).
2. **Derivative θ=5/32 + MV discharge v2**.
3. **ZFR v2 width β=5/8<1**: polynomial part |t|^{−5/8}; contour balance reopened (Phase 159). No Mertens rate yet.

## Phase 157 Key Formalized Advances
1. **Contour components**: Perron-integrand rectangle bounds; ZFR rectangle form at δ(T)≍T^{−5/4}polylog^{−1}.
2. **Conditional assembly**: Mertens bound under named ZetaInvBoundHyp157 + PerronHyp157 (Mathlib-absent).
3. **Proved obstruction**: contourErr≳N(logN)^{1/5} ∀T at width exponent 5/4 — no rate; Phase 158 targets β<1. No unconditional claim.

## Phase 156 Key Formalized Advances
1. **[0,1] interpolation**: ‖ζ‖≤C(|t|+2)^{1−σ}(4+log) on [0,1] (localized Hadamard for G, distinct Re=0/Re=1 boundaries).
2. **Derivative bound + MV discharge**: ‖ζ'‖≤Cd(|t|+3)^{5/16}(4+log) on [3/4,5/4] ⟹ MVBoundHyp D.
3. **Improved unconditional ZFR**: width ≍1/(|t|^{5/4}(log|t|)⁵) (vs Phase 153 |t|^{−24}log). Sharp width open. No unconditional Erdős claim.

## Phase 155 Key Formalized Advances
1. **Entire G + a priori bound**: G=riemannZeta₁, Re=1/Re=2 boundary bounds, poly-log strip bound on [1,2].
2. **Interpolation bound**: localized Hadamard (distinct constants) ⟹ ‖ζ‖≤C(4+log)^{2−σ} on [1,2], |Im|≥2.
3. ZFR width unchanged: MVBoundHyp needs [3/4,5/4] derivative bound (Phase 156). No unconditional Erdős claim.

## Phase 154 Key Formalized Advances
1. **Localized interpolation (tier C)**: Gaussian-damped Phragmén–Lindelöf lemma `norm_le_of_boundary_poly_gauss` (entire f, exp prior + poly boundary same exponent ⟹ strip poly bound).
2. No ZFR improvement: σ-dependent interpolation for (z−1)ζ(z) + unconditional a priori strip bound still missing.
3. Session hygiene: wrong-session message corrected, both provers stopped/confirmed idle, noncompiling appended section removed by lead before integration.

## Phase 153 Key Formalized Advances
1. **Eta infrastructure**: η defined, ‖η(s)‖≤10(1+‖s‖²) on Re>0 (double by-parts), η=(1−2^{1−s})ζ.
2. **Middle strip ζ bounds** on (0,1) via η + FE reflection; StripBoundHyp' discharged.
3. **Unconditional ZFR**: ζ≠0 for Re ≥ 1−1/(1536·log(|t|+2)·poly⁴) (|t|≥2). Sharp width open. No unconditional Erdős claim.

## Phase 152 Key Formalized Advances
1. **Γ decay sharp rate**: finite-shift product bound ⟹ ‖Γ(s)‖≤4e³(|Im|+2)⁴exp(−(π/2)|Im|) on 1/4≤Re≤2; Γ·cos poly bound.
2. ζ bound on −1≤Re≤0 via FE.
3. Remaining: middle-strip interpolation (localized PL), AveragedChebotarev, AbcPow10, SecondMoment. No unconditional claim.

## Phase 151 Key Formalized Advances
1. **Boundary fragments**: σ=0 reflection bound, strip [1,2] log bound, 3-4-1 product.
2. **Conditional ZFR**: StripBoundHyp ⟹ MVBoundHyp (Cauchy) ⟹ ZFR width 1/(393216·C⁴·log·(|t|+3)^{4θ}).
3. Sharp width blocked on Γ decay + localized three-lines (absent from Mathlib). No unconditional claim.

## Phase 150 Key Formalized Advances
1. **Search**: no PNT error term / quantitative WI / ZFR in Mathlib (documented).
2. **ζ bounds near Re=1**: partial-summation quantitative bounds incl. ‖ζ(1+it)‖≤4+log(|t|+2); fixed-prime ψ(AP) bound.
3. Remaining: strip bound + three-lines ZFR (151), contour shift, AveragedChebotarev, AbcPow10, SecondMoment. No unconditional claim.

## Phase 149 Key Formalized Advances
1. **Mertens M(x)=o(x)** via μ± Wiener–Ikehara (residue 3/π² cancellation).
2. **ε-form Type-II** corollary with honest ε·Q·logQ coefficient (sharper form not claimed).
3. Remaining: quantitative Mertens rate, BT assembly, AveragedChebotarev, AbcPow10, SecondMoment. No unconditional claim.

## Phase 148 Key Formalized Advances
1. **Double-expansion identity** + kernel closed form via Mertens sums (exact).
2. **Conditional assembly** proved; trivial Mertens bound loses ≈Q·logQ on MN term — loss localized to quantitative Mertens (absent from Mathlib).
3. Remaining: Mertens o(x)/rate, central Type-II sharp, AveragedChebotarev, AbcPow10, SecondMoment. No unconditional claim.

## Phase 147 Key Formalized Advances
1. **Parametric delta II**: DeltaBasePosFour (2^s·3) ∀s≥1 (uniform per parity; bases 5/18, 35/144).
2. HrAll ∀s (val-1 witness); averaged/terminal family capstones.
3. Remaining: AveragedChebotarev, AbcPow10, SecondMoment. Strategy change next (user direction). No unconditional claim.

## Phase 146 Key Formalized Advances
1. **Terminal family corollaries**: k=2·3^e (given HrAll) and e=2^s (unconditional finite side) in SecondMoment form.
2. Remaining: AveragedChebotarev, AbcPow10, SecondMoment. No unconditional claim.

## Phase 145 Key Formalized Advances
1. **Parametric delta**: DeltaBasePosFour (2·3^e) ∀e≥1 (uniform tables per parity; yB-split tail uniform).
2. HrAll for e=2^s (direct witness); averaged-form family capstones.
3. Remaining: AveragedChebotarev, AbcPow10, SecondMoment. No unconditional claim.

## Phase 144 Key Formalized Advances
1. **Φ_n(2)>n** for n≥3 non-prime-power ≠6 (expand identities; ≡1 mod n route refuted by counterexamples).
2. **Base-2 Bang complete**: primitive prime divisor of 2^n−1 ∀n≥3≠6. Zsigmondy complete all bases.
3. Remaining: AveragedChebotarev, AbcPow10, SecondMoment. No unconditional claim.

## Phase 143 Key Formalized Advances
1. **General Bang b≥3**: primitive prime divisor of b^n−1, sole exception (n=2, b+1 a 2-power).
2. Base 2 prime-power exponents done; (2,6) explicit exception documented.
3. Remaining: base-2 general n, AveragedChebotarev, AbcPow10, SecondMoment. No unconditional claim.

## Phase 142 Key Formalized Advances
1. **Squareness trick**: ord_q(4)∣(q−1)/2 ⟹ primitive divisors q≥2n+1, never n+1 (valuation 0).
2. **omegaFour eventually** for k=4^a, ALL a (subsumes Phase 139 even case; known-family caveat).
3. Remaining: AveragedChebotarev, AbcPow10 (general), SecondMoment. No unconditional claim.

## Phase 141 Key Formalized Advances
1. **Terminal master**: AveragedChebotarev + AbcPow10 + SecondMoment (+finite checks) ⟹ (A k).Infinite — weakest current package.
2. Strong variant + Pairs⇒SecondMoment implication; terminal corollaries at 6,10,162. False UniformSplit⇒Averaged implication not claimed.
3. Remaining: the three terminal hyps. No unconditional claim.

## Phase 140 Key Formalized Advances
1. **k=162 completed**: exact delta (base 13/72, full sum at yB=162), capstones in strong/weak/averaged forms.
2. Covered set now 138 values. Remaining: AveragedChebotarev, AbcPow10, SecondMoment/SignedEquid. No unconditional claim.

## Phase 139 Key Formalized Advances
1. **Bang base 4** formalized (primitive prime divisor of Φ_n(4), all n≥1; absent from Mathlib).
2. **omegaFour>0 eventually** unconditionally for k=4^a, a even (caveat: already-known 2^i family; odd a open).
3. Remaining: AveragedChebotarev, AbcPow10 (general), SecondMoment/SignedEquid. No unconditional claim.

## Phase 138 Key Formalized Advances
1. **Second-moment reduction**: `SecondMomentHypFour → SignedEquidHypFour` at exact CS strength (Parseval identity + quantified √N_X loss).
2. Sharp-sieve double-sum route blocked (no single-sequence regrouping); barrier lemmas proved.
3. Remaining: SecondMoment/SignedEquid, AveragedChebotarev, AbcPow10. No unconditional claim.

## Phase 137 Key Formalized Advances
1. **Gcd criterion**: `¬HrAll k ↔ ∃ odd prime q ∣ valGcd k`; pow-two gcd suffices (generalizes val∈{1,2}).
2. Instances: failures at 108/216/250/−54; **HrAll 162 holds** (valGcd=4, correction).
3. Remaining: DeltaBasePosFour general form, AveragedChebotarev, AbcPow10, SignedEquid. No unconditional claim.

## Phase 136 Key Formalized Advances
1. **Dyadic Type-II bound** in subrange Q²≤N (≤24·MN·Σ|α|²Σ|β|²) via sharp sieve + sup CS.
2. Central BV regime blocked (sup loses M vs Q² term; needs fourth-moment treatment) — documented.
3. Remaining: central Type-II/BT, averaged Chebotarev, AbcPow10, SignedEquid. No unconditional claim.

## Phase 135 Key Formalized Advances
1. **Vaughan identity** for Λ + sharp-sieve Λ mean value (96(X+Q²)X log X).
2. **Prime-modulus AP bound** with √φ(q) loss; uniform BT NOT proved (Type-II/BV missing, documented).
3. Remaining: Type-II estimates, averaged Chebotarev, AbcPow10, SignedEquid. No unconditional claim.

## Phase 134 Key Formalized Advances
1. **AveragedChebotarevHypFour** (Hooley form) named; proved to imply UBAveragedHypFour.
2. Master variant on AveragedChebotarev + AbcPow10 + SignedEquid (k=6,10 corollaries).
3. Remaining: AveragedChebotarev itself, BT uniform, AbcPow10, SignedEquid. No unconditional claim.

## Phase 133 Key Formalized Advances
1. **Signed Hilbert inequality**: Abel regularisation ⇒ circle cot (5/δ), line (6π/δ), circDisp (7π/δ) forms.
2. **Sharp large sieve**: `largeSieve_prim_sharp` C=8, no log — removes Phase 132 log loss.
3. Remaining: averaged Chebotarev/UBAveraged intermediate, BT, AbcPow10, SignedEquid. No unconditional claim.

## Phase 132 Key Formalized Advances
1. **Log-loss large sieve**: Farey/Hilbert absolute route ⇒ `largeSieve_prim_log` (C=3, (N+Q²)·log(Q+2)).
2. Sharp form blocked on signed Hilbert inequality (absent from Mathlib).
3. Remaining: signed Hilbert, BT, averaged Chebotarev, UBAveraged intermediate, AbcPow10, SignedEquid. No unconditional claim.

## Phase 130 Key Formalized Advances
1. **Gate G130 INCONCLUSIVE ×3**: k=6 ratio 0.000 (main<5), k=10/18 ratios 0.667/0.798 (main<5); ECM added zero completions at k=6,10.
2. Evidence only; SignedEquidHypFour unchanged/open. No unconditional claim.

## Phase 131 Key Formalized Advances
1. **Generalized Parseval** (corrected unit-class form) + diagonal corollary; **primitive orthogonality** summed over moduli (exact Möbius form) (131a).
2. **Large sieve weak form** (131b): (QN+Q²) coefficient; sharp absolute-constant form open.
3. Remaining: sharp large sieve, BT (132), averaged Chebotarev (133), SignedEquid, AbcPow10. No unconditional claim.

## Phase 129 Key Formalized Advances
1. **Cyclotomic bound**: ord_p(a)=d ⇒ p∣Φ_d(a); count ≤3φ(d) for a=4.
2. **Tail discharged**: summed tail over ℓ>√X·logX is o(π(X)) (`tailSum_badFour_le_eps`). Gate G129 passed.
3. Remaining: intermediate range in UBAveragedHypFour; AbcPow10; SignedEquid. No unconditional claim.

## Phase 128 Key Formalized Advances
1. **Split characterization**: M4/Mk splitting ⟺ `2ℓ∣p−1 ∧ a^{(p−1)/(2ℓ)}≡1` outside E4'/Ek' (both directions; orderOf + membership forms).
2. Gate G128 passed. Remaining: UniformSplitPlusOne/UBAveraged, AbcPow10, SignedEquid (all open). No unconditional claim.

## Phase 127 Key Formalized Advances
1. **Final audit PASS**: build 8986 jobs, 19590 declarations, 0 non-standard axioms, Statement untouched, capstones exactly conditional.
2. **Program stopped** (user decision). Unconditional content: degree formula, ideal counting/PIT, weakened conditional master. Erdős 479 OPEN on three named weak hypotheses.

## Phase 126 Key Formalized Advances
1. **Sieve scout**: pure Selberg/BT caps at X/(ℓ log X), one ℓ short; UBAveraged needs averaged Chebotarev (open).
2. **Construction scout**: T/adjoin/self-log provably stall; unconditional list remains {0,−1,±2^i}.
3. No Lean changes; three weak hypotheses unchanged/open. No unconditional claim.

## Phase 125 Key Formalized Advances
1. **Evidence**: exact ν/main ratios for SignedEquidHypFour at k=6 (0.000, small prefix) and k=10 (0.60–1.00); verdict INCONCLUSIVE both.
2. No Lean changes; all hypotheses unchanged/open. No unconditional claim.

## Phase 124 Key Formalized Advances
1. **Scouts**: UniformSplit full range beyond GRH-Chebotarev; HTAD not GRH-implied; Mathlib lacks all analytic inputs (Selberg framework only).
2. **Weakened master**: conclusions now from UniformSplitPlusOne (+1 form) + AbcPow10 + SignedEquid (one-sided) — strictly weaker than UniformSplit+abc+HTAD.
3. Remaining: the three weak hypotheses (all open). No unconditional claim.

## Phase 123 Key Formalized Advances
1. **Final batch**: master corollaries k=254,258,260,262,264,−94 (val-1 witnesses; exact δ-bases yB=|k|).
2. **Coverage**: one hundred thirty-seven k values in master form, each under UniformSplit+abc+HTAD.
3. **Pivot**: batch program closed (user direction). Remaining: uniform split bound, abc, HTADFour — sole targets now (Phase 124: hypothesis-attack scout). No unconditional claim.

## Phase 122 Key Formalized Advances
1. **Batch**: master corollaries k=242,244,246,248,252,−90 (val witnesses; exact δ-bases yB=|k|).
2. **Coverage**: one hundred thirty-one k values in master form, each under UniformSplit+abc+HTAD.
3. Remaining: uniform split bound, abc, HTADFour (Phase 123: batch 254,258,260,262,264,−94). No unconditional claim.

## Phase 121 Key Formalized Advances
1. **Batch**: master corollaries k=232,234,236,238,240,−86 (val-1 witnesses; exact δ-bases yB=|k|).
2. **Coverage**: one hundred twenty-five k values in master form, each under UniformSplit+abc+HTAD.
3. Remaining: uniform split bound, abc, HTADFour (Phase 122: batch 242,244,246,248,252,−90). No unconditional claim.

## Phase 120 Key Formalized Advances
1. **Batch**: master corollaries k=222,224,226,228,230,−82 (val-1 witnesses; exact δ-bases yB=|k|).
2. **Coverage**: one hundred nineteen k values in master form, each under UniformSplit+abc+HTAD.
3. Remaining: uniform split bound, abc, HTADFour (Phase 121: batch 232,234,236,238,240,−86). No unconditional claim.

## Phase 119 Key Formalized Advances
1. **Batch**: master corollaries k=208,210,212,214,220,−78 (val-1 witnesses; exact δ-bases yB=|k|; 210 256-pair base).
2. **Coverage**: one hundred thirteen k values in master form, each under UniformSplit+abc+HTAD.
3. Remaining: uniform split bound, abc, HTADFour (Phase 120: batch 222,224,226,228,230,−82). No unconditional claim.

## Phase 118 Key Formalized Advances
1. **Batch**: master corollaries k=198,200,202,204,206,−74 (val witnesses; exact δ-bases yB=|k|).
2. **Coverage**: one hundred seven k values in master form, each under UniformSplit+abc+HTAD.
3. Remaining: uniform split bound, abc, HTADFour (Phase 119: batch 208,210,212,214,220,−78). No unconditional claim.

## Phase 117 Key Formalized Advances
1. **Batch**: master corollaries k=188,190,192,194,196,−70 (val witnesses; exact δ-bases yB=|k|; 196 sqf=1 taken branch).
2. **Coverage**: one hundred one k values in master form, each under UniformSplit+abc+HTAD.
3. Remaining: uniform split bound, abc, HTADFour (Phase 118: batch 198,200,202,204,206,−74). No unconditional claim.

## Phase 116 Key Formalized Advances
1. **Batch**: master corollaries k=178,180,182,184,186,−66 (val-1 witnesses; exact δ-bases yB=|k|).
2. **Coverage**: ninety-five k values in master form, each under UniformSplit+abc+HTAD.
3. Remaining: uniform split bound, abc, HTADFour (Phase 117: batch 188,190,192,194,196,−70). No unconditional claim.

## Phase 115 Key Formalized Advances
1. **Batch**: master corollaries k=168,170,172,174,176,−62 (val-1 witnesses; exact δ-bases yB=|k|).
2. **Coverage**: eighty-nine k values in master form, each under UniformSplit+abc+HTAD.
3. Remaining: uniform split bound, abc, HTADFour (Phase 116: batch 178,180,182,184,186,−66). No unconditional claim.

## Phase 114 Key Formalized Advances
1. **Batch**: master corollaries k=156,158,160,164,166,−58 (val-1 witnesses; exact δ-bases yB=|k|).
2. **Coverage**: eighty-three k values in master form, each under UniformSplit+abc+HTAD.
3. Remaining: uniform split bound, abc, HTADFour (Phase 115: batch 168,170,172,174,176,−62). No unconditional claim.

## Phase 113 Key Formalized Advances
1. **Batch**: master corollaries k=146,148,150,152,154,−50 (val witnesses; exact δ-bases yB=|k|).
2. **Coverage**: seventy-seven k values in master form, each under UniformSplit+abc+HTAD.
3. Remaining: uniform split bound, abc, HTADFour (Phase 114: batch 156,158,160,164,166,−58). No unconditional claim.

## Phase 112 Key Formalized Advances
1. **Batch**: master corollaries k=134,136,138,140,144,−46 (val witnesses; exact δ-bases yB=|k|; 144 sqf=1 taken branch).
2. **Coverage**: seventy-one k values in master form, each under UniformSplit+abc+HTAD.
3. Remaining: uniform split bound, abc, HTADFour (Phase 113: batch 146,148,150,152,154,−50). No unconditional claim.

## Phase 111 Key Formalized Advances
1. **Batch**: master corollaries k=122,124,126,130,132,−42 (val-1 witnesses; exact δ-bases yB=|k|).
2. **Coverage**: sixty-five k values in master form, each under UniformSplit+abc+HTAD.
3. Remaining: uniform split bound, abc, HTADFour (Phase 112: batch 134,136,138,140,144,−46). No unconditional claim.

## Phase 110 Key Formalized Advances
1. **Batch**: master corollaries k=112,114,116,118,120,−38 (val-1 witnesses; exact δ-bases yB=|k|).
2. **Coverage**: fifty-nine k values in master form, each under UniformSplit+abc+HTAD.
3. Remaining: uniform split bound, abc, HTADFour (Phase 111: batch 122,124,126,130,132,−42). No unconditional claim.

## Phase 109 Key Formalized Advances
1. **Batch**: master corollaries k=102,104,106,110,−34 (val-1 witnesses; exact δ-bases yB=|k|; 102/110 64-pair bases).
2. **k=108 excluded**: HrAll 108 FALSE (v₃=3∉{1,2}; ¬HrAll scratch-verified) — odd-part p^e e≥3 paradigm.
3. **Coverage**: fifty-three k values. Remaining: uniform split bound, abc, HTADFour (Phase 110: batch 112,114,116,118,120,−38). No unconditional claim.

## Phase 108 Key Formalized Advances
1. **Batch**: master corollaries k=92,94,96,98,100,−30 (val witnesses; exact δ-bases yB=|k|; k=100 sqf=1 taken branch).
2. **Coverage**: forty-eight k values in master form, each under UniformSplit+abc+HTAD.
3. Remaining: uniform split bound, abc, HTADFour (Phase 109: batch 102,104,106,108,110,−34). No unconditional claim.

## Phase 107 Key Formalized Advances
1. **Batch**: master corollaries k=78,82,84,88,90,−26 (val witnesses; exact δ-bases yB=|k|).
2. **Coverage**: forty-two k values in master form, each under UniformSplit+abc+HTAD.
3. Remaining: uniform split bound, abc, HTADFour (Phase 108: batch 92,94,96,98,100,−30). No unconditional claim.

## Phase 106 Key Formalized Advances
1. **Batch**: master corollaries k=62,66,68,70,74,76 (val-1 witnesses; exact δ-bases yB=|k|; 66/70 64-pair bases).
2. **Coverage**: thirty-six k values in master form, each under UniformSplit+abc+HTAD.
3. Remaining: uniform split bound, abc, HTADFour (Phase 107: batch 78,82,84,88,90,−26). No unconditional claim.

## Phase 105 Key Formalized Advances
1. **Batch**: master corollaries k=56,58,60,−12,−18,−22 (val witnesses; exact δ-bases yB=|k|).
2. **Coverage**: thirty k values in master form, each under UniformSplit+abc+HTAD.
3. Remaining: uniform split bound, abc, HTADFour (Phase 106: batch 62,66,68,70,74,76). No unconditional claim.

## Phase 104 Key Formalized Advances
1. **Batch**: master corollaries k=42,44,46,48,50,52 (val witnesses; exact δ-bases yB=|k|; 42 {2,3,7} 64-pair base).
2. **Coverage**: twenty-four k values in master form, each under UniformSplit+abc+HTAD.
3. Remaining: uniform split bound, abc, HTADFour (Phase 105: batch 56,58,60,−12,−18,−22). No unconditional claim.

## Phase 103 Key Formalized Advances
1. **Batch**: master corollaries k=20,24,28,34,38,40 (val=1 witnesses; exact δ-bases yB=|k|).
2. **Coverage**: eighteen k values in master form, each under UniformSplit+abc+HTAD.
3. Remaining: uniform split bound, abc, HTADFour (Phase 104: batch 42,44,46,48,50,52). No unconditional claim.

## Phase 102 Key Formalized Advances
1. **Batch**: master corollaries k=12,14,22,26,−10,−14 (HrAll val=1 witnesses; exact δ-bases, Python cross-checked).
2. **Coverage**: twelve k values in master form, each under UniformSplit+abc+HTAD.
3. Remaining: uniform split bound, abc, HTADFour (Phase 103: batch 20,24,28,34,38,40). No unconditional claim.

## Phase 101 Key Formalized Advances
1. **Corollaries**: master instances k=18,36,−6,30 (Phase82 finite inputs).
2. **Coverage**: master form complete for k∈{−6,6,10,18,30,36}.
3. Remaining: uniform split bound, abc, HTADFour (Phase 102: more k). No unconditional claim.

## Phase 100 Key Formalized Advances
1. **Master theorem**: `A_infinite_of_uniformSplit_abc_HTAD` — general even k under HrAll+DeltaBasePosFour+UniformSplit+abc+HTAD ⟹ (A k).Infinite (all other links discharged).
2. **Corollaries**: k=6,10 instances with finite checks discharged.
3. Remaining: uniform split bound, abc, HTADFour (Phase 101: master corollaries k=18,36,−6,30). No unconditional claim.

## Phase 99 Key Formalized Advances
1. **Implication**: `uniformSplit_of_uniformPrimeIdealUpper` — π_K-form ⟹ split-form (good/bad ℓ levels; C' absorption).
2. **HTAD scout**: blocked — HTADFour minimal (AvgCharHypFour-equiv), absolute form false, per-prime GRH insufficient (Parseval), no Mathlib Chebotarev/sieve/BV/explicit formula.
3. Remaining: uniform split bound, abc, HTADFour. Phase 100: master reduction. No unconditional claim.

## Phase 98 Key Formalized Advances
1. **Shape correction**: `UniformSplitPrimeUpperHypFour` (split primes ≤ C·X/(ℓ²logX) uniform) replaces π_K-form (degree-swamped, documented heuristic).
2. **Reassembly**: `UBAveragedHypFour_of_uniformSplitPrimeUpperHypFour` + capstone variants k=6,10.
3. Remaining: uniform split bound itself (effective Chebotarev), abc, HTADFour. No unconditional claim.

## Phase 97 Key Formalized Advances
1. **Explicit conductors**: discrConductorM4/Mk (discriminant denominators, prime control via f′(x) norm).
2. **Exceptions discharged**: E4′≤2, Ek′≤2+ω(k) cards; `exceptionBoundHypFour'_proved` unconditional.
3. Remaining: corrected uniform split-prime bound (Phase 98; π_K form wrong-shaped), abc, HTAD. No unconditional claim.

## Phase 96 Key Formalized Advances
1. **Discr control**: primeFactors(discr M4)⊆{2,ℓ}, Mk⊆{2,ℓ}∪pf(k) (tower ramification + derivative-in-different core lemma).
2. **Decomposition**: E4/Ek ⊆ discr-primes ∪ conductor-norm primes; conditional discharge under ConductorPrimeDivisorsBound.
3. **Obstruction**: conductor spec scale-invariant (proved) — explicit conductor needed (Phase 97). No unconditional claim.

## Phase 95 Key Formalized Advances
1. **Subfield bridge**: M4/Mk Galois + degree ≥ℓ(ℓ−1) + one-step splitting lemmas outside explicit E4/Ek + bad-set bridges.
2. **Reduction**: `UBAveragedHypFour_of_uniform` from UniformPrimeIdealUpperHypFour + ExceptionBoundHypFour (both named OPEN).
3. Remaining: exception discharge (Phase 96), uniform prime-ideal bound, abc, HTAD. No unconditional claim.

## Phase 93 Key Formalized Advances
1. **Generic helper**: `A_infinite_of_UBAvg_abc_HTAD_of_sectorSplit` (SectorSplitHypFour ⟹ conditional infinitude).
2. **Batch**: HTAD capstones k=18,36,−6,30 — coverage k∈{−6,6,10,18,30,36}, each under UBavg+abc+HTAD.
3. Remaining: averaged UB (Phase 94 uniformity scout), abc, HTADFour. No unconditional claim.

## Phase 92 Key Formalized Advances
1. **Signed rewiring**: `A_six/ten_infinite_of_UBAvg_abc_HTAD` — err-route replaced by HTADFour (err=o(main) heuristically false, Phase91 scout).
2. **Obstruction lemma**: `sum_sector_errFour_ge_sqrt` (sector Parseval lower bound, machine-checked).
3. Remaining: averaged UB, abc, HTADFour (all open). No unconditional claim.

## Phase 90 Key Formalized Advances
1. **Counting proved**: `idealCountingHyp_proved` — IdealCountingHyp K (1−1/finrank) ∀K (sandwich+tube along Asymptotics skeleton).
2. **Capstones discharged**: `A_six/ten_infinite_of_UBAvg_abc` (counting hyp removed; UBavg+abc+err remain).
3. Remaining: averaged UB, abc, err IsLittleO (Phase 91 scout: err derivability). No unconditional claim.

## Phase 89 Key Formalized Advances
1. **Tube bound**: `normLeOne_frontier_tube_bound` — vol(frontier(t•normLeOne)+B) ≤ C·t^{d−1} (∀ bounded B; scaling + radial coneParam + grid tubes).
2. **Scaling**: frontier_smul_set + one-scale⟹t-form reduction (same constant).
3. Remaining: IdealCountingHyp assembly (Phase 90), averaged UB, abc. No unconditional claim.

## Phase 88 Key Formalized Advances
1. **Sandwich**: `zlat_abs_ncard_mul_covolume_sub_le` — |card·covolume − vol(S)| ≤ vol(frontier S + (F₀−F₀)) (upper/lower/difference, scaled forms).
2. **Namespace**: `ProofGen.Erdos479.Phase88` (audit entries prefixed accordingly).
3. Remaining: normLeOne frontier-tube bound (Phase 89), counting assembly (90), averaged UB, abc. No unconditional claim.

## Phase 86 Key Formalized Advances
1. **Residuals closed**: prim-root maximality (ramification), tower descent coeffPair86, |sqf|=2 impossibility.
2. **Final headline**: `finrank_KMN_eq_arithComplete_final` — degree formula fully arithmetic ∀m,n, no residuals/splits.
3. Remaining (analytic only): IdealCountingHyp(θ<1), averaged UB, abc, error. No unconditional claim.

## Phase 85 Key Formalized Advances
1. **General-j iff**: `exists_pow_two_pow_rat_iff_powTwoArith85` — 2^j-th powers ∀j (d=1 complete; d=−1 recursion + level-3 criterion).
2. **Uniform headline**: `finrank_KMN_eq_arithComplete_all` (d2arithAll, all s₂/m/n; regressions s₂≤3).
3. Remaining: level≥3 d=−1 residuals (Phase 86), counting estimate, averaged UB, abc. No unconditional claim.

## Phase 84 Key Formalized Advances
1. **Residual discharged**: `powThreeNegSq83_iff_false84` — never occurs at s₂=3 (descent ℚ(ζ_{4m})→ℚ(ζ_m) + (T-sq)).
2. **Complete s₂=3**: `exists_pow_eight_rat_iff_powThreeArith84`, `finrank_KMN_eq_arithComplete_general_s2three`.
3. Remaining: s₂≥4 criterion (Phase 85), counting estimate, averaged UB, abc. No unconditional claim.

## Phase 83 Key Formalized Advances
1. **2^j criteria**: fourth powers classified (all s₂); sqfRat∈{±1} obstruction j≥2; recursion Pow_{j+1}(b²)↔Pow_j(±b).
2. **s₂=3 orders**: ord₁ formula + ord₂rel via powThreeCond83; headline finrank_KMN_eq_arithComplete_general (regression to Phase73 at s₂≤2).
3. Remaining: powThreeNegSq83 subcase (Phase 84), s₂≥4, counting/UB/abc. No unconditional claim.

## Phase 82 Key Formalized Advances
1. **HrAll criterion**: `HrAll_of_val_mem` (odd prime divisor valuation 1|2 ⟹ HrAll).
2. **Capstone batch**: k=18,36,−6,30 finite δ-bases (exact, explorer-cross-checked) ⟹ conditional (A k).Infinite ×4.
3. Remaining: s₂≥3 arithmetic (Phase 83), counting estimate, averaged UB, abc. No unconditional claim.

## Phase 81 Key Formalized Advances
1. **Odd part general**: `finrank_step_odd_prime_pow` = q^(v_q(m)+v_q(n)), no squarefree (prime-power descent G6PP/DescentPP).
2. **Assembly**: `finrank_KMN_eq_general` — [K:ℚ]=φ(2l)·oddPart(m)·oddPart(n)·d₂ ∀m,n≠0; arithmetic d₂ for v₂≤2.
3. Remaining: s₂≥3 arithmetic 2-part (named sInf), counting estimate, averaged UB, abc. No unconditional claim.

## Phase 80 Key Formalized Advances
1. **Averaged UB**: `UBAveragedHypFour_of_UBPerPrimeHypFour` (pointwise ⟹ averaged, provably weaker).
2. **Rewiring**: `SectorDensityHypFour_of_SectorSplitHypFour_UBAvg`; capstones `A_six/ten_infinite_of_idealCountingHyp_UBAvg_abc`.
3. Remaining: counting estimate, averaged UB, abc (all GRH-strength/open); non-squarefree next. No unconditional claim.

## Phase 79 Key Formalized Advances
1. **Continuation reduced**: `ZetaKContinuationHyp_of_idealCountingHyp` (partial summation; remainder holomorphic Re>θ, no extra hyps).
2. **Single-estimate PIT**: `primeIdealTheoremHyp_of_idealCountingHyp` (+KMN form) — θ<1 counting error is the sole PIT-side wall (Mathlib θ=1 insufficient).
3. Remaining: IdealCountingHyp itself, UB (Phase 80 scoping), abc. No unconditional claim.

## Phase 78 Key Formalized Advances
1. **3-4-1**: `norm_dedekindZeta_product_ge_one` (termwise 2(1+cosθ)²≥0, Λ_K/log coefficients ≥0).
2. **Discharge**: `ZetaKNonvanishingHyp_of_continuation`; `primeIdealTheoremHyp_of_continuation` (PIT from continuation alone).
3. Remaining: continuation via ideal-counting error (Phase 79), UB, abc. No unconditional claim.

## Phase 77 Key Formalized Advances
1. **Conditional PIT**: `primeIdealTheoremHyp_of_continuation_nonvanishing` from ZetaKContinuationHyp + ZetaKNonvanishingHyp (both named OPEN).
2. **Unconditional Λ_K theory**: Chebyshev bound, `psiK_eq_sum_LambdaK`, log-derivative identity (`zetaKLogDerivHyp_proved`).
3. Remaining: nonvanishing from continuation (3-4-1, Phase 78), continuation itself, UB/abc. No unconditional claim.

## Phase 76 Key Formalized Advances
1. **Base checks**: `deltaBasePosFour_six` (637/2880), `deltaBasePosFour_ten` (105937/529200); `hrOne_six/ten`.
2. **Capstone**: `A_six_infinite_of_primeIdealTheoremHyp_UB_abc`, `A_ten_...` — (A k).Infinite for k=6,10 under ∀-PIT + UB + abc + error hyps (all named, all open).
3. Remaining: PIT assembly from continuation/nonvanishing (Phase 77), UB, abc. No unconditional infinitude; Erdős 479 open.

## Phase 75 Key Formalized Advances
1. **δ clause**: `sectorSplitHypFour_of_hrOne_deltaBasePosFour` — SectorSplitHypFour from HrOne + ∀-PIT + finite base positivity.
2. **d₂-invariance**: `d2InvAtPrime_of_not_dvd` (prime multiplication away from k); tail ∏L_q ≥ 1/2.
3. Remaining: DeltaBasePosFour for concrete k (Phase 76, k=6), UB, PIT. No infinitude; G1–G4 not achieved.

## Phase 74 Key Formalized Advances
1. **Density assembly**: `sectorDensityUniform_of_forall_primeIdealTheoremHyp_KMN` — ∀-PIT ⟹ SectorSplitDensityFour (clauses 1–2).
2. **Bridge**: `exists_abs_levelCountFour_sub_split_card_le` (finite exceptional primes); uniformity via Finset.eventually_all.
3. Remaining: δ-positivity (Phase 75), intermediate UB, PIT. No infinitude; G1–G4 not achieved.

## Phase 73 Key Formalized Advances
1. **Arithmetic complete**: `finrank_KMN_eq_arithComplete` — `d₂` arithmetic in all parity cases, no residuals (squarefree, `hr`).
2. **Case table**: (0,1) w/o hkdvd, (1,0) swapped, (1,1) quartic pair; Dep₂ evaluations via (T-4)(ii)+(T-sq).
3. Remaining: SectorSplitHypFour assembly (Phase 74), δ-positivity (75), PIT. No infinitude; G1–G4 not achieved.

## Phase 72 Key Formalized Advances
1. **Dep₁ decided**: Galois obstruction (`false_of_pow_four_mem_cycloAdj_of_sqfInt_ne_pm_one`); `dep1_iff_dep1Arith_undecided`.
2. **Single-valued d₂**: `finrank_KMN_eq_arith_dep1Arith_uncond` — degree formula fully arithmetic (squarefree, `hr`).
3. Remaining: conditional infinitude under PIT (Phase 73 chain), PIT itself, non-squarefree steps. No infinitude; G1–G4 not achieved.

## Phase 71 Key Formalized Advances
1. **(T-sq) unconditional**: `exists_sq_fcyc_iff_natAbs_quadDisc_sqfInt_dvd_uncond` (Gauss sums + discr formula + ramification; D4 by `ℚ(ζ_{4m})=ℚ(ζ_m)(i)` descent).
2. **Arithmetic headline**: `finrank_KMN_eq_arith_uncond` — closed form with disc-divisibility tests; ±1/±2 decided.
3. Remaining: quartic `Dep₁` test (√√k ∈ Fcyc, Phase 72); PIT. No infinitude; G1–G4 not achieved.

## Phase 70 Key Formalized Advances
1. **Closed form**: `finrank_KMN_eq_twoPart_closed` — `[K_{m,n}:ℚ] = φ(2l)·l_odd·gcd_odd·d₂closed` (squarefree, `hr`); `s=1` unconditional.
2. **Descent at 2**: `exists_pow_four_eq_of_mem_adjoin_sq` (eigenvalue descent), `finrank_adjoin_pair_sq`, `finrank_adjoin_pair_four`.
3. Remaining: (T-sq)/D4 arithmetic evaluation of Fcyc square tests + `Dep₁` quartic test (Phase 71); PIT. No infinitude; G1–G4 not achieved.

## Phase 69 Key Formalized Advances
1. **Odd assembly**: `finrank_fcyc_KMN_eq_d2_mul_odd_prod` — `[K_{m,n}:Fcyc] = d₂ · ∏_{odd q∣l} q^(1+[q∣gcd])` (squarefree, hypothesis `hr`).
2. **Arithmetic identity**: `prod_odd_primeFactors_erase_two_eq` — odd product `= oddPart(l)·oddPart(gcd)`; Bézout `gcd_two_mul_lcm_exponents_eq_one`; `d₂ ∣ 2^(2s)`.
3. Remaining: G7–G8 2-part closed form for `d₂`, full closed form, PIT. No infinitude; G1–G4 not achieved.

## Phase 68 Key Formalized Advances
1. **Independence helper**: `finrank_adjoin_pair_prime_eq_sq` — descent contrapositive gives step-2 degree `q`.
2. **Step degree**: `finrank_step_odd_prime` — `q^(1+[q∣gcd(m,n)])` per odd prime `q∣l`.
3. Remaining: odd product assembly, 2-part (G7–G8). No infinitude; G1–G4 not achieved.

## Phase 67 Key Formalized Advances
1. **Valuations of `4`**: `v₂(4)=2`, `v_r(4)=0` odd `r`.
2. **Power criteria**: `4^e`/`k^e` are `q`-th powers iff `q∣e` (odd `q`, given `r₀∣pk` hypothesis).
3. **Dependence forces**: `dvd_of_depends_k_four`, `dvd_of_depends_four_k`.
4. Remaining: odd product assembly, 2-part (G7–G8). No infinitude; G1–G4 not achieved.

## Phase 66 Key Formalized Advances
1. **Nat root**: `exists_pow_eq_of_forall_prime_dvd_factorization` — `q`-divisible factorization ⟹ `q`-th power.
2. **Rational criterion**: `exists_pow_rat_iff_forall_dvd` — `q ∣ padicValRat` at all primes (odd `q`).
3. **G6 descents**: `exists_pow_cyclotomic_iff`, `depends_cyclotomic_iff` over `ℚ(ζ_N)`.
4. Remaining: odd product formula, 2-part (G7–G8). No infinitude; G1–G4 not achieved.

## Phase 65 Key Formalized Advances
1. **Symmetry**: `depends_symm` — dependence is symmetric in `Fˣ/(Fˣ)^q`.
2. **Prime order**: `finrank_adjoin_prime_pow_order` — single-step degree `∈{1,q}`.
3. **Assembly**: `finrank_adjoin_pair_prime` — `[F⟮α,β⟯:F] ∈ {1,q,q²}` by dependence pattern.
4. Remaining: odd evaluation over `Fcyc`, 2-part (G7–G8). No infinitude; G1–G4 not achieved.

## Phase 64 Key Formalized Advances
1. **Descent**: `exists_pow_eq_mul_pow_of_mem_adjoin` — `a₂` a `q`-th power in `F⟮α⟯` (`[F⟮α⟯:F]=q`) ⟹ `a₂ = c^q·a₁^i` in `F`.
2. **Proof**: `σ(α)=ζq·α` via `PowerBasis.lift`; `σ(y)=ζq^i·y`; basis-coefficient comparison forces `y = c·α^i`.
3. Remaining: pairing assembly, odd evaluation, 2-part (G7–G8). No infinitude; G1–G4 not achieved.

## Phase 63 Key Formalized Advances
1. **Bézout compositum**: `adjoin_pair_eq_sup_pow` — `F⟮α,β⟯ = ⨆ᵢ F⟮α^(eᵢ),β^(eᵢ)⟯` when `∑uᵢeᵢ=1`.
2. **Coprime product**: `finrank_sup_finset_eq_prod` + `finrank_adjoin_pair_eq_prod` — `[F⟮α,β⟯:F] = ∏dᵢ`.
3. Remaining: pairing count (G5 proper), 2-part (G7–G8). No infinitude; G1–G4 not achieved.

## Phase 62 Key Formalized Advances
1. **G6 odd injectivity**: `exists_pow_eq_of_cyclotomic` — `q`-th powers in `ℚ(ζ_N)` (`q` odd prime `∣N`) descend to `ℚ`.
2. **Proof**: `[ℚ(x):ℚ]=q` (minpoly degree + `sInf` order), abelian-Galois normality ⟹ `ζq∈ℚ(x)`, contradiction `q-1∣q`.
3. Remaining: G5 pairing, G7–G8 2-part, closed form. No infinitude; G1–G4 not achieved.

## Phase 61 Key Formalized Advances
1. **Lemma D1**: `finrank_adjoin_radical` — `[F⟮α⟯:F] = min{t>0 : ∃x∈F, x^N=a^t}` for `α^N=a`, `η∈F` primitive.
2. **Key steps**: `α^deg ∈ F` via split-minpoly `coeff₀=±∏roots`; `a^t=x^N ⟺ α^t∈F` via root-of-unity adjustment.
3. Remaining: G5 pairing, G6 injectivity, G7–G8 2-part, closed form. No infinitude; G1–G4 not achieved.

## Phase 60 Key Formalized Advances
1. **Splitting characterization**: `splitCompletely_KMN_iff_level` — `splitCompletely (K_{m,n}) p ↔ levelPred m n k p` outside finite exceptions (fixed conductor norms `dα, dβ`, discriminant).
2. **Assembly**: Lemma R ×2 through `ℚ ⊆ Fcyc ⊆ Fα ⊆ K_{m,n}` + cyclotomic step + residue glue + `ℤ/p` criterion + discriminant control.
3. **Tower chains**: `tower_inertiaDeg_eq_one`, `tower_ramificationIdx_eq_one` over the three-step tower.
4. Remaining: degree closed form (G4–G8), PIT (continuation — deepest blocker). No infinitude; G1–G4 not achieved.

## Phase 59 Key Formalized Advances
1. **`orderOf` glue**: `orderOf_zmod_eq_one_iff` — `orderOf (p : ZMod N) = 1 ↔ N ∣ p-1`.
2. **Cyclotomic step**: `forall_ramificationInertia_fcyc_iff` — `e=f=1` at all primes over `p` in `𝓞Fcyc` iff `2l ∣ p-1`.
3. **Tower packaging**: `inertiaDeg/ramificationIdx_eq_one_and_eq_one_of_tower`.
4. Remaining: tower assembly to `splitCompletely ⟺ Level`, degree closed form (G4–G8). No infinitude; G1–G4 not achieved.

## Phase 58 Key Formalized Advances
1. **`Fα` tower**: `Falpha = Fcyc(α)` inside `K_{m,n}`, `alphaFa`, NumberField instances for `Fcyc`/`Falpha`.
2. **Integral generators + power laws**: `alphaO ∈ 𝓞Fα` with `α^(2m)=4` (`alphaO_pow`), `betaO ∈ 𝓞K_{m,n}` with `β^(2n)=k` (`betaO_pow`).
3. **Primitive generation**: `adjoin_alphaFa_eq_top`, `adjoin_betaK_eq_top` — both Lemma R steps fully instantiated.
4. Remaining: cyclotomic step, tower assembly, degree closed form (G4–G8). No infinitude; G1–G4 not achieved.

## Phase 57 Key Formalized Advances
1. **C1 ⟹ conductor comap**: `exists_mem_comap_conductor` — nonzero `d` in `(conductor 𝓞F x).comap`.
2. **Coprimality criterion**: `conductor_sup_eq_top_of_mem_not_mem` — `d ∉ 𝔓` ⟹ comap `⊔ 𝔓 = ⊤`.
3. **Norm bound**: `dvd_norm_natAbs_of_mem_liesOver` — `d ∈ 𝔓` over `p` ⟹ `p ∣ |Norm(d)|`; combined `exists_conductor_bound`.
4. Remaining: `K_{m,n}` splitting assembly, degree closed form (G4–G8). No infinitude; G1–G4 not achieved.

## Phase 56 Key Formalized Advances
1. **Relativized `f`/`e` formulas**: `inertiaDeg_span_aeval_eq_natDegree`, `ramificationIdx_span_aeval_eq_multiplicity` over `R = 𝓞F` (double-quotient equiv `quotSpanFactorEquiv`).
2. **Factor criterion + root step**: `forall_eq_one_iff_forall_factors`, `forall_factors_eq_one_iff_exists_root` (separability + `X_pow_sub_C_eq_prod`).
3. **Lemma R (`lemmaR`)**: `α^N = a`, conductor coprime to `𝔓`, `p∤N`, `N∣p-1`, `f(𝔓/ℤ)=1` ⟹ `(∀𝔭∣𝔓, e=f=1) ↔ ā` is an `N`-th power in `𝓞F/𝔓`.
4. Remaining: `K_{m,n}` splitting assembly, degree closed form (G4–G8). No infinitude; G1–G4 not achieved.

## Phase 55 Key Formalized Advances
1. **ℤ/p power criterion + primitive roots**: `exists_pow_zmod_iff`, `exists_primitive_root_zmod` in `ZMod p` for `N ∣ p-1`.
2. **Residue-field glue**: `quotientEquivZModOfInertiaDegEqOne` — inertia degree 1 prime over `p` has residue field `𝓞F/𝔓 ≃+* ℤ/p`.
3. **Lemma C1 (conductor denominators)**: `exists_denom_ringOfIntegers` + `exists_conductor_denom` — nonzero `d ∈ 𝓞F` with `d·𝓞E ⊆ 𝓞F[x]` for primitive generator `x`.
4. Remaining: Lemma R (relative Kummer–Dedekind), splitting characterization, degree closed form (G4–G8). No infinitude; G1–G4 not achieved.

## Phase 54 Key Formalized Advances
1. **`K_{m,n}` constructed** (ℂ-adjoin route (a), Phase 46 S1): explicit exp/log generators with root power laws and integrality; `numberField_KMN`.
2. **Internal cyclotomic packaging**: `Fcyc = ℚ⟮ζK⟯ ⊆ K_{m,n}`, `IsCyclotomicExtension {2l} ℚ Fcyc`, `finrank = φ(2l)`, tower formula `finrank_KMN_eq`.
3. **Galois**: radical splitting lemma + `isGalois_of_splits` ⟹ `IsGalois ℚ (KMN m n k)` — Phase 45 isolation inputs complete except PIT.
4. Remaining: splitting characterization (relative Kummer–Dedekind Lemma R + conductor C1), degree closed form (G4–G8). No infinitude; G1–G4 not achieved.

## Phase 53 Key Formalized Advances
1. **Support lemma**: prime factors of norm-`p^e` ideals lie over `p` with `N𝔭=p^{inertiaDeg}`.
2. **Counting equiv** `idealEquivExp`: ideals of norm `p^e` ↔ exponent functions of weighted degree `e`; `idealCount_prime_pow`.
3. **Pi-type geometric HasSum** by Finset induction (manual insert equiv; no Mathlib pi-HasSum lemma exists).
4. **Local factor identity** `localFactor_eq` and **global prime-ideal Euler product** `dedekindZeta_eq_eulerProduct_primeIdeals` (sigma-fiber tprod + sigma≃height-one equiv via `primeBelow`).
5. Continuation/nonvanishing/PIT remain open (Phase 44 roadmap (ii)); no infinitude; G1–G4 not achieved.

## Phase 52 Key Formalized Advances
1. **Higher-B1 ECM campaign** (360 curves, B1≤3×10⁶, 1891s) on 9 unresolved cofactors (348–923 bits): exactly 2 qualifying adjoin primes found.
2. **Both continuations kernel-verified** (`Phase52Adjoin`): 55619730959085420534∈A82, 32360547675460201794930∈A94. 206 repo witnesses total.
3. **Successors terminate rigorously within bound**: L=46817955352765505 (k=82) and L=579938130384591430 (k=94), both >10⁸ ⇒ zero candidates ≤10⁸.
4. No infinitude; G1–G4 not achieved. Adjoin continuation total: 8 single steps at 94 stop points (Phases 49–52).

## Phase 51 Key Formalized Advances
1. **Montgomery ECM implemented** in pure Python (XZ ladder validated 300/300 vs affine arithmetic; Suyama curves; stage-1 to B1=10⁶).
2. **No qualifying adjoin prime found** at any of 12 remaining stop points (cofactors 118–9492 bits; 717s wall).
3. **`k=98` chain provably terminates**: `2^207−98` fully factored (kernel-verified identity in `Phase51Factor`); neither extra prime qualifies.
4. `k=34, n=9570`: ECM found only non-qualifying factor 64077552887. Unresolved cofactors 348–9492 bits remain (undetermined). No infinitude; G1–G4 not achieved.

## Phase 50 Key Formalized Advances
1. **Pollard factoring** (batched Brent, 19s/10 workers) of the 10 remaining ≤600-bit cofactors of `2^n−k` at Phase 49 stop points.
2. **5 qualifying adjoin primes `>10⁸`** found (`k=-26`, `k=-10`, `k=-34`×3); all five single-step continuations kernel-verified (`Phase50Adjoin`). 204 repo witnesses total.
3. **Sequential adjoins fail**: all 6 orders for the k=-34 triple fail at step 2; combined products fail too.
4. Unresolved cofactors 118–584 bits remain (Pollard caps; ECM not available in env). No infinitude; G1–G4 not achieved.

## Phase 49 Key Formalized Advances
1. **Per-prime search to 10⁸** at all 94 Phase 48 stop points: exactly 1 continuation (`k=98`, p=27196313).
2. **Primorial extraction** (`2^n−k`, factors ≤10⁸ removed, cofactor primality): 2 cofactor-prime continuations (`k=37` P=27207473390891278569211521; `k=22` p=104715393121); other cofactors composite >10⁸ (undetermined beyond).
3. **Next stops terminate within bound**: k=37/k=22 successors have L>10⁸ (zero candidates ≤10⁸, rigorous); k=98 successor none ≤10⁸.
4. **3 continuations kernel-verified** (`Phase49Adjoin`) via `adjoin_coprime_of_dvd` (no primality needed). 202 repo witnesses total. No infinitude; G1–G4 not achieved.

## Phase 48 Key Formalized Advances
1. **Stale processes killed**: 10 orphaned Python workers (27k-38k CPU-s each) terminated; verified none remaining.
2. **T_k iteration refuted**: tested all census seeds n≤20,000 — works only at tiny seeds/fixed points; k=37 orbit explained by single-prime cofactor.
3. **Adjoin chains bounded**: 137 step-1 adjoins (p≤1.1×10^6, condition L|p-1); longest chains 3 steps; all stop within bound (larger primes not excluded).
4. **Direct-decide ceiling located**: pass at n=16,297,953, fail at 17,009,517 (≈2^21-byte kernel cap); band extended beyond S2's 6,611,474.
5. **+110 witnesses** (`Phase48Seeds`): 199 repo witnesses total. No infinitude found; G1–G4 not achieved.

## Phase 47 Key Formalized Advances
1. **Direct census (S1)**: 87 k scanned exhaustively to NMAX ≥ 20,000,000; 746 hits, all re-verified + factored; validation sets fully recovered.
2. **51 new kernel-verified witnesses** (`Phase47Seeds`): self-log pair route; one per newly covered k (47 values) plus 3763/1803962∈A12, 1010∈A14, 2951∈A20.
3. **Structured large-exponent proof**: 2817889∈A(-62) via ZMod 41 exponent reduction (ord=20).
4. **Exclusions honored**: already-formalized hits for k=5,11,21 (and earlier seeds) not re-claimed.
5. **Honest outcome**: no G1–G4 milestone; infinitude remains open for all k.
6. **Follow-up (S2 integrated)**: verification-route audit delivered; 38 large witnesses (`n ≤ 6,611,474`) formalized by direct kernel `decide` — 89 Phase 47 witnesses total, 60 values of `k` covered.

## Phase 46 Key Formalized Advances
1. **Ideal-count multiplicativity proved**: a(mn)=a(m)a(n) coprime via unique-factorization Equiv splitting by primes below.
2. **Summability Re s>1**: partial summation vs Mathlib ideal-counting asymptotics.
3. **Rational Euler product proved**: dedekindZeta_eq_eulerProduct via Mathlib EulerProduct API.
4. **K_{m,n} audited (S1)**: ℂ-adjoin construction scratch-verified; splitting characterization = cyclotomic Mathlib + relative Kummer–Dedekind lemma (one new lemma); conductor exceptions.
5. **Honest outcome**: no G1–G4 milestone; local factors/continuation/PIT remain.

## Phase 45 Key Formalized Advances
1. **Isolation theorem proved**: PIT(K) + IsGalois ℚ K ⟹ split density 1/[K:ℚ] (tendsto_split_density).
2. **Decomposition bound**: |ψ_K − n·θ_split| ≤ (2n√x+n|D|)·log x via fiber trichotomy (split/ramified/nonsplit), Galois f-uniformity essential.
3. **Numerics**: E/(√x log x) ≤ 0.42 decreasing; densities within 0.5% (S2).
4. **Honest outcome**: no G1–G4 milestone; PIT(K_{m,n}) remains open (ζ_K continuation infrastructure).

## Phase 44 Key Formalized Advances
1. **ψ_K foundations proved**: primeIdealsLe (⊥ excluded), psiK/psiK1, PIT hypothesis isolated.
2. **Elementary bounds**: card bound, prime-power tail ≤(log₂x)ψ_K(√x), ψ_K≤2x under PIT.
3. **ζ_K route BLOCKED at continuation (S1)**: Mathlib has only real-axis residue; no Euler product/continuation/nonvanishing/error terms. Multi-phase gap itemized.
4. **Isolation needs Galois (S3)**: non-Galois counterexample Q(∛2); inertiaDeg API inventoried, scratch pieces compiled for Phase 45.
5. **Honest outcome**: no G1–G4 milestone; SectorSplitHypFour NOT discharged.

## Phase 43 Key Formalized Advances
1. **Exact FinPass identity proved**: FinPass(X)=Σ±levelCount(rad,rad) over powersets (finite, no tail), via radCondEquiv.
2. **FinPassHyp eliminated**: replaced by SectorSplitHypFour (complete-splitting densities c_{m,n}=1/[K_{m,n}:Q]>0 uniform + δ(y₁)≥δ uniform); derivation in Lean.
3. **S1 corrections**: K_{m,n} nonabelian metabelian (identity-class density via ζ_K prime ideal theorem suffices); δ(y₀)≥δ∞/2 ∀y₀; k=−30 δ∞=0.182786 (Phase 40 value corrected).
4. **Honest outcome**: no G1–G4 milestone; split densities open (Dedekind-zeta infrastructure absent from Mathlib).

## Phase 42 Key Formalized Advances
1. **LargeTailHypFour proved unconditional** (k∉{1,−1}): elementary divisor counting, ω(N)≤log₂N, small-order bound ≪Y².
2. **UB weakened**: SectorUBHypFour' (FinPass + intermediate per-prime UB only) ⟹ sector density (large tail discharged).
3. **Exceptions sharp**: k=±1 have positive-density large bad sets (census ratios 0.28/0.12 rising); a^d≠1 hypothesis necessary (S3 counterexamples).
4. **Honest outcome**: no G1–G4 milestone; first UB input eliminated — remaining are finite Chebotarev main term + intermediate UB.

## Phase 41 Key Formalized Advances
1. **Möbius identity proved (unconditional)**: sectorCard = Σμ(m)μ(n)·levelCountFour; per-element indicator lemma.
2. **FinPass route formalized**: finPass_card_le decomposition; Σ1/ℓ²≤1/y₀; SectorUBHypFour ⟹ SectorDensityHypFour ⟹ Σ_{P_k}1/p→∞ (all derivations in Lean).
3. **TailAbs route refuted (S1)**: multiplicity countermodel — absolute tail not implied by per-ℓ UB; FinPass avoids multiplicity.
4. **Boundary map updated**: Phases 31–40 (routes 17–26) appended to Phase 30 survey with 13-hypothesis strength table.
5. **Honest outcome**: no G1–G4 milestone; UB remains open (averaged Chebotarev, intermediate ℓ; Mathlib lacks Chebotarev density).

## Phase 40 Key Formalized Advances
1. **j=2 sector formalized**: sectorTwoFour/sectorLeFour (admissible with 2·d_p=p−1), SectorDensityHypFour.
2. **Chain proved**: sector density ⟹ DensityHypFour ⟹ Σ_{P_k}1/p→∞ ⟹ divMain→∞ / divisor hits (with DivEquid).
3. **Honest outcome**: no G1–G4 milestone; sector density open (Hooley unconditionality audit pending). Sector is 75–89% of P_k empirically.

## Phase 39 Key Formalized Advances
1. **DensityHyp formalized**: positive lower density of admissible primes P_k (cumulative form).
2. **Derivation proved**: DensityHyp ⟹ Σ_{P_k}1/p→∞ (geometric blocks R>16/c, PNT bounds, harmonic divergence; no AP uniformity needed).
3. **Corollaries**: Density ⟹ divMain→∞ (Phase 38 chain) and divisor-hit existence with DivEquid.
4. **Honest outcome**: no G1–G4 milestone; DensityHyp is GRH-Chebotarev-strength (Hooley fixed-index route; fixed-d sectors finite). Empirical ratios stable ≥0.19.

## Phase 38 Key Formalized Advances
1. **DivEquidHyp formalized**: all-squarefree divisor hits with ω′-main term divMain (Σ2^{ω'}/φ).
2. **divMain divergence proved**: from eventual ω≥1 + Σ1/p→∞ (per-term 2^{ω'}/φ ≥ 2/p).
3. **Hit existence proved conditional**: DivEquid ⟹ arbitrarily large admissible p with divisor hit (no A(k) claim without sharpness).
4. **Honest outcome**: no G1–G4 milestone; divisor equidistribution is HT-AD-strength.

## Phase 37 Key Formalized Advances
1. **Sharp filter formalized**: CompositeSharp exact criterion (no Squarefree req), mem_A_of_sharpCompHit via Phase 11.
2. **Inclusion proved**: Carmichael hits ⊆ sharp hits (compositeSharp_of_squarefree_carmichael).
3. **SharpCompSupplyHyp + infinitude chain** (even k) formalized.
4. **Honest outcome**: no G1–G4 milestone; sharp census pending (whether any composite hits exist beyond prime hits).

## Phase 36 Key Formalized Advances
1. **Composite supply formalized**: compHitDivsFour (Korselt divisors, >=3 prime factors forced), mem_A_of_compHit via Phase 13 criterion.
2. **Infinitude conditional proved**: CompSupplyHypFour (even k) ⟹ solutionSet infinite.
3. **Honest outcome**: no G1–G4 milestone; divisor-class equidistribution is HT-AD-strength (audits pending).

## Phase 35 Key Formalized Advances
1. **Filter characterization proved**: top filter = {2·ord=p−1 ∧ X<4·ord} (brute-force verified, S1).
2. **UTCHyp1 formalized** both tracks; UTCHyp1 ⟹ UTCHyp ⟹ TopBlockHyp (equivalence, no weakening).
3. **Top CS bound proved**: ‖top‖² ≤ N_top·Σ_{top}pairs (√N loss in t_p=1 regime).
4. **Honest outcome**: no G1–G4 milestone; uniform Chebotarev blocked at every θ (exact budget ≍X^{5/2}).

## Phase 34 Key Formalized Advances
1. **t_p=1 characterization proved**: top block ord>X/4 forces 2·ord=p−1 (injective moduli).
2. **Top character-sum identity + UTCHyp** formalized both tracks; UTCHyp ⟹ TopBlockHyp proved.
3. **Uniform Chebotarev BLOCKED at every θ** (S1 exact budget: error/main≍X^{2θ−1/2}, summed ≍X^{5/2}≫main).
4. **Honest outcome**: no G1–G4 milestone; UTCHyp≡TopBlockHyp remains open analytic input.

## Phase 33 Key Formalized Advances
1. **Adjoin iteration formalized**: seed + adjoinability ⟹ infinite both forms; k=27 corollary.
2. **Chains dead at step 1** (S1 computed): all 12 seeds, 0 admissible primes ≤10^7 (k^p congruence obstruction).
3. **Interval attack blocked** (S3): effective-Chebotarev uniformity, error/main→∞ ∀θ>0.
4. **Honest outcome**: no G1–G4 milestone; outside-HD′ mechanism refuted at searched seeds.

## Phase 32 Key Formalized Advances
1. **Moving split formalized**: small/top sums at threshold X/4, split identities both tracks.
2. **CS bound proved**: ‖small‖² ≤ card·Σ_{small}pairs; SmallMovingBoundHyp named — heuristic-false by ~3×10⁶ (S3).
3. **TopBlockHyp formalized**: plausible truncated (TopSum/Main −0.004…−0.002, ν_top=0; bias caveat 77–328×); singleton regime (S1).
4. **Honest outcome**: no G1–G4 milestone; CS route dead, top block needs per-p equidistribution mod d_p≍p/2.

## Phase 30 Key Formalized Advances
1. **Boundary map** (730 lines, citations verified): 16 refuted routes with formalized obstructions.
2. **Free small part proved**: ord≤Y forces p≤4^Y (resp. 2^Y) — finite, bounded, o(Main).
3. **Fixed-Y equivalence proved**: LargeOrdHyp(Y) ⟺ HT-AD given Main→∞ (vacuous restructuring, machine-checked).
4. **Signed⇏HT-AD countermodel proved** (sequence level). Split attack blocked at both parts quantitatively (S2).

## Phase 29 Key Formalized Advances
1. **Q-side identity** (`AvgCharDoubleSum*_eq_QSide`): fiberwise rearrangement + per-pair orthogonality, both tracks.
2. **QSHyp equivalence** (`QSHyp*_iff_HTAD*`) + complete chains.
3. **Direct attack blocked** (S1): e_q>X singleton fibres, dual modulus >X; A2 full-modulus obstruction.
4. **Outside-HD′ hunts negative** (S3): pools max 3 no growth; self-log verified 0–2/k (bottleneck a_p∣4^p−k).

## Phase 28 Key Formalized Advances
1. **BMRespHyp formalized** (both tracks): fixed-modulus periodic coefficients β(q)=f(q mod M).
2. **Hierarchy proved**: BMHyp ⟹ BMRespHyp(M) ⟹ HT-AD (specialization).
3. **Calibration**: BMHyp heuristic-false (uniform phases); BMResp plausible conditional on gcd-bias vanishing; HT-AD weakest/open.
4. **Honest outcome**: no G1–G4 milestone; strength ladder complete with proved implications.

## Phase 27 Key Formalized Advances
1. **BMHyp formalized** (`BMHypFour/Two`): uniform bounded-β bilinear first-moment hypothesis over admLe primes.
2. **Derivation** `HTAD*_of_BMHyp*` by β≡1 specialization (identities proved); complete BM chains both tracks.
3. **k=6 census exhausted**: exactly 1 seed (6611474, Lean alias) — seed scarcity universal (−3:6, 36:2, 27:1, 6:1).
4. **Honest outcome**: no G1–G4 milestone; BMHyp stronger than HT-AD and heuristically doubtful (uniformity breaks the LS analogy).

## Phase 26 Key Formalized Advances
1. **Parseval identities** (`parseval_sum_norm_sq_*`, erased forms) extracted and proved both tracks.
2. **LSQHyp formalized** (`OffDiag*`, `LSQHyp*`): plausibly true (S1/S2: OffDiag/Main→0 Poisson; truncated ratios declining, one collision total at k=36).
3. **Insufficiency proved**: CS barrier `‖AvgCharSum‖² ≤ N_X·PairsSum` in Lean; ν≡0 countermodel (OffDiag=0, ΣD=−Main) at class-count level (S1/S3).
4. **Honest outcome**: no G1–G4 milestone; second-moment route closed — first-moment cancellation (HT-AD) remains the exact gap.

## Phase 25 Key Formalized Advances
1. **MV double-sum form** (`MVHyp*_iff_AvgCharHyp*`): HT-AD ≡ AvgCharHyp ≡ MVHyp (repackaging, honestly labeled).
2. **Complete MV chains** both tracks.
3. **k=27 census exhausted**: exactly 1 pair seed (174934013, Lean) + prime 5.
4. **Honest outcome**: no G1–G4 milestone; annealed inputs unchanged in substance.

## Phase 24 Key Formalized Advances
1. **AvgChar equivalence** (`HTAD*_iff_AvgCharHyp*`): HT-AD is exactly first-moment averaged character cancellation; strictly weaker input than err=o.
2. **Per-prime identities** extracted (`nu*_sub_mainTerm*_eq`) + summed identities.
3. **k=36 census exhausted**: exactly 2 certified seeds (1738, 21338), both formalized in Lean.
4. **Honest outcome**: no G1–G4 milestone; AvgCharHyp/HT-AD remains open (equivalence is repackaging, S3).

## Phase 23 Key Formalized Advances
1. **HT-AD formalized** (`HTADFour/Two`): νSum−Main=o(Main) ⟹ signed at any δ<1; err=o(main) ⟹ HT-AD (two-sided orthogonality extracted).
2. **Complete HT-AD chains** both tracks + k=−3 conditional corollaries.
3. **Six certified A(−3) seeds in Lean**: 5, 917, 3223, 62911, 329129, 395819 — complete census in box p≤10⁶, q≤10⁷ (S1).
4. **Honest outcome**: no G1–G4 milestone; HT-AD/abc/divergence open; finite seeds ≠ infinitude.

## Phase 22 Key Formalized Advances
1. **Signed hypothesis named** (`SignedEquidHypFour/Two` in `Phase22SignedEquid.lean`): eventually `νSum ≥ (1/2)·main`.
2. **Complete signed chains** (both tracks): abc/ω₂ + `Σ1/p` divergence + signed ⟹ `(solutionSet k).Infinite`.
3. **Honest outcome**: no G1–G4 milestone; signed equidistribution (Chebotarev-strength), abc, reciprocal divergence remain open.

## Phase 21 Key Formalized Advances
1. **Per-prime error barrier** (`errFour_le_totient_mul_mainTermFour`): `err ≤ (φ(d_p)−1)·main`, sharp at ω=1 — the half bound is irreducibly averaged.
2. **Complete conditional chains** (both tracks): abc/eω₂ + `Σ1/p` divergence + `err=o(main)` ⟹ `(solutionSet k).Infinite`.
3. **Commit** `eef260a`: Phases 9–20 (+ Phase 21 Lean). Large regenerable JSONs excluded; Conjecture 84 files untouched.
4. **Honest outcome**: no G1–G4 milestone; abc, reciprocal divergence, error little-o remain open.

## Phase 20 Key Formalized Advances
1. **RPow bridge** (`abcConjecture_imp_abcPow10`, `omegaFour_pos_eventually_of_abcConjecture`): the full abc conjecture (rpow form) implies `AbcPow10`, hence eventual non-smoothness at base 4 — in Lean, from the named conjecture.
2. **Base-2 obstruction** (`no_primorial_constant_for_base_two`): the primorial+abc route provably cannot port to base 2 (needs `(11/10)c < log 2`, forcing `c < 1`, contradicting PNT). Base 4 is minimal.
3. **Reciprocal reduction** (`inv_le_invTotientFour/Two`, `tendsto_sumInvTotient*_of_tendsto_sumInvPrime*`): `Σ_{P_k} 1/p = ∞` implies `Σ 1/φ(d_p) = ∞` in both tracks; chained in `tendsto_mainFour_of_abcConjecture_of_tendsto_sumInvPrimeFour`.
4. **Honest outcome**: no G1–G4 milestone; abc, reciprocal-prime divergence, and the HD′ error clause remain open.

## Phase 19 Key Formalized Advances
1. **Conditional ABC bridge** (`omegaFour_pos_eventually_of_abcPow10` in `Phase19ABC.lean`): assuming `AbcPow10` (abc at ε = 1/10, integer-power form — a hypothesis, not a theorem), every fixed `k ≠ 0` has `0 < omegaFour k p` for all large admissible `p`.
2. **PNT primorial bound** (`exists_primorial_le_exp`): eventual `(primorial p : ℝ) ≤ exp((6/5)p)` from `Nat.tendsto_log_primorial_div_atTop`.
3. **Radical wrappers** (`radical_four_pow`, `radical_le_primorial_of_smooth`) over `UniqueFactorizationMonoid.radical`.
4. **Honest outcome**: no G1–G4 milestone; `AbcPow10`, reciprocal-totient divergence, and the HD′ error clause remain open. The rpow bridge from full abc is paper-only.
- `ProofGen/Erdos479/Statement.lean`: Untouched (`0` bytes diff).
- Forbidden markers: zero code occurrences across `ProofGen/Erdos479/*.lean`.

## Phase 17 Key Formalized Advances
1. **Redundancy lemma** (`not_dvd_ordFour_of_gt`, `not_dvd_ordTwo_of_gt`): for admissible `p`, every `q > p` automatically satisfies `q ∤ d_p`, so the reduced-count filter is redundant on that range.
2. **Smoothness reformulation** (`omegaFour_eq_zero_iff_smooth`, `omegaTwo_eq_zero_iff_smooth`): `ω(p) = 0` iff `4^p − k` (resp. `2^p − k`) is `p`-smooth. Computationally exactly one smooth admissible case occurs up to `p ≤ 500000` (`k=10, p=3`), and a rigorous lower bound for `Main` grows log-log-like to `X = 10^6`.
3. **Dichotomy packaging** (`mainTerm*_le_err*_of_nu*_eq_zero`, `bounded_main*_of_bounded_hits`): bounded hits + half-error ⟹ bounded main sum; hence the divergence clause of `HDPrimeHalf` is necessary for unbounded hits under the error clause.
4. **Computational verdict**: across 72,002 admissible primes (`p ≤ 500000`, seven even `k`), exactly one smooth case occurs (`k=10, p=3`).
5. **Honest outcome**: no G1–G4 milestone; the supply bottleneck is unchanged.

## Key Reports
- [PHASE20_FINAL_REPORT.md](../research/phase20/PHASE20_FINAL_REPORT.md)
- [PHASE20_VERIFICATION_REPORT.md](../research/phase20/PHASE20_VERIFICATION_REPORT.md)
- [PHASE19_FINAL_REPORT.md](../research/phase19/PHASE19_FINAL_REPORT.md)
- [PHASE19_VERIFICATION_REPORT.md](../research/phase19/PHASE19_VERIFICATION_REPORT.md)
- [PHASE19_ABC_PROOF.md](../research/phase19/PHASE19_ABC_PROOF.md)
- [PHASE18_FINAL_REPORT.md](../research/phase18/PHASE18_FINAL_REPORT.md)
- [PHASE17_BASELINE_AUDIT.md](../research/phase17/PHASE17_BASELINE_AUDIT.md)
- [PHASE17_RECURSION_LEDGER.md](../research/phase17/PHASE17_RECURSION_LEDGER.md)
- [PHASE15_BASELINE_AUDIT.md](../research/phase15/PHASE15_BASELINE_AUDIT.md)
- [PHASE15_RECURSION_LEDGER.md](../research/phase15/PHASE15_RECURSION_LEDGER.md)
- [PHASE15_HD_BRIDGE_DESIGN.md](../research/phase15/PHASE15_HD_BRIDGE_DESIGN.md)
- [PHASE14_FINAL_REPORT.md](../research/phase14/PHASE14_FINAL_REPORT.md)
- [PHASE14_VERIFICATION_REPORT.md](../research/phase14/PHASE14_VERIFICATION_REPORT.md)
- [PHASE14_COHERENT_POOL.md](../research/phase14/PHASE14_COHERENT_POOL.md)
- [PHASE14_RECURSION_LEDGER.md](../research/phase14/PHASE14_RECURSION_LEDGER.md)
- [PHASE11_FINAL_REPORT.md](../research/phase11/PHASE11_FINAL_REPORT.md)
- [PHASE11_VERIFICATION_REPORT.md](../research/phase11/PHASE11_VERIFICATION_REPORT.md)
- [PHASE11_SELFLOG_DESCENT.md](../research/phase11/PHASE11_SELFLOG_DESCENT.md)
- [PHASE11_AVERAGE_SUPPLY.md](../research/phase11/PHASE11_AVERAGE_SUPPLY.md)
- [PHASE10_FINAL_REPORT.md](../research/phase10/PHASE10_FINAL_REPORT.md)
- [PHASE10_VERIFICATION_REPORT.md](../research/phase10/PHASE10_VERIFICATION_REPORT.md)
- [PHASE10_BASELINE_AUDIT.md](../research/phase10/PHASE10_BASELINE_AUDIT.md)
- [PHASE10_NOVELTY_AUDIT.md](../research/phase10/PHASE10_NOVELTY_AUDIT.md)
- [PHASE10_REFEREE_REVIEWS.md](../research/phase10/PHASE10_REFEREE_REVIEWS.md)
- [PHASE10_UNRESOLVED_OBLIGATIONS.md](../research/phase10/PHASE10_UNRESOLVED_OBLIGATIONS.md)
- *(This Key Reports list is the Phase-10-era index and is retained for provenance. The complete, current index for all phases 1–271 is [`../reports/README.md`](../reports/README.md); per-phase records are under `../research/phase<N>/`.)*
