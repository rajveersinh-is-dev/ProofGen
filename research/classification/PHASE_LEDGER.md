# ProofGen Phase Ledger — Discovery / Difficulty Classification (Phases 1–234)

Repo: `C:\Users\davea\OneDrive\Desktop\ProofGen`, branch `erdos-479-phase9`.
Convention: **Discovery class 1–5** (1 = honestly worthy of its own paper, 5 = minor glue) and
**Problem difficulty 1–5** (1 = easiest, 5 = most difficult), per `AGENTS.md`.
Difficulty is that of the problem the phase attacked, not of the phase's execution.
Unless stated otherwise every phase is conditional and Erdős 479 remains OPEN.

| Phase | Main result (one line) | Class | Difficulty | Justification |
|---|---|---|---|---|
| 1 | Lean foundation for Erdős 479: exact statement preservation, resolved families `{0,−1,±2^i}`, universal non-triviality, first support/cofactor barriers | 3 | 4 | Foundational formalization of known families and elementary barriers; no new `k` solved. |
| 2 | Complete `ω_o≤1` classification (`A_le_one_infinite_iff`), Aurifeuillean `ω_o=2` families, two-prime growth barrier, exact multi-prime adjoining | 2 | 4 | A full classification of bounded odd support plus genuinely new infinite families. |
| 3 | Fermat-power two-prime families, multi-prime adjoining iff for arbitrary odd composites, four sharp cyclotomic/order obstructions, exact conditional reduction | 2 | 4 | Substantial structural characterization of adjoining plus sharp barriers. |
| 4 | Weakened reductions audited, `T₃` refuted, strengthened cyclotomic/linear/geometric barriers, `{3,6}` exclusions, LTE transfers | 3 | 3 | Repairs and strengthens reductions; no new `k` solved. |
| 5 | Reduction audit removes a tautology (`H_multi_pair ≡` infinitude), replaces it with `H_alt ∨ H_analytic ∨ ExpFamAP`; exact order-power cap; lifting dichotomy | 2 | 4 | Removes circularity and proves a genuine conditional reduction plus new order/lifting theorems. |
| 6 | Lifting dichotomy collapses: `ord_{n_odd}(k) = outsideOrderIndex(n)`, hence `A(k)` infinite ↔ outside-order index unbounded | 2 | 4 | Sharp structural equivalence converting the conjecture into an unboundedness statement. |
| 7 | Unbounded-lift track: sharp order transfers (`mod 6 = 5` chains, even `k`), prime-power gap families, anti-circularity audit | 2 | 4 | Further genuine transfer theorems tightening the conditional graph. |
| 8 | Sharp transfer graph, seed obstructions, outside-`HD′` mechanisms isolated; no fixed-`k` seed | 3 | 4 | Substantial transfer graph but no seed found. |
| 9 | Reciprocal-prime construction: exact discrete-log iff, `admissibleFourPrimes_infinite_iff`, new witnesses `k=6,9,10,12,27,−29`, transfer rigidity | 2 | 4 | Genuine iff for admissible prime supply plus exact discrete-log criterion. |
| 10 | Prime-supply escape; exact squarefree anchored-network and neutral-rest cycle characterizations of `A`-membership (with counterexamples) | 3 | 4 | Characterizations with sharp counterexamples; no fixed `k` solved. |
| 11 | Divisor-spectrum supply and self-log descent; average-supply audit | 3 | 4 | Useful supply criteria, no new infinitude. |
| 12 | Recursive-frontier map; kernel-checked structural theorems; G1–G4 not reached | 3 | 3 | Map of the frontier rather than a new theorem family. |
| 13 | Factorized-target criteria and obstructions; G0 repair completed after red-team | 3 | 3 | Criteria and obstructions; no new `k`. |
| 14 | Coherent-pool criteria/obstructions and decisive negative computational evidence | 3 | 3 | Kernel-checked criteria but negative outcome overall. |
| 15 | Odd-track supply dictionary, nested-order adjoining criterion, fully formalized averaged bridge with sole input `HDPrimeHalf` | 2 | 4 | Complete dictionary and a full conditional bridge is a real reduction. |
| 16 | Base-2 completion: admissible infinitude and averaged bridge; `HDPrimeHalfTwo` isolated as single input | 2 | 4 | Complete base-2 track. |
| 17 | Smoothness dichotomy: `ω(p)=0` iff `4^p−k` is `p`-smooth; rigorous `Main` lower bound; one smooth case up to `5·10⁵` | 2 | 3 | Exact reformulation plus a computational verdict. |
| 18 | Divergence clause packaged into eventual non-smoothness + reciprocal-totient divergence (both tracks); base-2 smoothness data | 3 | 3 | Packaging of existing inputs into named forms. |
| 19 | `AbcPow10 ⇒` eventual non-smoothness, kernel-checked (conditional on abc) | 3 | 5 | Formal conditional bridge; the attacked problem (abc) is at the top of the scale. |
| 20 | Full abc `⇒ AbcPow10` rpow bridge; base-2 primorial route proved impossible; reciprocal-totient reduced to reciprocal-prime divergence | 2 | 5 | Genuine conditional reductions around abc including a sharp impossibility. |
| 21 | Per-prime error barrier `err ≤ (φ(d_p)−1)·main` (sharp at `ω=1`); complete conditional chains in base 4; Phases 9–20 committed | 2 | 5 | Proves the exact per-prime barrier and assembles the full conditional package. |
| 22 | `SignedEquidHypFour` named; complete signed chains (`abc/ω₂ + Σ1/p +` signed ⇒ infinitude); signed red team | 2 | 5 | Names the sharp sufficient condition and completes both chains. |
| 23 | HT-AD formalized with complete chains; six certified `A(−3)` seeds (complete census in box) | 2 | 5 | Exact averaged hypothesis plus full chain; seeds certified. |
| 24 | HT-AD ≡ averaged first-moment character-sum hypothesis; `k=36` census exhausted (2 seeds) | 2 | 5 | Equivalence pinpoints the analytic content exactly. |
| 25 | Mean-value double-sum form `MVHyp ≡` HT-AD; `k=27` census (1 pair seed) | 3 | 5 | Repackaging equivalence, honestly labelled. |
| 26 | LSQ second-moment layer formalized; Parseval + Cauchy–Schwarz barrier; LSQ cannot imply HT-AD | 3 | 5 | Proves insufficiency of the second-moment route with a countermodel. |
| 27 | Bilinear first-moment `BMHyp`; HT-AD derived by specialization; `k=6` census | 3 | 5 | Stronger hypothesis honestly labelled, with a derivation. |
| 28 | Periodic `BMRespHyp`; strength ladder `BMHyp ⇒ BMResp ⇒ HT-AD` | 3 | 5 | Calibrated ladder of implications. |
| 29 | Q-side double-count identity for HT-AD; direct attack blocked at singleton fibres; outside-`HD′` mechanisms absent | 3 | 5 | Proved identity plus a precise obstruction. |
| 30 | Boundary map of 16 refuted routes; free small part; fixed-`Y` equivalence; signed `⇏` HT-AD countermodel | 3 | 5 | Consolidation with rigorous obstructions and a countermodel. |
| 31 | Dyadic uniformity isolated: partition identity, per-`d` finiteness, HT-AD from a uniform dyadic rate; rate heuristic-false at top | 3 | 5 | Isolates the smallest unresolved sub-statement. |
| 32 | Moving split with CS-optimal small part; `TopBlockHyp`; CS route shown dead by ~`3×10⁶` | 3 | 5 | Quantitative refutation of a natural route. |
| 33 | Adjoin-iteration mechanism formalized; chains dead at step 1 for all seeds; short-interval attack blocked | 3 | 5 | Rigorous in-range refutation of the outside-`HD′` route. |
| 34 | `t_p=1` characterization; top character-sum identity; `UTCHyp`; uniform Chebotarev insufficient at every `θ` | 3 | 5 | Exact error budget refutes the natural uniformity at every truncation. |
| 35 | Top `t_p=1` regime isolated; `UTCHyp1` formalized; top CS bound | 3 | 5 | Exact filter characterization and barrier. |
| 36 | Composite Carmichael-divisor supply; conditional infinitude chain | 3 | 5 | Alternative supply route with named open input. |
| 37 | Sharp composite filter; Carmichael hits ⊆ sharp hits; sharp supply chain | 3 | 5 | Relaxation formalized; census pending. |
| 38 | Divisor-class first moment: `divMain` divergence and `DivEquid ⇒` hit existence | 3 | 5 | Genuine derivation but equidistribution is HT-AD-strength. |
| 39 | Density of admissible primes `⇒ Σ1/p=∞` fully derived in Lean; `DensityHyp` is GRH–Chebotarev strength | 2 | 5 | Real implication proved; the hard open input is exactly isolated. |
| 40 | `j=2` sector density chain; sector carries 75–89% of `P_k` empirically | 3 | 5 | Isolates the dominant sector; density still open. |
| 41 | Unconditional double-Möbius identity for the sector count; absolute-tail route refuted; `FinPass` route formalized | 3 | 5 | Genuine identity plus a multiplicity obstruction. |
| 42 | `LargeTailHypFour` proved unconditionally for `k∉{1,−1}`: first UB input eliminated | 2 | 4 | A real unconditional elimination of one input. |
| 43 | Exact `FinPass` powerset identity; `FinPassHyp` eliminated in favour of `SectorSplitHypFour`; `K_{m,n}` structure corrected (nonabelian metabelian) | 2 | 5 | Structural reduction of a GRH-strength input. |
| 44 | `ψ_K` foundations and elementary bounds; `ζ_K` continuation blocked by Mathlib-gap audit; Galois needed for isolation | 3 | 4 | Solid foundations plus a documented blocker. |
| 45 | Isolation theorem: PIT + Galois ⇒ completely split density `1/[K:ℚ]`; decomposition bound via fiber trichotomy | 2 | 4 | Genuine density theorem conditional on PIT. |
| 46 | Rational Euler product for `ζ_K` proved; `K_{m,n}` ℂ-adjoin construction scoped | 2 | 4 | Real analytic infrastructure plus scoping. |
| 47 | Direct census: 89 new kernel-verified seed witnesses (51 pair + 38 direct decide), 60 values of `k` covered | 4 | 2 | Witness batch; no mechanism or infinitude. |
| 48 | `T_k` orbit and prime-adjoin mechanisms refuted in range; direct-decide ceiling located; 110 more witnesses | 4 | 3 | Computational refutation of candidate mechanisms plus witnesses. |
| 49–52 | Adjoin-continuation campaign beyond `10⁸`: eight single-step continuations kernel-verified, all chains terminate within bound (Pollard/ECM factorizations) | 4 | 3 | Sustained computation with rigorous termination, but no infinitude. |
| 53 | Prime-ideal Euler product `ζ_K(s)=∏'_{𝔭}(1−N𝔭^{−s})^{−1}` for `Re s>1` proved | 2 | 4 | Genuine analytic infrastructure absent from Mathlib. |
| 54 | `K_{m,n}` constructed (ℂ-adjoin), internal cyclotomic subfield packaged, `IsGalois ℚ K_{m,n}` proved | 2 | 4 | Core construction and Galois theorem. |
| 55 | Lemma C1 (conductor denominators), `ℤ/p` power criterion, primitive roots, residue-field glue proved | 3 | 4 | Kummer ingredients, individually standard but substantial. |
| 56 | Relative Kummer–Dedekind Lemma R proved over `𝓞_F` | 2 | 4 | Key structural lemma (G1) discharged. |
| 57 | Conductor-exception bound (G2 bridge): outside `Norm(d)` primes Lemma R applies | 3 | 4 | Bookkeeping bridge with a clean norm bound. |
| 58 | `F_α` tower inside `K_{m,n}`; integral generators with exact power laws; primitive generation at both steps | 3 | 4 | Assembly infrastructure, no headline. |
| 59 | Cyclotomic step: all primes over `p` have `e=f=1` iff `2l ∣ p−1`; tower `e`/`f` packaging | 3 | 4 | Standard cyclotomic step formalized. |
| 60 | Splitting characterization: `splitCompletely (K_{m,n}) p ↔ levelPred p` outside finite exceptions | 1 | 4 | Complete structural characterization of the splitting law of the project's central field. |
| 61 | Lemma D1: `[F⟮α⟯:F] = min{t>0 : a^t ∈ F^N}` (order in `F*/F*^N`) | 2 | 4 | Foundational degree lemma. |
| 62 | G6 odd injectivity: `q`-th powers in `ℚ(ζ_N)` descend to `ℚ` for odd `q ∣ N` | 2 | 4 | Clean structural theorem. |
| 63 | Bézout compositum and coprime finrank product (G5 infrastructure) | 3 | 4 | Infrastructure for the pairing count. |
| 64 | G5 descent: dependence over `F(α)` forces `a₂ = c^q a₁^i` in `F` | 2 | 4 | Hard direction of the pairing count. |
| 65 | Prime-case pairing assembly: `[F⟮α,β⟯:F] ∈ {1,q,q²}` by dependence pattern | 2 | 4 | Assembly of D1+descent+symmetry. |
| 66 | Odd evaluation bridge: `q`-th powers in `F_cyc` reduce to `padicValRat` at all primes | 3 | 3 | Technical bridge. |
| 67 | Odd evaluation over `ℚ`: power and dependence criteria for `4^e`, `k^e` | 3 | 3 | Technical valuation work. |
| 68 | Odd prime step degree `q^(1+[q∣gcd])` | 3 | 4 | Case analysis with squarefree arithmetic. |
| 69 | Odd product assembly: `[K:F_cyc] = d₂·oddPart(l)·oddPart(gcd)` | 2 | 4 | Real assembly theorem under `hr`. |
| 70 | Two-part closed form `d₂closed`; descent at the prime 2 | 2 | 4 | Closes the `d₂` factor in an if-formula. |
| 71 | `(T-sq)` proved unconditionally (Gauss sums + ramification + D4 descent); arithmetic headline | 2 | 4 | Unconditional evaluation of a named square test. |
| 72 | Quartic `Dep₁` decided by Galois obstruction; single-valued `d₂` in the decided regime | 2 | 4 | Sharp obstruction settles a residual predicate. |
| 73 | Arithmetic `d₂` complete in all parity cases (`finrank_KMN_eq_arithComplete`) | 2 | 4 | Completes the case table. |
| 74 | Sector density assembly under `∀`-PIT | 2 | 4 | Bridges KMN split density to the sector count. |
| 75 | `δ`-positivity modulo finite `DeltaBasePosFour`; `d₂` invariance at primes away from `k` | 2 | 4 | Reduces a clause to a finite check. |
| 76 | Conditional capstones `(A 6).Infinite`, `(A 10).Infinite` under four named hypotheses; exact base checks | 2 | 5 | Concrete capstones on the main conjecture, fully conditional. |
| 77 | Conditional PIT via Wiener–Ikehara; `Λ_K` theory and log-derivative identity proved | 2 | 4 | Real analytic structure, standard ingredients. |
| 78 | Nonvanishing from continuation via 3-4-1; PIT from continuation alone | 2 | 4 | Clean reduction to continuation. |
| 79 | Continuation from quantitative ideal counting; single-hypothesis PIT | 2 | 4 | Reduces PIT to one elementary estimate. |
| 80 | Averaged UB rewiring (pointwise ⇒ averaged proved weaker); weaker capstones | 2 | 4 | Weakens the consumed hypothesis genuinely. |
| 81 | Non-squarefree odd part of the degree formula completed (`q^(a+b)`) | 2 | 4 | Extends the formula beyond squarefree. |
| 82 | `HrAll` valuation criterion; capstone batch `k=18,36,−6,30` | 4 | 3 | Criterion is small; batch is finite-check work. |
| 83 | 2-part arithmetic at `s₂=3`: fourth-power classification, obstruction, recursion | 3 | 4 | Substantial case analysis. |
| 84 | `powThreeNegSq` never occurs; complete eighth-power criterion; `s₂=3` headline | 3 | 4 | Closes the last `s₂=3` residual. |
| 85 | General-`j` 2-power criterion for rational radicands; uniform `d2arithAll` | 2 | 4 | General induction result. |
| 86 | Degree formula complete with no residuals (`finrank_KMN_eq_arithComplete_final`) | 1 | 4 | Completion of a novel exact degree formula for the nonabelian Kummer fields. |
| 87 | Scout for the counting-estimate route (no final report survives) | 5 | 4 | Planning only; no proved theorem recorded. |
| 88 | Davenport sandwich: `\|card·covolume − vol S\| ≤ vol(frontier S + (F₀−F₀))` | 3 | 3 | Clean lattice-counting lemma. |
| 89 | `normLeOne` frontier-tube bound `vol ≤ C·t^{d−1}` | 3 | 4 | Geometric measure estimate, nontrivial. |
| 90 | `IdealCountingHyp` proved for all number fields, `θ=1−1/d` | 2 | 4 | Quantitative ideal count (Davenport-type) formalized from scratch. |
| 91 | Scout: err-term derivability; `err=o(main)` shown heuristically false by Parseval | 3 | 4 | Negative scoping result that redirected the chain. |
| 92 | Signed capstone rewiring to `HTADFour`; sector Parseval lower bound | 3 | 5 | Rewiring plus a machine-checked obstruction lemma. |
| 93 | HTAD capstone batch `k=18,36,−6,30` via generic helper | 4 | 4 | Mostly instantiation work. |
| 94 | Scout: UB uniformity; `A_K` route dead via log-loss, precise fields needed | 3 | 4 | Scoping that killed one shape and motivated Phase 98. |
| 95 | Subfield bridge `M4/Mk`; averaged UB reduced to uniform prime-ideal/split inputs | 2 | 4 | Correct structural bridge (single-generator subfields). |
| 96 | Discriminant exceptions controlled: `primeFactors(discr M4)⊆{2,ℓ}`, `Mk⊆{2,ℓ}∪pf(k)` | 3 | 4 | Ramification control, real but technical. |
| 97 | Explicit conductors; exception bound discharged in `E′` form | 2 | 4 | Discharges a named exception hypothesis. |
| 98 | Corrected split-prime hypothesis: `π_K` form proved wrong-shaped; `UniformSplitPrimeUpperHypFour` defined | 3 | 4 | Correction that prevents a vacuous master. |
| 99 | `π_K ⇒ split` implication; HTAD scout verdict (minimal, no Mathlib inputs) | 3 | 4 | Documents the stronger hypothesis and minimality of HTAD. |
| 100 | Master reduction theorem `A_infinite_of_uniformSplit_abc_HTAD` | 2 | 5 | Single theorem assembling the whole conditional chain to the main conjecture. |
| 101 | Master corollaries `k=18,36,−6,30`: initial coverage `{−6,6,10,18,30,36}` | 4 | 2 | Instantiation of the master theorem. |
| 102–123 | Per-`k` batch expansion: master-form corollaries for 131 further `k` values (coverage 137), each with exact `HrAll`/`DeltaBase` finite checks | 4 | 2 | Repetitive finite-check work; mathematically routine. |
| 124 | Weakened master: `UniformSplitPlusOne + AbcPow10 + SignedEquid`; scouts show full uniformity beyond GRH–Chebotarev and HTAD not GRH-implied | 2 | 5 | Strictly weaker terminal package plus honest strength analysis. |
| 125 | `SignedEquid` numerical evidence at `k=6,10`: INCONCLUSIVE | 4 | 4 | Evidence only, no Lean changes. |
| 126 | Sieve and construction scouts both blocked (Selberg framework one `ℓ` short; adjoin/self-log stall) | 3 | 4 | Precise negative scoping of two routes. |
| 127 | Final independent audit PASS and program stop: 137 conditional `k` values, three named weak hypotheses | 4 | 3 | Consolidation and audit, no new theorem. |
| 128 | Split characterization in `M4/Mk` via `orderOf` (elementary bridge) | 3 | 4 | Elementary but necessary bridge. |
| 129 | Cyclotomic exact-order tail counting: bad-prime tail above `√X log X` is `o(π(X))` | 3 | 4 | Tail of a GRH-strength count discharged unconditionally. |
| 130 | `SignedEquid` numerics at scale `k=6,10,18`: INCONCLUSIVE (ECM added zero completions) | 4 | 4 | Evidence only. |
| 131 | Generalized Parseval (unit-class form) and primitive orthogonality over moduli (131a) | 3 | 4 | Correct, corrected infrastructure. |
| 131b | Large sieve weak form `(QN+Q²)` coefficient | 3 | 4 | Partial form of a deep theorem. |
| 132 | Large sieve with log loss (Farey/Hilbert absolute route); sharp form blocked | 3 | 4 | Real progress toward the sharp sieve. |
| 133 | Signed Hilbert inequality ⇒ sharp large sieve with absolute constant (`C=8`) | 2 | 4 | A genuine sharp analytic inequality proved in Lean. |
| 134 | `AveragedChebotarevHypFour` named (Hooley form); implies `UBAveragedHypFour`; master restated | 2 | 5 | Cleanest standard-shaped reduction of Wall 1. |
| 135 | Vaughan identity + sharp-sieve `Λ` mean value; prime-modulus AP bound; uniform BT not proved | 3 | 4 | Substantial partial infrastructure. |
| 136 | Dyadic Type-II estimates in subrange `Q²≤N`; central BV regime blocked | 3 | 4 | Partial Type-II theory with a documented obstruction. |
| 137 | `HrAll` classified by gcd criterion `¬HrAll k ↔ ∃ odd q ∣ valGcd k`; 162 holds, 108 fails | 3 | 3 | Clean criterion; small theory. |
| 138 | `SecondMomentHypFour ⇒ SignedEquidHypFour` reduction at exact CS strength; sharp-sieve double-sum route blocked | 2 | 5 | Real reduction of the main analytic wall plus a barrier. |
| 139 | Bang base 4 proved; `ω₄(4^a)>0` eventually for even `a` | 3 | 3 | Instance of Zsigmondy; small math. |
| 140 | `k=162` finite checks complete (`DeltaBasePosFour`, `HrAll`) + capstones | 4 | 2 | Finite computation. |
| 141 | Terminal master: `AveragedChebotarev + AbcPow10 + SecondMoment ⇒ (A k).Infinite`; `UniformSplit ⇏ Averaged` documented | 2 | 5 | Weakest terminal package assembled on the main conjecture. |
| 142–144 | Zsigmondy completed: Bang for all `a` (`ω₄`), all bases `b≥3`, and base 2 (only `(2,6)` exception) | 2 | 3 | A complete classical theorem formalized from scratch (Mathlib had none). |
| 145 | Parametric `DeltaBasePosFour` for `k=2·3^e` (uniform tables, tail split) | 3 | 3 | Uniform family computation. |
| 146 | Terminal family corollaries `k=2·3^e`; finite side unconditional for `k=2·3^{2^s}` | 4 | 3 | Corollary instantiation. |
| 147 | Parametric `DeltaBasePosFour` for `k=2^s·3`; `HrAll` all `s`; capstones `∀s` | 3 | 3 | Uniform family computation. |
| 148 | Exact Type-II double expansion; kernel = Mertens sum; sharp bound blocked on quantitative Mertens | 3 | 4 | Exact identity plus localized loss. |
| 149 | Mertens `M(x)=o(x)` via `μ±` Wiener–Ikehara; `ε`-form Type-II with honest `Q log Q` loss | 2 | 4 | A real unconditional analytic theorem in Lean. |
| 150 | Mertens rate attempt: `ζ` bounds near `Re=1` (`‖ζ(1+it)‖≤4+log(\|t\|+2)`); rate left open | 3 | 4 | Useful fragments; no rate. |
| 151 | Conditional ZFR from strip-bound hypothesis; Γ decay identified as blocker | 3 | 4 | Conditional assembly with precise blocker. |
| 152 | Sharp Γ decay in the strip: `‖Γ(s)‖ ≤ 4e³(\|Im\|+2)⁴ exp(−(π/2)\|Im\|)` | 3 | 4 | Nontrivial uniform estimate. |
| 153 | Middle-strip `ζ` bounds via `η` and FE; unconditional weak ZFR | 2 | 4 | First unconditional zero-free region in the project. |
| 154 | Generic localized interpolation lemma (Gaussian-damped Phragmén–Lindelöf) | 3 | 4 | Reusable analytic lemma. |
| 155 | `ζ` interpolation bound on `[1,2]` via localized Hadamard | 3 | 4 | Technical interpolation with distinct constants. |
| 156 | `[0,1]` interpolation, derivative bound `θ=5/32`, improved unconditional ZFR width `\|t\|^{−5/4}` | 2 | 4 | Real improvement of the unconditional region. |
| 157 | Mertens contour shift: conditional assembly; contour obstruction proved at the 156 width | 3 | 4 | Obstruction is a genuine negative theorem. |
| 158 | Sharper ZFR width `β=5/8`: `θ(σ)=(1−σ)/2` and derivative `θ=5/32` | 3 | 4 | Sharpens the interpolation exponents. |
| 159 | Conditional Mertens rate at `β=5/8` under `ZetaInvBoundHyp159 + PerronHyp157` | 3 | 4 | Conditional assembly. |
| 160 | Unconditional polynomial `1/ζ` strip lower bound from 3-4-1 | 2 | 4 | Discharges the strip-bound shape polynomially. |
| 161 | Assembly with `ZetaInvBoundHyp160`; small-`\|Im\|` piece reduced to compactness | 3 | 4 | Assembly detail. |
| 162 | Small-`\|Im\|` transfer: Perron-only Mertens rate (headline later vacuous per 163) | 3 | 4 | Genuine transfer; hypothesis later refuted. |
| 163 | `PerronHyp157` refuted as stated; corrected Perron proved; unconditional Mertens rate `\|M(N)\|≤C·N/(logN)^{1/3}` | 2 | 4 | Honest correction plus a real unconditional rate. |
| 164 | Uniform BT gate: conditional prime-modulus BT under `UniformPsiMeanHyp164`; unconditional subranges | 3 | 5 | Attacks uniform Brun–Titchmarsh, a hard open uniformity. |
| 165 | `ψ`-mean components; scale check shows `hyp164` false by a log factor; corrected `hyp165Log` | 3 | 5 | Precise scale obstruction. |
| 166 | Weighted primitive means with exact `√(Q log X)` loss; BV-strength conditional; `AveragedChebotarev` not implied by BV | 3 | 5 | Honest strength comparison at the main wall. |
| 167 | `SecondMomentHypFour` proved **FALSE** in the good regime (Parseval diagonal + `φ_p≥2`); exact corrected bound | 2 | 5 | A rigorous refutation of a live route to the main analytic hypothesis. |
| 168 | Cauchy–Schwarz route to `SignedEquid` proved dead (sharp barrier); direct-route components; conductor-coefficient blocker | 2 | 5 | Sharp barrier closing the natural second-moment route. |
| 169 | `AveragedChebotarev` main term proved incompatible with the expansion; corrected AC assembly under a named remainder | 2 | 5 | Correction/obstruction on the terminal hypothesis itself. |
| 170 | `¬AveragedChebotarevHypFour` `∀k` under `ℓ3SplitLowerHyp170`; `ℓ=3` discrepancy `41/900`; mod-6 AP lower bound unconditional | 2 | 5 | Conditional disproof of a central named hypothesis plus unconditional AP piece. |
| 171 | Corrected terminal master (tier A): `KMNCharRemainder169 + SignedEquid + AbcPow10 ⇒ (A k).Infinite` | 2 | 5 | Repairs the terminal chain to a live package. |
| 172 | KMN remainder split `APDev + Kummer`; unconditional large-`ℓ` tail; three pinpointed gaps G1/G2/G3 | 2 | 5 | Decomposition plus an unconditional tail. |
| 173 | `ψ`-rate: contour obstruction proved (`∀T` error `≥ cX(logX)^{2/5}`); `μ`-transfer identity; sharp route documented | 2 | 5 | Rigorous obstruction closing the Perron route at the phase-156 width. |
| 174 | G2 closed for general `q`: exact induced-character `ψ` identity with prime-power correction and grouping | 2 | 4 | Real structural progress on the Kummer remainder. |
| 175 | `π↔ψ` components: exact AP Abel identity, prime-power correction; main conversion not completed | 3 | 4 | Components only. |
| 176 | Two-sided `π↔ψ` conversion completed with explicit constants | 2 | 4 | Completes a required bridge. |
| 177 | 3-4-1 in `−ζ'/ζ` form; Borel–Carathéodory + Cauchy derivative bound; sharp width conditional; polynomial obstruction quantified | 2 | 4 | Substantial analytic assembly with an honest obstruction. |
| 178 | `ψ`-rate from `SharpWidth + LogDerivBound + SmallLogDeriv + PerronRect` (named) | 2 | 4 | Conditional assembly with explicit named inputs. |
| 179 | `Λ` Perron inversion and shifted-rectangle identity; `ψ`-rate from three named inputs | 2 | 4 | Core Perron machinery completed. |
| 180–181 | Wall-1 foundations: Jensen zero-list forms, Blaschke machinery, entire Ξ extension, `N(T) ≪ T log T` | 2 | 4 | Foundational zero-counting absent from Mathlib. |
| 182 | Exact `N(T)`, `−ζ'/ζ` toolkit, zero isolation from `LocalZeroCountHyp182` | 2 | 4 | Toolkit plus exact zero count. |
| 183a | `HrAll ↔ valGcd=2^e`; family ports; L5b sharp-from-principal-part blocked | 3 | 4 | Mixed: one clean algebraic criterion, one blocked lead. |
| 183b | Cauchy partial fractions for `ζ'/ζ`; principal-part lower bound near a zero | 3 | 4 | Local analytic identity. |
| 184 | `APDevSmall` isolation repair (`φ(q)` kept) and local zero-count isolation inputs | 3 | 4 | Technical repair with real content. |
| 185 | Sharp assembly obstructions proved (strip cap, quadratic error); digamma attempt | 3 | 5 | Attacks the sharp ZFR; obstruction is sharp and useful. |
| 186 | Digamma Gauss representation and log bound on `−1≤Re≤2` | 2 | 4 | Foundational special-function theorem, kernel-checked. |
| 187 | Squarefree criterion (tier A) + corrected census | 3 | 2 | Small but correct criterion. |
| 188 | No committed record survives (empty phase dir); later reports cite Phase 188 for the digamma log bound | 5 | 3 | Nothing proved under this number in the record; attribution only. |
| 189–194 | Hadamard factorization of Ξ: `Σ1/‖ρ‖²` convergence, canonical product, order theorem, circle selection, tail bound, `Ξ = e^{az+b}·∏(1−z/ρ)^{m}e^{zm/ρ}` | 1 | 4 | A complete Hadamard factorisation with all supporting order theory, absent from Mathlib. |
| 195 | Partial fractions for `ζ'/ζ` from the Hadamard product | 2 | 4 | Direct but substantial consequence. |
| 196 | Principal part with `log²` error (restricted, unconditional) | 2 | 4 | Key quantitative principal-part estimate. |
| 197 | `(log)²`-width zero-free region, unconditional | 2 | 4 | Real unconditional ZFR from the Hadamard chain. |
| 198 | Vertical integral components for the `ψ`-rate assembly | 3 | 4 | Component estimates. |
| 199 | `ψ`-rate assembly under `VerticalLogDerivBound199`; local-count audit shows the Jensen route misses by `log T` | 3 | 4 | Assembly plus a sharp negative audit. |
| 200 | Small-height ZFR (`\|Im\|≥1/2`) and `ψ`-rate wiring under three named inputs | 2 | 4 | Extends the region to small height. |
| 201 | Compact-strip attempts: imaginary-axis zero-free, ball around 1, mirror region; first-moment obstruction proved | 3 | 4 | Partial results plus an obstruction. |
| 202 | Truncated first moment `≤ C log²(T+2)`; comparison shows the route misses `LocalZeroCountHyp184` by `log T`; interval probe | 3 | 4 | Sharp miss quantified. |
| 203 | `η` lower-bound reduction; sharpened local count with documented limits (`not_localForm203`) | 3 | 4 | Reduction plus honest impossibility. |
| 204–211 | Validated-numerics foundation: `RatInterval` core with certified exp, trig, log tables and `η` boxes covering `[1,2]×[−2,2]` plus partial middle strip | 3 | 3 | Real from-scratch interval arithmetic infrastructure; boxes are computational. |
| 212–214 | Computable log tables (to 128/256) and zone-cancellation bookkeeping; exact negative net recorded | 4 | 2 | Table/engineering work with an honest negative finding. |
| 215–218 | `η` kernel boxes at high `t` and in-progress screening; several positive boxes certified | 4 | 2 | Incremental box certification. |
| 219 | Unconditional sharp-width zero-free region `ζ≠0` for `Re ≥ 1−c₂/log(\|Im\|+2)` | 1 | 4 | The classical `1/log` region proved unconditionally end-to-end; a major capstone (not RH). |
| 220 | Kummer round 2: canonical signed remainder; downstream reductions; choice-dependence corrected | 3 | 4 | Conceptual correction plus reductions. |
| 221 | Kummer round 3: `DyadicChiSqHyp221 ⇒ KummerSignedRemainder220`; per-level uniform `χ²` too weak | 3 | 4 | Reduction with a sharp correction. |
| 222 | Kummer round 4: `χ²=diag+offDiag`; `DyadicChiSq ↔ OffDiagChiSq`; BDH regrouping to single-`d` sums | 3 | 4 | Exact identities and reductions. |
| 223 | Kummer round 5: orthogonality and `a=4` halving; `KummerReciprocity + SummedFixedModulusBV ⇒ DyadicChiSq`; `SingleD` from named Type I/II | 3 | 4 | Multiple exact reductions. |
| 224 | Kummer round 6: cubic reciprocity equivalent to the Eisenstein form input; Hecke uniformity implication audited | 2 | 4 | A real equivalence and an audited implication. |
| 225 | Kummer round 7: repaired `χ²`; exact `ℓ=3` decomposition; truth-gate floor; EqualPair identities | 3 | 4 | Repairs a definitional error and proves exact `ℓ=3` forms. |
| 226 | Kummer round 8: `KChiSq ↔ EqualValueK`; `μ_ℓ` Parseval; `FourPart ↔ FourCubicSum` | 3 | 4 | Exact equivalences. |
| 227 | Kummer round 9: `SplitPrimaryHyp226` proved; cubic symbol at 2 settled; reciprocity reduced to two named split-case inputs | 2 | 4 | Genuine progress on cubic reciprocity. |
| 228 | Kummer round 10: `CubicReciprocityZero/One` FALSE as defined (`p=43`); geometric Kummer remainder ⇒ `DensityHyp` ⇒ terminal masters | 2 | 4 | Important refutation plus a weaker sufficient input. |
| 229 | Kummer round 11: `MixedWeak229 ⇒ KummerSignedRemainder220`; `ℓ=3` `D²` condition and scale gap | 3 | 4 | Strict weakening plus exact scale analysis. |
| 230 | Kummer round 12: consolidated terminal package and weakest geo-constant form; equivalence graph; `WeakFour` chain | 2 | 5 | The current terminal reduction on the main conjecture. |
| 231 | Kummer round 13: canonical C220 chain and harvest table; `L(χ3)` Hadamard; `η` on the line | 3 | 4 | Canonicalization plus a new Hadamard factor. |
| 232 | `L` strip bound, `Ξ_χ` Hadamard, `PartialReHalf`, `η≥1/10` on the critical line, finer boxes, `ζ_ω` stitch | 3 | 4 | Several forward steps, none terminal. |
| 233 | `Ξ_χ` entire-log factorization, unconditional | 3 | 4 | Analog of the Ξ entire-log step for Dirichlet `L`. |
| 234 | `Ξ_χ` affine factorization; `L(χ3)` and `ζ_ℚ(ω)` `1/log` ZFR stitched; `ψ`-rate vertical-bound ingredients; `VerticalLogDerivBound199` corrected | 2 | 4 | Real analytic progress toward a `ψ`-rate, still conditional. |

## Summary counts

- **Class-1 rows at difficulty 5: 0.** No phase settled an open difficulty-5 problem: Erdős 479 itself remains open and every terminal master is conditional (class 2 at most).
- **Class-1 rows by difficulty:** difficulty 4: 4 rows (Phases 60, 86, 189–194, 219); difficulty 5: 0. There are no class-1 rows at difficulty 1–3.
- **Top 10 discoveries overall (class first, then depth):**
  1. Phase 86 (with 61–85): complete degree formula `[K_{m,n}:ℚ] = φ(2l)·oddPart(l)·oddPart(gcd)·d₂`.
  2. Phases 189–194: Hadamard factorization of `Ξ`.
  3. Phase 219: unconditional sharp-width (`1/log`) zero-free region.
  4. Phase 60: complete splitting characterization `splitCompletely(K_{m,n}) p ↔ levelPred p`.
  5. Phase 100: master reduction `UniformSplit + abc + HTAD ⇒ (A k).Infinite`.
  6. Phase 141: terminal master on `AveragedChebotarev + AbcPow10 + SecondMoment`.
  7. Phase 171: corrected terminal master `KMNCharRemainder169 + SignedEquid + AbcPow10`.
  8. Phase 230: consolidated terminal package with the weakest geo-constant form.
  9. Phase 170: conditional `¬AveragedChebotarev` for every `k` plus the unconditional mod-6 AP piece.
  10. Phase 90: quantitative ideal-counting theorem for all number fields.

## How to read this

The classification is a judgement call. Class measures the mathematical worth of what was **proved** in the phase (conditional reductions are capped at class 2; refutations count as discoveries when they close a serious route). Difficulty measures the **problem attacked**, not the execution effort, so a small lemma aimed at Riemann-hypothesis-strength uniformity can be difficulty 5 while batch finite checks are difficulty 2.

The three most disputable rows:
1. **Phase 219 (sharp-width ZFR), class 1 / difficulty 4.** One can argue class 2 because the `1/log` region is classical (de la Vallée Poussin), or difficulty 5 because Wall 1's actual target is the `ψ`-rate/RH-adjacent analytic input rather than the region itself.
2. **Phases 102–123 (batch corollaries), class 4 / difficulty 2.** One can argue class 5 because each phase is routine finite-check instantiation, or class 3 because the program is what extends the master to 137 values of `k`.
3. **Phases 189–194 (Hadamard factorization), class 1 / difficulty 4.** One can argue difficulty 5 (the order theory, circle selection and tail bound are genuinely deep) or class 2 (Hadamard's theorem is classical and the contribution is formalization).
