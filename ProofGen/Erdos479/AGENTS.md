# Erdos479 — Nested Instructions (loaded when working in this directory)

## Current verified state

- Branch `erdos-479-phase9`; Phases 68–271 committed (see git log).
  Roadmap execution is complete through Phase 271; per-phase records in
  `research/phase<N>/` (236–271 are retrospective records created
  2026-12-18 — see `research/README.md`).
- Verified baseline (2026-12-18 hygiene pass, on top of Phase 270-271
  `cce1405`): `lake build` exit 0, 19282 jobs, 0 `sorry` warnings;
  formal axiom audit 27722 declarations, 0 non-standard (env-wide
  `Tests/AxiomAudit.lean`: 28588 theorems); `Statement.lean` 0-byte diff.
  (Re-run the full gate after any edit; numbers here are the last recorded
  baseline, not a substitute.)
- Erdős 479 **OPEN**. The Phase 141 terminal form
  (AveragedChebotarevHypFour + AbcPow10 + SecondMomentHypFour; finite checks
  at 138 k values + parametric families k=2·3^e, k=2^s·3) has since been
  corrected/obstructed at Phases 166–171 — use the current conditional
  packages named in `erdos-479-research/STATUS.md`, not the Phase 141 form.
  Split char (128), tail (129), Parseval (131a), sharp sieve
  (133), averaged implication (134), Vaughan+mean (135),
  Type-II subrange (136) + central identity (148) + Mertens
  o(x)/ε-form (149) + ζ bounds (150), HrAll gcd classification (137),
  Signed moment reduction (138), Bang all bases (139+142+143+144),
  Delta 162 (140), parametric Delta families (145, 147),
  conditional ZFR (151), Γ decay (152), middle strip + unconditional
  weak ZFR (153), localized interpolation tier C (154),
  [1,2] interpolation tier B+ (155), [0,1] interpolation + MV
  discharge + improved ZFR (156); Mertens contour obstruction (157);
  sharper ZFR width β=5/8 (158); conditional Mertens rate (159);
  strip lower bound hyp160 (160); assembly with hyp160 (161);
  small-Im transfer, Perron-only rate (162; headline vacuous per 163
  correction — use corrected163 unconditional rate);
  Perron correction + unconditional Mertens rate (163); uniform BT
  gate conditional (164); psi-mean components (165); BV assembly
  conditional + AveragedChebotarev-not-implied verdict (166);
  SecondMoment obstruction + corrected bound (167; Phase 141
  SecondMoment headline vacuous in good regime); terminal repair:
  CS barrier proved + direct components (168); AveragedChebotarev
  main-term correction (169); ¬AveragedChebotarev conditional (170);
  corrected terminal master tier A (171); KMN remainder split (172);
  ψ-rate obstruction (173); conductor grouping G2 closed (174);
  π↔ψ components (175); two-sided conversion completed (176);
  sharp width conditional + BC obstruction quantified (177);
  ψ-rate from sharp package conditional (178); ψ-rate from 3 named
  inputs (179); Jensen zero-count N(T)≪TlogT (180/181);
  exact N(T), log-deriv toolkit, isolation (182).
- Next: see `erdos-479-research/STATUS.md` (current open inputs and routes);
  this snapshot no longer tracks the live "next step".
- Do NOT touch unrelated untracked files, e.g.
  `ProofGen/Conjecture84Rad5Ecc6.lean` (user-owned WIP),
  `ProofGen/Erdos479/Phase272ConductorRegroup.lean` (untracked WIP),
  untracked `research/wave*/` contents, or dirty phase21/28/29/36
  research files. Large regenerable JSONs (>1MB) stay uncommitted.

## Roadmap pointers (read before proving)

- `research/phase46/PHASE46_KMN_AUDIT.md` — K_{m,n} roadmap:
  §3.5 Lemma R, §3.6 Lemma C1, §4 degree formula (G4–G8).
- `research/phase43/PHASE43_SPLIT_THEORY.md` — §3.3 odd-prime
  computation, §3.4 2-part, §3.5 assembled degree formula.
- `research/phase44/PHASE44_ZETAK_AUDIT.md` — ζ_K continuation gaps;
  roadmap (i)–(v). Continuation/PIT is the deepest blocker.

## Key modules

- Phase 53: KMN construction, Galois, `primeBelow`/`primeIdealsEquiv`.
- Phase 58: `Falpha`, `alphaO`/`betaO`, power laws, generation.
- Phase 60: `splitCompletely_KMN_iff_level`, tower chains, `levelPred`.
- Phase 61: Lemma D1 (`finrank_adjoin_radical`). Phase 62: G6.
- Phase 63: Bézout compositum + coprime finrank product.
- Phase 64: descent. Phase 65: pairing assembly.
- Phase 66–67: odd evaluation (`padicValRat` criteria). Phase 68:
  per-odd-prime step degree `q^(1+[q∣gcd])`. Phase 69: odd product
  assembly `finrank_fcyc_KMN_eq_d2_mul_odd_prod` (d₂∣2^(2s), odd
  product = oddPart(l)·oddPart(gcd), under hypothesis `hr`).
  Phase 70: two-part closed form `finrank_KMN_eq_twoPart_closed`
  (`Dep₁` named predicate in undecided regime). Phase 71: (T-sq)
  unconditional (`exists_sq_fcyc_iff_natAbs_quadDisc_sqfInt_dvd_uncond`),
  headline `finrank_KMN_eq_arith_uncond`. Phase 72: `Dep₁` decided
  (Galois obstruction, regime (0,1)+hkdvd only).
  Phase 73: arithmetic complete all cases (`finrank_KMN_eq_arithComplete`).
  Phase 74: SectorSplitDensityFour under ∀-PIT (`sectorDensityUniform_of_forall_primeIdealTheoremHyp_KMN`).
  Phase 75: δ-positivity (`sectorSplitHypFour_of_hrOne_deltaBasePosFour`).
  Phase 76: conditional capstones `A_six/ten_infinite_of_primeIdealTheoremHyp_UB_abc`.
  Phase 77: conditional PIT (`primeIdealTheoremHyp_of_continuation_nonvanishing`).
  Phase 78: nonvanishing from continuation (`primeIdealTheoremHyp_of_continuation`).
  Phase 79: continuation from counting (`primeIdealTheoremHyp_of_idealCountingHyp`).
  Phase 80: averaged UB (`A_six/ten_infinite_of_idealCountingHyp_UBAvg_abc`).
  Phase 81: non-squarefree formula (`finrank_KMN_eq_general`, oddPart(m)·oddPart(n)).
  Phase 82: HrAll batch capstones k=18,36,−6,30.
  Phase 83: s₂=3 arithmetic (`finrank_KMN_eq_arithComplete_general`).
  Phase 84: neg-sq closure (`finrank_KMN_eq_arithComplete_general_s2three`).
  Phase 85: general-j criterion (`finrank_KMN_eq_arithComplete_all`).
  Phase 86: residuals closed (`finrank_KMN_eq_arithComplete_final`).
  Phase 88: Davenport sandwich (`Phase88.zlat_abs_ncard_mul_covolume_sub_le`).
  Phase 89: tube bound (`Phase89.normLeOne_frontier_tube_bound`).
  Phase 90: counting proved (`idealCountingHyp_proved`, all K).
  Phase 92: HTAD signed capstones k=6,10 (`A_six/ten_infinite_of_UBAvg_abc_HTAD`).
  Phase 93: HTAD batch k=18,36,−6,30 (generic helper).
  Phase 95: subfield bridge (`UBAveragedHypFour_of_uniform`).
  Phase 96: discr exceptions (`primeFactors_discr_M4/Mk_subset`).
  Phase 97: explicit conductors (`exceptionBoundHypFour'_proved`).
  Phase 98: split-uniform correction (`UBAveragedHypFour_of_uniformSplitPrimeUpperHypFour`).
  Phase 99: π_K⟹split implication (`uniformSplit_of_uniformPrimeIdealUpper`).
  Phase 100: master reduction (`A_infinite_of_uniformSplit_abc_HTAD`).
  Phase 101: master corollaries k=18,36,−6,30.
  Phase 102: expanded batch k=12,14,22,26,−10,−14.
  Phase 103: batch k=20,24,28,34,38,40.
  Phase 104: batch k=42,44,46,48,50,52.
  Phase 105: batch k=56,58,60,−12,−18,−22.
  Phase 106: batch k=62,66,68,70,74,76.
  Phase 107: batch k=78,82,84,88,90,−26.
  Phase 108: batch k=92,94,96,98,100,−30.
  Phase 109: batch k=102,104,106,110,−34 (108 HrAll false, excluded).
  Phase 110: batch k=112,114,116,118,120,−38.
  Phase 111: batch k=122,124,126,130,132,−42.
  Phase 112: batch k=134,136,138,140,144,−46.
  Phase 113: batch k=146,148,150,152,154,−50.
  Phase 114: batch k=156,158,160,164,166,−58.
  Phase 115: batch k=168,170,172,174,176,−62.
  Phase 116: batch k=178,180,182,184,186,−66.
  Phase 117: batch k=188,190,192,194,196,−70.
  Phase 118: batch k=198,200,202,204,206,−74.
  Phase 119: batch k=208,210,212,214,220,−78.
  Phase 120: batch k=222,224,226,228,230,−82.
  Phase 121: batch k=232,234,236,238,240,−86.
  Phase 122: batch k=242,244,246,248,252,−90.
  Phase 123: batch k=254,258,260,262,264,−94 (FINAL batch; program closed).
  Phase 124: weakened master (UniformSplitPlusOne + AbcPow10 + SignedEquid).
  Phase 125: evidence-only (SignedEquid numerics at k=6,10: INCONCLUSIVE).

## Lean pitfalls (accumulated, likely to recur)

- `ℕ` subtraction truncates: use `((4:ℤ)^p−k).natAbs`.
- `orderOf 0 = 0` junk; `Fintype (primesOver)` is NOT synthesized —
  use `fintypePrimesOverSpanInt`.
- `open Classical` is load-bearing in these files (decidability).
- `Ideal.absNorm` is a `MonoidZeroHom` (junk 0 at ⊥).
- Kernel `Nat.pow` numeral cap (~2²¹ bytes) bounds direct `decide`;
  `norm_num` primality fails at 27196313; primality-by-`decide` can
  OOM — prefer `adjoin_coprime_of_dvd` (no primality needed).
- Huge `exponentiation.threshold` (10²⁹) panics kernel `Nat.pow`.
- `IsPrimitiveRoot.pow` signature: `(hn : 0 < n) (h) (hprod : n = a*b)`.
- `IsCyclotomicExtension.Rat.finrank (k K)` takes explicit args and
  needs a `[NeZero k]` instance.
- `subset_adjoin` base-field argument must be the true base (`ℚ`),
  not the intermediate field, or elaboration diverges (whnf loop).
- `haveI` algebra instances are opaque to simp/defeq — use `letI`
  when unfolding is needed; `set` tactic renames dependent hyps —
  use `let` for field abbreviations.
- Taken from Mathlib: `Polynomial.finsetSum_coeff`,
  `Module.Basis.repr_self`, `Nat.factorization_def`,
  `Nat.squarefree_iff_factorization_le_one (hn : n ≠ 0)`,
  `Nat.factorization_lcm (hm hn)`, `Nat.lcm_dvd` (a function).
- Docstrings must not have `set_option ... in` inserted between the
  docstring and the declaration — put `set_option` first.
- `if_pos`/`if_neg` are deprecated in favour of
  `ite_eq_left`/`ite_eq_right` (warnings only, still work).

## Open hypotheses (never claim proved)

`AbcConjecture`, `AbcPow10`, `HDPrimeHalf*`, `SignedEquidHyp*`,
`HTADFour/Two`, `AvgCharHyp*`, `MVHyp*`, `SectorSplitHypFour`,
`PrimeIdealTheoremHyp K`, `H_adjoin`/`AdjoinableAboveHyp`, eventual
ω₂≥1. Conditional results must name their hypotheses. Erdős 479 is
OPEN; no infinitude is proved.
