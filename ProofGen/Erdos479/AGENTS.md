# Erdos479 — Nested Instructions (loaded when working in this directory)

## Current verified state

- Branch `erdos-479-phase9`; Phases 68–124 committed
  (`bdf0b7b`/`c216f03`/`a466330`/`edda672`/`56266a2`/`5dff4fa`/`7151193`/`df8d469`/`1d93549`/`378f437`/`3ed6233`/`c726636`/`4054d2d`/`85bb718`/`6fdc6df`/`37f4165`/`1c4f998`/`8e48814`/`cf80427`/`ccdf4eb`/`3461f5c`/`1173f69`/`498f9c3`/`57cfebc`/`8e8e3c6`/`b82fba3`/`340dcca`/`a96e91e`/`3e9b8ab`/`930ee2e`/`31440b7`/`341ec53`/`8c3411f`/`54bbd96`/`98692d4`/`6194505`/`201a884`/`2d7cf2e`/`4bbf153`/`47f02a7`/`fd07295`/`04e0e7a`/`5dfd6f4`/`e7a3a81`/`00298f7`/`f3b71ef`/`49a4a69`/`1601d56`/`4d2a05f`/`1d996db`/`f73e32c`/`1ca0bf5`/`2e295eb`/`2352c02`),
  OpenCode stack (`5ba48ae`), Phases 69–124 audited PASS; Phase 125 evidence on top (91/94 scout-only).
- Verified baseline (Phase 124 Lean; Phase 125 evidence-only):
  `lake build` exit 0, 8986 jobs;
  axiom audit 19590 declarations, 0 non-standard;
  `Statement.lean` 0-byte diff.
- Master coverage: one hundred thirty-seven k values (Phases 100-123),
  weakened master (Phase 124). HrAll false for odd part p^e (e≥3).
- BATCH PROGRAM CLOSED. SignedEquid evidence INCONCLUSIVE.
- Next: sieve route scoping / construction-route scout.
- Do NOT touch unrelated untracked files
  `ProofGen/Conjecture84Rad4Ecc4Part1.lean`,
  `ProofGen/Conjecture84Rad5Ecc6.lean`, or dirty phase21/28/29/36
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
