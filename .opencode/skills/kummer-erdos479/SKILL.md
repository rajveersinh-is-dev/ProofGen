---
name: kummer-erdos479
description: Use for any Erdős 479 / K_{m,n} degree-formula work. Domain state: KMN construction, Fcyc, Lemmas R/C1/D1, G5/G6, pairing assembly, odd steps, and the remaining gaps (odd product, 2-part G7/G8, PIT/continuation). Read references/roadmap-index.md first.
---

# Kummer / Erdős 479 Domain State

Goal: prove every `k ≠ 1` has `A(k) = {n ≥ 1 : n ∣ 2^n − k}`
infinite. Route: degree formula for `K_{m,n} = ℚ(ζ_{2l}, 4^{1/m}·…,
k^{1/n}·…)`-type fields (Phase 46 audit §4), splitting
characterization (Phase 60), then PIT (Phase 44: deepest blocker —
ζ_K continuation/nonvanishing absent from Mathlib).

## Verified Lean spine (all kernel-checked, standard axioms)

- Phase 53: KMN construction via ℂ-adjoin, NumberField, Galois;
  Euler product for ζ_K (Re s > 1).
- Phase 55: Lemma C1 conductor denominators; ℤ/p power criterion.
- Phase 56: Lemma R (relative Kummer–Dedekind): double-quotient
  equiv, `f`/`e` formulas, factor criterion, root step.
- Phase 57: conductor bound (G2 bridge).
- Phase 58: `Falpha = Fcyc(α)`, integral generators + power laws,
  primitive generation both steps, tower packaging.
- Phase 59: cyclotomic step (`e=f=1` iff `2l ∣p−1`).
- Phase 60: `splitCompletely (KMN) p ↔ levelPred p` outside finite
  exceptions (conductor norms + discriminant).
- Phase 61: Lemma D1 `[F⟮α⟯:F] = min{t>0 : ∃x∈F, x^N=a^t}`.
- Phase 62: G6 — `q`-th powers in `ℚ(ζ_N)` descend to `ℚ`.
- Phase 63: Bézout compositum `adjoin_pair_eq_sup_pow`; coprime
  finrank product `finrank_sup_finset_eq_prod`.
- Phase 64: G5 descent. Phase 65: pairing assembly
  `[F⟮α,β⟯:F] ∈ {1,q,q²}` by dependence pattern; `depends_symm`.
- Phase 66: `padicValRat` criterion in ℚ + G6 descents.
- Phase 67: odd evaluation over ℚ (`4^e`/`k^e` criteria, dependence
  divisibility forces).
- Phase 68: per-odd-prime step `q^(1+[q∣gcd(m,n)])` over Fcyc for
  squarefree `m,n` (`finrank_step_odd_prime`).
- Phase 69: odd product assembly (`finrank_fcyc_KMN_eq_d2_mul_odd_prod`):
  `[K_{m,n}:Fcyc] = d₂ · oddPart(l) · oddPart(gcd)` under `hr`;
  `d₂ ∣ 2^(2s)`; Bézout gcd lemma; generalized `finrank_adjoin_radical_dvd`.
- Phase 70: two-part closed form (`finrank_KMN_eq_twoPart_closed`):
  `[K_{m,n}:ℚ] = φ(2l)·l_odd·gcd_odd·d₂closed`; s=1 unconditional;
  descent at 2 (`exists_pow_four_eq_of_mem_adjoin_sq`); undecided
  regime keeps named `Dep₁` predicate.
- Phase 71: (T-sq) unconditional for Fcyc
  (`exists_sq_fcyc_iff_natAbs_quadDisc_sqfInt_dvd_uncond`, D4 by
  ζ_{4m} descent); headline `finrank_KMN_eq_arith_uncond`.
- Phase 72: `Dep₁` decided by Galois obstruction in regime
  (0,1)+hkdvd (`finrank_KMN_eq_arith_dep1Arith_uncond`).
- Phase 73: arithmetic complete all parity cases
  (`finrank_KMN_eq_arithComplete`, `d2arith` def, no residuals).
- Phase 74: SectorSplitDensityFour (clauses 1–2) under ∀-PIT
  (`sectorDensityUniform_of_forall_primeIdealTheoremHyp_KMN`).
- Phase 75: δ clause (`sectorSplitHypFour_of_hrOne_deltaBasePosFour`),
  d₂ prime-invariance, tail ≥ 1/2.
- Phase 76: conditional capstones for k=6,10
  (`A_six/ten_infinite_of_primeIdealTheoremHyp_UB_abc`) under
  ∀-PIT + UB + abc + error-IsLittleO (all named, all open).
- Phase 77: conditional PIT via Wiener–Ikehara
  (`primeIdealTheoremHyp_of_continuation_nonvanishing`); Λ_K
  Chebyshev + log-derivative identity proved.
- Phase 78: nonvanishing from continuation (3-4-1);
  `primeIdealTheoremHyp_of_continuation` (single-hyp PIT).
- Phase 79: continuation from counting error
  (`primeIdealTheoremHyp_of_idealCountingHyp`); Mathlib θ=1 only.
- Phase 80: averaged UB rewiring; capstones under counting +
  averaged UB + abc + error (weakest sufficient hyps).
- Phase 81: non-squarefree odd part complete
  (`finrank_KMN_eq_general`); s₂≥3 named sInf predicates.
- Phase 82: HrAll batch capstones k=18,36,−6,30.
- Phase 83: s₂=3 arithmetic 2-part (`finrank_KMN_eq_arithComplete_general`;
  powThreeNegSq83 residual).
- Phase 84: powThreeNegSq83 discharged (never occurs);
  s₂=3 complete arithmetic headline.
- Phase 85: general-j criterion (`finrank_KMN_eq_arithComplete_all`).
- Phase 86: residuals closed; `finrank_KMN_eq_arithComplete_final`
  — degree formula DONE (all m,n, no residuals).
- Phase 88: Davenport sandwich (`Phase88.zlat_abs_ncard_mul_covolume_sub_le`).
- Phase 89: normLeOne tube bound (`Phase89.normLeOne_frontier_tube_bound`).
- Phase 90: IdealCountingHyp proved ∀K (`idealCountingHyp_proved`).
- Phase 92: HTAD signed capstones k=6,10 (err-route heuristically false).
- Phase 93: HTAD batch k=18,36,−6,30 (generic sector-split helper).
- Phase 95: subfield bridge M4/Mk (`UBAveragedHypFour_of_uniform`).
- Phase 96: discr-prime control; conductor residual named.
- Phase 97: explicit conductors; exception bound proved (E′ form).
- Phase 98: split-uniform correction (`UniformSplitPrimeUpperHypFour`).
- Phase 99: π_K⟹split implication; HTAD scout blocked/minimal.
- Phase 100: master reduction theorem (general even k).
- Phase 101: master corollaries k=18,36,−6,30.
- Phase 102: expanded batch k=12,14,22,26,−10,−14 (12 covered).
- Phase 103: batch k=20,24,28,34,38,40 (18 covered).
- Phase 104: batch k=42,44,46,48,50,52 (24 covered).
- Phase 105: batch k=56,58,60,−12,−18,−22 (30 covered).
- Phase 106: batch k=62,66,68,70,74,76 (36 covered).
- Phase 107: batch k=78,82,84,88,90,−26 (42 covered).
- Phase 108: batch k=92,94,96,98,100,−30 (48 covered).
- Phase 109: batch k=102,104,106,110,−34 (53 covered; 108 HrAll false).
- Phase 110: batch k=112,114,116,118,120,−38 (59 covered).
- Phase 111: batch k=122,124,126,130,132,−42 (65 covered).
- Phase 112: batch k=134,136,138,140,144,−46 (71 covered).
- Phase 113: batch k=146,148,150,152,154,−50 (77 covered).
- Phase 114: batch k=156,158,160,164,166,−58 (83 covered).
- Phase 115: batch k=168,170,172,174,176,−62 (89 covered).
- Phase 116: batch k=178,180,182,184,186,−66 (95 covered).
- Phase 117: batch k=188,190,192,194,196,−70 (101 covered).
- Phase 118: batch k=198,200,202,204,206,−74 (107 covered).
- Phase 119: batch k=208,210,212,214,220,−78 (113 covered).
- Phase 120: batch k=222,224,226,228,230,−82 (119 covered).
- Phase 121: batch k=232,234,236,238,240,−86 (125 covered).
- Phase 122: batch k=242,244,246,248,252,−90 (131 covered).
- Phase 123: batch k=254,258,260,262,264,−94 (137 covered; BATCHES CLOSED).

## Remaining (never claim closed)

1. UniformSplitPrimeUpperHypFour (effective Chebotarev);
   abc; HTADFour. Batches CLOSED after Phase 123 (137 covered);
   Phase 124 weakened the named hyps to UniformSplitPlusOne +
   AbcPow10 + SignedEquidHypFour (all still open); next: attack
   those (sieve route / computational evidence / constructions).
2. ζ_K continuation / PIT (now: counting estimate); abc/ω₂/HT-AD/
   intermediate-UB routes stay conditional, always named.

Numbers of record (Phase 235): build 19014 jobs, 24754 audited
declarations. Empirical census: 746 hits to
NMAX≥20M (87 k), 206 witnesses through Phase 52; adjoin
continuations are single-step only at 8/94 stop points — iteration
mechanisms are REFUTED as unconditional routes (see phase48/51/52
ledgers). Load `lean-pitfalls` before debugging Lean in this area.
