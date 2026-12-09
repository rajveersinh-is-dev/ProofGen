# ProofGen — Multi-Problem Formal Verification Mega-Repository

**ProofGen** is a multi-problem Lean 4 + Mathlib4 formal verification repository configured with strict zero-`sorry`, zero-custom-axiom verification rules ([AGENTS.md](./AGENTS.md)) and the `proofgen-verifier` workspace plugin ([.agents/plugins/proofgen-verifier](./.agents/plugins/proofgen-verifier)).

Every theorem in `ProofGen` is required to:
1. Build cleanly via `lake build` with exit code `0` and zero `declaration uses 'sorry'` warnings.
2. Depend only on the standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]` (verified via `#print axioms`).

---

## Verified Problems Index

| Problem | Namespace / Entrypoint | Verified Scope | Open / Remaining |
|---|---|---|---|
| **WOWII Conjecture 84** | `ProofGen.Conjecture84` ([Conjecture84Main.lean](./ProofGen/Conjecture84Main.lean)) | All $\delta(G) \ge 2$, $\mathrm{rad}(G) \le 4$, $2\cdot\mathrm{rad}(G)-1 \le \mathrm{diam}(G)$, trees `G.IsTree`, leaf-neighbor $\mathrm{ecc}(v) \ge 2\cdot\mathrm{rad}(G) - 3$, and general $\mathrm{ecc}(v) = 2r - 4$ reduction to `S1Config` | Non-tree $\delta(G) = 1$, $\mathrm{rad}(G) \ge 5$, $\mathrm{rad}(G)+1 \le \mathrm{diam}(G) \le 2\cdot\mathrm{rad}(G)-2$, all leaf neighbors $\mathrm{ecc}(v) \le 2\cdot\mathrm{rad}(G)-4$ |
| **WOWII Conjecture 199** | `ProofGen.Conjecture199` ([Conjecture199.lean](./ProofGen/Conjecture199.lean)) | $\mathrm{tree}(G) \le 3$ (`conjecture199_of_tree_le_three`), $\kappa(G) \le 1$ (`conjecture199_of_kappa_le_one`), $\alpha(G) \le 2$ (`hamPath_of_alpha_le_two`) | $\kappa(G) \ge 2$ and $\mathrm{tree}(G) \ge 4$ |
| **Erdős Problem 479** | `ProofGen.Erdos479` ([Main.lean](./ProofGen/Erdos479/Main.lean)) | Exact `479.lean` binder equivalence, infinitude for $k \in \{0, -1, 2^i, -2^i : i \ge 1\}$ (`erdos_479_known_infinite`), universal non-triviality (`erdos_479_non_trivial`), complete $\omega_o(n) \le 1$ classification (`erdos_479_bounded_one_odd_prime_iff`), arbitrary-$r$ $\omega_o(n) = r$ for $k=-1$, elementary Aurifeuillean $\omega_o(n) = 2$ for $k=2$, two-prime growth barrier (`erdos_479_two_prime_growth_barrier`), multi-prime adjoining (`MultiPrime.lean`), and recurrences (`Recurrences.lean`) | Infinitude for fixed $k \notin \{0, -1, 2^i, -2^i : i \ge 1\}$ (e.g. $k = 3, -3, 5, 6$) |

Problem discovery and scoring notes are tracked in [PROBLEM_SCORING.md](./PROBLEM_SCORING.md).

---

## Repository Layout & Adding New Problems

```text
ProofGen/
├── ProofGen.lean                  # Root import barrel (grouped by problem)
├── ProofGen/
│   ├── Basic.lean                 # Shared utilities across problems
│   ├── Conjecture84*.lean         # WOWII Conjecture 84 modules
│   ├── Conjecture199.lean         # WOWII Conjecture 199 module
│   └── <NewProblem>/              # Recommended folder for new multi-file proofs
├── reports/                       # Unified research, referee, and verification reports
│   ├── README.md                  # Master report index
│   └── erdos-479/                 # Erdős 479 reports (general, phase5, phase6, phase8, phase9)
├── research/                      # Computational verification suites & datasets
│   ├── phase8/computational/
│   └── phase9/computational/
├── findings/                      # Counterexample hunts, proof blueprints, and scripts
│   ├── <problem>_*.{md,js,py}     # Keep new problem notes/scripts prefixed or in subfolders
├── AGENTS.md                      # Mandatory Lean verification & axiom rules
└── lakefile.toml                  # Lean 4 + Mathlib4 build configuration
```

### Checklist for Adding a New Problem
1. Create `ProofGen/<Problem>.lean` (or `ProofGen/<Problem>/Core.lean`, `Main.lean`, etc.) inside a dedicated namespace `ProofGen.<Problem>`.
2. Add the new module imports under a new `-- ## <Problem Name>` section in [ProofGen.lean](./ProofGen.lean).
3. Place any exploratory scripts or mathematical writeups in `findings/` (e.g., `findings/<problem>/` or `findings/<problem>_*`).
4. Run full verification before committing:
   ```powershell
   lake build
   ```
   and confirm `#print axioms <theorem>` prints only `[propext, Classical.choice, Quot.sound]`.
5. Add a row to the **Verified Problems Index** table above.

---

## Module Details

### WOWII Conjecture 84 (`ProofGen.Conjecture84`)
> For every finite simple connected graph $G$ with $\delta(G) > 0$,
> $$\mathrm{tree}(G) \ge \frac{2 \cdot \mathrm{rad}(G)}{\delta(G)}.$$

- [Conjecture84.lean](./ProofGen/Conjecture84.lean): Formal definitions of `eccentricity`, `radius`, `largestInducedTreeSize`, and `Conjecture84Statement`.
- [Conjecture84Lemmas.lean](./ProofGen/Conjecture84Lemmas.lean): Finiteness of `eccentricity` and `radius`, `rad_add_one_le_largestInducedTreeSize`, and `conjecture84_minDegree_two` (all $\delta(G) \ge 2$).
- [Conjecture84Cases.lean](./ProofGen/Conjecture84Cases.lean): `conjecture84_case_radius_le_one` (all $\mathrm{rad}(G) \le 1$) and `largestInducedTreeSize_eq_card_of_isTree`.
- [Conjecture84Rad2.lean](./ProofGen/Conjecture84Rad2.lean), [Conjecture84Rad3.lean](./ProofGen/Conjecture84Rad3.lean): Complete proofs for $\delta(G) = 1$, $\mathrm{rad}(G) \in \{2, 3\}$.
- [Conjecture84Rad4.lean](./ProofGen/Conjecture84Rad4.lean), [Conjecture84Rad4Ecc5.lean](./ProofGen/Conjecture84Rad4Ecc5.lean), [Conjecture84Rad4Ecc4.lean](./ProofGen/Conjecture84Rad4Ecc4.lean) (with `Core`, `LemmaM`, `CaseA3`, `CaseA1`, `CaseBranchBad`, `CaseBranch`): Complete proof for all $\delta(G) = 1, \mathrm{rad}(G) = 4$.
- [Conjecture84Trees.lean](./ProofGen/Conjecture84Trees.lean), [Conjecture84DiamBound.lean](./ProofGen/Conjecture84DiamBound.lean), [Conjecture84General.lean](./ProofGen/Conjecture84General.lean): `conjecture84_of_two_rad_sub_one_le_diam`, `rad_le_diam_sub_one_of_rad_ge_two`, `conjecture84_isTree`, and `two_mul_rad_le_tree_of_leaf_ecc` ($\mathrm{ecc}(v) \ge 2r - 2$).
- [Conjecture84Ecc2rMinus3.lean](./ProofGen/Conjecture84Ecc2rMinus3.lean): `conjecture84_rad_ge_four_of_ecc_eq_two_mul_rad_sub_three` (all $r \ge 4, \delta(G) = 1, \mathrm{ecc}(v) = 2r - 3$).
- [Conjecture84Ecc2rMinus4Core.lean](./ProofGen/Conjecture84Ecc2rMinus4Core.lean), [Conjecture84Rad5Ecc6LemmaM.lean](./ProofGen/Conjecture84Rad5Ecc6LemmaM.lean): General $\mathrm{ecc}(v) = 2r - 4$ reduction to `S1Config`, and `r = 5` Lemma M + Seg `decide` infrastructure.
- [Conjecture84Main.lean](./ProofGen/Conjecture84Main.lean): `conjecture84_verified_regimes` unifying all verified regimes.

### WOWII Conjecture 199 (`ProofGen.Conjecture199`)
- [Conjecture199.lean](./ProofGen/Conjecture199.lean): `alpha_le_two_of_tree_le_three`, `hamPath_of_alpha_le_two`, `conjecture199_of_tree_le_three`, and `conjecture199_of_kappa_le_one`.

### Erdős Problem 479 (`ProofGen.Erdos479`)
- [Statement.lean](./ProofGen/Erdos479/Statement.lean): Exact `479.lean` binder equivalence (`erdos479Statement_iff`), `zero_not_mem_solutionSet`, `solutionSet_eq_A`, and `mem_A_one_iff`.
- [PrimeAdjoining.lean](./ProofGen/Erdos479/PrimeAdjoining.lean): `adjoin_coprime_of_dvd`, `adjoin_prime_of_dvd`, and `pow_modEq_self_of_orderOf_dvd`.
- [LocalObstructions.lean](./ProofGen/Erdos479/LocalObstructions.lean): Parity/valuation obstructions, `witness_4700063497_mem_A_three`, and `exists_gt_one_mem_A`.
- [SpecialCases.lean](./ProofGen/Erdos479/SpecialCases.lean) & [NegTwoPow.lean](./ProofGen/Erdos479/NegTwoPow.lean): Complete proofs for $k = 0, -1, 2^i, -2^i$ ($i \ge 1$).
- [StructuralTheorems.lean](./ProofGen/Erdos479/StructuralTheorems.lean): `odd_prime_pow_dvd_k_pow_pred_sub_one`, `finite_mem_A_of_primeFactors_subset`, and `finite_fixed_cofactor_prime_of_not_two_pow`.
- [BoundedSupport.lean](./ProofGen/Erdos479/BoundedSupport.lean): `A_le_one_infinite_iff`, `mem_A_neg_one_omegaO_le_one_iff`, `A_neg_one_omegaO_eq_infinite`, elementary Aurifeuillean `A_two_omegaO_eq_two_infinite`, `A_two_pow_mul_odd_prime_pow_omegaO_eq_two`, `finite_mem_A_of_primeFactors_sdiff_card_le_one`, and `two_primes_gt_of_infinite_subset_A`.
- [MultiPrime.lean](./ProofGen/Erdos479/MultiPrime.lean): `adjoin_coprime_iff`, `adjoin_squarefree_finset_iff`, `bypass_ten_witness`, and `bypass_twelve_witness`.
- [Recurrences.lean](./ProofGen/Erdos479/Recurrences.lean): `ngai_lam_wong_step` ($k = -2$ coupled step) and boundary-exact `alekseyev_map_mem_A`.
- [ReductionAudit.lean](./ProofGen/Erdos479/ReductionAudit.lean): Phase 5 audit of `weakened_disjunction_iff_infinite`, non-tautological `erdos_479_reduced_to_H_alt_or_ExpFamAP`, König `H_fs1_implies_H_seeded`, FLT finset/pair criteria, and repaired `twisted_cyclotomic_mem_iff`.
- [OrderLiftingAndShift.lean](./ProofGen/Erdos479/OrderLiftingAndShift.lean): Phase 5 N2 order-power cap, N3 `outsideOrderIndex` vs. `wieferichOrderPrimes` lifting dichotomy, N4 unconditional `d = 1` removal of `ω_o ≤ R`, and Group E NGW shift / Bang / Alekseyev bounds.
- [TransferAndMultiplicity.lean](./ProofGen/Erdos479/TransferAndMultiplicity.lean): Phase 5 exact power-transfer iff (`exact_power_transfer_mem_A_iff`), density-1 multiplicity (`density_one_exists_two_gt_one_mem_A`), and infinite prime-power-gap composite families (`85 ∈ A(2 + 5^m)`, `217 ∈ A(2 + 7^m)`).
- Phases 6–8 ([Phase6*](./ProofGen/Erdos479/Phase6LiftingDichotomy.lean), [Phase7*](./ProofGen/Erdos479/Phase7UnboundedLiftAndTrackE.lean), [Phase8*](./ProofGen/Erdos479/Phase8TransferGraph.lean)): Lifting-dichotomy collapse, `outsideOrderIndex` framework, sharp transfer graph, and anchored reciprocal-prime reduction (`anchored_reciprocal_two_implies_infinite`).
- Phase 9 ([Phase9ReciprocalOrders.lean](./ProofGen/Erdos479/Phase9ReciprocalOrders.lean), [Phase9PrimePairConstruction.lean](./ProofGen/Erdos479/Phase9PrimePairConstruction.lean), [Phase9DirectSeed.lean](./ProofGen/Erdos479/Phase9DirectSeed.lean), [Phase9TransferExtensions.lean](./ProofGen/Erdos479/Phase9TransferExtensions.lean), [Phase9Obstructions.lean](./ProofGen/Erdos479/Phase9Obstructions.lean)): Exact discrete-log/subgroup `iff`, unconditional Dirichlet infinitude of admissible primes `P_k` (`admissibleFourPrimes_infinite_iff`), new gap/even witnesses (`k = 6, 9, 10, 12, 27, -29`), `k = -6` `T_k`-orbit refutation, transfer-graph rigidity, and algebraic/congruence obstructions.
- Phase 10 ([Phase10ReciprocalNetworks.lean](./ProofGen/Erdos479/Phase10ReciprocalNetworks.lean), [Phase10StructuralAndObstructions.lean](./ProofGen/Erdos479/Phase10StructuralAndObstructions.lean)): Exact squarefree anchored-network and neutral-rest cycle `iff`s, sharp composite reciprocal-partner criterion (`two_mul_prime_mul_composite_mem_A_iff`, `reciprocalCompositeSupply_implies_infinite`), unconditional preseed order identity and `e = 1` adjoining `iff` (`preseed_adjoin_prime_iff`), and discrete-log endpoint escape (`admissibleFourPrimes_discreteLog_endpoint_finite`).
- Phase 11 ([Phase11DivisorSpectrum.lean](./ProofGen/Erdos479/Phase11DivisorSpectrum.lean)): Self-log reciprocal pairs (`selfLog_two_mul_mem_A`, `selfLog_mem_A`), admissible-partner theorem (`prime_dvd_four_pow_sub_mem_admissibleFourPrimes`), self-log supply bridge (`selfLogSupply_implies_infinite`), composite divisor-spectrum criterion (`composite_spectrum_mem_A`), and the Fermat-on-base power transfer (`mem_A_prime_mul_of_prime_dvd_two_pow_sub`).
- Phase 12 ([Phase12SupplyEquivalence.lean](./ProofGen/Erdos479/Phase12SupplyEquivalence.lean)): Supply dictionary (`four_pow_sub_dvd_iff_modEq_discreteLog`: `p ∣ 4^q - k ↔ q ≡ a [MOD orderOf (4 : ZMod p)]`), half-bound (`orderOf_four_dvd_half`), unit discrete logs (`gcd_pow_discreteLog_orderOf`), divisor dichotomy (`prime_dvd_four_pow_sub_dichotomy`), and the odd-`k` supply bridge (`selfLogSupplyOdd_implies_infinite`).
- Phase 13 ([Phase13FactorizedTarget.lean](./ProofGen/Erdos479/Phase13FactorizedTarget.lean)): Carmichael sharpness (`compositeSharp_of_squarefree_carmichael`), the Carmichael divisor bridge (`carmichael_divisor_mem_A`), the new transfer chain `3·A(5) ⊆ A(125)` (`three_mul_mem_A_125_of_mem_A_five`, `A_125_infinite_of_A_five_infinite`), the homogeneity rigidity core (`eq_two_pow_of_infinite_prime_dvd_sub`), and the square-target parity obstruction (`not_selfLog_of_mod_eight`).
- Phase 14 ([Phase14CoherentPool.lean](./ProofGen/Erdos479/Phase14CoherentPool.lean)): Coherent-pool criterion (`coherent_pool_mem_A`), fixed-exponent pool finiteness (`finite_pool_of_ne_two_pow`), and signed-pair obstructions for square targets (`dvd_c_mul_c_sub_one_of_mem_sq`, `dvd_c_mul_c_add_one_of_mem_sq`).
- Phase 15 ([Phase15OddSupply.lean](./ProofGen/Erdos479/Phase15OddSupply.lean), [Phase15NestedTower.lean](./ProofGen/Erdos479/Phase15NestedTower.lean), [Phase15HDBridge.lean](./ProofGen/Erdos479/Phase15HDBridge.lean)): Odd-track supply dictionary and `ReciprocalTwoPrimeSupply ↔ TrackFPairHypothesis` equivalence, nested-order tower step, and the conditional averaged bridge `HDPrimeHalf → ReciprocalFourPrimeSupply` (character orthogonality formalized; the analytic hypothesis remains open).
- Phase 16 ([Phase16OddInfinitude.lean](./ProofGen/Erdos479/Phase16OddInfinitude.lean), [Phase16HDBridgeTwo.lean](./ProofGen/Erdos479/Phase16HDBridgeTwo.lean)): Base-2 admissible infinitude iff `k ∉ {-1,0,1}` and the base-2 averaged bridge `HDPrimeHalfTwo → ReciprocalTwoPrimeSupply` (orthogonality formalized; analytic hypothesis open).
- Phase 17 ([Phase15HDBridge.lean](./ProofGen/Erdos479/Phase15HDBridge.lean), [Phase16HDBridgeTwo.lean](./ProofGen/Erdos479/Phase16HDBridgeTwo.lean)): Smoothness dichotomy in both tracks (`omegaFour_eq_zero_iff_smooth`, `omegaTwo_eq_zero_iff_smooth`) and bounded-hit packaging.
- Phase 18 ([Phase15HDBridge.lean](./ProofGen/Erdos479/Phase15HDBridge.lean), [Phase16HDBridgeTwo.lean](./ProofGen/Erdos479/Phase16HDBridgeTwo.lean)): Divergence packaging in both tracks (`tendsto_main*_of_eventually_omega*_pos_of_tendsto_sumInvTotient`): eventual `ω ≥ 1` plus `Σ 1/φ(d_p) = ∞` implies `Main → ∞`.
- Phase 19 ([Phase19ABC.lean](./ProofGen/Erdos479/Phase19ABC.lean)): Conditional ABC bridge (`omegaFour_pos_eventually_of_abcPow10`): `AbcPow10` (abc at ε = 1/10, a hypothesis) implies eventual non-smoothness for every fixed `k ≠ 0`, via the PNT primorial bound and the gcd-divided triple.
- Phase 20 ([Phase20AbcBridge.lean](./ProofGen/Erdos479/Phase20AbcBridge.lean)): RPow bridge (`abcConjecture_imp_abcPow10`, `omegaFour_pos_eventually_of_abcConjecture`): the full abc conjecture implies eventual non-smoothness at base 4; base-2 primorial obstruction (`no_primorial_constant_for_base_two`); reciprocal reductions (`inv_le_invTotientFour/Two`, `tendsto_sumInvTotient*_of_tendsto_sumInvPrime*`).
- Phase 21 ([Phase21ErrorBridge.lean](./ProofGen/Erdos479/Phase21ErrorBridge.lean)): Per-prime error barrier (`errFour_le_totient_mul_mainTermFour`) and complete conditional chains (`solutionSet_infinite_of_abcConjecture_..._of_isLittleO_errFour`): abc + `Σ_{P_k}1/p=∞` + `err=o(main)` ⟹ infinite. Phases 9–20 committed as `eef260a`.
- Phase 23 ([Phase23HTAD.lean](./ProofGen/Erdos479/Phase23HTAD.lean)): HT-AD averaged first-moment hypothesis (`HTADFour/Two`, `signedEquidHyp*_of_HTAD`, `HTAD*_of_isLittleO_err`) with complete chains, k=−3 conditional corollaries, and six explicit witnesses `5, 917, 3223, 62911, 329129, 395819 ∈ A (-3)` (complete census p≤10⁶, q≤10⁷).
- Phase 24 ([Phase24AvgChar.lean](./ProofGen/Erdos479/Phase24AvgChar.lean)): Averaged character-sum form of HT-AD (`HTAD*_iff_AvgCharHyp*`, per-prime identities extracted, complete AvgChar chains) and k=36 witnesses `1738, 21338 ∈ A 36` (complete census: exactly 2 seeds).
- Phase 25 ([Phase25MV.lean](./ProofGen/Erdos479/Phase25MV.lean)): Mean-value double-sum form (`MVHyp*_iff_AvgCharHyp*`, rearrangements `avgCharSum*_per_prime`) with complete MV chains, and k=27 census (exactly 1 pair seed `174934013`, Lean-certified).
- Phase 26 ([Phase26LSQ.lean](./ProofGen/Erdos479/Phase26LSQ.lean)): Large-sieve-strength off-diagonal layer — Parseval identities, `OffDiag*`/`LSQHyp*` definitions, defect bounds, Cauchy–Schwarz barrier (`norm_AvgCharSum*_sq_le`). LSQHyp plausibly true but proved insufficient for HT-AD (countermodels + √N loss).
- Phase 27 ([Phase27BM.lean](./ProofGen/Erdos479/Phase27BM.lean)): Bilinear first-moment hypothesis (`BMHyp*`, uniform over bounded β) with specialization derivation `HTAD*_of_BMHyp*` and complete BM chains; k=6 census (exactly 1 seed `6611474`, Lean-certified alias).
- Phase 28 ([Phase28BMResp.lean](./ProofGen/Erdos479/Phase28BMResp.lean)): Periodic-coefficient bilinear layer (`BMRespHyp*` fixed modulus M, hierarchy from BMHyp, specialization `HTAD*_of_BMRespHyp*`, complete chains). BMRespHyp is stronger than HT-AD, weaker than BMHyp; plausibility conditional on gcd-bias vanishing.
- Phase 29 ([Phase29QSide.lean](./ProofGen/Erdos479/Phase29QSide.lean)): Q-side double-count identity (`avgCharPair*_eq`, `AvgCharDoubleSum*_eq_QSide`, `QSHyp*_iff_HTAD*`) — direct HT-AD attack blocked at singleton fibres (e_q>X) per audit; outside-HD′ mechanisms (pools/self-log) hunted, none found.
- Phase 30 ([Phase30Split.lean](./ProofGen/Erdos479/Phase30Split.lean)): Small/large order split — free fixed-Y small part (`smallOrdHyp*_of_tendsto_main*`), fixed-Y equivalence `largeOrdHyp*_iff_HTAD`, signed⇏HT-AD countermodel; boundary-map survey [`research/phase30/PHASE30_BOUNDARY_MAP.md`](./research/phase30/PHASE30_BOUNDARY_MAP.md).
- Phase 31 ([Phase31Dyadic.lean](./ProofGen/Erdos479/Phase31Dyadic.lean)): Dyadic uniformity in d_p — partition identities, per-d free finiteness, `UniDyadicHyp*` uniform-rate hypothesis with derivation `HTAD*_of_UniDyadicHyp` and complete chains. Uniform rate heuristic-false (fixed-j blocks → nonzero constants); per-block o(Main) plausible.
- Phase 32 ([Phase32TopBlock.lean](./ProofGen/Erdos479/Phase32TopBlock.lean)): Top dyadic block attack — moving-threshold split at X/4, CS bound `smallMovingSum*_sq_le`, `SmallMovingBoundHyp*` (heuristic-false by ~10⁶, CS route dead), `TopBlockHyp*` (plausible truncated, singleton regime), complete top-block chains.
- Phase 33 ([Phase33Adjoin.lean](./ProofGen/Erdos479/Phase33Adjoin.lean)): Adjoin-iteration mechanism outside HD′ — `AdjoinableHyp`/`AdjoinableAboveHyp`, iteration steps, infinitude from one seed (`solutionSet_infinite_of_adjoinableHyp`, k=27 corollary). Chains length 0 at all 12 seeds (k^p congruence fails).
- Phase 34 ([Phase34TopChar.lean](./ProofGen/Erdos479/Phase34TopChar.lean)): Top-block character sums — t_p=1 characterization (`ordFour_eq_half_of_gt`), cast identities, `UTCHyp*` (uniform top Chebotarev form) with derivations and complete UTC chains. Uniform Chebotarev blocked at every θ (exact error budget, audit).
- Phase 35 ([Phase35TopT1.lean](./ProofGen/Erdos479/Phase35TopT1.lean)): t_p=1 top regime — filter characterization (`filter_top_eq_t1Four`), `TopT1CharSum*` identities, `UTCHyp1*` with derivations, top CS bounds, complete UTCHyp1 chains. UTCHyp1 ≡ UTCHyp (filter equality); uniform Chebotarev blocked at every θ (exact budget).
- Phase 36 ([Phase36Comp.lean](./ProofGen/Erdos479/Phase36Comp.lean)): Composite Carmichael-divisor supply outside prime-hit HD′ — `compHitDivsFour`, `mem_A_of_compHit` (via Phase 13 criterion), `solutionSet_infinite_of_CompSupplyHypFour`. Composite hits are abundant (divisor scale (log X)³) but class equidistribution is HT-AD-strength.
- Phase 37 ([Phase37Sharp.lean](./ProofGen/Erdos479/Phase37Sharp.lean)): Sharp (relaxed) composite supply — exact `CompositeSharp` filter (`sharpCompHitDivsFour`, no Squarefree req), `mem_A_of_sharpCompHit` via Phase 11 criterion, Carmichael⊆sharp inclusion, `SharpCompSupplyHypFour` infinitude chain. Sharp census beyond Carmichael box pending audit.
- Phase 38 ([Phase38DivEquid.lean](./ProofGen/Erdos479/Phase38DivEquid.lean)): Divisor-class first-moment equidistribution — all-squarefree divisor hits (`allSqfreeDivsFour`, ω′-main term `divMainFour`), `tendsto_divMainFour_of_eventually_omega`, `DivEquidHypFour` ⟹ arbitrarily large divisor hits (`exists_gt_of_DivEquid`). Hits alone give no A(k) elements (sharpness missing).
- Phase 39 ([Phase39Density.lean](./ProofGen/Erdos479/Phase39Density.lean)): Reciprocal divergence from positive density — `DensityHypFour` (lower density of admissible primes), PNT π-bounds, `tendsto_sumInvPrimeFour_of_DensityHyp` (geometric blocks R>16/c + harmonic; no AP uniformity). DensityHyp open (GRH-Chebotarev strength; Hooley fixed-index route). Empirical ratios stable ≥0.19.
- Phase 40 ([Phase40Sector.lean](./ProofGen/Erdos479/Phase40Sector.lean)): Fixed-index (j=2) sector — `sectorTwoFour`/`sectorLeFour`, `SectorDensityHypFour` ⟹ DensityHypFour ⟹ Σ_{P_k}1/p→∞ chain (Phases 39–40), divMain/hit corollaries. Sector density open (Hooley unconditionality audit pending). Sector carries 75–89% of P_k mass empirically.
- Phase 41 ([Phase41UB.lean](./ProofGen/Erdos479/Phase41UB.lean)): UB formalized — unconditional double-Möbius identity `sectorCard_eq_moebius`, FinPass decomposition (`finPass_card_le`), per-prime UB (Bad≪π(X)/ℓ²) + finite-pass + large-tail package `SectorUBHypFour` ⟹ sector density ⟹ Σ1/p→∞. TailAbs route refuted (multiplicity countermodel). Boundary map updated Phases 31–40.
- Phase 42 ([Phase42LargeTail.lean](./ProofGen/Erdos479/Phase42LargeTail.lean)): Large tail discharged unconditionally — `LargeTailHypFour_of_ne` (k∉{1,−1}) by elementary divisor counting (ω≤log₂, small-order bound ≪Y² at Y=√X/(2logX)); `SectorUBHypFour'` drops the large-tail input. Exceptions k=±1 sharp (positive density).
- Phase 43 ([Phase43Split.lean](./ProofGen/Erdos479/Phase43Split.lean)): FinPass reduced to complete-splitting densities — exact finite inclusion–exclusion `finPassCard_eq_sum_split` (no tail), `SectorSplitHypFour` (uniform c_{m,n}>0 + δ(y₁)≥δ), derivation to sector density with intermediate UB. Split densities open (identity-class Frobenius density; ζ_K infrastructure absent from Mathlib). K_{m,n} nonabelian correction; k=−30 δ∞ corrected to 0.182786.
- Phase 44 ([Phase44SplitDensity.lean](./ProofGen/Erdos479/Phase44SplitDensity.lean)): ψ_K foundations — prime ideals of bounded norm, `psiK`, `PrimeIdealTheoremHyp`, elementary bounds + prime-power tail (`psiK_le_psiK1_add`). ζ_K discharge BLOCKED at analytic continuation (Mathlib: real-axis residue only, no error terms); isolation needs Galois form (Phase 45). Degree formula verified ≤1.6%.
- Phase 45 ([Phase45Isolation.lean](./ProofGen/Erdos479/Phase45Isolation.lean)): Split-prime isolation proved — PIT + IsGalois ⟹ π_split/π → 1/[K:ℚ] (`tendsto_split_density`), via fiber decomposition |ψ_K−n·θ_split|≤(2n√x+n|D|)log x, Σef fiber cardinalities, Galois f-uniformity vanishing. PIT itself open (ζ_K continuation).
- Phase 46 ([Phase46Euler.lean](./ProofGen/Erdos479/Phase46Euler.lean)): ζ_K rational Euler product proved — ideal-count multiplicativity (unique factorization Equiv), Re s>1 summability via partial summation, `dedekindZeta_eq_eulerProduct`. K_{m,n} ℂ-adjoin construction audited (scratch-verified); local factors/continuation/PIT remain.
- Phase 47 ([Phase47Seeds.lean](./ProofGen/Erdos479/Phase47Seeds.lean)): 89 new kernel-verified seed witnesses from a direct census (51 pair-route + 38 large) (87 k scanned to NMAX ≥ 20M, 746 hits; one witness per newly covered k plus 3763/1803962∈A12, 1010∈A14, 2951∈A20; follow-up `Phase47LargeSeeds`: +38 large direct-decide witnesses, 89 total). Infinitude remains open.
- Phase 48 ([Phase48Seeds.lean](./ProofGen/Erdos479/Phase48Seeds.lean)): infinitude hunt — stale workers killed; T_k/adjoin iteration tested across census (chains ≤3 steps within prime bound, no mechanism); direct-decide ceiling located (16,297,953 pass / 17,009,517 fail); +110 kernel-verified witnesses (199 total). Erdős 479 remains open.
- Phase 49 ([Phase49Adjoin.lean](./ProofGen/Erdos479/Phase49Adjoin.lean)): adjoin continuation beyond 1.1×10⁶ tested at all stop points (per-prime to 10⁸; primorial extraction + cofactor primality) — exactly 3 continuations, all kernel-verified (5629636791∈A98, 91·P∈A37, 42·104715393121∈A22); all other stops terminate within bound. No infinitude; Erdős 479 open.
- Phase 50 ([Phase50Adjoin.lean](./ProofGen/Erdos479/Phase50Adjoin.lean)): Brent Pollard factoring of remaining ≤600-bit cofactors of `2^n−k` found 5 qualifying adjoin primes `>10⁸` at `k=-26,-10,-34`; all five single-step continuations kernel-verified; sequential adjoins fail in all orders. No infinitude; Erdős 479 open.
- Phase 51 ([Phase51Factor.lean](./ProofGen/Erdos479/Phase51Factor.lean)): Montgomery ECM (pure Python, validated ladder) on remaining unresolved cofactors at 12 stop points — no qualifying adjoin prime found; `2^207−98` now fully factored (kernel-verified), so the `k=98` chain provably terminates. No infinitude; Erdős 479 open.
- Phase 52 ([Phase52Adjoin.lean](./ProofGen/Erdos479/Phase52Adjoin.lean)): higher-B1 ECM campaign (360 curves, B1≤3×10⁶) on unresolved cofactors found exactly 2 qualifying adjoin primes (`k=82`, `k=94`), both kernel-verified; successors have `L>10⁸` (rigorous termination within bound). No infinitude; Erdős 479 open.
- Phase 53 ([Phase53LocalFactor.lean](./ProofGen/Erdos479/Phase53LocalFactor.lean)): prime-ideal local factor identity + global Euler product `ζ_K(s)=∏'_{𝔭}(1−N𝔭^{-s})^{-1}` (Re s>1) proved in Lean (counting equiv, pi-geometric HasSum, sigma-fiber assembly, sigma≃height-one equiv). Continuation/nonvanishing/PIT remain open; no infinitude.
- Phase 54 (`Phase53LocalFactor.lean` Phase-54 part): `K_{m,n}` constructed in Lean (ℂ-adjoin `ℚ(ζ_{2l},4^{1/2m},k^{1/2n})`), NumberField instance, internal cyclotomic subfield `Fcyc` with finrank `φ(2l)` + tower formula, and `isGalois_KMN`. Splitting characterization + degree closed form + PIT remain open; no infinitude.
- Phase 55 ([Phase55Kummer.lean](./ProofGen/Erdos479/Phase55Kummer.lean)): Kummer ingredients toward relative Kummer–Dedekind Lemma R — ℤ/p power criterion `exists_pow_zmod_iff`, primitive roots `exists_primitive_root_zmod`, residue-field glue `quotientEquivZModOfInertiaDegEqOne`, denominator clearing `exists_denom_ringOfIntegers`, and conductor Lemma C1 `exists_conductor_denom`. Lemma R + splitting characterization + degree closed form + PIT remain open; no infinitude.
- Phase 56 ([Phase56LemmaR.lean](./ProofGen/Erdos479/Phase56LemmaR.lean)): relative Kummer–Dedekind Lemma R proved — relativized `f`/`e` formulas over `𝓞F`, factor criterion, root step, and `lemmaR`: every prime over `𝔓` has `e=f=1` iff `ā` is an `N`-th power in `𝓞F/𝔓` (conductor coprime, `p∤N`, `N∣p-1`). Splitting assembly + degree closed form + PIT remain open; no infinitude.
- Phase 57 ([Phase57Conductor.lean](./ProofGen/Erdos479/Phase57Conductor.lean)): conductor bound (G2 bridge) — one nonzero `d ∈ 𝓞F` in the conductor comap, coprime at `𝔓` when `d ∉ 𝔓`, exceptions divide `|Norm(d)|` (`exists_conductor_bound`). Splitting assembly + degree closed form + PIT remain open; no infinitude.
- Phase 58 ([Phase58Split.lean](./ProofGen/Erdos479/Phase58Split.lean)): splitting-assembly infrastructure — `Falpha = Fcyc(α)` inside `K_{m,n}`, integral generators `alphaO`/`betaO` with power laws `α^(2m)=4`, `β^(2n)=k`, NumberField instances, primitive generation at both Lemma R steps. Cyclotomic step + tower assembly remain open; no infinitude.
- Phase 59 ([Phase59Cyclotomic.lean](./ProofGen/Erdos479/Phase59Cyclotomic.lean)): cyclotomic step — every prime over `p` in `𝓞Fcyc` has `e=f=1` iff `2l ∣ p-1` (`p ∤ 2l`), plus tower splitting lemmas for `e`/`f`. Tower assembly + degree closed form + PIT remain open; no infinitude.
- Phase 60 ([Phase60Assembly.lean](./ProofGen/Erdos479/Phase60Assembly.lean)): splitting characterization proved — `splitCompletely (K_{m,n}) p ↔ levelPred m n k p` for all `p` outside finite exceptions (conductor norms + discriminant), by two Lemma R applications through the tower. Degree closed form + PIT remain open; no infinitude.
- Independent Programme E ([ProgrammeE.lean](./ProofGen/Erdos479/ProgrammeE.lean)): Teichmüller stabilization in `ZMod (p^E)`, fixed-prime power finiteness except `(p, k) = (3, -1)` (`finite_prime_pow_mem_A_of_not_novak`), and prime cyclotomic/Mersenne norm finiteness except `k = 2` (`finite_mersenne_prime_mem_A_of_ne_two`, `mersenne_prime_mem_A_two`).
- [Main.lean](./ProofGen/Erdos479/Main.lean): Top-level unified entrypoints.

## Research Reports & Status
- **Status**: `Erdos479Statement` remains **OPEN** on $K_{\mathrm{remaining}}$ (`8840` build jobs, `556` audited Lean declarations, standard axioms only; Phases 9–20 committed as `eef260a`, Phase 21 committed (3c20d51)).
- See the unified report index at [reports/README.md](./reports/README.md), [Phase 14 Verification Report](./research/phase14/PHASE14_VERIFICATION_REPORT.md), [Phase 13 Verification Report](./research/phase13/PHASE13_VERIFICATION_REPORT.md), [Phase 12 Verification Report](./research/phase12/PHASE12_VERIFICATION_REPORT.md), [Phase 11 Verification Report](./research/phase11/PHASE11_VERIFICATION_REPORT.md), [Phase 10 Final Report](./research/phase10/PHASE10_FINAL_REPORT.md), [Phase 9 Final Report](./reports/erdos-479/phase9/PHASE9_FINAL_REPORT.md), and [erdos-479-research/STATUS.md](./erdos-479-research/STATUS.md).
