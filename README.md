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
- [Main.lean](./ProofGen/Erdos479/Main.lean): Top-level unified entrypoints.

## Research Reports & Status
- **Status**: `Erdos479Statement` remains **OPEN** on $K_{\mathrm{remaining}}$ (`8246` build jobs, `348` audited Lean declarations, standard axioms only).
- See the unified report index at [reports/README.md](./reports/README.md), [Phase 9 Final Report](./reports/erdos-479/phase9/PHASE9_FINAL_REPORT.md), [Phase 9 Verification Report](./reports/erdos-479/phase9/PHASE9_VERIFICATION_REPORT.md), and [erdos-479-research/STATUS.md](./erdos-479-research/STATUS.md).
