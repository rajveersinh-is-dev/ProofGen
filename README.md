# ProofGen — Formal Verification Mega-Repository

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
| **Erdős Problem 479** | `ProofGen.Erdos479` ([Main.lean](./ProofGen/Erdos479/Main.lean)) | Infinitude for $k \in \{0, -1, 2^i, -2^i : i \ge 1\}$ (`erdos_479_known_infinite`), universal non-triviality $\forall k \neq 1, \exists n > 1 \in A(k)$ (`erdos_479_non_trivial`), prime-adjoining (`adjoin_prime_of_dvd`), global valuation & finite-prime-support barrier (`erdos_479_finite_support_barrier`), fixed-cofactor barrier (`erdos_479_fixed_cofactor_barrier`) | Infinitude for fixed $k \notin \{0, -1, 2^i, -2^i : i \ge 1\}$ (e.g. $k = 3, -3, 5, 6$) |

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
