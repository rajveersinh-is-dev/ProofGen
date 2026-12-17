# ProofGen — Formal Verification Mega-Repository

**ProofGen** is a multi-problem Lean 4 + Mathlib4 formal verification repository configured with strict zero-`sorry`, zero-custom-axiom verification rules ([AGENTS.md](./AGENTS.md)) and the `proofgen-verifier` workspace plugin ([.agents/plugins/proofgen-verifier](./.agents/plugins/proofgen-verifier)).

Every theorem in `ProofGen` is required to:
1. Build cleanly via `lake build` with exit code `0` and zero `declaration uses 'sorry'` warnings.
2. Depend only on the standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]` (verified via `#print axioms` and the axiom audit in [Tests/AxiomAudit.lean](./Tests/AxiomAudit.lean)).

---

## Verified Problems Index

| Problem | Namespace / Entrypoint | Machine-verified Scope | Open / Remaining |
|---|---|---|---|
| **WOWII Conjecture 84** | `ProofGen.Conjecture84` ([Conjecture84Main.lean](./ProofGen/Conjecture84Main.lean)) | **Proved unconditionally**: `conjecture84 : Conjecture84Statement` (`conjecture84_unconditional` in [Conjecture84CutVertex.lean](./ProofGen/Conjecture84CutVertex.lean)), via Gebendorfer's cut-vertex theorem (Gebendorfer 2026; `ProblemHunter/wowii84-lean`, Apache-2.0) and the locally proved Erdős–Saks–Sós bound ([Conjecture84TreeBound.lean](./ProofGen/Conjecture84TreeBound.lean)). Finer-grained conditional regimes remain assembled by `conjecture84_verified_regimes` ($\delta(G) \ge 2$, $\mathrm{rad}(G) \le 4$, $2\cdot\mathrm{rad}(G)-1 \le \mathrm{diam}(G)$, trees `G.IsTree`, and leaf-neighbor $2\cdot\mathrm{rad}(G) - 3 \le \mathrm{ecc}(v)$); separately, $\mathrm{ecc}(v) = 2\cdot\mathrm{rad}(G) - 4$ is formally **reduced** to `S1Config` by `ecc_two_mul_rad_sub_four_reduces_to_S1` | None |
| **WOWII Conjecture 199** | `ProofGen.Conjecture199` ([Conjecture199.lean](./ProofGen/Conjecture199.lean)) | **Partial**: $\mathrm{tree}(G) \le 3$ (`conjecture199_of_tree_le_three`), $\kappa(G) \le 1$ (`conjecture199_of_kappa_le_one`), $\alpha(G) \le 2 \Rightarrow$ Hamiltonian path (`hamPath_of_alpha_le_two`) | **`Conjecture199Statement` is not proved in full generality.** Open: $\kappa(G) \ge 2$ and $\mathrm{tree}(G) \ge 4$ |

> **Scope note.** `Conjecture84Statement` is proved unconditionally (`conjecture84`); `conjecture84_verified_regimes` still records the individual conditional regimes, and the $\mathrm{ecc}(v) = 2r - 4$ layer is only a formal reduction to `S1Config`. `Conjecture199Statement` is **not** proved in full generality: the verified cases are $\mathrm{tree}(G) \le 3$, $\kappa(G) \le 1$, and $\alpha(G) \le 2 \Rightarrow$ Hamiltonian path.

Problem discovery and scoring notes are tracked in [PROBLEM_SCORING.md](./PROBLEM_SCORING.md).

---

## Repository Layout & Adding New Problems

```text
ProofGen/
├── ProofGen.lean                      # Root import barrel (grouped by problem)
├── ProofGen/
│   ├── Basic.lean                     # Shared utilities across problems
│   ├── Conjecture84.lean              # Definitions + Conjecture84Statement
│   ├── Conjecture84Lemmas.lean
│   ├── Conjecture84Cases.lean
│   ├── Conjecture84CoreHelpers.lean
│   ├── Conjecture84Rad2.lean
│   ├── Conjecture84Rad3.lean
│   ├── Conjecture84Rad4.lean
│   ├── Conjecture84Rad4Ecc5.lean
│   ├── Conjecture84Rad4Ecc4.lean      # + Rad4Ecc4Core / LemmaM / CaseA3 / CaseA1 /
│   │                                  #   CaseBranchBad / CaseBranch
│   ├── Conjecture84Ecc2rMinus3.lean
│   ├── Conjecture84Ecc2rMinus4Core.lean
│   ├── Conjecture84Rad5Ecc6LemmaM.lean
│   ├── Conjecture84Trees.lean
│   ├── Conjecture84TreeBound.lean
│   ├── Conjecture84CutVertex.lean      # Gebendorfer cut-vertex theorem + unconditional Conj. 84
│   ├── Conjecture84DiamBound.lean
│   ├── Conjecture84General.lean
│   ├── Conjecture84Main.lean          # conjecture84 (unconditional) + verified regimes
│   └── Conjecture199.lean
├── Tests/
│   ├── AxiomAudit.lean                # Axiom audit of the compiled library
│   └── SanityTests.lean               # Sanity checks for statements and invariants
├── findings/                          # Counterexample hunts, proof blueprints, scripts
│   ├── README.md                      # Index + verification status of every finding
│   ├── run_checks.js                  # Reproducible computational checks
│   └── <problem>_*.{md,js,py}          # Keep new problem notes/scripts prefixed or in subfolders
├── AGENTS.md                          # Mandatory Lean verification & axiom rules
└── lakefile.toml                      # Lean 4 + Mathlib4 build configuration
```

### Checklist for Adding a New Problem
1. Create `ProofGen/<Problem>.lean` (or `ProofGen/<Problem>/Core.lean`, `Main.lean`, etc.) inside a dedicated namespace `ProofGen.<Problem>`.
2. Add the new module imports under a new `-- ## <Problem Name>` section in [ProofGen.lean](./ProofGen.lean).
3. Place any exploratory scripts or mathematical writeups in `findings/` (e.g., `findings/<problem>/` or `findings/<problem>_*`) and record their status in [findings/README.md](./findings/README.md).
4. Run full verification before committing:
   ```powershell
   lake build
   lake env lean Tests/AxiomAudit.lean
   lake env lean Tests/SanityTests.lean
   node findings/run_checks.js
   ```
   and confirm `#print axioms <theorem>` prints only `[propext, Classical.choice, Quot.sound]`.
5. Add a row to the **Verified Problems Index** table above.

---

## Module Details

### WOWII Conjecture 84 (`ProofGen.Conjecture84`)
> For every finite simple connected graph $G$ with $\delta(G) > 0$,
> $$\mathrm{tree}(G) \ge \frac{2 \cdot \mathrm{rad}(G)}{\delta(G)}.$$

- [Conjecture84.lean](./ProofGen/Conjecture84.lean): Formal definitions of `eccentricity`, `radius`, `largestInducedTreeSize`, and `Conjecture84Statement`. The statement is proved unconditionally as `conjecture84` (see [Conjecture84CutVertex.lean](./ProofGen/Conjecture84CutVertex.lean) and [Conjecture84Main.lean](./ProofGen/Conjecture84Main.lean)).
- [Conjecture84Lemmas.lean](./ProofGen/Conjecture84Lemmas.lean): Finiteness of `eccentricity` and `radius`, `rad_add_one_le_largestInducedTreeSize`, and `conjecture84_minDegree_two` (all $\delta(G) \ge 2$).
- [Conjecture84Cases.lean](./ProofGen/Conjecture84Cases.lean): `conjecture84_case_radius_le_one` (all $\mathrm{rad}(G) \le 1$) and `largestInducedTreeSize_eq_card_of_isTree`.
- [Conjecture84Rad2.lean](./ProofGen/Conjecture84Rad2.lean), [Conjecture84Rad3.lean](./ProofGen/Conjecture84Rad3.lean): Complete proofs for $\delta(G) = 1$, $\mathrm{rad}(G) \in \{2, 3\}$.
- [Conjecture84Rad4.lean](./ProofGen/Conjecture84Rad4.lean), [Conjecture84Rad4Ecc5.lean](./ProofGen/Conjecture84Rad4Ecc5.lean), [Conjecture84Rad4Ecc4.lean](./ProofGen/Conjecture84Rad4Ecc4.lean) (with `Rad4Ecc4Core`, `Rad4Ecc4LemmaM`, `Rad4Ecc4CaseA3`, `Rad4Ecc4CaseA1`, `Rad4Ecc4CaseBranchBad`, `Rad4Ecc4CaseBranch`): Complete proof for all $\delta(G) = 1, \mathrm{rad}(G) = 4$ (`eight_le_of_rad4_ecc4`).
- [Conjecture84Trees.lean](./ProofGen/Conjecture84Trees.lean), [Conjecture84TreeBound.lean](./ProofGen/Conjecture84TreeBound.lean), [Conjecture84DiamBound.lean](./ProofGen/Conjecture84DiamBound.lean), [Conjecture84General.lean](./ProofGen/Conjecture84General.lean): `conjecture84_isTree`, `two_mul_rad_sub_one_le_largestInducedTreeSize` (the Erdős–Saks–Sós 1986 bound $\mathrm{tree}(G) \ge 2\cdot\mathrm{rad}(G)-1$), `conjecture84_of_two_rad_sub_one_le_diam`, `rad_le_diam_sub_one_of_rad_ge_two`, and `two_mul_rad_le_tree_of_leaf_ecc` ($\mathrm{ecc}(v) \ge 2r - 2$).
- [Conjecture84CutVertex.lean](./ProofGen/Conjecture84CutVertex.lean): Gebendorfer's cut-vertex theorem `two_mul_rad_le_largestInducedTreeSize_of_cut_vertex` (a connected graph with a cut vertex has an induced tree on at least $2\cdot\mathrm{rad}(G)$ vertices) and the unconditional `conjecture84_unconditional`. Ported from `ProblemHunter/wowii84-lean` (Apache-2.0), the Lean 4 formalization of Gebendorfer (2026), substituting the local Erdős–Saks–Sós proof from `Conjecture84TreeBound.lean`.
- [Conjecture84CoreHelpers.lean](./ProofGen/Conjecture84CoreHelpers.lean): Shared core lemmas such as `no_one_neighbor_of_lt` and `isTree_insert_of_unique_adj`.
- [Conjecture84Ecc2rMinus3.lean](./ProofGen/Conjecture84Ecc2rMinus3.lean): `conjecture84_rad_ge_four_of_ecc_eq_two_mul_rad_sub_three` (all $r \ge 4, \delta(G) = 1, \mathrm{ecc}(v) = 2r - 3$).
- [Conjecture84Ecc2rMinus4Core.lean](./ProofGen/Conjecture84Ecc2rMinus4Core.lean), [Conjecture84Rad5Ecc6LemmaM.lean](./ProofGen/Conjecture84Rad5Ecc6LemmaM.lean): General $\mathrm{ecc}(v) = 2r - 4$ formal **reduction to `S1Config`** (open for elimination), and the $r = 5$ Lemma M/Seg `decide` infrastructure.
- [Conjecture84Main.lean](./ProofGen/Conjecture84Main.lean): `conjecture84 : Conjecture84Statement` (the unconditional theorem) and `conjecture84_verified_regimes` (conditional regime disjunction covering $\delta(G) \ge 2$, $\mathrm{rad}(G) \le 4$, $2\cdot\mathrm{rad}(G) - 1 \le \mathrm{diam}(G)$, `G.IsTree`, and leaf-neighbor $2\cdot\mathrm{rad}(G) - 3 \le \mathrm{ecc}(v)$).

### WOWII Conjecture 199 (`ProofGen.Conjecture199`)
- [Conjecture199.lean](./ProofGen/Conjecture199.lean): `vertexConnectivity`, `Conjecture199Statement`, `vertexConnectivity_eq_upstream` (proves `vertexConnectivity` equal to `upstreamVertexConnectivity`, a local transcription of the `formal-conjectures` definition), `alpha_le_two_of_tree_le_three`, `hamPath_of_alpha_le_two`, `conjecture199_of_tree_le_three`, and `conjecture199_of_kappa_le_one`. The full statement is **not** proved; the verified cases are `tree(G) ≤ 3`, `κ(G) ≤ 1`, and `α(G) ≤ 2` (which implies a Hamiltonian path).

### Verification & Reproducible Checks
- [Tests/AxiomAudit.lean](./Tests/AxiomAudit.lean): Axiom audit of the compiled library (`#print axioms`), expected result `[propext, Classical.choice, Quot.sound]`.
- [Tests/SanityTests.lean](./Tests/SanityTests.lean): Sanity checks for the formal statements and the graph invariants they use.
- [findings/run_checks.js](./findings/run_checks.js): Runs the reproducible computational checks stored in `findings/`.
- [.github/workflows/lean_action_ci.yml](./.github/workflows/lean_action_ci.yml): CI runs `lake build`, `lean-action`'s `axiom-audit`, a forbidden-escape scan (`sorry`/`admit`/`native_decide`/`unsafe`) across `ProofGen/` and `Tests/`, the two `Tests/` files, and `findings/run_checks.js`.

### License
Released under Apache 2.0 license; see [LICENSE](./LICENSE). Includes an Apache-2.0 port of `ProblemHunter/wowii84-lean` in [Conjecture84CutVertex.lean](./ProofGen/Conjecture84CutVertex.lean).
