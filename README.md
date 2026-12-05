# ProofGen — Formal Verification of Open Math Problems (WOWII Conjecture 84)

**ProofGen** is a Lean 4 + Mathlib4 formal verification repository configured with strict zero-`sorry`, zero-custom-axiom rules ([AGENTS.md](./AGENTS.md)) and the `proofgen-verifier` workspace plugin ([.agents/plugins/proofgen-verifier](./.agents/plugins/proofgen-verifier)).

## Summary of Work & Honest Results

1. **Open Problem Discovery & Scoring** ([PROBLEM_SCORING.md](./PROBLEM_SCORING.md)):
   - Sourced 10 genuinely open (`@[category research open]`) problems from [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) and [erdosproblems.com](https://www.erdosproblems.com).
   - Scored all 10 problems and selected **WOWII Conjecture 84** (`35/40`):
     > For every finite simple connected graph $G$ with $\delta(G) > 0$,
     > $$\mathrm{tree}(G) \ge \frac{2 \cdot \mathrm{rad}(G)}{\delta(G)},$$
     > where $\mathrm{tree}(G)$ is the maximum number of vertices in an induced subtree of $G$, $\mathrm{rad}(G)$ is the radius, and $\delta(G)$ is the minimum degree.

2. **Machine-Verified Lean 4 Proofs** (exit code `0` via `lake build`, zero `sorry`s, standard axioms `[propext, Classical.choice, Quot.sound]` only):
   - [ProofGen/Conjecture84.lean](./ProofGen/Conjecture84.lean): Formal definitions of `eccentricity`, `radius`, `largestInducedTreeSize`, and `Conjecture84Statement`.
   - [ProofGen/Conjecture84Lemmas.lean](./ProofGen/Conjecture84Lemmas.lean): Finiteness of `eccentricity` and `radius`, `rad_add_one_le_largestInducedTreeSize` ($\mathrm{tree}(G) \ge \mathrm{rad}(G) + 1$), and **`conjecture84_minDegree_two`** (all $\delta(G) \ge 2$).
   - [ProofGen/Conjecture84Cases.lean](./ProofGen/Conjecture84Cases.lean): **`conjecture84_case_radius_le_one`** (all $\mathrm{rad}(G) \le 1$) and `largestInducedTreeSize_eq_card_of_isTree`.
   - [ProofGen/Conjecture84Rad2.lean](./ProofGen/Conjecture84Rad2.lean): **`conjecture84_rad2_minDeg1`** ($\delta(G) = 1, \mathrm{rad}(G) = 2 \implies \mathrm{tree}(G) \ge 4$).
   - [ProofGen/Conjecture84Rad3.lean](./ProofGen/Conjecture84Rad3.lean): **`conjecture84_rad3_minDeg1`** ($\delta(G) = 1, \mathrm{rad}(G) = 3 \implies \mathrm{tree}(G) \ge 6$).
   - [ProofGen/Conjecture84Trees.lean](./ProofGen/Conjecture84Trees.lean): **`diam_add_one_le_largestInducedTreeSize`** ($\mathrm{tree}(G) \ge \mathrm{diam}(G) + 1$) and **`conjecture84_of_two_rad_sub_one_le_diam`** (all $2 \cdot \mathrm{rad}(G) - 1 \le \mathrm{diam}(G)$).
   - [ProofGen/Conjecture84DiamBound.lean](./ProofGen/Conjecture84DiamBound.lean): **`rad_le_diam_sub_one_of_minDegree_one`** & **`rad_le_diam_sub_one_of_rad_ge_two`** (when $\delta(G) = 1$ and $\mathrm{rad}(G) \ge 2$, $\mathrm{rad}(G) + 1 \le \mathrm{diam}(G)$, eliminating $\mathrm{diam}(G) = \mathrm{rad}(G)$).
   - [ProofGen/Conjecture84General.lean](./ProofGen/Conjecture84General.lean): **`conjecture84_isTree`** (all trees `G.IsTree`) and **`two_mul_rad_le_tree_of_leaf_ecc`** (all $\delta(G) = 1$ graphs where a leaf's neighbor $v$ satisfies $2 \cdot \mathrm{rad}(G) - 2 \le \mathrm{ecc}(v)$).
   - [ProofGen/Conjecture84Rad4.lean](./ProofGen/Conjecture84Rad4.lean): **`five_le_diam`**, **`conjecture84_rad4_minDeg1_of_ecc_ge_six`**, and **`conjecture84_rad4_minDeg1_of_diam_ge_seven`** for $\mathrm{rad}(G) = 4, \delta(G) = 1$.
   - [ProofGen/Conjecture84Rad4Ecc5.lean](./ProofGen/Conjecture84Rad4Ecc5.lean): **`conjecture84_rad4_minDeg1_of_ecc_eq_five`** (complete proof for $\mathrm{rad}(G) = 4, \delta(G) = 1$ with a leaf neighbor of eccentricity $5$).
   - [ProofGen/Conjecture84Rad4Ecc4.lean](./ProofGen/Conjecture84Rad4Ecc4.lean) (with `Core`, `LemmaM`, `CaseA3`, `CaseA1`, `CaseBranchBad`, `CaseBranch`): **`eight_le_of_rad4_ecc4`** and **`conjecture84_rad4_minDeg1`** (complete proof for all $\mathrm{rad}(G) = 4, \delta(G) = 1$ graphs).
   - [ProofGen/Conjecture84CoreHelpers.lean](./ProofGen/Conjecture84CoreHelpers.lean): **`isTree_insert_of_unique_adj`**, **`no_one_neighbor_of_lt`**, and **`two_add_dist_le_tree_of_leaf`** (generalized core helpers).
   - [ProofGen/Conjecture84Main.lean](./ProofGen/Conjecture84Main.lean): **`conjecture84_verified_regimes`** unifying all verified regimes (now covering all $\mathrm{rad}(G) \le 4$).
   - [ProofGen/Conjecture199.lean](./ProofGen/Conjecture199.lean): Formalization of **WOWII Conjecture 199** ($\mathrm{tree}(G) - 2 \le \kappa(G) \implies$ Hamiltonian path), proving **`alpha_le_two_of_tree_le_three`**, **`hamPath_of_alpha_le_two`**, **`conjecture199_of_tree_le_three`**, and **`conjecture199_of_kappa_le_one`** (settling all $\kappa(G) \le 1$ and $\mathrm{tree}(G) \le 3$ cases).

3. **Computational Verification & Remaining Open Core** ([findings/](./findings/)):
   - Exhaustive check of all **828,962** labeled connected $\delta(G) = 1$ graphs ($n = 4..7$), **65,000** random graphs ($n = 8..16$), **41,251** targeted/annealing graphs, **3,674** $\mathrm{rad} = 3, \delta = 1$ graphs ($n = 10..20$), **8,320** structured + tabu/SA graphs ($n = 10..24$), **7,327** $\mathrm{rad} \ge 4$ graphs ($n = 9..28$, `hunt_r4.js`), **10,295** $\mathrm{rad} \ge 5$ core graphs (`hunt_r5_plus.js`), and **73** cages / generalized Petersen / Cartesian products / regular graphs + leaves (`test_induced_cages.js`): **0 counterexamples** found.
   - **Honest Scope**: Conjecture 84 is completely machine-verified in Lean 4 for all $\delta(G) \ge 2$, all $\mathrm{rad}(G) \le 4$, all trees `G.IsTree`, all $2 \cdot \mathrm{rad}(G) - 1 \le \mathrm{diam}(G)$, and all $\delta(G) = 1$ graphs with a leaf neighbor of eccentricity $\ge 2 \cdot \mathrm{rad}(G) - 2$. What remains open is non-tree $\delta(G) = 1$ graphs with $\mathrm{rad}(G) \ge 5$, $\mathrm{rad}(G) + 1 \le \mathrm{diam}(G) \le 2 \cdot \mathrm{rad}(G) - 2$, and every leaf neighbor having $\mathrm{ecc}(v) \le 2 \cdot \mathrm{rad}(G) - 3$.

## Verification Commands

```powershell
lake build
```

All theorems depend only on `[propext, Classical.choice, Quot.sound]`.
