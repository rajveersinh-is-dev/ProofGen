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
   - [ProofGen/Conjecture84Lemmas.lean](./ProofGen/Conjecture84Lemmas.lean): Finiteness of `eccentricity` and `radius` for connected graphs, chordlessness & treehood of induced shortest paths, `rad_add_one_le_largestInducedTreeSize` ($\mathrm{tree}(G) \ge \mathrm{rad}(G) + 1$), and **`conjecture84_minDegree_two`** (complete proof of Conjecture 84 for all $\delta(G) \ge 2$).
   - [ProofGen/Conjecture84Cases.lean](./ProofGen/Conjecture84Cases.lean): **`conjecture84_case_radius_le_one`** (complete proof for $\mathrm{rad}(G) \le 1$) and `largestInducedTreeSize_eq_card_of_isTree`.
   - [ProofGen/Conjecture84Rad2.lean](./ProofGen/Conjecture84Rad2.lean): **`conjecture84_rad2_minDeg1`** (complete proof for $\delta(G) = 1, \mathrm{rad}(G) = 2$ via explicit `P₄` isomorphism on `{u, v, x, w}`).
   - [ProofGen/Conjecture84Rad3.lean](./ProofGen/Conjecture84Rad3.lean): **`conjecture84_rad3_minDeg1`** (complete proof for $\delta(G) = 1, \mathrm{rad}(G) = 3 \implies \mathrm{tree}(G) \ge 6$ via `isTree_insert_leaf`, `no_one_neighbor_of_lt_six`, and full case analysis).
   - [ProofGen/Conjecture84Trees.lean](./ProofGen/Conjecture84Trees.lean): **`diam_add_one_le_largestInducedTreeSize`** ($\mathrm{tree}(G) \ge \mathrm{diam}(G) + 1$) and **`conjecture84_of_two_rad_sub_one_le_diam`** (complete proof whenever $2 \cdot \mathrm{rad}(G) - 1 \le \mathrm{diam}(G)$).
   - [ProofGen/Conjecture84Main.lean](./ProofGen/Conjecture84Main.lean): **`conjecture84_verified_regimes`** unifying all verified regimes ($\delta(G) \ge 2$, $\mathrm{rad}(G) \le 3$, and $2 \cdot \mathrm{rad}(G) - 1 \le \mathrm{diam}(G)$).

3. **Computational Verification & Remaining Open Core** ([findings/](./findings/)):
   - Exhaustive check of all **828,962** labeled connected $\delta(G) = 1$ graphs for $n = 4..7$, **65,000** random graphs ($n = 8..16$), **41,251** targeted/annealing graphs, **3,674** targeted $\mathrm{rad}(G) = 3, \delta(G) = 1$ graphs ($n = 10..20$), and **8,320** structured + tabu/SA graphs ($n = 10..24$): **0 counterexamples** found (`min margin = 0` with tight examples across $n = 4..24$).
   - **Honest Scope**: Conjecture 84 is completely machine-verified in Lean 4 for all $\delta(G) \ge 2$, all $\mathrm{rad}(G) \le 3$, and all graphs with $2 \cdot \mathrm{rad}(G) - 1 \le \mathrm{diam}(G)$. The remaining open core is $\delta(G) = 1$ with $\mathrm{rad}(G) \ge 4$ and $\mathrm{diam}(G) \le 2 \cdot \mathrm{rad}(G) - 2$.

## Verification Commands

```powershell
lake build
```

All theorems depend only on `[propext, Classical.choice, Quot.sound]`.
