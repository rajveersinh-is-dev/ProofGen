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
   - [ProofGen/Conjecture84Cases.lean](./ProofGen/Conjecture84Cases.lean): **`conjecture84_case_radius_le_one`** (complete proof for $\mathrm{rad}(G) \le 1$) and `largestInducedTreeSize_eq_card_of_isTree` (tree characterization).
   - [ProofGen/Conjecture84Rad2.lean](./ProofGen/Conjecture84Rad2.lean): **`conjecture84_rad2_minDeg1`** (complete proof for $\delta(G) = 1, \mathrm{rad}(G) = 2$ via explicit `P₄` isomorphism on `{u, v, x, w}`).
   - [ProofGen/Conjecture84Main.lean](./ProofGen/Conjecture84Main.lean): **`conjecture84_verified_regimes`** unifying all verified regimes ($\delta(G) \ge 2$ or $\mathrm{rad}(G) \le 2$).

3. **Computational Verification & Remaining Open Core** ([findings/](./findings/)):
   - Exhaustive check of all **828,962** labeled connected $\delta(G) = 1$ graphs for $n = 4..7$, plus **65,000** random graphs ($n = 8..16$), **41,251** targeted/simulated-annealing graphs, and **3,674** targeted $\mathrm{rad}(G) = 3, \delta(G) = 1$ graphs ($n = 10..20$): **0 counterexamples** found.
   - **Honest Scope**: Conjecture 84 is completely machine-verified in Lean 4 for all $\delta(G) \ge 2$ and all $\mathrm{rad}(G) \le 2$. The remaining open core is precisely $\delta(G) = 1$ with $\mathrm{rad}(G) \ge 3$ and $\mathrm{diam}(G) \le 2 \cdot \mathrm{rad}(G) - 2$.

## Verification Commands

```powershell
lake build
```

All theorems depend only on `[propext, Classical.choice, Quot.sound]`.
