# Open Problem Discovery & Scoring

> **Update 2026-12-18 (repository hygiene pass): Rank 1, WOWII Conjecture 84, is
> RESOLVED — proved unconditionally in this repository** as
> `ProofGen.Conjecture84.conjecture84 : Conjecture84Statement`
> ([Conjecture84Main.lean](../ProofGen/Conjecture84/Conjecture84Main.lean)),
> depending only on `[propext, Classical.choice, Quot.sound]`. The scoring below
> is the historical record from problem-selection time (when all 10 were open);
> Conjecture 199 (Rank 2) remains partially open (κ ≥ 2 / tree ≥ 4 regimes).
> Erdős 479, tracked separately in this directory, remains OPEN.

All 10 problems below were sourced from live open-problem catalogs ([google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) and [erdosproblems.com](https://www.erdosproblems.com)) and verified to have `@[category research open]` status.

## Scoring Rubric (1–10 per criterion, max 40)
- **Formalizability**: How cleanly the statement and its invariants formalize in Lean 4 + Mathlib.
- **Computational Tractability**: Whether finite search / counterexample hunting / empirical testing can guide or settle the problem.
- **Proof Tractability**: Realism of an elementary or structural mathematical proof if the conjecture is true.
- **Honest Resolution Chance**: Overall likelihood of reaching a complete, machine-verified resolution (either proof or concrete counterexample).

## Scored List of 10 Open Problems

| Rank | Problem | Domain | Formal. | Comp. | Proof | Honest Chance | Total (/40) |
|---:|---|---|---:|---:|---:|---:|---:|
| 1 | **WOWII Conjecture 84** (`tree(G) ≥ 2·rad(G)/δ(G)`) — **RESOLVED: proved unconditionally in this repo (2026)** | Graph Theory | 9 | 9 | 8 | 9 | **35** |
| 2 | **WOWII Conjecture 199** (`tree(G) - 2 ≤ κ(G) ⇒ Hamiltonian path`) | Graph Theory | 9 | 8 | 6 | 7 | **30** |
| 3 | **WOWII Conjecture 133** (`path(G) ≥ rad(G) + l(G)^cC4(G)`) | Graph Theory | 8 | 8 | 6 | 7 | **29** |
| 4 | **WOWII Conjecture 189** (`max distEven(v) ≤ 1 + σ(G) ⇒ Hamiltonian path`) | Graph Theory | 8 | 8 | 5 | 6 | **27** |
| 5 | **WOWII Conjecture 40** (`f(G) ≥ ⌈(p(G) + b(G) + 1)/2⌉`) | Graph Theory | 8 | 7 | 5 | 6 | **26** |
| 6 | **Erdős Problem #124 (`ne_zero`)** (Complete sequences of base-$d_i$ powers, $k \ne 0$) | Additive Number Theory | 7 | 4 | 3 | 3 | **17** |
| 7 | **Erdős Problem #60** ($> \mathrm{ex}(n; C_4)$ edges $\implies \gg n^{1/2}$ copies of $C_4$) | Extremal Graph Theory | 7 | 3 | 2 | 2 | **14** |
| 8 | **Erdős Problem #82** ($F(n)/\log n \to \infty$ for regular induced subgraphs) | Extremal Graph Theory | 7 | 3 | 2 | 2 | **14** |
| 9 | **Erdős Problem #61** (Erdős–Hajnal Conjecture) | Extremal Graph Theory | 7 | 2 | 1 | 1 | **11** |
| 10 | **Erdős Problem #165** (Asymptotic formula for $R(3, k)$) | Ramsey Theory | 6 | 2 | 1 | 1 | **10** |

## Selected Problem: WOWII Conjecture 84 (now resolved — see banner above)

**Statement** ([WrittenOnTheWallII/GraphConjecture84.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture84.lean)):
> For every finite simple connected graph $G$ with minimum degree $\delta(G) > 0$,
> $$\mathrm{tree}(G) \ge \frac{2 \cdot \mathrm{rad}(G)}{\delta(G)},$$
> where $\mathrm{tree}(G)$ is the maximum number of vertices in an induced subtree of $G$, $\mathrm{rad}(G)$ is the radius of $G$, and $\delta(G)$ is the minimum degree of $G$.

### Why It Scored Highest
1. For $\delta(G) \ge 2$, $\mathrm{tree}(G) \ge \mathrm{diam}(G) + 1 \ge \mathrm{rad}(G) + 1 > \frac{2\cdot \mathrm{rad}(G)}{\delta(G)}$ is immediate.
2. Thus the entire conjecture reduces to the $\delta(G) = 1$ case ($\mathrm{tree}(G) \ge 2 \cdot \mathrm{rad}(G)$), which is both **amenable to fast computational counterexample search** and **cleanly analyzable structurally** in Lean 4.
