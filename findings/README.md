# Findings Index

`findings/` collects exploratory notes, proof blueprints, counterexample hunts, and the
scripts that generated them. Nothing in this directory is part of the Lean library: only
`ProofGen/` is machine-checked by `lake build`. Several notes carry an `AUDIT NOTE` banner at
the top; read it before trusting the historical text underneath.

Status legend:

- **Machine-checked in Lean** — the claim is (or is subsumed by) a theorem in `ProofGen/`
  that is checked by `lake build` and the axiom audit.
- **Open computational residual** — evidence, finite-scope computation, or a proof
  blueprint with an explicit remaining gap; *not* a proof for all graphs.
- **Defective / superseded** — the conclusion does not stand as stated (definition
  mismatch, missing artifacts), or the note has been replaced by later, stronger work.

---

## Machine-checked in Lean

| File(s) | Content | Lean artifact |
|---|---|---|
| `seaglass_ecc_2r_minus_3.md` | The `ecc(v) = 2r − 3` layer for all `r ≥ 4`: `tree(G) ≥ 2r`. | `ProofGen/Conjecture84Ecc2rMinus3.lean` (`conjecture84_rad_ge_four_of_ecc_eq_two_mul_rad_sub_three`) |
| `rad4_ecc4_complete_proof.md` | Completes `rad = 4`, `δ = 1`, `ecc(v) = 4`: `tree(G) ≥ 8` (Lemma M/Seg, `(M1)`, Bad cases). | `ProofGen/Conjecture84Rad4Ecc4*.lean` (`eight_le_of_rad4_ecc4`) |

---

## Open computational residual

### `ecc(v) = 2r − 4` and the `r = 5` layers

| File(s) | Content | Status |
|---|---|---|
| `seaglass_ecc_2r_minus_4.md` | Blueprint for all `r ≥ 4`, `ecc(v) = 2r − 4`; reduces the span-1 residual to `(S1)`. | Open for `r ≥ 5`; `r = 4` is Lean-verified. |
| `seaglass_ecc_2r_minus_4_S1.md` | Attempted closure of `(S1)` via `(M1)`, Lemma H, and Route B. | Open / partly circular; see the banner. |
| `seaglass_rad5_ecc6.md` | The `r = 5`, `ecc(v) = 6` instance. | Open; scripts missing, `j = 1` omitted, Route B is prose; see the banner. |
| `flint_rad5_ecc5_R.md` | Closing attempt for residual `R` at `rad = 5`, `ecc(v) = 5`. | Not a proof (stated by the author). |
| `savant_rad5_ecc5.md`, `nemotron_rad5_ecc5.md`, `tinsel_rad5_general.md` | Reductions, structural lemmas, and the general `r ≥ 5` middle-of-`P_{2r−1}` + arm question. | Open; the general `r ≥ 5` proof is not obtained. |
| `nemotron_rad5_ecc5_check.js`, `nemotron_d4_check.js`, `nemotron_d4one_check.js`, `test_rad5_ecc5.js`, `test_S1_lemmaM_close.js` | Computational checks supporting the above. | Evidence only. |

### Generalized Lemma M + Lemma Seg

| File(s) | Content | Status |
|---|---|---|
| `mimo_lemma_M_gen.md`, `test_lemma_M_gen.js`, `lemma_M_gen_results.json` | Exhaustive test of generalized Lemma M/Seg for `r = 4, 5, 6`. | Open beyond `r = 4`: `test_lemma_M_gen.js` yields `3, 4, 6` survivors for `r = 4, 5, 6` (and an `r = 7` extension gives `8`); `test_S1_lemmaM_close.js` reproduces an unclosed `r = 6` (`k=1, L=3, N={2,3,7,8}`, mask 8) graph with `maxTree = 11 < 12`. |

### Counterexample hunts and finite-scope tests

| File(s) | Content | Status |
|---|---|---|
| `hunt_r4.js`, `hunt_r5_deep.js`, `hunt_r5_plus.js`, `nemotron_r5_deep_hunt.md`, `tinsel_r4_hunt.md`, `tinsel_r5_hunt.md`, `hunt_large_conj84.js`, `search_conj84.js`, `targeted_conj84.js`, `team_agent1_hunt.md` | Searches for Conjecture 84 counterexamples in the open core. | No counterexample found; search only, not a proof. The `rad = 4` portion is superseded by the Lean proof. |
| `hunt_conj199.js`, `hunt_conj199_v2.js`, `hunt_conj199_v3.js`, `hunt_conj199_alpha.js`, `hunt_conj199_alpha_bound.js`, `hunt_conj199_cubic.js`, `hunt_conj199_targeted.js`, `hunt_conj199_tree4.js` | Searches for Conjecture 199 counterexamples. | No counterexample found; search only, not a proof. |
| `tinsel_induced_cages.md`, `test_induced_cages.js` | Exact induced-tree tests for the `δ = 1` specialization, `rad ≥ 4`. | No counterexample in the tested scope; `rad ≥ 5` remains open. |
| `tinsel_rad_diam_tree.md`, `test_rad_diam_tree.js` | Tests the candidate inequality `tree(G) ≥ rad(G) + diam(G) − 1`. | Computational evidence only; no Lean claim. |
| `tinsel_lemma_L.md`, `test_lemma_L.js` | Exact finite tests of Lemma L (induced `P_{2r−1}` through a center). | Finite scope only; not a proof for all graphs. |
| `run_checks.js` | Non-mutating deterministic regression suite (`node findings/run_checks.js`). | Verifies fixed JS defects, self-tests, and non-mutation of `.md` reports. |

---

## Defective / superseded

| File(s) | Why | Replacement |
|---|---|---|
| `tinsel_quoted_hunt.md` | **Defective:** `tree(G)` was operationalized as the cyclomatic number `m − n + 1`. All 18 reported graphs are unicyclic (`m − n + 1 = 1`) and their true largest induced tree satisfies `tree(G) ≥ 2·rad(G)`. | None for this log; `hunt_quoted_core.js` has since been rewritten to compute exact `largestInducedTreeSize`. |
| `agent2_proof_strategy.md` | Early strategy analysis; its empirical evidence is explicitly computational, not machine-checked. | The Lean proofs for `δ ≥ 2`, `rad ≤ 4`, trees, diameter, `ecc = 2r − 3`, and `rad = 4, ecc = 4`. |
| `agent2b_targeted_report.md` | Targeted search (`n = 7..16`) and annealing; explicitly not a proof. | Same Lean proof base. |
| `agent2c_r3_report.md`, `check_r3.js` | Radius-3 report and check. | `conjecture84_rad3_minDeg1` in `ProofGen/Conjecture84Rad3.lean`. |
| `savant_rad4_ecc4.md` | Analysis of `rad = 4`, `ecc = 4`, superseded once the remaining cases were closed. | `rad4_ecc4_complete_proof.md`, machine-checked as `eight_le_of_rad4_ecc4`. |
