# Findings Index

> **WOWII Conjecture 84 is PROVED unconditionally**
> (`ProofGen.Conjecture84.conjecture84 : Conjecture84Statement`,
> `ProofGen/Conjecture84/Conjecture84Main.lean`:111, standard axioms
> `propext`/`Classical.choice`/`Quot.sound` only).
> The ecc-layer (`S1`/Lemma-M, `rad ≥ 5`) residuals discussed in the
> Conjecture 84 notes below are **SUPERSEDED approaches, not open problems**:
> they are preserved as historical exploratory work and must not be read as
> remaining gaps in Conjecture 84.
>
> **Conjecture 199 is partially proved** (see its section below): the
> `tree ≤ 3`, `κ ≤ 1`, and `α ≤ 2` regimes are proved; `κ ≥ 2` / `tree ≥ 4`
> remain open. The hunt scripts here are search only.
>
> **Erdős 479 is OPEN.** The notes under `erdos479/` are exploratory
> (conditional reductions and partial transfers only); nothing there proves
> the problem unconditionally.
>
> **OEIS A109905 is OPEN.** The notes under `a109905/` document 31 full
> research waves (+ Waves 32p–36p) alongside **244** machine-checked Lean 4
> theorems in `ProofGen/A109905/` (zero `sorry`, standard axioms only);
> neither `conjecture` nor `noAdditionalZeros` is proved unconditionally.

`findings/` collects exploratory notes, proof blueprints, counterexample hunts, and the
scripts that generated them, organized per problem (`conjecture84/`,
`conjecture199/`, `erdos479/`, `a109905/`). Nothing in this directory is part of the Lean library: only
`ProofGen/` is machine-checked by `lake build`. Several notes carry an `AUDIT NOTE` banner at
the top; read it before trusting the historical text underneath.

Status legend:

- **Machine-checked in Lean** — the claim is (or is subsumed by) a theorem in `ProofGen/`
  that is checked by `lake build` and the axiom audit.
- **Superseded historical approach** — Conjecture 84 material written before the
  unconditional proof; kept for the record, no longer an open gap.
- **Open computational residual / search only** — evidence, finite-scope computation, or a
  proof blueprint with an explicit remaining gap; *not* a proof for all graphs.
- **Exploratory (open problem)** — Erdős 479 notes; conditional or partial results only.
- **Defective / superseded** — the conclusion does not stand as stated (definition
  mismatch, missing artifacts), or the note has been replaced by later, stronger work.

Classification note: the formerly ambiguous flat files (`agent2_proof_strategy.md`,
`agent2b_targeted_report.md`, `agent2c_r3_report.md`, `tinsel_induced_cages.md`,
`check_r3.js`) are all Conjecture 84-only by their headers (the one Erdős-479
mention in `agent2_proof_strategy.md` is a project-scoring remark, not problem
content), so all five live in `findings/conjecture84/`. No file in this
reorganization genuinely covered multiple problems.

---

## Conjecture 84 — PROVED (`findings/conjecture84/`)

Unconditional proof: `ProofGen.Conjecture84.conjecture84 : Conjecture84Statement`
in `ProofGen/Conjecture84/Conjecture84Main.lean` (line 111). Everything in this
folder predates or is subsumed by that proof.

Paper: `findings/conjecture84/conjecture84.pdf` (TeX source alongside; Rajveersinh
Pardeshi & Ayan Asthana, 12 pp., Dec 2026) — the unconditional proof with a
formal-verification note.

### Machine-checked subcases referenced by the notes

| File | Content | Lean artifact |
|---|---|---|
| `findings/conjecture84/seaglass_ecc_2r_minus_3.md` | The `ecc(v) = 2r − 3` layer for all `r ≥ 4`: `tree(G) ≥ 2r`. | `ProofGen/Conjecture84/Conjecture84Ecc2rMinus3.lean` (`conjecture84_rad_ge_four_of_ecc_eq_two_mul_rad_sub_three`) |
| `findings/conjecture84/rad4_ecc4_complete_proof.md` | Completes `rad = 4`, `δ = 1`, `ecc(v) = 4`: `tree(G) ≥ 8` (Lemma M/Seg, `(M1)`, Bad cases). | `ProofGen/Conjecture84/Conjecture84Rad4Ecc4.lean` (`eight_le_of_rad4_ecc4`) |
| `findings/conjecture84/agent2c_r3_report.md`, `findings/conjecture84/check_r3.js` | Radius-3 report and check (`rad ≤ 2` skeleton; empirical `rad = 3` search). | `conjecture84_rad3_minDeg1` in `ProofGen/Conjecture84/Conjecture84Rad3.lean` |
| `findings/conjecture84/savant_rad4_ecc4.md` | Analysis of `rad = 4`, `ecc = 4`; superseded once the remaining cases were closed. | `findings/conjecture84/rad4_ecc4_complete_proof.md`, machine-checked as `eight_le_of_rad4_ecc4` |

### Superseded ecc-layer approaches (`S1`/Lemma-M, `rad ≥ 5`)

These attempted the former `ecc(v) = 2r − 4` / `rad = 5` residuals. With the
unconditional proof above they are historical approaches, not open problems;
individual notes still carry their AUDIT NOTE caveats (circular Route B,
non-reproducible temp-dir scripts, omitted `j = 1` scan) — read those banners.

| File(s) | Content | Status |
|---|---|---|
| `findings/conjecture84/seaglass_ecc_2r_minus_4.md` | Blueprint for all `r ≥ 4`, `ecc(v) = 2r − 4`; reduces the span-1 residual to `(S1)`. | Superseded (was open for `r ≥ 5`; `r = 4` Lean-verified). |
| `findings/conjecture84/seaglass_ecc_2r_minus_4_S1.md` | Attempted closure of `(S1)` via `(M1)`, Lemma H, and Route B. | Superseded / partly circular; see the banner. |
| `findings/conjecture84/seaglass_rad5_ecc6.md` | The `r = 5`, `ecc(v) = 6` instance. | Superseded; scripts missing, `j = 1` omitted, Route B is prose; see the banner. |
| `findings/conjecture84/flint_rad5_ecc5_R.md` | Residual `R` at `rad = 5`, `ecc(v) = 5`: closing attempt via external vertex. | Superseded (was not a proof, as stated by the author). |
| `findings/conjecture84/savant_rad5_ecc5.md`, `findings/conjecture84/nemotron_rad5_ecc5.md`, `findings/conjecture84/tinsel_rad5_general.md` | `rad = 5`, `ecc(v) = 5` reductions and the general `r ≥ 5` middle-of-`P_{2r−1}` + arm question. | Superseded approaches. |
| `findings/conjecture84/nemotron_rad5_ecc5_check.js`, `findings/conjecture84/nemotron_d4_check.js`, `findings/conjecture84/nemotron_d4one_check.js`, `findings/conjecture84/test_rad5_ecc5.js`, `findings/conjecture84/test_S1_lemmaM_close.js` | Computational checks supporting the above. | Evidence only; frozen with the superseded approaches. |

### Generalized Lemma M + Lemma Seg

| File(s) | Content | Status |
|---|---|---|
| `findings/conjecture84/mimo_lemma_M_gen.md`, `findings/conjecture84/test_lemma_M_gen.js`, `findings/conjecture84/lemma_M_gen_results.json` | Exhaustive test of generalized Lemma M/Seg for `r = 4, 5, 6`. | Superseded as a route to the general proof (Conjecture 84 is proved otherwise); `test_lemma_M_gen.js` yields `3, 4, 6` survivors for `r = 4, 5, 6` (and an `r = 7` extension gives `8`); `test_S1_lemmaM_close.js` reproduces an unclosed-under-this-route `r = 6` (`k=1, L=3, N={2,3,7,8}`, mask 8) graph with `maxTree = 11 < 12`. |

### Counterexample hunts and finite-scope tests

| File(s) | Content | Status |
|---|---|---|
| `findings/conjecture84/hunt_r4.js`, `findings/conjecture84/tinsel_r4_hunt.md` | `rad ≥ 4` counterexample hunt (script + generated report). | Search only; `rad = 4` portion superseded by the Lean proof. |
| `findings/conjecture84/hunt_r5_deep.js`, `findings/conjecture84/nemotron_r5_deep_hunt.md`, `findings/conjecture84/hunt_r5_plus.js`, `findings/conjecture84/tinsel_r5_hunt.md` | Deep `rad ≥ 5` open-core hunts (scripts + generated reports). | Search only; superseded as proof routes. |
| `findings/conjecture84/hunt_large_conj84.js`, `findings/conjecture84/team_agent1_hunt.md`, `findings/conjecture84/search_conj84.js`, `findings/conjecture84/targeted_conj84.js` | Large-`n`, general, and targeted searches for Conjecture 84 counterexamples. | No counterexample found; search only, not a proof. |
| `findings/conjecture84/hunt_quoted_core.js` | Rewritten quoted-core hunt computing exact `largestInducedTreeSize`. | Search only (see defective entry below for its predecessor log). |
| `findings/conjecture84/tinsel_induced_cages.md`, `findings/conjecture84/test_induced_cages.js` | Exact induced-tree tests for the `δ = 1` specialization, `rad ≥ 4`. | No counterexample in the tested scope; finite-scope evidence only. |
| `findings/conjecture84/tinsel_rad_diam_tree.md`, `findings/conjecture84/test_rad_diam_tree.js` | Tests the candidate inequality `tree(G) ≥ rad(G) + diam(G) − 1`. | Computational evidence only; no Lean claim. |
| `findings/conjecture84/tinsel_lemma_L.md`, `findings/conjecture84/test_lemma_L.js` | Exact finite tests of Lemma L (induced `P_{2r−1}` through a center). | Finite scope only; not a proof for all graphs. |

### Early strategy notes

| File | Content | Status |
|---|---|---|
| `findings/conjecture84/agent2_proof_strategy.md` | Early strategy analysis and lemma decomposition for `δ ≥ 2` / `δ = 1`; empirical evidence explicitly computational, not machine-checked. | Superseded by the Lean proof base. |
| `findings/conjecture84/agent2b_targeted_report.md` | Targeted search (`n = 7..16`) and annealing for the `δ = 1` case; explicitly not a proof. | Superseded by the Lean proof base. |

### Defective

| File | Why | Replacement |
|---|---|---|
| `findings/conjecture84/tinsel_quoted_hunt.md` | **Defective:** `tree(G)` was operationalized as the cyclomatic number `m − n + 1`. All 18 reported graphs are unicyclic (`m − n + 1 = 1`) and their true largest induced tree satisfies `tree(G) ≥ 2·rad(G)`. | None for this log; `findings/conjecture84/hunt_quoted_core.js` has since been rewritten to compute exact `largestInducedTreeSize`. |

---

## Conjecture 199 — partial results (`findings/conjecture199/`)

Partial results: the `tree ≤ 3`, `κ ≤ 1`, and `α ≤ 2` regimes are proved;
`κ ≥ 2` / `tree ≥ 4` remain open. The scripts below are counterexample
searches only — no counterexample found is reported by them, and a finished
search is not a proof.

| File(s) | Content | Status |
|---|---|---|
| `findings/conjecture199/hunt_conj199.js`, `findings/conjecture199/hunt_conj199_v2.js` | Exhaustive/structured searches for a non-traceable connected graph with `tree(G) − 2 ≤ κ(G)`. | Search only. |
| `findings/conjecture199/hunt_conj199_v3.js`, `findings/conjecture199/hunt_conj199_targeted.js` | Deep SA / targeted searches minimizing `tree(G) − κ(G)` over non-traceable graphs (exit 2 on hit). | Search only. |
| `findings/conjecture199/hunt_conj199_tree4.js` | Extends the `n=7` seed graph (`κ=2, tree=4, α=4`) aiming at a `tree ≤ 4`, `κ ≥ 2` counterexample. | Search only; the `tree ≥ 4` regime is open. |
| `findings/conjecture199/hunt_conj199_alpha.js`, `findings/conjecture199/hunt_conj199_alpha_bound.js` | Searches testing the necessary `α`-side conditions (`tree ≤ α`, `κ ≥ α − 2`) via Chvátal–Erdős. | Search only. |
| `findings/conjecture199/hunt_conj199_cubic.js` | Tests on regular graphs and structured non-traceable graphs (`n = 10..14`). | Search only. |

---

## Erdős 479 — OPEN (`findings/erdos479/`)

Exploratory notes toward Erdős Problem 479 (`A k = {n > 0 : n ∣ 2^n − k}`):
conditional reductions, lifting/transfer dichotomies, and computational
searches. Erdős 479 remains open; nothing below proves any `k`'s solution
set infinite unconditionally.

| File(s) | Content | Status |
|---|---|---|
| `findings/erdos479/bridge_lifting_transfer_synthesis.md` | Track A (lifting dichotomy) × Track B (prime-power gap / exact power transfer) synthesis; formalized in `ProofGen/Erdos479/BridgeLiftingTransfer.lean` (see its Phase 6 caveat). | Exploratory; conditional transfer only. |
| `findings/erdos479/trackC_higher_order_monomial_chains.md` | Track C: higher-order monomial chains (`d ≥ 2`) in `A k`; references `ProofGen/Erdos479/CyclotomicObstructions.lean`, `OrderLiftingAndShift.lean`, `HigherOrderMonomialChains.lean`. | Exploratory. |
| `findings/erdos479/trackC_d2_exact_step_and_k_power.md` | Track C addendum: the exact `d = 2` step, the correct power of `k`, and the prime-chain obstruction; complements `trackC_higher_order_monomial_chains.md` (same folder). | Exploratory. |
| `findings/erdos479/trackF_analytic_dynamics.md` | Track F: analytic number theory / dynamical systems approach (`ProofGen/Erdos479/TrackFAnalyticDynamics.lean`); states explicitly that unconditional infinitude is not proved. | Exploratory; separation result only. |
| `findings/erdos479/programmeE/neg6_lift_search.py` | Pure-stdout arithmetic search for the `k = −6` lift (`ord` computations, `2^1030 + 6` factorization, targeted prime search). No file I/O. | Exploratory computation, evidence only. |
| `findings/erdos479/programmeE/quartic324_search.py` | Pure-stdout search for the `k = 324` quartic family (`q ∣ 4^p − 324` reciprocity checks). No file I/O. | Exploratory computation, evidence only. |

---

## OEIS A109905 — OPEN (`findings/a109905/`)

Proof-driven research programme on OEIS A109905 (`P_n(k) = k(n - k) + 1`,
`a(n) = sup{P_n(k) : 1 ≤ k ≤ ⌊n/2⌋, Prime(P_n(k))}`, known positive zeros
`{1, 6, 30, 54}`): **244** audited Lean 4 theorems in `ProofGen/A109905/`
(zero `sorry`, standard axioms only), 31 full research waves (155 reports) +
Waves 32p–39p, and 54 MathMind knowledge records. A109905 remains **OPEN**.

| File(s) | Content | Status |
|---|---|---|
| `findings/a109905/README.md` | Problem statement, formal outcomes (`conjecture` vs `noAdditionalZeros`), and file index. | Live index |
| `findings/a109905/CURRENT_STATUS.md` | Headline verified theorems, analytic bounds (`PD-1D-BV`, `P_6`, `J2-Brun`, `12 ≤ \|S(N)\|`, `N ≥ 49`), and exact terminal frontier. | Live status |
| `findings/a109905/PROOF_DEPENDENCIES.md` | Mermaid proof dependency DAG and verified-vs-open obligation ledger. | Live DAG |
| `findings/a109905/RESEARCH_LEDGER.md` | Strict provenance ledger (`L001–L155`) separating `VERIFIED`, `PROVED`, `CANDIDATE`, `CITATION_GAP`, and `REJECTED`. | Live ledger |
| `findings/a109905/DHR_K2_P5_CERT.md` | Exact closed form for `σ₂(u)` on `[2, 4]`, 16-digit zero-table adjoint recovery of DHR `κ=2` `(α₂, β₂)`, and `P_5` Richert certificate (`5.0652494 < 6`). | `CANDIDATE / CITATION_GAP` |
| `findings/a109905/INITIAL_RESEARCH.md`, `findings/a109905/waves/WAVE_001..032/` | Baseline structural notes and five-agent wave reports (`WAVE_032` blocked on OpenCode HTTP 429). | Research archive |

---

## MathOverflow Question 512339 — Partially solved (`findings/mo512339/`)

Formalized partial results for Veronica Phan's convolution uniformity defect
inequality (MO 512339, 2026-06-16): **35** audited principal Lean 4 theorems in
`ProofGen/MO512339/` (zero `sorry`, zero `native_decide`, standard axioms only).
General non-cyclic Question 1 ($n \ge 3$) remains open, as it implies the open
unfair 0–1 polynomial conjecture.

| File(s) | Content | Status |
|---|---|---|
| `findings/mo512339/README.md` | Problem overview, Theorems 1–4 summary, and reproduction commands. | Live index |
| `findings/mo512339/manuscript.md` | Complete mathematical manuscript (Abstract + Sections 1–12). | Complete |
| `findings/mo512339/research_dossier.md` | 7-candidate evaluation, literature background, and open-status verification. | Complete |
| `findings/mo512339/research_log.md` | Chronological log (including failed hypotheses and Lean fixes). | Complete |
| `findings/mo512339/verification_report.md` | Build, `#print axioms`, placeholder, and statement-correspondence audits. | Verified |
| `findings/mo512339/audit.lean` | `#print axioms` script checking all 35 principal theorems in `ProofGen.MO512339`. | Audit script |

---

## OEIS A182750 — Proved (Lean-verified modulo Nagura & Dusart) (`findings/a182750/`)

Complete proof of Jon E. Schoenfield's conjecture (Jun 01 2024): `a(n) > 0` for
all nonsquarefree `n ≠ 4`. Lemmas 1–4 and the Bertrand case (`4 ∣ n ∨ 9 ∣ n`)
are proved unconditionally in `ProofGen/A182750/`; the full conjecture is proved
from explicit `NaguraHypothesis` and `DusartHypothesis` `Prop` hypotheses.

Paper: `findings/a182750/a182750.pdf` (TeX source alongside; Rajveersinh
Pardeshi & Ayan Asthana, 7 pp., Dec 2026).

| File(s) | Content | Status |
|---|---|---|
| `findings/a182750/README.md` | Problem overview, theorem inventory, and reproduction commands. | Live index |
| `findings/a182750/proof.md` | Self-contained proof (Lemmas 1–5 + Main Theorem) and formalization fix note (`q > p` subcase). | Complete |
| `findings/a182750/check_greedy.py` | Sanity check script verifying greedy construction for all nonsquarefree `8 ≤ n ≤ 5000`. | Verified |
| `findings/a182750/audit.lean` | `#print axioms` audit script for all 12 principal theorems in `ProofGen.A182750`. | Audit script |

---

## e-KQD_p Counterexample (`p > 1`) — Refuted (`findings/kqd_counterexample/`)

Counterexample disproving Naslidnyk–Chau–Briol–Muandet (ICML 2025, arXiv:2505.20433v1, Appendix C.5, Conjecture 1) for `p > 1` on both separated and connected domains. All **11** principal theorems are formalized unconditionally in `ProofGen/KQD/Main.lean` (zero `sorry`, standard axioms only).

| File(s) | Content | Status |
|---|---|---|
| `findings/kqd_counterexample/README.md` | Problem overview, theorem inventory, and reproduction commands. | Live index |
| `findings/kqd_counterexample/kqd_counterexample.pdf` | Original paper (*Failure of a Conjectured Finite-Sample Rate for Expected Kernel Quantile Discrepancies when `p > 1`*, Rajveersinh Pardeshi, 23 Dec 2026). | Archived PDF |
| `findings/kqd_counterexample/audit.lean` | `#print axioms` audit script for all 11 principal theorems in `ProofGen.KQD`. | Audit script |

---

## Mira-Albanés Conjecture 6.6 — Proved (`findings/mira_albanes_6_6/`)

Complete proof of real-rootedness of the labelling-averaged matching polynomial of every finite simple graph, plus the spectral-radius root enclosure `[-Δ(G), Δ(G)]`. Formalized via the self-contained discrete-grid averaging proof in `ProofGen/MiraAlbanes66/Main.lean` (**11** audited theorems, zero `sorry`, standard axioms only). Both archived papers are included; Corollary 1 (vertex-deletion interlacing) is present in the PDFs and not yet formalized in Lean 4.

| File(s) | Content | Status |
|---|---|---|
| `findings/mira_albanes_6_6/README.md` | Problem overview, proof selection rationale, theorem inventory, and reproduction commands. | Live index |
| `findings/mira_albanes_6_6/discrete_grid_proof.pdf` | Discrete-grid averaging proof (arXiv:2612.29742v1, 17 Dec 2026). | Archived PDF |
| `findings/mira_albanes_6_6/asthana_2026_tensor_lift.pdf` | Tensor-lift proof + Proposition 12 root enclosure (Ayan Asthana, 23 Dec 2026). | Archived PDF |
| `findings/mira_albanes_6_6/audit.lean` | `#print axioms` audit script for all 11 principal theorems in `ProofGen.MiraAlbanes66`. | Audit script |

---

## Gurvich–Naumova 3-good multiplicity — core Lean proof + paper (`findings/gurvich_naumova/`)

Complete mathematical proof (modulo Bhattacharjee–Bhattacharya Results B1–B3) of the disproof family $f(3^t-6)=2$ ($t\ge3$) and the full multiplicity classification, by Rajveersinh Pardeshi & Ayan Asthana. Kernel-verified Lean core in `ProofGen/GurvichNaumova/Main.lean` (`f_eq_two_sub_six`, Lemma 2, Lemma 1(i)); the $f(n)\ge3$ direction is in the paper proof but not yet Lean-formalized (see the paper's formal-verification note).

| File(s) | Content | Status |
|---|---|---|
| `findings/gurvich_naumova/README.md` | Problem overview, Lean inventory, honest scope, reproduction commands. | Live index |
| `findings/gurvich_naumova/gurvich_naumova_multiplicity.pdf` | Research paper (Pardeshi & Asthana, Dec 2026), 9 pp.; TeX source alongside. | Paper |

---

## Shah–Kiselev Wronskian constants (OEIS A392714) — window theorem + paper (`findings/shah_kiselev_wronskian/`)

Exterior-algebraic and interlacing-involution proofs of the Generalized Window-Invariant Theorem, Wilson reduction, and $v_p(c(p))=p-1$ with sharp residue $(-1)^{p(p+1)/2}$, by Rajveersinh Pardeshi & Ayan Asthana. Kernel-verified Lean core in `ProofGen/ShahKiselev/Main.lean` (DP-form `window_invariant`; valuation under SK monomial identity `hmono` — see the paper's formal-verification note).

| File(s) | Content | Status |
|---|---|---|
| `findings/shah_kiselev_wronskian/README.md` | Problem overview, Lean inventory, honest scope, reproduction commands. | Live index |
| `findings/shah_kiselev_wronskian/shah_kiselev_wronskian.pdf` | Research paper (Pardeshi & Asthana, Dec 2026), 8 pp.; TeX source alongside. | Paper |

---

## WOWII Conjecture 111 — Proved (Unconditional) (`findings/conjecture111/`)

Unconditional proof of $\alpha(G)\le\lceil 1+\lvert\overline{N}(S)\rvert\,(l(G)-1)\rceil$ for every connected $G$, by strong induction on $\lvert V\rvert$ with the component bound $c(G-v)\le\lambda(v)$ and the double count $\sum_{u\in I}d(u)+\alpha\le\sum_v\lambda(v)$. Lean: `ProofGen.Conjecture111.conjecture111` (zero `sorry`, standard axioms only). Tight on stars (paper-level, not formalized).

| File(s) | Content | Status |
|---|---|---|
| `findings/conjecture111/README.md` | Overview, Lean inventory, honest scope, reproduction commands. | Live index |
| `findings/conjecture111/conjecture111.pdf` | Research paper (Pardeshi & Asthana, 6 pp., Dec 2026); TeX source alongside. | Paper |

---

## WOWII Conjecture 137 — Proved (Unconditional) (`findings/conjecture137/`)

Unconditional proof of $\mathrm{path}(G)\ge 4/p(\overline{G})$ for connected $G$ on $n\ge2$ vertices, without Seinsche/cograph theory: a one-part path cover of $\overline{G}$ is an induced spanning path, so $G$ is the complement of a path and contains an induced $P_4$. Lean: `ProofGen.Conjecture137.conjecture137` (zero `sorry`, standard axioms only).

| File(s) | Content | Status |
|---|---|---|
| `findings/conjecture137/README.md` | Overview, Lean inventory, honest scope, reproduction commands. | Live index |
| `findings/conjecture137/conjecture137.pdf` | Research paper (Pardeshi & Asthana, 4 pp., Dec 2026); TeX source alongside. | Paper |

---

## WOWII Conjecture 179 — Proved (Unconditional) (`findings/conjecture179/`)

Unconditional proof of $L_s(G)+b(G)\ge\Delta(G)+\gamma(G)+\max_v l(v)$ for finite simple connected $G$ with $\lvert V\rvert\ge2$, plus the strengthening with $i(G)$ in place of $\gamma(G)$, following the attached upstream argument (Lemmas 1–4). Lean: `ProofGen.Conjecture179.conjecture179`, `strengthened179` (zero `sorry`, standard axioms only). Upstream credit is preserved in the paper.

| File(s) | Content | Status |
|---|---|---|
| `findings/conjecture179/README.md` | Overview, Lean inventory, honest scope, reproduction commands. | Live index |
| `findings/conjecture179/conjecture179.pdf` | Research paper (Pardeshi & Asthana, 5 pp., Dec 2026); TeX source alongside. | Paper |

---

## WOWII Conjecture 189 — Proved (Unconditional) (`findings/conjecture189/`)

Unconditional proof that a nontrivial finite simple connected $G$ with $\max_v\mathrm{dist}_{\mathrm{even}}(v)\le 1+\sigma(G)$ has a Hamiltonian path. Lean: `ProofGen.Conjecture189.conjecture189`, ported from the complete Apache-2.0 proof by `@ali-hamdan-007` and contributors (credited in the paper).

| File(s) | Content | Status |
|---|---|---|
| `findings/conjecture189/README.md` | Overview, Lean inventory, honest scope, reproduction commands. | Live index |
| `findings/conjecture189/conjecture189.pdf` | Research paper (Pardeshi & Asthana, 16 pp., Dec 2026); TeX source alongside. | Paper |

---

## WOWII Conjecture 392e — REFUTED (`findings/conjecture392e/`)

Explicit connected 20-vertex counterexample (two 9-vertex blocks on a shared hub plus one leaf) with $\gamma_2=11>9+0+1=10$; a $k$-block family shows $\gamma_2(\mathcal F_k)=5k+1$ against right-hand side $4k+2$, with equality only at $k=1$. Lean: `ProofGen.WOWII392e.conjecture392e_false` (kernel `decide`/`omega`, no `native_decide`).

| File(s) | Content | Status |
|---|---|---|
| `findings/conjecture392e/README.md` | Construction, verification, honest scope, reproduction commands. | Live index |
| `findings/conjecture392e/conjecture392e.pdf` | Research paper (Pardeshi & Asthana, 6 pp., Dec 2026); TeX source alongside. | Paper |

---

## WOWII Conjecture 395a — REFUTED (`findings/conjecture395a/`)

Explicit connected 33-vertex counterexample (hub, two isomorphic 9-vertex gadgets, fourteen leaves) with $\gamma_2\ge24>14+9+0\ge$ right-hand side. Lean: `ProofGen.WOWII395a.conjecture395a_false` (zero `sorry`, standard axioms only).

| File(s) | Content | Status |
|---|---|---|
| `findings/conjecture395a/README.md` | Construction, verification, honest scope, reproduction commands. | Live index |
| `findings/conjecture395a/conjecture395a.pdf` | Research paper (Pardeshi & Asthana, 6 pp., Dec 2026); TeX source alongside. | Paper |

---

## MathOverflow 519892 — Solved (`findings/mo519892/`)

Least positive multiplier for window sums of an integer-valued polynomial: $g(f) = \mathrm{lcm}_{m \le d}\, \Lambda_{m+1} / \gcd(\Lambda_{m+1}, c_m)$, proved via the telescoping window identity, Vandermonde coefficient extraction, and $p$-adic sharpness. Lean: `MO519892.main` in `ProofGen/MO519892.lean` (zero `sorry`, standard axioms only).

| File(s) | Content | Status |
|---|---|---|
| `findings/mo519892/README.md` | Problem overview, Lean inventory, honest scope, reproduction commands. | Live index |
| `findings/mo519892/mo519892.pdf` | Research paper (Pardeshi & Asthana, 8 pp., Dec 2026); TeX source alongside. | Paper |

---

## OEIS A006165 — Peter Bala's Conjectures (i)–(vi) — Proved (`findings/a006165/`)

All six conjectures on the iterates of $a(n)=a(\lfloor n/2\rfloor)+a(\lceil n/2\rceil)$, proved from the dyadic ramp-and-plateau closed form of every iterate, with sharpness at $k=1$, $n=5$. Lean: `ProofGen.A006165` (`bala_conjectures_all`).

| File(s) | Content | Status |
|---|---|---|
| `findings/a006165/README.md` | Problem overview, Lean inventory, honest scope, reproduction commands. | Live index |
| `findings/a006165/a006165.pdf` | Research paper (Pardeshi & Asthana, 6 pp., Dec 2026); TeX source alongside. | Paper |

---

## McKean Conjecture 5.6 — Refuted (`findings/mckean_toda/`)

Unconditional disproof of both parts of McKean (*Toda primes*, arXiv:2511.19744v1): `(d, a, m) = (1410, 23, 47)` refutes Part (i) and `(690, 11, 5)` refutes Part (ii) under both readings. Lean: `ProofGen.McKeanToda.Main` (`theorem1_part_i_disproof`, `theorem3_part_ii_disproof`).

| File(s) | Content | Status |
|---|---|---|
| `findings/mckean_toda/README.md` | Counterexamples, exact characterization, artifacts. | Live index |
| `findings/mckean_toda/mckean_toda.pdf` | Research paper (Pardeshi & Asthana, Dec 2026); TeX source alongside. | Paper |

---

## Kimberling Golden Ratio (OEIS A294532–A294565) — Proved (`findings/kimberling_golden/`)

Unconditional proof that $a(n)/a(n-1) \to \varphi = (1+\sqrt{5})/2$ for all 35 complementary Fibonacci recurrence tuples in OEIS A294532–A294565 (including both `-3` and `-2` variants of A294565). Lean: `ProofGen.KimberlingGolden.Main` (`theorem1_golden_ratio_limit`, `kimberling_all_35_admissible`).

| File(s) | Content | Status |
|---|---|---|
| `findings/kimberling_golden/README.md` | Summary, Lean inventory, artifacts. | Live index |
| `findings/kimberling_golden/kimberling_golden.pdf` | Research paper (Pardeshi & Asthana, Dec 2026); TeX source alongside. | Paper |

---

## Kok Jaconian-Set Conjectures 2.5 & 2.6 — Proved (`findings/kok_jaco/`)

Exact Wythoff/Beatty classification of the maximum-degree set `X(J_n(x))` of linear Jaco graphs (arXiv:2507.16500), confirming Conjectures 2.5(a), 2.5(c), 2.6 verbatim and clarifying the `t ≥ 2` vs `n ≥ 3` boundary in 2.5(b). Lean: `ProofGen.KokJaco.Main` (`floor_inv_jump_iff`, `crossover_eq_upperWythoff`, `con2_6_floor_identity`).

| File(s) | Content | Status |
|---|---|---|
| `findings/kok_jaco/README.md` | Summary, Lean inventory, honest scope. | Live index |
| `findings/kok_jaco/kok_jaco.pdf` | Research paper (Pardeshi & Asthana, Dec 2026); TeX source alongside. | Paper |

---

## Maity–Saikia–Talukdar Conjecture 8.2 — Proved (`findings/maity_saikia_talukdar/`)

Unconditional proof of $\overline{t}(96n+20) \equiv 0 \pmod{1458}$ for all $n \ge 0$ (sharpening the conjectured modulus $729 = 3^6$ to the best-possible $1458 = 2 \cdot 3^6$). Lean: `ProofGen.MaitySaikiaTalukdar.Main` (`bottomRowsMod6_card`, `x0_cusp_orders`, `g_cusp0_order_j0`, `conjecture8_2_of_mmp_identity`).

| File(s) | Content | Status |
|---|---|---|
| `findings/maity_saikia_talukdar/README.md` | Summary, honest scope, artifacts. | Live index |
| `findings/maity_saikia_talukdar/maity_saikia_talukdar.pdf` | Research paper (Pardeshi & Asthana, Dec 2026); TeX source alongside. | Paper |

---

## Root files

| File | Content | Status |
|---|---|---|
| `findings/run_checks.js` | Non-mutating deterministic regression suite (`node findings/run_checks.js`, run from the repo root; scripts are resolved relative to `findings/` itself). Recursively verifies fixed JS defects, `--self-test`/bounded runs in `conjecture84/` and `conjecture199/`, and non-mutation of all `.md` reports under `findings/`. | 10 checks; must exit 0. |
| `findings/README.md` | This index. | — |

Note on script outputs: most hunt/test scripts write their reports next to
themselves via `path.join(__dirname, …)`, so after this reorganization a
`--write`/default run regenerates the report inside the same per-problem
folder as its script (e.g. `findings/conjecture84/tinsel_r4_hunt.md`).
`hunt_r5_deep.js` previously defaulted to the cwd-relative
`findings/nemotron_r5_deep_hunt.md`; its default is now
`path.join(__dirname, 'nemotron_r5_deep_hunt.md')`. Historical note bodies
still quote pre-reorganization flat paths (e.g. `ProofGen/Conjecture84….lean`,
`findings/…`); those are preserved verbatim as history.
