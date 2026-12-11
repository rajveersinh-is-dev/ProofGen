# Chronological Research Log — Erdős Problem 479

## Cycle 0 — Environment & Baseline Setup (2026-12-06)
- Verified workspace `ProofGen` (`leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`), `lake build ProofGen` exited `0` (6498 jobs).
- Probed OpenCode CLI (`v2.4.3`, `--standalone` required); identified 6 responsive free models (`subq-savant-1.4-free`, `flint-40b-free`, `iceman-free`, `nemotron-3.5-lightning-free`, `seaglass-alpha-free`, `tinsel-alpha-free`) and 6 quota-limited/unavailable models.
- Shallow-cloned `google-deepmind/formal-conjectures` (commit `e1528c85e79cbeb98f16943eeef9079c068c79e7`) into gitignored `erdos-479-research/formal-conjectures-ref/`.

## Cycle 1 — Literature Audit, Baseline Computations & 6-Agent Parallel Exploration
- Downloaded and audited primary sources:
  - `erdosproblems.com/479` & discussion thread (T. F. Bloom, Quanyu Tang, Terence Tao).
  - Quanyu Tang, *A Note on Erdős Problem #479* (`A_note_on_Erdos_Problem_479.tex`, Dec 2025).
  - *Mathematical Excalibur* Vol. 14 No. 2 (2009), Problem 323 (`k = -2` coupled invariant `n - 1 ∣ 2^n + 1`).
  - `mnn31/erdos-lean` (`Erdos479.lean`, commit `1b13018b...`, formalizing `k = -2^i` via Bang's theorem).
  - OEIS Wiki `2^n mod n` (including Max Alekseyev's identity).
- Ran `baseline_scan.py` ($n \le 200{,}000$, $k \in [-30, 30] \setminus \{1\}$) and `explore_patterns.py` ($n \le 500{,}000$); observed `n = 946 ∈ A(-2)` fails `2^n + 2 ∈ A(-2)` because `945 ∤ 2^946 + 1`, and observed prime-adjoining dead-ends (`k = 5, n = 3`; `k = 9, n = 7`).
- Ran 6 parallel OpenCode agents:
  - Agent D (`iceman-free`) proved $p$-adic Cauchy/Teichmüller obstruction for pure $p$-power towers ($k \notin \{-1, 0, 1\}$) and tabulated local congruences for $k \in \{3, -3, 5, 6, 9, 10, 12\}$.
  - Agent E (`seaglass-alpha-free`) derived the exact CRT system, compatibility conditions (A)/(B), and demonstrated computationally how Zsigmondy primitive primes still introduce extra prime factors (`extras = {2, 3, 59}` for $k=4, d=[5,7,11,13]$).
  - Agent G (`tinsel-alpha-free`) audited all 5 known proof templates, flagged the bibliographic discrepancy between Tang's note and `mnn31`, and cataloged 7 common proof fallacies.
  - Agent I (`nemotron-3.5-lightning-free`) audited Max Alekseyev's identity and confirmed $c \mapsto 2^{2^r(c-1)}$ maps only back into $\{2^i\}$.
  - Agent C (`flint-40b-free`) surveyed coupled invariants across `k = -2^i, 2^i ± 1, -2^i - 2` and confirmed $k=-2$ coupled goodness fails beyond $\{2, 6, 66\}$ up to $2 \cdot 10^6$ (though $n=2 \to 6 \to 66 \to 2^{66}+2$ continues).
- Formalized `ProofGen/Erdos479/Statement.lean` (discovering `Batteries.Util.ExtendedBinder`'s shadowed binder behavior in `∀ᵉ (k : ℤ) (k ≠ 1)` and proving equivalence with `∀ k : ℤ, k ≠ 1 → ...`).

## Cycle 2 — Deeper Extensions, Non-Triviality & Global Structural Theorems
- Agent B2 (`iceman-free`) analyzed composite adjoining, unanchored $Mp$ (e.g. $k=3, M=893, p=5263229$), and Korselt-type systems, isolating three exact algebraic bottlenecks.
- Agent E2 (`nemotron-3.5-lightning-free`) verified the Carmichael limitation ($\lambda(n) \mid n - c \implies k = 2^c$ for large $n$) and the complete elementary classification of $A(k) \setminus \{1\} \neq \emptyset$ (leaving only $k = 3$, resolved by $4700063497$).
- Discovered and proved two sharp structural theorems strengthening Cycle 1:
  1. **Global Valuation Bound ($p^a \mid n \in A(k) \implies p^a \mid k^{p-1} - 1$ for odd $p$)** and **Finite-Prime-Support Finiteness** ($k \notin \{-1, 0, 1\}$).
  2. **Fixed-Cofactor Finiteness** ($k \neq 2^i \implies$ finitely many $Mp \in A(k)$ for fixed $M$).
- Formalized and compiled `PrimeAdjoining.lean`, `LocalObstructions.lean`, `SpecialCases.lean` (using Mathlib's `Nat.exists_prime_gt_modEq_one`), `StructuralTheorems.lean`, `NegTwoPow.lean`, and `Main.lean`.

## Cycle 3 — Adversarial Audit, Referee Review & Full Build Verification
- Completed independent adversarial audit (`research` subagent -> **PASS**) and independent referee review (`iceman-free` -> **APPROVED**).
- Full `lake build` (6516 jobs) and `AxiomAudit.lean` (24 declarations) exited `0` with standard Lean 4 axioms only.

---

## Phase 2 — Structural Breakthrough & Bounded-Support Initiative (2026-12-06)

### Cycle 1 (Phase 2) — Baseline Checkpoint, 2M/10M Scans & OpenCode Discovery
- Checked out branch `erdos-479-phase2` and created Phase 1 baseline checkpoint commit `310530776baccc7b0ea1cdea7a70c9c8aec53aa1`.
- Probed all 12 OpenCode models with `stdin=DEVNULL`: confirmed 6 working distinct models (`subq-savant-1.4-free`, `flint-40b-free`, `iceman-free`, `nemotron-3.5-lightning-free`, `seaglass-alpha-free`, `tinsel-alpha-free`) and diagnosed shell-loop/server-contention causes of earlier timeouts.
- Executed `phase2_bounded_support_and_families.py` ($N \le 10^6$), `phase2_w1_w2_scan.py` ($N \le 2 \times 10^6$), `phase2_deep_scan.py` ($N \le 10^7$, 13.11s), `phase2_experiments.py`, and `phase2_verify_aurifeuillean_and_a3.py` ($k \in [-50, 50] \setminus \{1\}$):
  - Observed exact Track A1 separation (`k = 2, 4, 16, 256` huge $\omega_o \le 1$ counts vs `k = 8, 32, 64` tiny finite counts; zero violations).
  - Reached $10^7$-range solutions matching OEIS records (`6611474 = 2 * 211 * 15667 ∈ A(6)` in `A128122`, and `2228071 = 17 * 131063 ∈ A(9)` in `A051447`).
  - Verified multi-prime strict bypasses (`4 * 23 * 1823 ∈ A(12)` while `2^4 - 12 = 4` admits zero single-prime odd extensions; `2 * 13 * 641 ∈ A(10)`).
  - Verified `3^m * 19 ∈ A(-1)` ($m \ge 2$), `3^m * 87211 ∈ A(-1)` ($m \ge 3$), and Aurifeuillean `L_l * R_l = 2^(2l) + 1` ($l \ge 7$ prime).

### Cycle 2 (Phase 2) — New Phase 2 Theorems & Lean 4 Formalization
- Formalized and compiled three new Lean 4 modules in `ProofGen/Erdos479/`:
  - `BoundedSupport.lean`: `A_le_one_infinite_iff` (complete $\omega_o(n) \le 1$ iff across all `k : ℤ`), `mem_A_neg_one_omegaO_le_one_iff`, `two_pow_two_pow_mul_prime_mem_A`, `A_neg_one_omegaO_eq_infinite` ($\forall r \ge 1$), `A_two_omegaO_eq_two_infinite` (elementary Aurifeuillean), `A_two_pow_mul_odd_prime_pow_omegaO_eq_two`, `finite_mem_A_of_primeFactors_sdiff_card_le_one`, and `two_primes_gt_of_infinite_subset_A`.
  - `MultiPrime.lean`: `adjoin_coprime_iff`, `adjoin_squarefree_finset_iff`, `bypass_ten_witness`, and `bypass_twelve_witness`.
  - `Recurrences.lean`: `ngai_lam_wong_step` and boundary-corrected `alekseyev_map_mem_A` (fixing the `c = 1, r ≥ 1` gap).
- Expanded `Main.lean`, `ProofGen.lean`, and `AxiomAudit.lean` to 40 audited theorems (`lake build` 6522 jobs, exit `0`, `[propext, Classical.choice, Quot.sound]` only).
- Audited OpenCode `nemotron-3.5-lightning-free` outputs (`wave1b_agent5`, `wave2_literature_novelty`): caught and corrected the CRT extra-prime leakage in naive $H_{479}$ §3.2, and verified `oeis_2n_mod_n.txt` confirms OEIS already recorded `167716 ∈ A(12)`, `6611474 ∈ A(6)`, `16666 ∈ A(10)`, and `2228071 ∈ A(9)` (while Phase 2 contributes the formal Lean proofs of the strict single-prime bypass property).

### Cycle 3 (Phase 2) — Independent Adversarial & Referee Reviews
- Dispatched independent Phase 2 Adversarial Auditor and Phase 2 Independent Mathematical Referee subagents (`research`). Pending final report integration and post-final-edit verification.

## Phase 3 — Operation Erdős Closure (2026-12-06)

### Cycle 1 — Baseline Reproduction, Probes & 5-Track OpenCode Attack
- Created Phase 3 branch `erdos-479-phase3` from `erdos-479-phase2` (`f729dad`).
- Reproduced Phase 2 baseline: `lake build ProofGen.Erdos479.Main` (`5879 jobs`, exit `0`), full `lake build` (`6522 jobs`, exit `0`), and `AxiomAudit.lean` (`40` audited theorems, standard axioms only, exit `0`).
- Probed all 12 OpenCode models: 6 responsive free models (`subq-savant-1.4-free`, `nemotron-3.5-lightning-free`, `seaglass-alpha-free`, `tinsel-alpha-free`, `flint-40b-free`, `iceman-free`).
- Ran `phase3_cycle1_probes.py`: confirmed $2^s p q \in A_{=2}(2^{2^s})$ across $s \in \{0,1,2,3\}$, $\ell \in \{7,11,13\}$, and cataloged 2-prime bypasses ($k = -4, -6, 10, 12$) and order distributions up to $300{,}000$.
- Executed Cycle 1 OpenCode specialists (`iceman-free`, `flint-40b-free`, `nemotron-3.5-lightning-free`):
  - Track A (`iceman-free`): verified $A_{=2}(2^{2^s})$ infinite for all $s \ge 1$ and identified the equal-order subcase in Track A3 ($r = 2$).
  - Track B (`nemotron`): analyzed `k^Q ≡ k (mod n)` via `gcd(k, n)`; caught `nemotron` LTE error ($v_p(2^{nQ}-k) \neq v_p(2^{nQ_j}-k) + e_j$) and proved exact prime-power equivalence $p^e \mid 2^{M p^e} - k \iff p \mid 2^M - k \wedge p^e \mid k^{p-1} - 1$.
  - Track B4 (`iceman-free`): confirmed Carmichael/order-aligned outside-support finiteness barrier (`∀ p | Q, ord_p(2) | Q - 1`).
  - Track C (`flint-40b-free`): confirmed structural collapse of coupled linear-exponential invariants and Alekseyev-type shifts.
  - Track D/E (`nemotron`): analyzed GRH + Artin gap; caught two errors in `nemotron`'s draft ($P_2^+ \to \infty$ falsely claimed to refute $A_{=2}(k)$, and $T_3$ falsely constrained $\operatorname{ord}_p(2) = 2^n$).

### Cycle 2 — Exact Equivalence Probes & Adversarial Check
- Ran `phase3_cycle2_probes.py`: `0` mismatches across $(p, e, M, k)$ for exact prime-power equivalence; analyzed $k = -2$ and $k = 2^{15}$ (`8188 = 4 * 23 * 89`) order structures; scanned 2-prime bypasses up to $4000$.
- Track A2/A3 (`iceman-free`): confirmed aligned peel-off lemma and non-aligned $r = 2$ barrier.
- OpenCode free tier reached usage quota (`Free usage limit reached`) after Cycle 2; continued seamlessly via Antigravity subagents (`self` and `research`).

### Cycle 3 — Recursive Escalation & Lean 4 Formalization
- Dispatched 3 parallel Antigravity subagents (`8090063d`, `052b1ac2`, `0458ceb1`) + direct source/Python verification:
  - `8090063d` proved Capelli polynomial-factor obstruction, exponential-factor obstruction, bounded-fraction cyclotomic obstruction, 2-adic descent emptiness at $2^a = i$ for $A_{=2}(-2^i)$, and $\gcd(\operatorname{ord}_p(2), \operatorname{ord}_q(2))$ bounds for $A_{=2}(\pm 2^i)$.
  - `052b1ac2` proved `oddPart` order unboundedness ($d(n) \to \infty$), non-existence of linear cyclotomic bridges ($\operatorname{ord}_{\operatorname{oddPart}(n)}(2) \mid A n + B$), $\Omega(n^2/\log|u|)$ order growth for $2^{n-a} - u$, and fixed-$L$ prime-pool collapse, plus discovered verified multi-prime chains for $k = -5$ ($1 \to 7 \to 133 \to 1484413$, and $7 \to 7\cdot 53\cdot 1823$) and $k = 12$ ($5 \to 5\cdot 23\cdot 35059$).
- Formalized 4 new Lean 4 modules (`TwoPrimeStructure.lean`, `MultiPrimeExtensions.lean`, `StructuralBarriers.lean`, `ClosingReductions.lean`), extracted shared `exists_aurifeuillean_primes_gt` in `BoundedSupport.lean`, wired into `Main.lean`, `ProofGen.lean`, and `AxiomAudit.lean`.
- Verified full `lake build` (`6534 jobs`, exit `0`) and `AxiomAudit.lean` (`59` audited theorems, exit `0`, standard Lean 4 axioms only, zero forbidden markers).

---

## Phase 4 — Operation Universal Construction (2026-12-06)

### Cycle 1 (Phase 4) — Baseline, OpenCode Probe, Exact Probes & 5-Group Investigation
- Created isolated branch `erdos-479-phase4` from verified Phase 3 checkpoint (`573e2f6`).
- Reproduced Phase 3 baseline: `lake build` (`6534 jobs`, exit `0`), `AxiomAudit.lean` (`59` declarations, standard axioms only), and zero forbidden markers.
- Probed all 12 `opencode` models (`probe_opencode.py`): 11 returned `Free usage limit reached`, 1 (`tidepool-alpha-free`) returned `Model is unavailable`. Executed parallel Phase 4 investigation via Antigravity subagents (`self`, `research`).
- Ran `phase4_cycle1_probes.py` (fixed `mult_order` bug caught by Groups C/F so Euler totient factors `phi(m)` rather than `m`), verifying `cycle1_probes.json`.
- Completed 5 independent Cycle 1 group reports (`erdos-479-research/agent_outputs/phase4/cycle1_group*.md`):
  - **Group A (`H_adjoin`):** Refuted `H_adjoin(0)`, `H_pair(0)`, and `H_adjoin(-2^(2^a))` ($a \ge 1$) via General 2-Adic Descent (`2^a m ∉ A(-2^{2^a})` for odd `m > 1`); formulated weakened criteria C1–C4 (`H_seeded_*`, `H_multi_pair`, `H_anchor_pair`).
  - **Groups B & E (Aurifeuillean & Obstructions):** Proved Bounded-Index Outside-Support Obstruction (`ord_p(2)/gcd(ord_p(2), Q-1) ≤ C`), exposed 3 Capelli gaps in `phase3/informal_obstructions.md` Prop 1.1, found concrete counterexample (`k = -3, u = 3, ε = 1, n = 5`) to Prop 2.1's `2^u > |k| + 2` bound, strengthened Prop 3.1 to odd composite `M`, and tightened Prop 4.1 to `2^{n-a-1} < |u|^{2q+1}`.
  - **Groups C & F (Multi-Prime & Orders):** Proved `ord_{oddPart n}(k) = ord_{oddPart n}(2) / gcd(ord_{oddPart n}(2), n)`, two-large-order-primes requirement (`finite_mem_A_lt_two_large_order_primes`), non-coprime boosting laws & valuation ceiling, and exact two-stage CRT repair compatibility `Q_1 ≡ 1 [MOD gcd d_0 D_1]`.
  - **Groups D & G (Parameterizations & Recurrences):** Proved polynomial, geometric, generalized Alekseyev (`g(2^n)/m`, `g ∣ Y^D - 1`), and affine-exponential recurrence impossibilities, sharp linear-order bridge iff, and monomial collapse `ord_m(2) ∣ m^d → m = 1`.
  - **Group H (Classification):** Proved the `{3, 6}` single-odd-prime theorem (`A(k) ∩ {ω_o = 1} = ∅ ↔ k ∈ {0, 1, 3, 6}`), mod-6 exclusions, and even-base `2^r`-power transfer.

### Cycle 2 (Phase 4) — Deep Synthesis, Capelli Sub-Gap Closure, $T_3$ Refutation & Probes
- Ran `phase4_cycle2_probes.py` (`cycle2_probes.json`, exit `0`): verified 10 multi-prime witnesses (including `567442642711 = 7 * 17 * 4768425569 ∈ A(9)` and `61610, 469730 ∈ A(14)`) and 27 even-base transfer pairs.
- **Track 1 (`cycle2_track1_breakthrough_analytic.md`):** Disproved Phase 3 candidate `T_3` for every `k ∈ K_remaining` once `2^n > |k|`; formulated non-circular `H_analytic` (`↔ H_pair`) and `H_analytic_anchored`.
- **Track 2 (`cycle2_track2_obstruction_audit.md`):** Closed the remaining norm-descent/Kummer sub-gap in repaired Capelli Prop 1.1 (`B'(k) = 4(p_0 - 1) v_{p_0}(k)` across Cases A, B, C); separated monomial order bounds ($d=0, 1$ proved finite vs. $d \ge 2$ without `n ∈ A(k)` refuted by Zsigmondy).
- **Track 3 (`cycle2_track3_transfers_audit.md`):** Verified `{3, 6}` theorem, unified even-base power transfer to all even `m` with `∀ odd p ∣ m, p - 1 ∣ m` and `gcd(c, oddPart m) = 1`, and audited the `A_{=2}(±2^i)` open boundary.

### Cycle 3 (Phase 4) — Lean 4 Formalization, Verification & Independent Reviews
- Exposed `insideCofactor_le_max` (`TwoPrimeStructure.lean`) and `orderOf_two_dvd_pred_and_pow_sub_one` (`StructuralBarriers.lean`), and formalized 3 new Lean 4 modules (`WeakenedReductions.lean`, `CyclotomicObstructions.lean`, `SubclassClassification.lean`) wired into `Main.lean` and `ProofGen.lean`.
- Verified `lake build` (**6540 jobs**, exit `0`), `AxiomAudit.lean` (**111 audited declarations**, standard axioms only), and zero forbidden markers.
- Documented repaired obstructions (`repaired_obstructions.md`), updated status/ledger/open-questions/dependency-graph/reports, and prepared three independent Phase 4 reviews.

### Cycle 4 (Phase 4) — Conditional Conjectures, Multiplicity Bounds, Mixed LTE Transfers & Lean Formalization (2026-12-07)
- Investigated conditional implications from GRH + Artin, Schinzel H / Bateman–Horn, ABC, Mersenne/Wieferich primes, and finite covering systems (`cycle4_conditional_covering_transfers.md`): proved polynomial-exponential non-coincidence (`ℓ ∣ f_1(x)` with `2^{Q_1(x)} ≢ k (mod ℓ)`) and why shifted-exponential couplings escape all standard polynomial/Frobenius/covering hypotheses.
- Ran `phase4_cycle4_probes.py` (`cycle4_probes.json`, exit `0`): confirmed `k = 3` has zero solutions in `[2, 10^6]` (and `k = -21` has only `23` in `[2, 200000]`), tabulated `K_remaining ∩ [-25, 25]`, and verified 25 exact odd-prime LTE power transfers.
- Formalized 8 additional Cycle 4 theorems in Lean 4:
  - `CyclotomicObstructions.lean`: `finite_mem_A_of_linear_order_dvd_v2_gcd`, `finite_mem_A_of_geometric_progression`, and `finite_mem_A_of_orderOf_two_dvd_mul_pow_of_omegaO_le` (general `d ≥ 0` under `omegaO n ≤ R`).
  - `SubclassClassification.lean`: `even_or_odd_power_transfer_mem_A`, `odd_prime_pow_transfer_mem_A`, `even_or_odd_power_transfer_infinite`, `even_ne_zero_exists_two_gt_one_mem_A` (all even `k ≠ 0`), and `mod_six_eq_five_exists_two_gt_one_mem_A` (`k % 6 = 5`, including verified witnesses `10669 ∈ A(6)`, `19147 ∈ A(5)`, `262279 ∈ A(11)`).
- Expanded `Main.lean` and `AxiomAudit.lean` from **111** to **119** audited declarations.
