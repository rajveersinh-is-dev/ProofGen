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
