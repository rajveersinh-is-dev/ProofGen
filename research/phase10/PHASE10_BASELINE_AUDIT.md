# Phase 10 — Baseline Audit of Phase 9 Repository State

## 1. Repository & Toolchain State (Pre-Edit)

- **Branch & Commit:** `erdos-479-phase9` at commit `1b954d1` (`Add code-derived Phase 1-4 reports and consolidate Phase 7 reports into reports/erdos-479/`).
- **Pre-existing Untracked Files (Preserved Untouched):**
  - `ProofGen/Conjecture84Rad4Ecc4Part1.lean`
  - `ProofGen/Conjecture84Rad5Ecc6.lean`
- **Lean / Mathlib Toolchain:** `leanprover/lean4:v4.36.0` ([lean-toolchain](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/lean-toolchain)).
- **OpenCode CLI & Model Probe (`2026-12-08`):**
  - CLI: `opencode v2.4.3`
  - `opencode/subq-savant-1.4-free`: Exit code `0` (`OK`)
  - `opencode/tinsel-alpha-free`: Exit code `0` (`OK`)

### Baseline Machine Verification Gates

| Gate | Command | Exit Code | Observed Output |
|---|---|---:|---|
| Full Lean Build | `lake build` | `0` | `Build completed successfully (8246 jobs).` Zero errors, zero `sorry` warnings. |
| Axiom & Trust-Base Audit | `lake env lean erdos-479-research/formal/AxiomAudit.lean` | `0` | `348` audited declarations, `0` non-standard axioms (only `propext`, `Classical.choice`, `Quot.sound`, or `propext, Quot.sound`). |
| Statement Integrity | `git diff -- ProofGen/Erdos479/Statement.lean` | `0` | Empty diff (`0` lines). |
| Phase 9 Computational Suite | `python research/phase9/computational/phase9_verify_suite.py` | `0` | `PASS` across all 9 check groups (`155,122` total checks). |

---

## 2. Independent OpenCode Audit of Inherited & Phase 9 Theorems

Performed by OpenCode `opencode/tinsel-alpha-free` in [`w1_progF_phase9_audit.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave1/w1_progF_phase9_audit.md) (Programme F).

All 9 audited declarations compile cleanly with zero `sorry`s and standard axioms `[propext, Classical.choice, Quot.sound]` only:

1. **`infinite_A_iff_unbounded_outsideOrderIndex`** (`Phase6LiftingDichotomy.lean:342-360`): **PASS.** Exact equivalence `(A k).Infinite ↔ ∀ B, ∃ n ∈ A k, B < outsideOrderIndex n` for `k ∉ {-1, 0, 1}`. No hidden assumptions or vacuity. Equivalence/diagnostic only, not a proof of unboundedness.
2. **`anchored_reciprocal_two_implies_infinite`** (`Phase8SeedAndObstructions.lean:364-412`): **PASS.** Conditional reduction: `Even k → k ≠ 0 → ReciprocalTwoHypothesis k → (solutionSet k).Infinite` (note `_hk0` is redundant given `Even k` and `ReciprocalTwoHypothesis k`).
3. **`admissibleFourPrimes_infinite`** (`Phase9PrimePairConstruction.lean:111-380`) & **`admissibleFourPrimes_infinite_iff`** (`:383-461`): **PASS.** Unconditionally proves `P_k = {p > 2 prime : p ∤ k ∧ ord_p(k) = ord_p(4)}` is infinite iff `k ∉ {-1, 0, 1}`, via Dirichlet's theorem (`Nat.forall_exists_prime_gt_and_zmodEq`).
4. **`four_pow_sub_dvd_iff_discreteLog`** (`Phase9ReciprocalOrders.lean:352-385`): **PASS.** Exact discrete-log equivalence for `(r : ℤ) ∣ 4^x - k` handling `r ∤ k` and `ord_r(k) ∣ ord_r(4)`.
5. **`reciprocalFourPrimeSupply_iff_reciprocalTwoHypothesis`** (`Phase9PrimePairConstruction.lean:505-541`) & **`reciprocalFourPrimeSupply_implies_infinite`** (`:545-549`): **PASS.** Exact equivalence for `k ∉ {4^i}` and infinitude bridge for even `k ≠ 0`.
6. **`prime_le_two_pow_orderOf_four_add_one`** (`Phase9ReciprocalOrders.lean:449-474`): **PASS.** Proves `p ≤ 2^{ord_p(4)} + 1` for odd prime `p`.
7. **`preseed_cofactor_residue_pinning`** (`Phase9DirectSeed.lean:610-814`): **PASS** (formal statement). Proves `ord_{o(M)}(2^M) = X(M)` and residue pinning modulo `X(M)` when `M * p^e ∈ A k` (`p ∤ 2M`, `e ≥ 1`; `hpM` and `he` are unused in the proof body). Does not by itself prove infinitude or block all non-reciprocal routes.

---

## 3. Baseline Target & Inherited Bottleneck

- **Target:** `Erdos479Statement` (`∀ᵉ (k : ℤ) (k ≠ 1), (solutionSet k).Infinite`, equivalent to `(A k).Infinite` for `k ≠ 1`), with remaining domain `K_remaining = ℤ \ ({0, -1, 1} ∪ {±2^i : i ≥ 1})`.
- **Phase 9 Bottleneck:** `admissibleFourPrimes k` is unconditionally infinite for all `k ∈ K_remaining`, which gives `p ∣ 4^q - k` for infinitely many `q` once `p ∈ P_k`, but closing `q ∣ 4^p - k` simultaneously requires a prime factor `q ∣ 4^p - k` in the single discrete-log residue class `a_p (mod ord_p(4))`.
