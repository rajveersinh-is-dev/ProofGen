**Phase 10 Outcome Classification: C — Substantial Partial Progress**

---

# Phase 10 — Operation Prime-Supply Escape: Final Report

## 1. Primary Target Status
Erdős Problem 479 (`∀ᵉ (k : ℤ) (k ≠ 1), (solutionSet k).Infinite`) remains **open** on `K_remaining = ℤ \ ({0, -1, 1} ∪ {±2^i : i ≥ 1})`. The original statement in [`Statement.lean`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Statement.lean) is completely unchanged (`0` diff lines).

## 2. Whether a Fixed `k_0` Was Solved
**No.** No fixed parameter `k_0 ∈ K_remaining` has an unconditional proof of `(A k_0).Infinite`.

## 3. The Strongest Mathematical Result
Phase 10 delivered four mutually reinforcing unconditional advances formalized in Lean 4:
1. **Exact Squarefree Anchored Network & Neutral-Rest Cycle Characterizations** (`squarefree_anchored_network_mem_A_iff`, `neutral_rest_cycle_mem_A_iff`), showing that `r ≥ 3` directed cycles are neither sufficient (`81370 ∉ A(-6)`) nor necessary (`2838 ∈ A(-8)` via product compensation).
2. **Sharp Composite Reciprocal-Partner Criterion (`Theorem C`)** (`two_mul_prime_mul_composite_mem_A_iff`, `reciprocalCompositeSupply_implies_infinite`), strictly weakening `ReciprocalFourPrimeSupply` at fixed `p` (`215326 ∈ A(2)`) while refuting naive composite supply (`327594 ∉ A(10)`).
3. **Unconditional Preseed Order Identity & Exact `e = 1` Adjoining `iff`** (`orderOf_two_pow_mod_oddPart_eq_outsideOrderIndex`, `preseed_adjoin_prime_iff`), removing the `M * p^e ∈ A(k)` hypothesis from Phase 9's pinning theorem, plus the sharp quantitative bound `mem_A_le_abs_mul_pow_outsideOrderIndex`.
4. **Discrete-Log Endpoint Escape (`Lemma U`)** (`admissibleFourPrimes_discreteLog_endpoint_finite`, `exists_admissible_gt_and_log_far`), proving `{p ∈ P_k : a_p ≤ A ∨ d_p - a_p ≤ A}` is finite for `k ∉ {4^a : a ≤ A}`, rigorously eliminating cyclotomic/Aurifeuillean (`q ≡ ±1 mod d_p`) and fixed-field Chebotarev routes on `K_remaining`.

## 4. Complete Theorem Statement and Explanation
- **Squarefree Network `iff` (`Phase10ReciprocalNetworks.lean:151`):**
  For `Even k`, `1 ≤ c`, and a `Finset ℕ` `S` of distinct odd primes,
  `2^c * S.prod id ∈ A k ↔ ((2^c : ℕ) : ℤ) ∣ k ∧ ∀ p ∈ S, (4 : ZMod p) ^ (2^(c-1) * (S.erase p).prod id) = (k : ZMod p)`.
- **Sharp Composite Partner `iff` (`Phase10ReciprocalNetworks.lean:305`):**
  For `Even k`, `p.Prime`, `2 < p`, `1 < M`, `Odd M`, `Nat.Coprime p M`, `(p : ℤ) ∣ 4^M - k`, and `(M : ℤ) ∣ 4^p - k`,
  `2 * p * M ∈ A k ↔ CompositeSharp p M`, where `CompositeSharp p M` requires `orderOf (4 : ZMod (r^e)) ∣ p * (M - 1)` for all `r^e ∣ M`.
- **Unconditional Preseed Order & `e = 1` Adjoining (`Phase10StructuralAndObstructions.lean:47, 65`):**
  For all `M ≥ 1`, `orderOf ((2 : ZMod (oddPart M)) ^ M) = outsideOrderIndex M`; for `p.Prime`, `¬ p ∣ 2 * M`, `M * p ∈ A k ↔ ((2 ^ M.factorization 2 : ℕ) : ℤ) ∣ k ∧ (p : ℤ) ∣ 2^M - k ∧ ((2 : ZMod (oddPart M))^M)^p = (k : ZMod (oddPart M))`.
- **Lemma U (`Phase10StructuralAndObstructions.lean:207`):**
  For `k ≠ 0` and `∀ a ≤ A, k ≠ (4 : ℤ)^a`, `{p ∈ admissibleFourPrimes k | ∃ a < orderOf (4 : ZMod p), (4 : ZMod p)^a = (k : ZMod p) ∧ (a ≤ A ∨ orderOf (4 : ZMod p) - a ≤ A)}.Finite`.

## 5. Why It Is Genuinely Useful for the Original Target
These theorems: (a) strictly weaken the reciprocal-pair target from prime `q` to sharp composite `M` or compensated multi-prime products, (b) generalize `adjoin_coprime_iff` to arbitrary non-solution preseeds `M ≥ 1`, and (c) eliminate dead-end cyclotomic/Aurifeuillean/sieve/fixed-modulus strategies so future effort focuses squarely on the true remaining gap.

## 6. Exact Lean Declarations
19 new public theorems and 2 definitions across [`Phase10ReciprocalNetworks.lean`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase10ReciprocalNetworks.lean) and [`Phase10StructuralAndObstructions.lean`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase10StructuralAndObstructions.lean), indexed in [`PHASE10_FORMALIZATION_INDEX.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/PHASE10_FORMALIZATION_INDEX.md).

## 7. The Prime-Supply Result & Main Bottleneck
The main bottleneck (`ReciprocalFourPrimeSupply k_0`: finding `q ∣ 4^p - k_0` with `q ≡ a_p (mod d_p)`) was **not** solved unconditionally. Programme A proved why Brun/Selberg sieves, Large Sieve, Burgess/Weil character sums, fixed-field Chebotarev, and cyclotomic/Aurifeuillean primitive divisors (`Lemma U`) cannot close it.

## 8. Results from Independent Approaches
- **Approach A (CRT, `w1b_progE_indep_crt.md`):** Independently derived the squarefree adjoining `iff` (`nq ∈ A(k) ↔ q ∣ 2^n - k ∧ L^*(n) ∣ q - 1`) and isolated the growing-modulus obstacle at `k = -6` (`10 → 1030`).
- **Approach B (Group-Theoretic, `w1b_progE_indep_group.md`):** Proved `odd_squarefree_cross_criterion` and constructed `3, 39, 29991 ∈ A(125)` via `125 = 5^3`, showing the Eisenstein norm factor only forces `p ≡ 1 (mod 3)`, not `p ≡ 1 (mod 384)`.

## 9. Counterexamples & Failed Approaches
- Directed 3-cycle sufficiency refuted: `k = -6`, `(5, 103, 79)` → `81370 ∉ A(-6)`.
- Unweighted `c > 1` neutral cycle refuted: `k = 4`, `4 · 11 · 31 · 41 ∉ A(4)`.
- Naive composite partner refuted: `k = 10, p = 71, M = 2307` → `327594 ∉ A(10)`; `k = -6, p = 79, M = 25` → `3950 ∉ A(-6)`.
- Prime-order replacement on prime powers refuted: `k = -14, p = 13, M = 9` → `234 ∉ A(-14)`.
- Literal all-divisors cross-criterion refuted: `n = 39, k = 125`.
- New reciprocal-pair witnesses found and formalized: `10009593662 ∈ A(-6)` and `9227438 ∈ A(14)`.

## 10. New Theorem Count (Deduplicated & Classified)
**19** new public theorems + **2** new definitions (classified in [`PHASE10_NOVELTY_AUDIT.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/PHASE10_NOVELTY_AUDIT.md): 3 candidate-new theorems/obstructions not found in searched literature, 3 strengthenings/hypothesis-removals, 1 formalization of an elementary criterion, 2 conditional reductions, 10 verified witnesses/counterexamples).

## 11. Build & Axiom-Audit Evidence
- `lake build`: Exit `0`, `Build completed successfully (8250 jobs)`, `0` errors, `0` warnings in Phase 10 modules.
- `lake env lean erdos-479-research/formal/AxiomAudit.lean`: Exit `0`, `367` audited declarations (`348` inherited + `19` new Phase 10), `0` non-standard axioms (strictly `[propext, Classical.choice, Quot.sound]`).
- Forbidden-marker scan: `0` code hits. `Statement.lean` diff: `0` bytes.
- Computational suites: `phase8_verify_suite.py`, `phase9_verify_suite.py` (`155,122` checks), and `phase10_verify_suite.py` (`5,425` checks) all `PASS`.

## 12. OpenCode Model/Session Accounting
Exclusively OpenCode (`opencode v2.4.3`): `opencode/tinsel-alpha-free` completed `16 / 18` tasks (`2` timed out in Wave 1, retried cleanly); `opencode/subq-savant-1.4-free` timed out on `9 / 9` multi-step tasks at `420s–480s`. Full ledger in [`PHASE10_AGENT_ACCOUNTING.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/PHASE10_AGENT_ACCOUNTING.md).

## 13. Independent Referee Conclusions
Wave 1, Wave 2, and Wave 3 OpenCode referees (`tinsel-alpha-free`) all returned `PASS` after Wave 2 scope repairs were formalized (`w3_final_referee.md`, ≥99% confidence).

## 14. Literature & Novelty Assessment
No prior 479 infinitude proof for `k ∈ K_remaining` was found; `Theorem C`, `Lemma U`, `squarefree_anchored_network_mem_A_iff`, and `neutral_rest_cycle_mem_A_iff` were not found in searched sources (Tang, `erdosproblems.com/479`, OEIS snapshot, repo), qualified by lack of MathSciNet/zbMATH access.

## 15. Remaining Mathematical Obligations
Unconditional existence of prime/composite divisors of `4^p - k_0` (or `2^M - k_0`) in a growing residue class `a_p (mod d_p)` (or `r_M mod X(M)`) for any fixed `k_0 ∈ K_remaining`.

## 16. Single Strongest Next Research Direction
Investigate **non-fixed-modulus / average-order equidistribution or Kloosterman/bilinear-form bounds** for prime factors of `4^p - k_0` (or `2^M - k_0`) averaged over `p ∈ P_{k_0}` (or `M`) with `d_p ≈ log_2 p` ("near-Fermat" admissible primes), or **multi-prime product-compensation** where the target residue class is hit by a small product of prime factors of `4^p - k_0` satisfying `CompositeSharp p M`.
