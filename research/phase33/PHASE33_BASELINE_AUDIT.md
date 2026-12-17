# Phase 33 — Baseline Audit

**Date:** 2026-12-09
**Branch:** `erdos-479-phase9`, HEAD `dfb3b97` (+index fix `927e718`).
**Mandate:** outside-HD′ mechanism — adjoin iteration from finite seeds;
attack HT-AD via averaged character sums in varying moduli (final form).

## 1. Verified state (after Lean additions)

| Check | Result |
|---|---|
| `lake build` | exit 0, `8344` jobs |
| Axiom audit | exit 0, `598` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes |
| Forbidden markers | 0 code hits |

Pre-Phase-33 baseline was 8342 jobs / 593 declarations; Phase 33 added
5 audited theorems.

## 2. New Lean module `ProofGen/Erdos479/Phase33Adjoin.lean`

- `AdjoinableHyp k`: ∀n∈A k, 1≤n, ∃ prime p∤n, p|2^n−k, k^p≡k [ZMOD n].
- `AdjoinableAboveHyp k B`: eventual form.
- `exists_gt_mem_A_of_adjoinableHyp/AboveHyp`: iteration steps via
  `adjoin_prime_of_dvd` (PrimeAdjoining.lean:44).
- `solutionSet_infinite_of_adjoinableHyp/AboveHyp`: one seed + adjoinability
  ⟹ infinite (induction + Set.infinite_of_forall_exists_gt; k≠1 needed
  for solutionSet_eq_A).
- `solutionSet_infinite_27_of_adjoinableAboveHyp`: k=27 corollary (seed 5).

**Computational verdict (S1):** chains length **0** at all 12 seeds in
box p≤10⁷ — every prime divisor p∤n of 2^n−k fails k^p≡k (mod n)
(47 failures; only 2 congruence passes had p∣n). Mechanism dead at
step 1 for every known seed. Hypotheses remain open/formal only.

## 3. Scope

Touched `Phase33Adjoin.lean` (new), `Main.lean`, `ProofGen.lean`,
`AxiomAudit.lean`, `research/phase33/`, indexes. `Statement.lean` untouched.
