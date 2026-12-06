# Erdős Problem 479 — Autonomous Mathematical Research Workspace

## Problem Statement

For every integer $k \neq 1$, prove that there exist infinitely many positive integers $n$ such that:
$$2^n \equiv k \pmod{n}.$$

Equivalently, defining $A(k) = \{n \in \mathbb{N}_{>0} : n \mid 2^n - k\}$, prove:
$$\forall k \in \mathbb{Z},\quad k \neq 1 \implies A(k) \text{ is infinite.}$$

Reference formalization: `https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/479.lean`

## Workspace Structure

- `STATUS.md`: Live status dashboard updated every research cycle.
- `research/literature_review.md`: Verified primary-source literature & novelty audit.
- `research/claim_ledger.md`: Formal status ledger for every mathematical claim.
- `research/mathematical_strategy.md`: Active proof architecture and bottlenecks.
- `research/research_log.md`: Chronological cycle log.
- `research/open_questions.md`: Active open subproblems and obstructions.
- `research/approaches/`: Phase 1 track derivations (`prime_adjoining.md`, `recursive_constructions.md`, `local_arithmetic.md`, `alternative_approaches.md`).
- `research/phase2/`: Phase 2 deep-research reports (`bounded_prime_support.md`, `two_prime_support.md`, `multi_prime_growth.md`, `generalized_recurrences.md`, `independent_constructions.md`, `research_hypotheses.md`, `failed_approaches.md`).
- `research/proofs/`: Rigorous informal proofs (`informal_proofs.md`, `dependency_graph.md`).
- `research/computations/`: Deterministic Python scripts (`scripts/`, `phase2_scripts/`), outputs (`results/`, `phase2_results/`), and verification notes (`verification.md`).
- `research/reviews/`: Independent adversarial & referee reports (`adversarial_reviews.md`, `independent_referee.md`, `phase2_adversarial_review.md`, `phase2_independent_referee.md`).
- `formal/`: Lean 4 verification notes and isolated formalization checks (verified modules also live in `../ProofGen/Erdos479/`).
- `reports/`: Milestone and final reports.

## Reproducing Lean 4 Verification

From the repository root (`ProofGen`):
```powershell
$env:PATH = "$env:USERPROFILE\.elan\bin;$env:PATH"
lake build
```
