# Erdős Problem 479 — Autonomous Mathematical Research Workspace

## Problem Statement

For every integer $k \neq 1$, prove that there exist infinitely many positive integers $n$ such that:
$$2^n \equiv k \pmod{n}.$$

Equivalently, defining $A(k) = \{n \in \mathbb{N}_{>0} : n \mid 2^n - k\}$, prove:
$$\forall k \in \mathbb{Z},\quad k \neq 1 \implies A(k) \text{ is infinite.}$$

Reference formalization: `https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/479.lean`

## Current State (2026-12-18)

Erdős 479 remains **OPEN**. The Lean programme is at Phase 271
(`ProofGen/Erdos479/Phase271PsiRateGeneral.lean`); all infinitude results for
general `k` are conditional on named open hypotheses. Live status:
[`STATUS.md`](./STATUS.md). Per-phase records: [`../research/`](../research/README.md)
(phases 1–271). Master report index: [`../reports/README.md`](../reports/README.md).
Note: this repository is multi-problem — WOWII Conjecture 84 is proved
unconditionally and Conjecture 199 partially; see the root
[`README.md`](../README.md) problem index. This directory is the Erdős 479
programme home only.

## Workspace Structure

- `STATUS.md`: Live status dashboard / phase log (Erdős 479 programme).
- `formal/AxiomAudit.lean`: `#print axioms` registry for the Erdős 479 modules
  (plus the Conjecture 84/199 headline theorems).
- `archive/early-research/`: Original autonomous-research workspace, archived
  at the Phase 10 consolidation — `literature_review.md`, `claim_ledger.md`,
  `mathematical_strategy.md`, `open_questions.md`, `approaches/`, `phase2/`,
  `proofs/`, `computations/`, `reviews/`, plus source PDFs/HTML. Historical
  record; paths inside it predate the archive move.
- `archive/reports-legacy/`: Legacy Phase 1–9 report trees.
- `agent_outputs/`: Early agent analysis notes (historical).
- Verified Lean modules: `../ProofGen/Erdos479/`; per-phase written records:
  `../research/phase<N>/`; exploratory notes/scripts: `../findings/erdos479/`.

## Reproducing Lean 4 Verification

From the repository root (`ProofGen`):
```powershell
$env:PATH = "$env:USERPROFILE\.elan\bin;$env:PATH"
lake build
```
