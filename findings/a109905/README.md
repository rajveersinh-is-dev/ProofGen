# OEIS A109905 — Formal Mathematical Research Programme

> **Status: OPEN** (Wave 1 preparing; baseline Lean 4 formalization and structural reductions building).
> No unconditional proof of `conjecture` or `noAdditionalZeros` exists yet.

## Problem Statement

From `google-deepmind/formal-conjectures` (`FormalConjectures/OEIS/109905.lean`):

$$P_n(k) = k(n-k) + 1, \qquad
a(n) = \sup\{P_n(k) : 1 \le k \le \lfloor n/2 \rfloor,\; \operatorname{Prime}(P_n(k))\}$$

(with $\sup \emptyset = 0$). Known positive zeros: $\{1, 6, 30, 54\}$.
OEIS comment (Mauro Fiorentini, Jul 24 2023): no other zero for $n \le 10^9$.

- **Outcome A (`ProofGen.A109905.conjecture`):**
  $\exists n \in \mathbb{N},\; n > 0 \land a(n) = 0 \land n \notin \{1, 6, 30, 54\}$.
- **Outcome B (`ProofGen.A109905.noAdditionalZeros`):**
  $\forall n \in \mathbb{N},\; n > 0 \to a(n) = 0 \to n \in \{1, 6, 30, 54\}$.

**Difficulty:** 5/5 · **Discovery Class (upon full resolution):** 1/5.

## Index

| File | Purpose |
|---|---|
| [CURRENT_STATUS.md](./CURRENT_STATUS.md) | Live status, active wave, verified Lean modules, exact open obligations |
| [INITIAL_RESEARCH.md](./INITIAL_RESEARCH.md) | Exact structural baseline, OEIS provenance, MathMind Modules A/B/Op-10 outputs |
| [PROOF_DEPENDENCIES.md](./PROOF_DEPENDENCIES.md) | Proof dependency DAG (Mermaid + exact unresolved obligations) |
| [RESEARCH_LEDGER.md](./RESEARCH_LEDGER.md) | Chronological log of proved, candidate, and rejected results |
| [mathmind_baseline.json](./mathmind_baseline.json) | Raw MathMind Rust MCP baseline output (23 tools, 2 resources) |
| `waves/WAVE_<N>/AGENT{1..5}.md` | Five parallel OpenCode Subquadratic subagent reports per wave |
