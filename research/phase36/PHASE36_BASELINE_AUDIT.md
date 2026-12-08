# Phase 36 — Baseline Audit

**Date:** 2026-12-09
**Branch:** `erdos-479-phase9`, HEAD `62359df`.
**Mandate:** genuinely new supply mechanism outside HD′ — composite
Carmichael-divisor supply (Phase 13 criterion `carmichael_divisor_mem_A`).

## 1. Verified state (after Lean additions)

| Check | Result |
|---|---|
| `lake build` | exit 0, `8350` jobs |
| Axiom audit | exit 0, `619` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes |
| Forbidden markers | 0 code hits |

Pre-Phase-36 baseline was 8348 jobs / 617 declarations; Phase 36 added
2 audited theorems.

## 2. New Lean module `ProofGen/Erdos479/Phase36Comp.lean`

- `compHitDivsFour k p`: odd squarefree Korselt (∀r|M prime: r−1∣M−1)
  divisors M>1 of (4^p−k), coprime to p, in class a_p (mod d_p).
  (Def uses ℤ natAbs divisors — truncated ℕ subtraction would be wrong.)
- `mem_A_of_compHit`: each composite hit gives 2·p·M ∈ A k (even k)
  via Phase 13 `carmichael_divisor_mem_A`.
- `CompSupplyHypFour k`: arbitrarily large admissible primes carry a hit.
- `solutionSet_infinite_of_CompSupplyHypFour`: CompSupplyHyp ⟹ infinite.

Composite supply would bypass the ν_p first-moment wall (counts are
divisor-class counts, scale Σ2^{ω_p}/φ_p ~ (log X)³ ≫ Main), but its
equidistribution is HT-AD-strength in divisor form (audits pending).

## 3. Scope

Touched `Phase36Comp.lean` (new), `Main.lean`, `ProofGen.lean`,
`AxiomAudit.lean`, `research/phase36/`, indexes. `Statement.lean` untouched.
