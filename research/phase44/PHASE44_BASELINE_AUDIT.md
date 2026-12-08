# Phase 44 — Baseline Audit

**Date:** 2026-12-09
**Branch:** `erdos-479-phase9`, HEAD `db381cd`.
**Mandate:** begin discharging SectorSplitHypFour via Dedekind-zeta route
for fixed K_{m,n}: ζ_K Euler product, continuation/nonvanishing,
ψ_K(x)~x via Wiener–Ikehara, split-prime isolation.

Outcome: Step 1 formalized (ψ_K foundations + PIT hypothesis +
elementary bounds + prime-power tail). Full discharge is BLOCKED at
ζ_K analytic continuation (S1 audit: multi-phase; Mathlib has only
real-axis residue). Isolation step needs Galois hypothesis + inertiaDeg
API (S3, Phase 45).

## 1. Verified state (after Lean additions)

| Check | Result |
|---|---|
| `lake build` | exit 0, `8698` jobs (DedekindZeta import) |
| Axiom audit | exit 0, `655` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes |
| Forbidden markers | 0 code hits |

Pre-Phase-44 baseline was 8364 jobs / 651 declarations; Phase 44 added
4 audited theorems (plus supporting lemmas).

## 2. New Lean module `ProofGen/Erdos479/Phase44SplitDensity.lean`

- `primeIdealsLe K x`: nonzero prime ideals of norm ≤x (finite via
  `Ring.HasFiniteQuotients.finite_absNorm_le`; ⊥ excluded — norm junk).
- `absNorm_prime_ge_two`: N𝔭≥2 for nonzero prime 𝔭.
- `psiK K x`: Σ_{𝔭}Σ_{e≥1,N𝔭^e≤x} log N𝔭; `psiK1` (e=1 part).
- `PrimeIdealTheoremHyp K`: psiK(x)/x → 1 (**open**).
- `psiK1_le_psiK`, `card_primeIdealsLe_le` (#{𝔭≤y}≤ψ_K(y)/log2),
  `psiK_le_two_mul_of_PIT`, `psiK_le_psiK1_add` (prime-power tail
  ≤ (log₂x)·ψ_K(√x)).

## 3. Scope

Touched `Phase44SplitDensity.lean` (new), `Main.lean`, `ProofGen.lean`,
`AxiomAudit.lean`, `research/phase44/`, indexes. `Statement.lean` untouched.
