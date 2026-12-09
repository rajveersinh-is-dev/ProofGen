# Phase 50 — Baseline Audit

**Date:** 2026-12-09
**Branch:** `erdos-479-phase9`, HEAD `3b33caa`.
**Mandate:** continue the infinitude hunt; kill/check stale processes
first; factor the smaller composite cofactors of `2^n − k` (146–600
bits) at remaining adjoin stop points (ECM/Pollard) to test for
qualifying adjoin primes `>10⁸`, or pursue a proved mechanism.

Outcome: stale check clean (no processes). Batched Brent Pollard
factoring of the 10 remaining ≤600-bit cofactors found qualifying
adjoin primes `>10⁸` at three more stop points; **5 single-step
continuations kernel-verified** in Lean. Sequential/combined adjoins
fail numerically. Remaining cofactors (118–584 bits) unresolved
within Pollard caps. No infinitude proved.

## 1. Verified state (after Lean additions)

| Check | Result |
|---|---|
| `lake build` | exit 0, `8790` jobs |
| Axiom audit | exit 0, `870` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes |
| Forbidden markers | 0 code hits |

Pre-Phase-50 baseline was 8788 jobs / 865 declarations; Phase 50 added
5 audited theorems. Build log: 0 errors, 0 `sorry` warnings,
38 `exponentiation.threshold` warnings (kernel-checked).

## 2. New Lean module `ProofGen/Erdos479/Phase50Adjoin.lean`

Five theorems via `adjoin_coprime_of_dvd` (seed membership by direct
`decide`; adjoin hypotheses by `ZMod` kernel `decide`):
- `475749230901986627019428656483165045460915550 = 150·Q ∈ A(-26)`,
  `Q=3171661539346577513462857709887766969739437`;
- `1852673427797059126777135760139006525652319754650249024631321344126610074238981 = 261·Q ∈ A(-10)`,
  `Q=7098365623743521558533087203597726151924596761112065228472495571366322123521`;
- three `k=-34` continuations from seed `273` with primes
  `5748074953`, `33438778613`, `144618330954496612509108069285391155574732420854132676810229`.

## 3. Scope

Touched `Phase50Adjoin.lean` (new), `Main.lean`, `ProofGen.lean`,
`AxiomAudit.lean`, `research/phase50/`, indexes. `Statement.lean` untouched.
