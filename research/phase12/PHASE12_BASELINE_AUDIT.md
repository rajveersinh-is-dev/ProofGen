# Phase 12 — Baseline Audit

**Date:** 2026-12-08
**Branch:** `erdos-479-phase9`
**HEAD:** `1b954d1` (`Add code-derived Phase 1-4 reports and consolidate Phase 7 reports into reports/erdos-479/`)
**Mode:** Phase 12 "Operation Recursive Frontier" (G1–G4 breakthrough mandate).

## 1. Verified starting state

| Check | Command | Result |
|---|---|---|
| Full build (pre-Phase-12) | `lake build` | exit 0, `8256` jobs |
| Axiom audit (pre-Phase-12) | `lake env lean erdos-479-research/formal/AxiomAudit.lean` | exit 0, `386` declarations, 0 non-standard |
| Statement integrity | `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes |
| Forbidden markers | scan over `ProofGen/Erdos479/*.lean` | 0 code hits |

After the Phase 12 Lean additions: `lake build` exit 0 with `8258` jobs, and the audit has `391` declarations with 0 non-standard axioms.

## 2. Working-tree state (uncommitted, pre-existing)

Phases 10, 11 and 12 are uncommitted on `erdos-479-phase9`. Unrelated untracked work that must not be touched: `ProofGen/Conjecture84Rad4Ecc4Part1.lean`, `ProofGen/Conjecture84Rad5Ecc6.lean`. The uncommitted Erdős artifacts also include `Phase9ReciprocalCycles.lean`, `ProgrammeE.lean`, `findings/erdos479_programmeE/`, `research/phase10/`, `research/phase11/`.

## 3. The frontier at the start of Phase 12

`Erdős479Statement` is proved for `k ∈ {0, −1} ∪ {±2^i}` and open on
`K_remaining = ℤ \ ({0, −1, 1} ∪ {±2^i : i ≥ 1})`.

**Master supply statement (sufficient, exact bridge formalized).** For every fixed `k`, for every bound `B` there are odd primes `p, q > B` and `a < d_p := orderOf (4 : ZMod p)` with `4^a ≡ k (mod p)`, `q ∣ 4^p − k`, and `q ≡ a (mod d_p)`; then `2 p q ∈ A k` (even `k`) or the base-2 analogue gives `p q ∈ A k` (odd `k`).

**What is closed (no-go):** Brun/Selberg sieves; large sieve and Pólya–Vinogradov/Burgess/Weil character sums; Bombieri–Vinogradov; fixed-field Chebotarev and cyclotomic/Aurifeuillean primitive divisors (Lemma U); naive composite partners; directed-cycle sufficiency; fixed-cofactor compensation; AGP/Carmichael-style subset-product constructions with a fixed multiplier.

**What remains open:** the existence of a prime divisor of `4^p − k` in the discrete-log class `a_p (mod d_p)` for unbounded `p`, and every averaged/divisor-spectrum version of it.

## 4. Phase 12 scope

Only `ProofGen/Erdos479/Phase12*.lean`, `ProofGen.lean`, `Main.lean`, `AxiomAudit.lean`, and `research/phase12/` were touched. `Statement.lean` was not modified.
