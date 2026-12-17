# Phase 49 — Baseline Audit

**Date:** 2026-12-09
**Branch:** `erdos-479-phase9`, HEAD `5915e6f`.
**Mandate:** continue the infinitude hunt; first kill stale
subagent/task processes; then test adjoin continuation beyond the
`1.1×10⁶` prime bound at Phase 48 chain stop points (factor
`2^n − k`, e.g. `k=34, n=9570`) to determine whether chains genuinely
terminate or continue.

Outcome: stale-process check clean (none running). Extended search
(per-prime to `10⁸` at all 94 stop points; primorial extraction of
`2^n − k` at 27 small stop points) found exactly **three**
continuations above the old bound, all now kernel-verified in Lean.
At every other tested stop point there is no adjoin prime `≤10⁸`;
remaining cofactors are composite with prime factors `>10⁸`
(continuation beyond that range not excluded). No infinitude proved.

## 1. Verified state (after Lean additions)

| Check | Result |
|---|---|
| `lake build` | exit 0, `8788` jobs |
| Axiom audit | exit 0, `865` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes |
| Forbidden markers | 0 code hits |

Pre-Phase-49 baseline was 8786 jobs / 862 declarations; Phase 49 added
3 audited theorems. Build log: 0 errors, 0 `sorry` warnings,
33 `exponentiation.threshold` warnings (kernel-checked proof terms).

## 2. Stale processes

At phase start: **no** `python`/`lean` processes running (Phase 48
cleanup held). No kills needed this phase.

## 3. New Lean module `ProofGen/Erdos479/Phase49Adjoin.lean`

Three theorems via `adjoin_coprime_of_dvd` (no primality proof of the
adjoined factor needed; hypotheses by kernel `decide` on `ZMod` powers
with binary `npow`, `maxRecDepth 100000`):
- `5629636791 = 207·27196313 ∈ A 98` (per-prime search continuation);
- `2475880078570760549798248411 = 91·27207473390887478569211521 ∈ A 37`
  (cofactor prime of `2^91−37`);
- `4398046511082 = 42·104715393121 ∈ A 22`
  (cofactor prime of `2^42−22`).

## 4. Scope

Touched `Phase49Adjoin.lean` (new), `Main.lean`, `ProofGen.lean`,
`AxiomAudit.lean`, `research/phase49/`, indexes. `Statement.lean` untouched.
