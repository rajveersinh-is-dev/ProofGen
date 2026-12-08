# Phase 20 — Self-Recursion Ledger

Labels: [PROVED-LEAN | PROVED-INFORMAL | CONDITIONAL | COMPUTED | HEURISTIC | REFUTED | OPEN].

## Step R1 — RPow bridge (S1 scratch + lead formalization)

**C.** Full abc ⇒ `AbcPow10`.
**Objections.** rpow→nat-power rewriting; `C ≤ 0` case; ceil constant.
**Verdicts.** Discharged [PROVED-LEAN `abcConjecture_imp_abcPow10`]:
`C₁ = max C 1` avoids case splits; `Real.rpow_mul_natCast` does the exponent
arithmetic in one step; `⌈C₁^10⌉₊` closes the cast. S1's independent scratch
compilation agrees (different route, same statement).

## Step R2 — Base-2 port attempt (S2 + lead)

**C.** `AbcPow10 ⇒` eventual `omegaTwo ≥ 1` by the Phase 19 argument.
**Objection.** Constants: need `(11/10)c < log 2` for a primorial bound
`exp(c·p)`; PNT forces `c ≥ 1 > log 2/(11/10) ≈ 0.630`.
**Verdict.** [REFUTED as a route] `no_primorial_constant_for_base_two`
[PROVED-LEAN]. abc is *consistent* with `2^p − k` p-smooth (abc lower bound
`rad ≥ c·e^{0.63p}` vs smoothness allowance `rad ≤ e^p` and trivially
`rad ≤ 2^p`); a base-2 proof needs a genuinely different input, not a port.
Base 4 is the minimal base where `log B > (6/5)(11/10)`.

## Step R3 — Reciprocal divergence attack (S3)

**C.** `Σ_{p∈P_k} 1/φ(d_p) = ∞` follows from a sub-sum/divergence argument.
**Evidence.** [COMPUTED, S3] `Σ_{P_k} 1/p` grows with log-log slope
0.19–0.40 (densities 0.195–0.398 at X=10⁶), `R² ≥ 0.9996`. But the driver is
bounded index `(p−1)/d_p ≤ 10` (94–98% of S) — Artin-type, not elementary;
fixed/small order is finite or saturating, and no fixed AP ⊂ P_k exists.
**Verdict.** [NEEDS-CHEBOREV] The elementary reduction to `Σ_{P_k} 1/p = ∞`
is [PROVED-LEAN] (this phase); the latter needs positive lower density at
all Kummer levels + tail sieve [OPEN — Chebotarev absent from Mathlib].

## Fixpoint

After Phase 20 the conditional chain from the *actual* abc conjecture is
closed in Lean (base 4): abc ⇒ ω≥1 eventually, and abc + Σ1/p-divergence
⇒ Main→∞. Remaining open inputs: abc itself, reciprocal-prime divergence
(Chebotarev-strength), the HD′ error clause, and any base-2 non-smoothness
argument (abc provably insufficient via primorials). No G1–G4 milestone.
