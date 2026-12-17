# Phase 18 — Self-Recursion Ledger

Labels: [PROVED-LEAN | PROVED-INFORMAL | CONDITIONAL | COMPUTED | HEURISTIC | REFUTED | OPEN].

## Step R1 — Divergence packaging (base 4)

**C.** Eventual `ω(p) ≥ 1` + divergence of `Σ 1/φ(d_p)` ⟹ divergence of `mainFour`.
**Objections.**
1. The `ω(p) ≥ 1` hypothesis might be vacuous/trivial.
2. Prefix/split bookkeeping at `B₀` (strict vs non-strict).
3. `φ(d_p) = 0` junk cases.
**Verdicts.** 1: `ω(p) ≥ 1` is exactly eventual non-smoothness (Phase 17 reformulation),
nontrivial and open. 2: handled by the strict filter split [PROVED-LEAN
`sumInvTotientFour_le_mainFour_add_prefix`]. 3: admissibility gives `d_p > 0`, hence
`φ(d_p) > 0` [PROVED-LEAN `invTotientFour_le_mainTermFour`].
**Result.** [PROVED-LEAN] `tendsto_mainFour_of_eventually_omegaFour_pos_of_tendsto_sumInvTotient`.

## Step R2 — Base-2 port

**C.** Same packaging for `HDPrimeHalfTwo`.
**Objections.** Order bound differs (`ordTwo p ∣ p−1`, no half-bound); name collisions.
**Verdicts.** Discharged [PROVED-LEAN]; order bound uses Fermat directly.

## Step R3 — Eventual non-smoothness (base 2)

**C.** `ω₂(p) = 0` occurs for admissibleTwoPrimes `p`.
**Evidence.** Exact hunt to `p ≤ 500000` (85,465 admissible primes over 8 odd `k`):
exactly three smooth cases — `(k,p) = (5,3), (27,5), (11,3)`, all with `|2^p − k| ≤ 5`
and independent recheck clean (1,395 records `p ≤ 5000`, 0 mismatches).
**Verdict.** [COMPUTED] finite rarity; eventual absence [OPEN].

## Step R4 — Primitive-divisor route

**C.** Primitive divisors force `ω(p) ≥ 1` infinitely often.
**Verdict.** [PROVED] structural characterization of `ω(p)=0`; fixed-`t` route refuted
with explicit bounds; variable-`t` breaks at the discrete-log condition. No unconditional
route [OPEN].

## Fixpoint (final)

Divergence is now packaged as two named analytic inputs (non-smoothness + reciprocal
divergence) in both tracks, with the error clause separate. The base-2 divergence-data
track (S2) landed at `X = 10^6`: rigorous lower bounds grow log-log-like with no
saturation, and `ω₂(p) ≥ 1` throughout except `(5,3)`, `(27,5)`. No G1–G4 milestone is
claimed.
