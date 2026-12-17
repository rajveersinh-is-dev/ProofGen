# Phase 15 — Self-Recursion Ledger

Labels: [PROVED-LEAN | PROVED-INFORMAL | CONDITIONAL | COMPUTED | HEURISTIC | REFUTED | OPEN].

## Step R1 — Odd dictionary

**C.** The odd track has the same exact supply dictionary as the even track.
**Hypotheses.** `p` odd prime, `a < ord_p(2)`, `2^a ≡ k (mod p)`.
**Objections.**
1. The bound in `TrackFPairHypothesis` is only on the first prime; the second may be
   small a priori.
2. The second prime may be `2`, where base-2 orders degenerate.
3. Orientation: admissibility/logarithm data sit at the smaller prime.
**Verdicts.** All addressed: apply the hypothesis at `max B (2^B+|k|+4)`; exclude `q=2` by
boundedness using `k ≠ 2^i`; construct `a` at the smaller prime in both cases.
**Result.** [PROVED-LEAN] `two_pow_sub_dvd_iff_modEq_discreteLog`,
`reciprocalTwoPrimeSupply_iff_trackF` (for `k` not a power of two), and
`mem_admissibleTwoPrimes_of_pair`.

## Step R2 — Nested-order tower

**C.** Nesting orders discharges the old-prime congruence.
**Hypotheses.** `n ∈ A k`, `ord_{oddPart n}(2) ∣ ord_r(2)`, `r ∣ 2^n − k`.
**Objections.**
1. The preseed criterion's odd-part condition might need more than nesting.
2. Fermat candidate primes need exact orders.
3. The remaining `r ∣ 2^n − k` is still a supply condition.
**Verdicts.** 1–2 discharged [PROVED-LEAN] (`nested_order_adjoin_mem_A`,
`nested_two_pow_order_adjoin_mem_A`, `orderOf_two_eq_two_pow_succ_of_dvd_fermat`);
3 survives as the open gcd supply. **Next:** averaged bridge.

## Step R3 — Averaged bridge

**C.** `HDPrimeHalf` (main-term divergence + eventual error ≤ half main) implies
unbounded supply hits.
**Objections.**
1. The per-prime character bound needs orthogonality and an instance check.
2. The divergence clause must be `Main → ∞`, not merely `Σ 1/φ(d_p) = ∞` with an
   unjustified `ω(p) ≥ 1` (S3 countermodel).
3. Raw vs reduced `ω`: only divisors with `q ∤ d_p` enter the principal term.
**Verdicts.** 1 discharged by Mathlib orthogonality after importing the
algebraically-closed roots-of-unity instance [PROVED-LEAN
`mainTermFour_sub_errFour_le`]; 2–3 incorporated into `HDPrimeHalf` and the reduced
`bigPrimeDivsFour` definition. The analytic clauses of `HDPrimeHalf` remain
[CONDITIONAL]/[OPEN].

## Fixpoint (final)

The odd dictionary, nested step, and finite averaged bridge are formalized. The two
computational tracks completed: the coherent-pool extension (`E ≤ 500`) found no set of
size ≥ 4 on complete `E` (max size 3 at `k = 18`) with 1,214 unsplit cofactors recorded;
the exact `k = −3` census extension (`p ≤ 250`) found per-prime sharp counts of only 0 or 1
with no growth. The orthogonality per-prime bound is [PROVED-LEAN]; `HDPrimeHalf` remains
[CONDITIONAL]/[OPEN]. No G1–G4 milestone is claimed.
