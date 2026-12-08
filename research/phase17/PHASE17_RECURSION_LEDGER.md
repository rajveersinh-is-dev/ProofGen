# Phase 17 — Self-Recursion Ledger

Labels: [PROVED-LEAN | PROVED-INFORMAL | CONDITIONAL | COMPUTED | HEURISTIC | REFUTED | OPEN].

## Step R1 — Redundancy and smoothness

**C.** For admissible `p`, `ω(p) = 0` iff `4^p − k` is `p`-smooth.
**Objections.**
1. The `q ∤ d_p` filter might bite for some `q > p`.
2. Edge cases: `4^p = k`, `|4^p − k| = 1`, `ordFour p = 1`.
**Verdicts.** 1 discharged: `d_p ≤ (p−1)/2` (resp. `≤ p−1`) `< q`, so `q ∤ d_p`
automatically [PROVED-LEAN `not_dvd_ordFour_of_gt` / `not_dvd_ordTwo_of_gt`].
2 handled by the `hN : 4^p − k ≠ 0` hypothesis; `|4^p − k| = 1` gives empty
primeFactors on both sides [PROVED-LEAN `omegaFour_eq_zero_iff_smooth`].

## Step R2 — Dichotomy packaging

**C.** Bounded hits + half-error ⟹ bounded main sum.
**Objections.** Threshold bookkeeping (`max B₀ X₀`).
**Verdicts.** Discharged [PROVED-LEAN `bounded_mainFour_of_bounded_hits` and base-2
analogue]. Consequence: divergence in `HDPrimeHalf` is necessary, not an artifact.

## Step R3 — Smoothness occurrence

**C.** `ω(p) = 0` occurs for admissible `p`.
**Evidence.** Exact hunt (`p ≤ 200000`, 7 even `k`, 31,256 admissible primes):
exactly one smooth case, `k = 10, p = 3` (`4^3 − 10 = 54 = 2·3³`).
**Verdict.** [COMPUTED] finite-range rarity; eventual non-smoothness [OPEN]
(see theory/Zsigmondy tracks).

## Fixpoint (final)

The dichotomy is formalized and the degeneracy case is now a concrete smoothness
question. The smoothness hunt found exactly one smooth admissible case
(`k=10,p=3`) among 72,002 admissible primes up to `500000`; the Zsigmondy route is
proved unable to supply `ω(p) ≥ 1` unconditionally. The HD′ divergence extension reached
`X = 10^6` with a rigorous lower bound for Main growing log-log-like and no saturation.
No G1–G4 milestone is claimed.
