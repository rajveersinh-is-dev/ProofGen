# Phase 16 — Self-Recursion Ledger

Labels: [PROVED-LEAN | PROVED-INFORMAL | CONDITIONAL | COMPUTED | HEURISTIC | REFUTED | OPEN].

## Step R1 — Base-2 admissible infinitude

**C.** `admissibleTwoPrimes k` is infinite iff `k ∉ {-1,0,1}`.
**Objections.**
1. The `p=2` case of Part 3 is tight (`a+1 ≤ q`, equality allowed).
2. The auxiliary Dirichlet prime could be misread as a supply partner.
3. The converse for `k=1` needs `p∣1`, not a singleton.
**Verdicts.** All addressed: `Q0` forces `a<q`; docstring warning added; converse proved
directly (`k=0,1` empty, `k=-1` subset of `{3}`).
**Result.** [PROVED-LEAN] `admissibleTwoPrimes_infinite`, `..._iff`.

## Step R2 — Base-2 averaged bridge

**C.** `HDPrimeHalfTwo` implies the odd-track master supply.
**Objections.**
1. Discrete-log existence for base `2` was missing.
2. Roots-of-unity instance for `ℂ` in orthogonality.
3. Name collisions with the base-4 file.
**Verdicts.** 1 discharged by porting the cyclic-group existence proof
[PROVED-LEAN `exists_discreteLog_two_of_orderOf_dvd`]; 2 by importing the
algebraically-closed instances; 3 by renaming `hdPrimeHalfTwo_unbounded`.
**Result.** [PROVED-LEAN] orthogonality bound + conditional bridge. `HDPrimeHalfTwo`
itself remains [CONDITIONAL]/[OPEN].

## Step R3 — Nested tower supply

**C.** Fermat-prime towers give unbounded solutions for fixed `k`.
**Objections.** 1. The gcd condition is the whole content. 2. Search found max depth 1
for the tested targets (strict), no length ≥ 3.
**Verdicts.** Survived. **Result.** [COMPUTED] negative; tower step criterion remains
[PROVED-LEAN] from Phase 15, supply [OPEN].

## Fixpoint (final)

Both tracks now have: exact dictionaries, unconditional admissible infinitude, and a
conditional averaged bridge reduced to one analytic hypothesis. The HD′ divergence
computational track completed: a rigorous lower bound for Main grows log-log-like up to
`X = 200000` and `ω(p) ≥ 1` throughout that finite range (except `k=10, p=3`), matching
the divergence clause heuristically without proving it. No G1–G4 milestone is claimed.
