# Phase 19 — Self-Recursion Ledger

Labels: [PROVED-LEAN | PROVED-INFORMAL | CONDITIONAL | COMPUTED | HEURISTIC | REFUTED | OPEN].

## Step R1 — Statement design (S1)

**C.** `AbcPow10` (ε=1/10 integer form) is the right working hypothesis; full
rpow `AbcConjecture` is fidelity-only.
**Verdict.** [PROVED-LEAN, scratch] Both forms compile-checked in scratch;
all ten scratch theorems standard-axiom only. The Lean file adopts `AbcPow10`
with `UniqueFactorizationMonoid.radical` (no `Nat.radical` exists).

## Step R2 — Coprimality obstruction (S5 red team)

**C.** The naive triple `(4^p, |k|, |4^p−k|)` can feed abc directly.
**Objection.** [REFUTED] For every even `k ≠ 0`, `gcd(4^p,|k|) ≥ 2`; without
coprimality abc is false (e.g. `a=b=2^{n-1}`).
**Fix.** Divide by `g = gcd`; cost is the fixed factor `g ≤ |k|` in the `Z'`
lower bound. [PROVED-LEAN in `omegaFour_pos_eventually_of_abcPow10`]

## Step R3 — Radical/primorial inputs (S2, S4)

**C.** Smoothness ⟹ `rad ≤ primorial p ≤ exp((6/5)p)` eventually.
**Verdict.** [PROVED-LEAN] `radical_le_primorial_of_smooth`,
`exists_primorial_le_exp` (from `Nat.tendsto_log_primorial_div_atTop`).
No explicit `θ(x) ≤ cx`, `c < log 4`, exists in Mathlib; the PNT extraction
is required and now done.

## Step R4 — Paper proof (S3)

**C.** abc ⟹ `P⁺(4^p−k) > p` eventually for all fixed `k ≠ 0` (both signs,
any parity; `k=0` false since `4^p` is 2-smooth).
**Verdict.** [PROVED-INFORMAL] complete paper proof; primality/admissibility
of `p` unused in the core bound, entering only via
`omegaFour_eq_zero_iff_smooth` for the `omegaFour` corollary. [PROVED-LEAN]
for admissible `p` in the main theorem.

## Step R5 — Constants

`δ = 10 log 4 − 66/5 ≈ 0.6629 > 0`; margin is real but not large.
[COMPUTED, suite-checked]

## Fixpoint

Eventual non-smoothness (`ω ≥ 1`) is now a **proved conditional**: it follows
in Lean from the explicitly stated hypothesis `AbcPow10`. What remains open:
the rpow bridge `(full abc) ⇒ AbcPow10` in Lean (paper-only), reciprocal-totient
divergence, and the HD′ error clause. No G1–G4 milestone is claimed:
`AbcPow10` is unproved and `HDPrimeHalf` is not derived.
