Independent Approach B — exploring the codebase on a group-theoretic route, distinct from Phase 9, to find a concrete k or exact obstruction.
Fixed-cofactor and prime arguments look exhausted — fixed `m·p` forces `k=2^m`. Checking the negative two-power and recurrence mechanisms for a genuinely algebraic variant.
The `k=-6` lift `10 → 1030` worked once; next step needs a new prime divisor `p ∣ 2^1030+6` with `102 ∣ p-1`. Searching for such a prime computationally.
`k=-6` next lift is blocked at `p=1879` (fails mod 103) and no suitable prime ≤2×10⁸. Now testing the quartic `k=324` family computationally.
A clean elementary proof of the fixed-prime obstruction exists via Euler stabilization in `ZMod (p^E)` — no `p`-adic machinery needed. Formalizing that (and the prime-cyclotomic case) in Lean.
First compile revealed several fixable issues (motive-dependent rewrites, `pow_mul` direction). Refactoring with a generic monoid helper lemma.
Helper lemma in place. Fixing the remaining exponent-rewrite and membership arguments.
Down to two errors in the Mersenne lemma. Fixing the div-mod ordering and final `pow_one`.
`ProgrammeE.lean` compiles clean. Integrating into `Main`, the root barrel, and README, then running full verification.
