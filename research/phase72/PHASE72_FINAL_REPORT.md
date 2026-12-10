# Phase 72 — Quartic `Dep₁` Test Decided; Single-Valued `d₂`

**Outcome: FAILED to achieve G1–G4. No infinitude proved.**
Phase 72 decides Phase 71's sole residual predicate. Write
`k = d·t²`, `d = sqfInt k`. In the undecided regime
(`s=2`, `v₂(n)=1`, `|sqfInt k| ∣ l_odd`), `√u ∈ ℚ(ζ_N)` for a
sign of `u` (u²=k) iff:

- `d = 1` and `t` or `−t` is a square in `ℚ(ζ_N)` ((T-sq));
- `d = −1` and `2|t|` is a square in `ℚ(ζ_N)` ((T-sq), since
  `u = ±it`, `√(it) = √(2|t|)(1+i)/2`);
- `d ∉ {±1}`: **never** — Galois obstruction: a quartic root
  `y` (y⁴=k) in the abelian field ℚ(ζ_N) forces
  `ℚ(i,√d) ⊆ ℚ(y)` with equal degrees, then `y∈ℚ(i,√d)`
  gives `(a/b)² = −d` in ℚ(i), impossible for squarefree
  `d ∉ {±1}`.

No quartic Gauss sums or quartic reciprocity needed; no prime
case resists. Headline `finrank_KMN_eq_arith_dep1Arith_uncond`:
in the undecided regime
`[K_{m,n}:ℚ] = φ(2l)·l_odd·gcd_odd·(if dep1Arith then 1 else 2)`,
with `dep1Arith` an explicit arithmetic predicate (unfolded to
disc-divisibility for `d=±1`); corollary `d₂=2` when
`sqfInt k ∉ {±1}`. Combined with Phases 70–71, `d₂` is now
single-valued arithmetic in ALL regimes (squarefree, `hr`).

Remaining: conditional infinitude under PIT (Phase 73 target
via Phase 44 roadmap), PIT itself (deepest blocker),
non-squarefree prime-power steps.

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase72Quartic.lean`, 19 theorems + 2 defs)

Key: `exists_gal_neg_of_sq_eq_mem_cycloAdj` (Gal negation),
`linearIndependent_one_I_s_Is`, `four_le_finrank_adjoin_I_s`,
`false_of_pow_four_mem_cycloAdj_of_sqfInt_ne_pm_one`,
`exists_sq_sqrt_or_neg_cycloAdj_iff`,
`exists_sq_sqrt_or_neg_fcyc_iff`,
`dep1_iff_dep1Arith_undecided`,
`finrank_KMN_eq_arith_dep1Arith_uncond` (headline),
`finrank_KMN_eq_arith_dep1Arith_uncond_of_sqfInt_ne`,
`dep1Arith_iff_of_sqfInt_eq_one`, `dep1Arith_iff_of_sqfInt_eq_neg_one`.

Audit total: **1105 declarations**, **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8888 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **1105** declarations accounted,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase72_verify_suite.py`: **exit 0**, `PASS` (25 checks).

## 4. WHAT IS NOT PROVED

- Erdős 479 for any `k`; any infinitude mechanism (conditional
  or otherwise); PIT; ζ_K continuation; non-squarefree case.

## 5. Honest assessment

The Kummer degree formula for squarefree (m,n) under `hr` is
now completely arithmetic and single-valued. The remaining
mathematics to infinitude is analytic (PIT/continuation) plus
the bridge from split primes to `A(k)` — Phase 73 scoping via
the Phase 44 roadmap.

## 6. Recommendation

Commit Phase 72. Next: Phase 73 conditional infinitude chain.

## Errata (added at Phase 73 integration, 2026-12-10)

§5 above ("fully arithmetic in ALL regimes") overstated the
scope. Phase 72's headline `finrank_KMN_eq_arith_dep1Arith_uncond`
is correctly scoped in its own statement to the undecided
regime `(v₂m,v₂n)=(0,1)` WITH `(sqfInt k).natAbs ∣ oddPart(l)`.
The `s=2` cases `(1,0)`, `(1,1)`, and `(0,1)` without `hkdvd`
still carried `∃`-predicates (Dep₁/Dep₂) after Phase 72.
Phase 73 (`finrank_KMN_eq_arithComplete`) closes them; the
fully-arithmetic claim holds only from Phase 73 on.
