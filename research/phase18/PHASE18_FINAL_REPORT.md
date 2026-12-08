# Phase 18 — Divergence Packaging + Base-2 Data: Final Report

**Outcome: FAILED to achieve G1–G4.** No fixed `k ∈ K_remaining` was proved infinite, no new
infinite class was reached unconditionally, no unconditional named-conjecture equivalence was
proved, and no disproof was found. Phase 18 packaged the divergence clause of `HD′` into two
named analytic inputs (eventual non-smoothness + reciprocal-totient divergence) in both
tracks, and produced base-2 smoothness data showing the degenerate alternative is
essentially absent in range.

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` is byte-identical.

## 2. Kernel-checked Lean results (8 new theorems)

Both tracks (`Phase15HDBridge.lean`, `Phase16HDBridgeTwo.lean`):

1. `invTotient*_le_mainTerm*` — `ω(p) ≥ 1 ⟹ 1/φ(d_p) ≤ mainTerm`.
2. `sumInvTotient*_le_main*_add_prefix` — prefix comparison (strict split at `B₀`).
3. `tendsto_main*_of_eventually_omega*_pos_of_tendsto_sumInvTotient` — divergence transfer.
4. Supporting finset split/disjointness lemmas.

Audit total: **441 declarations**, all standard axioms.

## 3. Programme results (5 subagents, all landed)

- **Base-2 smoothness hunt (S1).** 85,465 admissibleTwoPrimes, `p ≤ 500000`, eight odd `k`:
  exactly **three** smooth cases — `(5,3)`, `(27,5)`, `(11,3)` — all with `|2^p − k| ≤ 5`.
  Independently re-verified by the lead (1,395 records `p ≤ 5000`, 0 mismatches; the
  `k=11,p=3` case needs `|R|=1`, since `2³−11 = −3`).
- **Primitive-divisor route (S5).** Fixed-`t` supply refuted with explicit bounds;
  variable-`t` breaks at the discrete-log condition. Computationally: 5,682 type-A vs
  exactly 1 type-B trial incidences; true `ω(p) ≥ 1` throughout except `(10,3)` in the
  base-4 data. Verdict: **[OPEN]**, no unconditional route.
- **ABC feasibility (S4).** `abc ⇒ P⁺(4^p−k) > p` eventually is formalizable with current
  Mathlib (PNT theta bound present via `Nat.tendsto_log_primorial_div_atTop`; radical API
  present as `UniqueFactorizationMonoid.radical`): estimated 250–400 lines conditional on an
  `AbcPow10` hypothesis; riskiest gap is ℤ↔ℕ sign-case plumbing. Not formalized here.
- **Red team (S3).** T1′/T2′/T3′ all CONFIRMED as written; the `p = B₀` tail misplacement
  and dropped-hypothesis variants are documented false readings.
- **Base-2 HD′ divergence data (S2).** `X ≤ 10^6` reached for all five odd `k`
  (exit 0, 190.1 s, 0 inconsistencies): `S` slopes vs `log log X` are 0.88–1.00
  (`R² ≥ 0.994`) and rigorous `Main_lb` slopes 1.17–1.38 (`R² ≥ 0.991`), strictly
  increasing at every checkpoint with no saturation; `ω₂(p) ≥ 1` rigorously for every
  admissible `p ≤ 10^6` except the known `(5,3)` and `(27,5)`. Finite evidence for the
  divergence inputs only; equidistribution was not tested.

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8272 jobs)`.
- Axiom audit: **exit 0**, **441** declarations, **0** non-standard axioms.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase18_verify_suite.py`: **exit 0**, `PASS` (1,397 Phase 18 records, 0 failures).

## 5. WHAT IS NOT PROVED

- Erdős Problem 479 for any `k ∈ K_remaining`.
- The master supply in either track; any nested-tower gcd supply.
- Eventual non-smoothness (`ω(p) ≥ 1` eventually) in either track.
- Reciprocal-totient divergence `Σ 1/φ(d_p) = ∞` in either track (finite log-log-like
  evidence only; base-2 lower bounds likewise log-log-like to `X = 10^6`).
- The error clauses of `HDPrimeHalf` / `HDPrimeHalfTwo`.
- The conditional `abc ⇒ eventual non-smoothness` formalization (feasibility audited only).
- Any priority claim beyond the qualified local-corpus search.

## 6. Honest assessment

After Phase 18, the analytic route is fully decomposed: orthogonality (proved), dichotomy
(proved), divergence transfer (proved), leaving exactly two named analytic inputs per track —
eventual non-smoothness and reciprocal-totient divergence — plus the equidistribution error
clause. Both inputs are consistent with strong finite evidence and both are implied by
`abc`-strength assumptions; neither is provable with current tools. That is a precise map of
the remaining difficulty, not a solution.

## 7. Recommendation

Next: (1) formalize the conditional `abc ⇒ eventual non-smoothness` implication
(S4's audit says the Mathlib ingredients exist; est. 250–400 lines);
(2) attack reciprocal-totient divergence via the small-order subsequence;
(3) commit Phases 10–18.
