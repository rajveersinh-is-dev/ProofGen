# Phase 15 — Odd Dictionary and Averaged Bridge: Final Report

**Outcome: FAILED to achieve G1–G4.** No fixed `k ∈ K_remaining` was proved infinite, no new
infinite class was reached unconditionally, no unconditional named-conjecture equivalence was
proved, and no disproof was found. Phase 15 delivered the complete odd-track supply
dictionary, a nested-order adjoining criterion, and a fully formalized conditional averaged
bridge whose only remaining input is the analytic hypothesis `HDPrimeHalf`.

## 1. Primary target status

Erdős Problem 479 remains **OPEN** on
`K_remaining = ℤ \ ({0, −1, 1} ∪ {±2^i : i ≥ 1})`. `Statement.lean` is byte-identical.

## 2. Kernel-checked Lean results (33 new public theorems)

**Odd dictionary (`Phase15OddSupply.lean`, 8 theorems).**
`two_discreteLog_unique`, `two_pow_sub_dvd_iff_modEq_discreteLog`,
`admissibleTwoPrimes`, `mem_admissibleTwoPrimes_of_pair`,
`gcd_two_discreteLog_orderOf`, `ReciprocalTwoPrimeSupply`,
`reciprocalTwoPrimeSupply_iff_trackF` (for `k` not a power of two), and the infinitude
corollaries.

**Nested tower (`Phase15NestedTower.lean`, 3 theorems).**
`nested_order_adjoin_mem_A`, `nested_two_pow_order_adjoin_mem_A`, and
`orderOf_two_eq_two_pow_succ_of_dvd_fermat`.

**Averaged bridge (`Phase15HDBridge.lean`, 22 theorems).**
Concrete `admLeFour`/`bigPrimeDivsFour`/`nuFour`/`charSumFour`/`mainFour`/`errSumFour`
definitions; the orthogonality bound `mainTermFour_sub_errFour_le`; hence
`hdPerPrimeBound_all`; and `hdPrimeHalf_reciprocalFourPrimeSupply` /
`hdPrimeHalf_solutionSet_infinite`, plus `eventually_errSumFour_le_half_of_isLittleO`.

## 3. Programme results (5 subagents)

- **Coherent-pool extension (S1).** `E ≤ 500`, exact validation, 0 failures. No coherent set
  of size ≥ 4 on complete `E` (max size 3, `k = 18`); 1,214 unsplit cofactors recorded, so
  absence above the bound is not proved.
- **Exact `k = −3` census extension (S2).** `p ≤ 250` (51 primes, 44 complete
  factorizations): 11 representations, 7 sharp-true, 7 validated, per-prime sharp counts
  only 0 or 1 — no growth. 7 unsplit primes recorded.
- **HD′ design (S3).** Sharp form `HD′½`: `Main → ∞` plus eventual `Err ≤ (1/2)·Main`.
  It also corrects Phase 12: without `Main → ∞` the older statement is insufficient
  (abstract countermodel), and the raw `ω` must be reduced (`q ∤ d_p`).
- **Mechanism innovation (S4).** Nested-order (2-power/Fermat) tower is the surviving
  mechanism; finite towers exist by CRT (e.g. `255 ∈ A(−127)`), infinite fixed-`k` supply
  open with a pessimistic heuristic. Several alternatives refuted.
- **Red team (S5).** 44 items: 34 confirmed, 5 scope errors, 4 unsupported, 1 false
  prose reading, 0 circular. Top repair: host-factor guard `c ≤ 2^p` (applied). It also
  confirmed the Phase 15 equivalence proof, including the `hk2` hypothesis and the
  `q = 2` exclusion.

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8268 jobs)`.
- Axiom audit: **exit 0**, **427** declarations, **0** non-standard axioms.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase15_verify_suite.py`: **exit 0**, `PASS` (23 Phase 15 records revalidated).

## 5. WHAT IS NOT PROVED

- Erdős Problem 479 for any `k ∈ K_remaining`.
- The master supply in either track; any nested-tower gcd supply.
- `HDPrimeHalf` (both clauses), `ω(p) ≥ 1` eventually, `Σ 1/φ(d_p) = ∞`.
- Infinitude of `admissibleTwoPrimes` (definition formalized; Dirichlet proof not ported).
- Coherent sets of size ≥ 4 (none found; absence not proved due to unsplit cofactors).
- Any priority claim beyond the qualified local-corpus search.

## 6. Honest assessment

Phase 15 is the strongest structural phase so far: both tracks now have exact supply
dictionaries, the nested-step criterion is formalized, and the averaged route is reduced —
with its finite character theory fully proved in Lean — to one explicit analytic
hypothesis `HDPrimeHalf`. That hypothesis is precisely where the difficulty now lives, and
the computational evidence (sparse sharp hits, no coherent growth) gives no reason to expect
an elementary shortcut. This is genuine, verified progress toward the problem, not a proof
of it.

## 7. Recommendation

Next: (1) port the Dirichlet infinitude proof to `admissibleTwoPrimes`; (2) attack
`HDPrimeHalf`'s divergence clause via the small-order subsequence of `P_k`; (3) run a
targeted nested-tower gcd search at levels above the known Fermat primes. Commit Phases
10–15 so this artifact is durable.
