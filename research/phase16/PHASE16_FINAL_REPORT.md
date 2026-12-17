# Phase 16 — Base-2 Completion: Final Report

**Outcome: FAILED to achieve G1–G4.** No fixed `k ∈ K_remaining` was proved infinite, no new
infinite class was reached unconditionally, no unconditional named-conjecture equivalence was
proved, and no disproof was found. Phase 16 completed the odd track: base-2 admissible
infinitude and the base-2 averaged bridge are now kernel-checked, with the analytic
hypothesis `HDPrimeHalfTwo` isolated as the single remaining input on that route.

## 1. Primary target status

Erdős Problem 479 remains **OPEN** on
`K_remaining = ℤ \ ({0, −1, 1} ∪ {±2^i : i ≥ 1})`. `Statement.lean` is byte-identical.

## 2. Kernel-checked Lean results

**Base-2 infinitude (`Phase16OddInfinitude.lean`, 3 theorems).**
- `not_dvd_k_of_dvd_two_pow_sub`
- `admissibleTwoPrimes_infinite`: for `k ∉ {-1,0,1}`, infinitely many odd primes `p ∤ k`
  with `ord_p(k) = ord_p(2)`.
- `admissibleTwoPrimes_infinite_iff`: exact characterization (for `k=-1` the set is
  `{3}`; for `k=0,1` empty).

**Base-2 averaged bridge (`Phase16HDBridgeTwo.lean`, 24 theorems).**
- `exists_discreteLog_two_of_orderOf_dvd`
- `mainTermTwo_sub_errTwo_le` / `hdPerPrimeBoundTwo_all` (orthogonality)
- `hdPrimeHalfTwo_reciprocalTwoPrimeSupply`, `hdPrimeHalfTwo_infinite`,
  `hdPrimeHalfTwo_solutionSet_infinite`
- `eventually_errSumTwo_le_half_of_isLittleO`

6 representative declarations were added to the axiom audit (427 → 433).

## 3. Programme results (4 subagents + lead)

- **Nested-tower search (S1).** Fermat levels `s ≤ 8` (complete through `s=6`):
  max strict depth 1 for every tested target, no length ≥ 3 chain, 477 gcd records.
  At maximal states all higher levels have gcd 1. Finite negative evidence.
- **HD′ divergence data (S2).** For even `k ∈ {18,36,10,-30,-6}`, `X ≤ 200000`:
  a rigorous lower bound for the true main term grows log-log-like (slopes 1.27–3.26
  vs `log log X`, `R² ≥ 0.995`), and `ω(p) ≥ 1` for every admissible `p ≤ 200000`
  except `k=10, p=3`. `Main_complete` freezes only because 99.8%+ of `p` are incomplete
  in the window. This supports — but does not prove — the divergence clause of
  `HDPrimeHalfTwo`; clause (ii) was not tested.
- **Base-2 design review (S3).** Confirmed the adaptation map: `c=1-2k`, `Q0` second/third
  components, `hc_ge3`, Part 4 bounds `3-3k ≤ -3` / `1+k ≤ -1`, tightest step the
  `p=2` valuation case.
- **Red team (S4).** 51 rows: 39 confirmed, 2 scope errors, 3 unsupported, 7 false
  readings, 0 circular. Top finding: the auxiliary Dirichlet prime is not a supply
  partner (repaired by docstring warning); runner-up stale HD′ docstrings (repaired).

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8272 jobs)`.
- Axiom audit: **exit 0**, **433** declarations, **0** non-standard axioms.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase16_verify_suite.py`: **exit 0**, `PASS` (94 Phase 16 records).

## 5. WHAT IS NOT PROVED

- Erdős Problem 479 for any `k ∈ K_remaining`.
- The master supply in either track; any nested-tower gcd supply beyond depth 1.
- `HDPrimeHalf` / `HDPrimeHalfTwo` (either clause).
- `ω(p) ≥ 1` eventually in general (verified only for `p ≤ 200000`).
- Coherent sets of size ≥ 4 (none found; absence not proved).
- Any priority claim beyond the qualified local-corpus search.

## 6. Honest assessment

Phase 16 is a completion phase, not a breakthrough: both tracks now possess exact
dictionaries, unconditional admissible infinitude, and a conditional averaged bridge
reduced to one explicit analytic hypothesis, with its finite character theory proved in
Lean. The empirical divergence data is encouraging at the `log log` scale, but the
equidistribution clause — the actual content — remains untouched. Erdős 479 is not solved.

## 7. Recommendation

Next: (1) attack the divergence clause of `HDPrimeHalfTwo` via the small-order
subsequence of `P_k^{(2)}` (now that both admissible sets are unconditional); (2) extend
the nested-tower gcd search to levels `s ≥ 9` with a stronger factorization budget;
(3) commit Phases 10–16.
