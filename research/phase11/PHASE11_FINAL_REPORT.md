# Phase 11 — Operation Divisor Spectrum: Final Report

**Project:** ProofGen — Erdős Problem 479
(`∀ k : ℤ, k ≠ 1 → (solutionSet k).Infinite`, `solutionSet k = {n > 0 : n ∣ 2^n - k}`)
**Branch:** `erdos-479-phase9` (Phase 10 is still uncommitted on it; Phase 11 is layered on top)
**Outcome classification:** **C/B — Substantial partial progress; no fixed `k` solved**

---

## 1. Primary target status

Erdős Problem 479 remains **OPEN** on
`K_remaining = ℤ \ ({0, -1, 1} ∪ {±2^i : i ≥ 1})`.
No fixed `k₀ ∈ K_remaining` has an unconditional proof of `(A k₀).Infinite`.
`Statement.lean` is untouched (0-byte diff). No new `k` is claimed solved.

## 2. What Phase 11 delivered

1. **A new kernel-checked Lean module**, `ProofGen/Erdos479/Phase11DivisorSpectrum.lean`,
   with 12 audited declarations, imported by `Main.lean` and audited in
   `AxiomAudit.lean`.
2. **A reproducible computational probe** with extended runs at `p ≤ 5,000`,
   `p ≤ 50,000`, and `p ≤ 150,000`, all hits re-validated exactly.
3. **Documentation consolidation**: Phase 10 status recorded in
   `STATUS.md`/`README.md`/`reports/README.md`, and a count discrepancy
   corrected (see §5).
4. **An average-supply research note** (`research/phase11/PHASE11_AVERAGE_SUPPLY.md`):
   precise H1 (averaged residue count), H2/H2♯ (divisor-spectrum membership), and
   H3 (character-sum cancellation) hypotheses, each with its bridge to the
   prime-supply target and an obstruction analysis. No hypothesis in it is proved;
   it is an organisational and elimination document.

## 3. Mathematical content

For `p ∈ P_k = admissibleFourPrimes k`, let `d_p = orderOf (4 : ZMod p)` and let
`a_p` be the discrete log `4 ^ a_p ≡ k (mod p)`, `a_p < d_p`
(equivalently `gcd(a_p, d_p) = 1`).

**Self-log pairs.** If `a_p` is an odd prime and `a_p ∣ 4 ^ p - k`, then
`p ∣ 4 ^ (a_p) - k` holds automatically, so `(p, a_p)` is a reciprocal pair.
Formalized:

- `selfLog_two_mul_mem_A`: even `k` ⟹ `2 * p * a ∈ A k`.
- `selfLog_mem_A`: odd `k` (base `2`) ⟹ `p * a ∈ A k`.
- `SelfLogSupply` + `selfLogSupply_implies_infinite`: unbounded self-log pairs
  imply `(solutionSet k).Infinite` for even `k ≠ 0`.
- Witnesses: `3634 ∈ A (-30)`, `1738 ∈ A 36`, `15 ∈ A (-7)`, `1727 ∈ A 7`.

**Admissible partner.** `prime_dvd_four_pow_sub_mem_admissibleFourPrimes`:
if `p ∈ P_k` and `2 < q < p` is a prime divisor of `4 ^ p - k`, then `q ∈ P_k`.
The pair graph stays inside `P_k`.

**Divisor spectrum.** `composite_spectrum_mem_A`: if `M ∣ 4 ^ p - k`,
`M ≡ a_p (mod d_p)`, `M > 1` odd, `gcd(M, p) = 1`, and `CompositeSharp p M`,
then `2 * p * M ∈ A k`. This discharges the `p ∣ 4 ^ M - k` hypothesis of
Phase 10's `two_mul_prime_mul_composite_mem_A_iff` from the residue condition.

**Fermat-on-base transfer.** `mem_A_prime_mul_of_prime_dvd_two_pow_sub`:
if `t ∈ A c`, `r` is prime, `r ∤ t`, and `r ∣ 2 ^ t - c`, then
`r * t ∈ A (c ^ r)`. This route is not covered by the existing LTE/Euler
transfers (`even_or_odd_power_transfer_mem_A` needs `r ∣ t` or `r - 1 ∣ m`).
The infinite form `infinite_pow_of_infinite_prime_dvd_two_pow_sub` and the
concrete instance `powerTransfer_witness : 13 * 1727 ∈ A (7 ^ 13)` are also proved.

**Descent.** Since `a_p < d_p ≤ p - 1 < p`, the map `p ↦ a_p` strictly decreases;
self-log hit chains form a finite forest with no cycles. This does not prove
infinitude of hits.

## 4. Computational evidence

`research/phase11/computational/phase11_spectrum_probe.py` (standard library only,
deterministic) enumerates primes, computes `d_p` and `a_p` by baby-step giant-step,
and validates every hit with `pow(2, n, n) == k % n`.

| bound | hit records | self-log | band | failures |
|---|---|---|---|---|
| 5,000 | 35 | 14 | 21 | 0 |
| 50,000 | 39 | 16 | 23 | 0 |
| 150,000 | 42 | 19 | 23 | 0 |

The search recovers witnesses found independently in earlier phases:
`16666 ∈ A(10)`, `1030 ∈ A(-6)`, `19147 ∈ A(5)`, `262279 ∈ A(11)`,
`3175999 ∈ A(21)`, and both Phase 9 `k = 9` witnesses `2228071`,
`16888457` (which turn out to be self-log pairs). This is a strong
cross-check between independent searches. Finite searches prove no infinitude
statement.

## 5. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8256 jobs)`, zero errors,
  zero `sorry` warnings (only pre-existing style lints).
- `lake env lean erdos-479-research/formal/AxiomAudit.lean`: **exit 0**, **386**
  audited declarations, **0** non-standard axioms (all Phase 11 declarations use
  only `[propext, Classical.choice, Quot.sound]`).
  *Correction:* the Phase 10 report's `367` omitted the `7` declarations of
  `ProgrammeE.lean`; the actual pre-Phase-11 count is `374` (`348 + 19 + 7`).
- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Forbidden-marker scan over `ProofGen/Erdos479/*.lean`, `ProofGen.lean`,
  `AxiomAudit.lean`: **0 code hits** (prose mentions only).
- Regression suites `phase8_verify_suite.py`, `phase9_verify_suite.py`,
  `phase10_verify_suite.py`: all exit `0` (Phase 10: 5,425 checks).
- Phase 11 probe: exit `0`, all stored hits validated.

## 6. Honest scope and remaining obligations

- **Not solved:** `SelfLogSupply k`, `ReciprocalTwoHypothesis k`,
  `ReciprocalFourPrimeSupply k`, `ReciprocalCompositeSupply k`, and the average
  supply hypotheses are unproved for every `k ∈ K_remaining`.
- The bottleneck is unchanged: a prime (or sharp composite) divisor of
  `4 ^ p - k` in the class `a_p (mod d_p)` with `d_p → ∞`.
- Novelty is qualified: `selfLog_two_mul_mem_A`, the admissible-partner theorem,
  and the Fermat-on-base transfer were not found in the repository's searched
  literature (Tang's note, the Erdős Problems page, local OEIS snapshots); this
  is a negative search result, not a priority claim, and no MathSciNet/zbMATH
  access was available.
- Phase 11 was not committed; the working tree also contains unrelated
  uncommitted Conjecture 84 files that were left untouched.

## 7. Files

- Lean: `ProofGen/Erdos479/Phase11DivisorSpectrum.lean` (+ imports in
  `ProofGen.lean`, `Main.lean`, audit lines in `AxiomAudit.lean`).
- Research: `research/phase11/` (baseline audit, computational results,
  self-log descent note, average-supply note, verification report, this report).
- Computational: `research/phase11/computational/phase11_spectrum_probe.py` and
  the `5k`/`50k`/`150k` JSON outputs plus the Phase 11 axiom audit.
