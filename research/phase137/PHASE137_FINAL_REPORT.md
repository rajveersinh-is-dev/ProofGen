# Phase 137 — HrAll Classification (gcd criterion)

**Outcome: classification proved. No unconditional infinitude proved.**

New file `Phase137HrAllClass.lean` (20 theorems):
- Bridge: `padicValRat r (k:ℚ) = (valAt k r : ℤ)` with
  `valAt k r = multiplicity r k.natAbs`; zero off divisors.
- `not_hrAll_iff`: `¬HrAll k ↔ ∃ odd prime q, ∀ odd prime r∣k.natAbs,
  q ∣ padicValRat r k` (plus positive `hrAll_iff`).
- Gcd form: `valGcd k` = gcd of `valAt` over odd prime divisors
  (0 if none). `not_hrAll_iff_exists_dvd_valGcd`:
  `¬HrAll k ↔ ∃ odd prime q, q ∣ valGcd k` — unconditional,
  K=0 edge handled. Positive forms with/without nonempty.
- `hrAll_of_valGcd_eq_pow_two`: strictly generalizes
  `HrAll_of_val_mem` (e.g. valuations {4,6}).
- Instances: `not_hrAll_108/216/250/neg_54`;
  **`hrAll_162`** (162=2·3⁴, valGcd=4 — earlier assumption that
  162 fails was wrong: only odd prime 3 with v=4, no odd prime
  divides 4); edge cases ±1, ±2^a, 0 fail.

`DeltaBasePosFour` remains per-k (162 not yet delta-checked).

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (9048 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **19800** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase137_verify_suite.py`: **exit 0**, `PASS` (26 checks).

## Recommendation

Commit Phase 137. Next: Phase 138 SignedEquid second-moment attempt.
