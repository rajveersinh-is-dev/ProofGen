# Phase 50 — Pollard-Factored Cofactors: Five More Single-Step Continuations

**Outcome: FAILED to achieve G1–G4. No infinitude found.** Phase 50
factored the remaining small composite cofactors of `2^n − k`
(146–584 bits, batched Brent Pollard rho, 19s wall on 10 workers) and
tested every divisor against the adjoin conditions. Five qualifying
adjoin primes `>10⁸` were found at three stop points; all five
single-step continuations are kernel-verified. Sequential adjoins
fail in every order.

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.
Stale-process check at phase start: none running.

## 2. Kernel-checked Lean results (`Phase50Adjoin.lean`)

Via `adjoin_coprime_of_dvd`:
- `475749230901986627019428656483165045460915550 ∈ A(-26)` (seed 150);
- `1852673427797059126777135760139006525652319754650249024631321344126610074238981 ∈ A(-10)` (seed 261);
- three `k=-34` continuations from seed 273 (primes `5748074953`,
  `33438778613`, `144618330954496612509108069285391155574732420854132676810229`).

Audit total: **870 declarations**, standard axioms only. Repo
witness total: 204.

## 3. Programme results

- Pollard factoring fully resolved the `k=-26` (146-bit),
  `k=-10` (257-bit), `k=-34` (264-bit) cofactors; partially factored
  six others (found factors do not qualify); unresolved composites
  118–584 bits remain at 7 points (`k=98`'s 118-bit piece included).
- `k=-34` sequential adjoins: all 6 permutations fail at step 2;
  combined-product adjoins (pairs, triple) also fail. Each prime
  works only singly from the original seed.

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8790 jobs)`;
  0 errors, 0 `sorry` warnings; 38 threshold warnings (kernel-checked).
- Axiom audit: **exit 0**, **870** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase50_verify_suite.py`: **exit 0**, `PASS` (9 records).
- Pollard log: `research/phase50/computational/phase50_pollard.txt`.

## 5. WHAT IS NOT PROVED

- Erdős 479 for any `k`; any infinitude mechanism; adjoin continuation
  inside unresolved cofactors (118–584 bits, Pollard caps exhausted)
  or the larger Phase 49 cofactors (695–9528 bits, untouched).

## 6. Honest assessment

The reviewer's concrete test is now answered at Pollard depth:
continuations beyond `10⁸` are real but sporadic — 6 stop points in
94 yield one step each (Phases 49–50), and the very next adjoin
condition fails every time it was testable (including all orders for
the triple-prime `k=-34` cofactor). Adjoining is not a mechanism;
it is a sequence of arithmetic accidents. Infinitude remains exactly
as open as before.

## 7. Recommendation

Commit Phase 50. Optional finite follow-up: ECM (needs tooling not
present in env) on the unresolved 118–584-bit cofactors. The
infinitude problem itself still requires an open analytic input.
