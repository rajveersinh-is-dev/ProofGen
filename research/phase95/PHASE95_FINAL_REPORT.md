# Phase 95 — Subfield Bridge; Averaged UB Reduced to Uniform Inputs

**Outcome: FAILED to achieve G1–G4 unconditionally. No
unconditional infinitude proved.** Phase 95 builds the correct
subfield bridge (scout correction: bad4/badk are controlled by
single-generator subfields, not full KMN fields):

- `M4 ℓ k := ↥(Falpha ℓ 1 k)`, `Mk ℓ k := ↥(adjoin (Fcyc 1 ℓ k) {betaK 1 ℓ k})`:
  NumberField instances (all parameters), Galois over ℚ
  (conjugates are root-of-unity multiples, ℂ-image route),
  degree bounds `ℓ(ℓ−1) ≤ finrank` (M4 unconditional for odd
  prime ℓ≥3 via G6; Mk under ¬∃t:ℚ, t^ℓ=k).
- One-step splitting lemmas (`splitCompletely_M4_iff`,
  `splitCompletely_Mk_iff`): outside explicit exception
  finsets E4/Ek (prime factors of 2ℓ·|Norm conductor|·|discr|
  (·|k|)), splitting ⟺ the bad4/badk level conditions.
  Bridges: `card_bad4SetFour_le`, `card_badkSetFour_le`.
- Named uniform inputs (OPEN): `UniformPrimeIdealUpperHypFour k`
  (π_{M4/Mk}(X) ≤ C·X/log X uniformly for ℓ≤√X log X) and
  `ExceptionBoundHypFour k` (|E4_ℓ|+|Ek_ℓ| ≤ C(1+log ℓ)).
- Assembly (`UBAveragedHypFour_of_uniform`): split primes
  contribute finrank prime ideals each
  (`card_splitPrimesLe_mul_finrank_le`), degree ≥ ℓ²/2 kills
  main term by 1/ℓ², exceptions o(π(X)) via log³ bound.

Remaining walls: the two uniform hypotheses above (effective
Chebotarev uniformity — GRH-strength range), abc, HTADFour.
Phase 96 targets ExceptionBoundHypFour (ramified-prime control:
exceptions ⊆ primes dividing 2ℓk·conductor norms, via
differentIdeal/derivative bounds).

## 1. Primary target status

Erdős Problem 479 remains **OPEN** (unconditionally).
`Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase95SubfieldBridge.lean`, 34 theorems + 14 defs/instances)

Key: `le_finrank_M4`, `le_finrank_Mk`, `isGalois_M4/Mk`,
`splitCompletely_M4_iff`, `splitCompletely_Mk_iff`,
`card_bad4SetFour_le`, `card_badkSetFour_le`,
`card_splitPrimesLe_mul_finrank_le`,
`UBAveragedHypFour_of_uniform` (headline reduction).

Audit total: **2018 declarations**, **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8928 jobs)`;
  0 errors, 0 `sorry` warnings (rebuilt after final Main edit).
- Axiom audit: **exit 0**, **2018** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase95_verify_suite.py`: **exit 0**, `PASS` (40 checks).

## 4. WHAT IS NOT PROVED

- Erdős 479 unconditionally; uniform prime-ideal upper bound;
  exception bound; abc; HTADFour.

## 5. Honest assessment

Averaged UB is now reduced to exactly two named analytic
inputs about explicit subfields, with the A_K log-loss trap
documented and avoided. ExceptionBoundHypFour looks closable
(ramified primes in M4/Mk are few: {2,ℓ}∪divisors of k·conductor);
UniformPrimeIdealUpperHypFour is effective-Chebotarev-strength
and remains a wall.

## 6. Recommendation

Commit Phase 95. Next: Phase 96 exception-bound discharge.
