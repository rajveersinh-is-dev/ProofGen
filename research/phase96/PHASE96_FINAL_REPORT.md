# Phase 96 — Discriminant Exceptions Controlled; Conductor Residual Named

**Outcome: FAILED to achieve G1–G4 unconditionally. No
unconditional infinitude proved.** Phase 96 controls the
discriminant part of the Phase 95 exception finsets:

- Core lemma `ramificationIdx_eq_one_of_pow_eq`: x^N=c (N≥2),
  x generates E/F, p∤N·c, lower step unramified ⟹ e(P/ℤ)=1
  (tower product + derivative-in-differentIdeal:
  ramified ⟹ 𝔭∣(f′(x)) ⟹ p∣N or p∣c).
- `not_int_dvd_discr_M4/Mk`: primes outside {2,ℓ}∪pf(k) do not
  divide discr(M4/Mk) (via not_dvd_discr_iff_isUnramifiedIn).
- `primeFactors_discr_M4_subset` ⊆ {2,ℓ} (card ≤2);
  `primeFactors_discr_Mk_subset` ⊆ {2,ℓ}∪pf(k).
- Decompositions: E4 ⊆ {2,ℓ}∪pf(|N conductorM4|),
  Ek ⊆ ({2,ℓ}∪pf(k))∪pf(|N conductorMk|); cardinal bounds.
- Conditional discharge `exceptionBoundHypFour_of_conductorBound`
  under named residual `ConductorPrimeDivisorsBound k`
  (pf(|Norm conductorM4|)⊆{2,ℓ}, pf(|Norm conductorMk|)⊆{2,ℓ}∪pf(k)).

Residual reason (proved `conductorBound_spec_mul`): Phase57/95
conductor spec is preserved under scaling witness by any prime
cast q, so prime-divisor control of the Classical.choose d
cannot follow from the spec alone. Phase 97 re-chooses the
conductor explicitly (discriminant denominator from
discr(minpoly)) and redoes the bridge with controlled E′.

Remaining: UniformPrimeIdealUpperHypFour, abc, HTADFour.

## 1. Primary target status

Erdős Problem 479 remains **OPEN** (unconditionally).
`Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase96Exceptions.lean`, 21 theorems + 1 def)

Key: `ramificationIdx_eq_one_of_pow_eq`,
`primeFactors_discr_M4_subset`, `primeFactors_discr_Mk_subset`,
`E4_subset`, `Ek_subset`, `exceptionBoundHypFour_of_conductorBound`,
`UBAveragedHypFour_of_uniformPrimeIdealUpperHypFour`,
`conductorBound_spec_mul` (scale-invariance obstruction).

Audit total: **2039 declarations**, **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8930 jobs)`;
  0 errors, 0 `sorry` warnings (rebuilt after final Main edit).
- Axiom audit: **exit 0**, **2039** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase96_verify_suite.py`: **exit 0**, `PASS` (27 checks).

## 4. WHAT IS NOT PROVED

- Erdős 479 unconditionally; ConductorPrimeDivisorsBound;
  UniformPrimeIdealUpperHypFour; abc; HTADFour.

## 5. Honest assessment

Exception control is two-thirds done: discriminant primes are
{2,ℓ,(k)} only. The conductor factor needs an explicit
(discriminant-denominator) conductor — Phase 97 reproves the
Phase95 splitting lemmas with E′ built from discr(minpoly),
whose prime divisors are {2,ℓ}∪pf(k) by direct computation.

## 6. Recommendation

Commit Phase 96. Next: Phase 97 explicit-conductor bridge.
