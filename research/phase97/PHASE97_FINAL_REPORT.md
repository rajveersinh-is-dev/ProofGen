# Phase 97 — Explicit Conductors; Exception Bound Discharged (E′ Form)

**Outcome: FAILED to achieve G1–G4 unconditionally. No
unconditional infinitude proved.** Phase 97 discharges the
conductor residual with explicit discriminant denominators:

- Generic `exists_explicit_conductor`: for E=F⟮x⟯, x^N=c∈ℤ,
  witness d=Algebra.discr F (power basis) ∈ 𝓞F with denominator
  property (∀y, d·y∈𝒪F[x] via discr_mul_isIntegral_mem_adjoin)
  + Phase57 sup-spec + prime control (p∣|Norm d| ⟹ p∣N ∨ p∣c
  via discr_powerBasis_eq_norm and f′(x)∣N·x^{N−1}).
- `discrConductorM4` (N=2ℓ,c=4), `discrConductorMk` (N=2ℓ,c=k)
  with specs + prime control.
- E′ finsets: `E4'_subset` ⊆{2,ℓ}, `Ek'_subset` ⊆{2,ℓ}∪pf(k)
  (prime control + Phase96 discr control); cards ≤2, ≤2+ω(k).
- Splitting lemmas reproved with E′ (`splitCompletely_M4/Mk_iff'`),
  bridges `card_bad4/ksSetFour'_le`.
- `exceptionBoundHypFour'_proved` (unconditional);
  headline `UBAveragedHypFour_of_uniformPrimeIdealUpperHypFour'`
  (UniformPrimeIdealUpperHypFour alone remains on UB side);
  bonus capstone `A_six_infinite_of_uniform_abc_HTAD'`.

Caveat filed for Phase 98: `UniformPrimeIdealUpperHypFour`
(π_K(X)≤C·X/logX uniform in ℓ) is wrong-shaped/false as stated
(degree≥2 prime ideals swamp π_K(X) for X≍ℓ²); correct form
bounds split primes. Phase 98 restates + reassembles.

## 1. Primary target status

Erdős Problem 479 remains **OPEN** (unconditionally).
`Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase97ExplicitConductor.lean`, 21 theorems + 5 defs)

Key: `exists_explicit_conductor`, `discrConductorM4/Mk` (+specs),
`E4'_subset`, `Ek'_subset`, `splitCompletely_M4/Mk_iff'`,
`card_bad4/ksSetFour'_le`, `exceptionBoundHypFour'_proved` (headline),
`UBAveragedHypFour_of_uniformPrimeIdealUpperHypFour'`,
`A_six_infinite_of_uniform_abc_HTAD'`.

Audit total: **2060 declarations**, **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8932 jobs)`;
  0 errors, 0 `sorry` warnings (rebuilt after final Main edit).
- Axiom audit: **exit 0**, **2060** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase97_verify_suite.py`: **exit 0**, `PASS` (27 checks).

## 4. WHAT IS NOT PROVED

- Erdős 479 unconditionally; UniformPrimeIdealUpperHypFour
  (and its π_K form is wrong-shaped — Phase 98 correction);
  abc; HTADFour.

## 5. Honest assessment

Exception side of UBavg is now unconditional. The remaining
UB-side input is a uniform split-prime upper bound
(effective Chebotarev shape) — Phase 98 states it correctly
and reassembles; its truth is GRH-strength effective
Chebotarev, still open.

## 6. Recommendation

Commit Phase 97. Next: Phase 98 corrected uniform hypothesis.
