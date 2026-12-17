# Phase 169 — AveragedChebotarev Attack (tier B-corrected + C)

**Outcome: Phase 134 main term proved incompatible with expansion;
corrected AC assembly under named remainder. Original not discharged.**

New file `Phase169AvgCheb.lean` (30 theorems):
- `powResidueVal169`: order-2ℓ character value at a (generator of
  cyclic (ZMod p)ˣ); `z=1 ↔ a^{(p−1)/(2ℓ)}=1`; a=4 ⟹ z^ℓ=1.
- `splitIndicator169`: indicator `=(2ℓ)⁻¹Σ_{j<2ℓ}z^j` — matches
  Phase 128 forms (`mem_splitPrimesLe_M4_iff:152`, Mk:174).
- Summed identities `elemSplit_M4/Mk_complex169` with
  `kummerCharSum169 X ℓ a E j = Σ_{p∈AP} (powResidueVal)^j`.
- Unconditional deviations `abs_splitM4_sub_main169` /
  `abs_splitMk_sub_main169` with corrected mains
  `X/(ℓ(ℓ−1)logX)`, `X/(2ℓ(ℓ−1)logX)` (j=ℓ principal for a=4).
- **Incompatibility** `not_corrected_and_original169`:
  CorrectedAC169 ∧ AveragedChebotarevHypFour impossible ∀k.
- **Tier B assembly:** named `KMNCharRemainder169 k` (AP deviations
  + Kummer char sums over levelRange169, ≤C·X/(logX)²) ⟹
  corrected169 ⟹ `UBAveragedHypFour_of_corrected169` (coeff 5/2
  replacing 2) ⟹ `UBAveragedHypFour_of_KMNCharRemainder169`;
  and remainder ⟹ `not_AveragedChebotarevHypFour_of_...169`.

Blockers: remainder BDH-strength (AP range ℓ≤√X·logX exceeds BV;
p-dependent characters with (p,ℓ,a)-joint coefficients block
Phase 133/131a fixed-modulus tools); no power reciprocity in
Mathlib beyond quadratic (search documented); π-vs-ψ rate absent.

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (9204 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **20825** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase169_verify_suite.py`: **exit 0**, `PASS` (36 checks).

## Recommendation

Commit Phase 169 (correction prominent). Next: Phase 170 prove
`¬AveragedChebotarevHypFour k` unconditionally via ℓ=3 fixed-field
Chebotarev lower bound (Mathlib search: Frobenius density /
Dirichlet L nonvanishing + WI for fixed χ mod 9/18), fallback
conditional on fixed-modulus ℓ=3 AP hyp.
