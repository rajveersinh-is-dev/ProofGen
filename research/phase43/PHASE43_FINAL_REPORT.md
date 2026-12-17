# Phase 43 — FinPass Reduced to Complete-Splitting Densities (Exact Finite Identity)

**Outcome: FAILED to achieve G1–G4.** Erdős 479 remains OPEN. Phase 43
proved the exact finite inclusion–exclusion identity for FinPass and
reduced its density to complete-splitting densities in fixed Kummer
fields — eliminating FinPassHyp as a separate input. Split densities
remain open (identity-class Frobenius density; Mathlib lacks the
Dedekind-zeta infrastructure).

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (`Phase43Split.lean`)

Unconditional:
1. `radCondEquiv`: (∀ℓ∈S Bad_ℓ) ⟺ (rad S ∣ t ∧ a^{t/rad}=1).
2. `finPassCard_eq_sum_split`: FinPass(X) = Σ_{S₄,Sₖ}(-1)^{|S₄|+|Sₖ|}
   levelCount(rad,rad) — finite, exact, no tail.

Conditional:
3. `finPass_lower_bound_of_SectorSplitHypFour` (finite ε-management).
4. `SectorDensityHypFour_of_SectorChebUBHypFour` (split+UB ⟹ sector density).

Audit total: **651 declarations**, standard axioms only.

## 3. Programme results

- **S1 theory:** identity [PROVED]; degrees
  [K_{m,n}:Q]=φ(2l)·l_odd·gcd(m,n)_odd·d₂(m,n,k) modulo standard
  Kummer/conductor lemmas (predicted c_{m,n} match S2 empiricals ≤1.6%);
  δ(y₀)=δ(5)∏_{7≤q≤y₀}L_q ↓ δ∞>0 with δ(y₀)≥δ∞/2 for ALL y₀ (uniform
  positivity as packaged). Corrections: K_{m,n} is generally
  NONABELIAN (metabelian — brief's "abelian" premise wrong; identity-
  class density needs only the prime ideal theorem for K via ζ_K +
  Wiener–Ikehara, no CFT); k=−30: δ∞=0.182786 (Phase 40's 0.18419
  missed a (2,15) joint; decisive empirical c_{30,1}=0.002051≈1/480).
  Mathlib gaps: ζ_K Euler product/continuation/nonvanishing on Re s≥1,
  prime ideal theorem, multi-generator Kummer (Wiener–Ikehara, PNT-AP,
  cyclotomic finrank present).
- **S2 census:** identity exact (integer diff 0) in all 100
  (k,X,y₀) combinations; empirical δ(y₀) decreasing to δ_{k,2} targets.
- **S3 red team:** [PASS] — radCondEquiv, expansion, per-prime and summed
  identities and the split⟹FinPass derivation all independently
  scratch-compiled (exit 0, no warnings); committed file builds exit 0,
  standard axioms. Flags adopted: `0<c_{m,n}` weakened to `0≤c_{m,n}`
  (strict positivity unused by derivation and falsified at k=0 where
  levelCount≡0); uniform ∀y₁ δ-clause verified correct as packaged
  (S1: δ(y₁)≥δ∞/2 ∀y₁).

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8364 jobs)`.
- Axiom audit: **exit 0**, **651** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase43_verify_suite.py`: **exit 0**, `PASS` (12 records).

## 5. WHAT IS NOT PROVED

- Erdős 479 for any k; SectorSplitHypFour (identity-class Frobenius
  density in fixed fields K_{m,n}); intermediate per-prime UB; abc;
  HT-AD; DivEquidHyp; SharpCompSupplyHyp.

## 6. Honest assessment

The FinPass main term is now reduced to the cleanest possible analytic
input: densities of complete splitting in FIXED finite extensions —
no uniformity in the extension, no error-term strength beyond o(π(X))
per field. S1 scoped the missing Mathlib infrastructure precisely
(Dedekind zeta continuation/nonvanishing + prime ideal theorem via
Wiener–Ikehara, which Mathlib has). Formalizing that route is a major
but well-defined project; it would discharge SectorSplitHypFour
unconditionally and leave intermediate UB as the sole remaining input
to reciprocal divergence.

## 7. Recommendation

Next: commit Phase 43 (+S3 follow-up). Then either (a) begin the
Dedekind-zeta/prime-ideal-theorem formalization for the specific
fields K_{m,n} (multi-phase Mathlib infrastructure), or (b) attack
intermediate UB via large-sieve/Bombieri–Vinogradov-type hypotheses
in the same packaged style. Either way the remaining analytic content
is now fully isolated in two named statements.
