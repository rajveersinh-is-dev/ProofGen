# Phase 64 — G5 Descent Proved (Dependence over F(α))

**Outcome: FAILED to achieve G1–G4. No infinitude proved.** Phase 64
proves the hard direction of the prime pairing count: if
`[F⟮α⟯:F] = q` (prime `q`, `α^q = a₁`, `ζq ∈ F`) and `a₂` is a
`q`-th power in `F⟮α⟯`, then `a₂ = c^q·a₁^i` in `F` for some
`i < q`. Proof: the `F`-automorphism `σ(α) = ζq·α` (via
`PowerBasis.lift`, using `minpoly F αE = X^q - a₁` from the degree
hypothesis) satisfies `σ(y) = ζq^i·y` for `y^q = a₂`; comparing
power-basis coefficients (`Basis.repr`) forces
`y = c·α^i`, and raising to `q` gives the claim. Together with
Lemma D1 (single-generator orders) this determines
`[F⟮α,β⟯:F] ∈ {1, q, q²}` by the dependence pattern; the
case assembly, odd-part evaluation via `ℚ`-valuations (G6), the
2-part tests (G7–G8), closed form, and PIT remain open.

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.
Stale-process check at phase start: none running.

## 2. Kernel-checked Lean results (new file `Phase64Descent.lean`)

- `exists_pow_eq_mul_pow_of_mem_adjoin` (**descent**): `q`-th power
  in `F⟮α⟯` ⟹ dependence `a₂ = c^q·a₁^i` over `F`.

Audit total: **965 declarations**, standard axioms only.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8848 jobs)`;
  0 errors, 0 `sorry` warnings; 40 threshold warnings (kernel-checked).
- Axiom audit: **exit 0**, **965** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase64_verify_suite.py`: **exit 0**, `PASS` (chains to Phase 17).

## 4. WHAT IS NOT PROVED

- Erdős 479 for any `k`; any infinitude mechanism; pairing-count
  assembly (case split), 2-part, closed form; PIT; continuation.

## 5. Honest assessment

The descent lemma is the Galois-theoretic core of the pairing
count: `[F⟮α,β⟯:F] = [F⟮α⟯:F]·[F⟮α,β⟯:F⟮α⟯]` with both factors in
`{1,q}` by D1, and the second factor is `1` iff dependence holds
(easy direction by exhibiting `c·α^i`; hard direction by Phase 64).
Remaining degree work: assemble cases, evaluate dependence over
`Fcyc` via G6 + valuations, and the 2-part. PIT remains deepest.

## 6. Recommendation

Commit Phase 64. Next: pairing assembly + odd-part evaluation.
