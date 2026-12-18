# Phase 273 — Final Report

**Module:** [`Phase273MersenneWieferich.lean`](../../ProofGen/Erdos479/Phase273MersenneWieferich.lean)
**Plan:** move V4 of `research/wave21/MERSENNE_NEXT.md` §2.4.

## What was done

On the surviving class `m ≡ 4 (mod 8)` (Phase 268: V1 kills `m ≡ 2`,
Phase 269: V2 pins the AP dichotomy), any failure of the Mersenne
barrier now forces the tight Bang prime `m + 1` to be a base-2
Wieferich prime whose `(m+1)`-adic exponent in `Φ_m(2)` exceeds every
fixed bound.

Proved declarations (all kernel-checked, standard axioms):

- `WieferichTwo q := q ^ 2 ∣ 2 ^ (q - 1) - 1` (new predicate).
- `MersenneModEightWitness A` + `mersenneModEightWitness_spec`: the
  explicit V3 threshold from `mul_pow_lt_cycloBNatAbs_two_of_mod_eight_four`.
- `factorization_gt_of_residual_failure_aux` and
  `factorization_gt_of_residual_failure_mod_eight_four (A) :
  ∃ M, ∀ m i, M ≤ m → MersenneResidual m → m % 8 = 4 →
  P(2^m - 1) ≤ m + i → i < m → A < (cycloBNatAbs 2 m).factorization (m+1)`.
- `M1 := MersenneModEightWitness 1` and
  `wieferichTwo_of_residual_failure_mod_eight_four`:
  `M1 ≤ m → MersenneResidual m → m % 8 = 4 → P(2^m - 1) ≤ m + i →
  i < m → WieferichTwo (m + 1)`.

The proof combines Phase 256's cyclotomic shape
`Φ_m(2) = (m+1)^a · U`, `U ∣ m`, with the Phase 268 size bound
`m (m+1)^A < Φ_m(2)`: if `a ≤ A` then `Φ_m(2) ≤ m (m+1)^A < Φ_m(2)`.
The Wieferich form is `A = 1` together with `Φ_m(2) ∣ 2^m - 1`.

## Verification

- Single-file: `lake env lean ProofGen/Erdos479/Phase273MersenneWieferich.lean` → exit 0, no warnings.
- Full gate: `lake build` → exit 0, 19288 jobs, zero errors, zero `sorry` warnings.
- Axiom audit: 27730 declarations, 0 non-standard (only
  `propext`, `Classical.choice`, `Quot.sound`).

## Remaining obligations

`MersenneMaxPrimeFacHyp` is still **OPEN**: V4 only shows that a
counterexample would sit at a primitive base-2 Wieferich prime of
unbounded order. Erdős 479 remains OPEN; no infinitude is claimed.
