# Phase 320 Final Report

**Module:** [`Phase320BadPrimeStructure.lean`](../../ProofGen/Erdos479/Phase320BadPrimeStructure.lean)
**Plan:** bad-prime class-structure scout Moves 1-2.

## What was done

```lean
theorem ordFour_le_two_mul_omegaFour_sq_of_bad {X p : ℕ}
    (hp : p ∈ badSetFour257 X) :
    ordFour p ≤ 2 * (omegaFour (4 : ℤ) p) ^ 2

theorem not_ordFour_determines_bad :
    ¬ ∀ p q : ℕ, ordFour p = ordFour q →
      (1 ≤ mainTermFour (4 : ℤ) p ↔ 1 ≤ mainTermFour (4 : ℤ) q)
```

- The first: on a bad prime `φ(ord_p 4) ≤ ω_p` (`Phase279:42`) and
  `d ≤ 2φ(d)²` (`Phase139:459`), so `ord_p(4) ≤ 2ω_p²`; with
  `p < 4^{ord_p 4}` this gives `ω_p ≳ √log p`.  It bounds `ω` from below, not
  the bad set.
- The second: `ord_11(4) = ord_31(4) = 5` but `mainTerm(11) = 1/2 < 1` and
  `mainTerm(31) = 5/4 ≥ 1` (`Phase252:204,239,578,813`).  Any order-based
  criterion for badness is refuted.

## Verification

- Single-file: `lake env lean` exit 0, no warnings; marker scan 0 hits.
- Full gate: `lake build` exit 0, 19376 jobs, zero `sorry` warnings.
- Axiom audit: 27836 declarations, 0 non-standard; both theorems depend only on `[propext, Classical.choice, Quot.sound]`.

## Remaining obligations

No bound on the bad set is obtained.  The exact remaining statement is the
class-count inequality `Σ_r n_{p,r} ≤ φ_p·n_{p,1}` on bad primes
(`Phase278:111`), equivalent to the pointwise budget.  Erdős 479 remains OPEN.
