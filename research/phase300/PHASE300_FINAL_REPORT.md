# Phase 300 — Final Report

**Module:** [`Phase300ClassCountSecondMoment.lean`](../../ProofGen/Erdos479/Phase300ClassCountSecondMoment.lean)
**Plan:** `BadSetPointwise257 c` scout (Move 1 interface + Move 2 obstruction).

## What was done

```lean
theorem nuFour_ge_of_classCount_secondMoment {k : ℤ} {p : ℕ} {c : ℝ}
    (hp : p ∈ admissibleFourPrimes k) [NeZero (ordFour p)] (hc : c ≤ 1)
    (h : ((Nat.totient (ordFour p) : ℝ) - 1) *
          ((Nat.totient (ordFour p) : ℝ) * charSecondMomentTermFour k p)
        ≤ (1 - c) ^ 2 * (mainTermFour k p) ^ 2) :
    c * mainTermFour k p ≤ (nuFour k p : ℝ)

theorem max265_bound_lt_required {φ : ℕ} (hφ : 2 ≤ φ) {m c : ℝ} (hm : 0 < m)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (1 - c) ^ 2 * m ^ 2 / ((φ : ℝ) - 1) <
      (m * (φ : ℝ)) ^ 2 * ((φ : ℝ) - 1) / (φ : ℝ)

theorem max265_bound_lt_required_needs_hc1 :
    ¬ ((1 - (100 : ℝ)) ^ 2 * (1 : ℝ) ^ 2 / (((2 : ℕ) : ℝ) - 1) <
        ((1 : ℝ) * ((2 : ℕ) : ℝ)) ^ 2 * (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ))
```

`nuFour_ge_of_classCount_secondMoment` is the exact bridge from a second-moment
defect bound to the signed positivity statement: via
`(ν_p − m_p)² ≤ (φ_p − 1)·SM_p` (`signed_coord_sq_le_defect237`,
`Phase237SignedEquid.lean:313`) and `SM_p ≥ 0`.

`max265_bound_lt_required` was **false as briefed** (`0 ≤ c` alone: `φ = 2`,
`m = 1`, `c = 100` gives `9801 < 2`); the true form needs `c ≤ 1` and the
counterexample is proved as `max265_bound_lt_required_needs_hc1`.  It certifies
that the only in-tree defect bound `D ≤ φ(φ−1)m²` (`Phase265WithinMax.lean:92`)
can never meet the requirement `D ≤ (1−c)²m²/(φ−1)` for any `c ≥ 0`.

Scout correction used: `nuFour_four_eq_classCount_one` (`Phase278:54`) is
specific to `k = 4`; the general route is `signed_coord_sq_le_defect237`.

## Verification

- Single-file: `lake env lean ProofGen/Erdos479/Phase300ClassCountSecondMoment.lean` → exit 0, no warnings.
- Full gate: `lake build` → exit 0, 19336 jobs, zero errors, zero `sorry` warnings.
- Axiom audit: 27780 declarations, 0 non-standard; all three theorems depend only on `[propext, Classical.choice, Quot.sound]`.
- Marker scan on the file: 0 hits.

## Remaining obligations

No `c > 0` makes `BadSetPointwise257 c` provable from in-tree mean-square data:
the available defect bound is far too weak.  The interface lemma would be
useful only if a future sharp defect bound were proved.  Erdős 479 remains OPEN.
