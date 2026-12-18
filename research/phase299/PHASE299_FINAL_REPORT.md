# Phase 299 — Final Report

**Module:** [`Phase299DeltaMulSq.lean`](../../ProofGen/Erdos479/Phase299DeltaMulSq.lean)
**Plan:** `HrAll`/`DeltaBasePosFour` audit Move 2 (square descent), **corrected**.

## Outcome: the planned targets were false; nearest true forms proved

The scout proposed `hrAll_mul_sq_iff` and `deltaBasePosFour_of_mul_sq`.  Both
fail, and the failures are proved in Lean:

- `hrAll_mul_sq_iff_counterexample : ¬ (HrAll ((1:ℤ) * 3^2) ↔ HrAll 1)` with
  `hrAll_nine : HrAll 9`.  The odd part of `valGcd` is *not* square-invariant
  (e.g. `valGcd 3 = 1` but `valGcd 27 = 3`).
- `quarticArith_not_sq_invariant : quarticArith 2 1 ∧ ¬ quarticArith 2 4`:
  `d2arith` contains a quartic test, so it is not invariant under squares.

## What is proved

```lean
theorem padicValRat_mul_sq_of_not_dvd {k t : ℤ} {r : ℕ} (hr : r.Prime)
    (hrt : ¬ r ∣ t.natAbs) : padicValRat r (k * t ^ 2 : ℚ) = padicValRat r (k : ℚ)

theorem hrAll_mul_sq_iff_of_no_odd_dvd {k t : ℤ} (_ht : t ≠ 0)
    (hodd : ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ t.natAbs) :
    HrAll (k * t ^ 2) ↔ HrAll k

theorem quarticArith_mul_pow_four {l : ℕ} {K s : ℤ} (hs : s ≠ 0) :
    quarticArith l (K * s ^ 4) ↔ quarticArith l K

theorem d2arith_mul_pow_four (m n : ℕ) {k s : ℤ} (hs : s ≠ 0) :
    d2arith m n (k * s ^ 4) = d2arith m n k

theorem deltaBasePosFour_of_mul_pow_four {k s : ℤ} (hs : s ≠ 0)
    (h : DeltaBasePosFour (k * s ^ 4)) : DeltaBasePosFour k
```

Supporting: `quarticCond` and its congruence lemmas, `sqfInt_mul_pow_four`,
`arithC_mul_pow_four`, `deltaSumOver_mul_pow_four`.

## Verification

- Single-file: `lake env lean ProofGen/Erdos479/Phase299DeltaMulSq.lean` → exit 0 (two style-only `haveI` linter warnings, false positives: the `Fact p.Prime` instances are required by `padicValRat.mul`/`.pow`).
- Full gate: `lake build` → exit 0, 19334 jobs, zero errors, zero `sorry` warnings.
- Axiom audit: 27777 declarations, 0 non-standard; the four headline theorems depend only on `[propext, Classical.choice, Quot.sound]`.
- Marker scan on the file: 0 hits.

## Source corrections

`d2arith` is at `Phase73ArithmeticComplete.lean:914` (not `Phase75Delta.lean:56-60`);
`not_hrAll_one` already existed at `Phase137HrAllClass.lean:340` and was reused.

## Remaining obligations

These are structural lemmas: they do not prove `DeltaBasePosFour` for any new
`k` and give no infinitude.  Erdős 479 remains OPEN.
