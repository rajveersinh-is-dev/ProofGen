# Phase 328 Final Report

**Module:** [`Phase328MainSquareSharp.lean`](../../ProofGen/Erdos479/Phase328MainSquareSharp.lean)
**Plan:** average-source constants scout Move 1.

## What was done

```lean
theorem signedEquidHypFour_of_mainSquareLinear_le_four
    {C : ℝ} (hC0 : 0 ≤ C) (hC4 : C ≤ 4)
    (h : ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      mainSquareSumFour (4 : ℤ) X ≤ C * ((admLeFour (4 : ℤ) X).card : ℝ)) :
    SignedEquidHypFour (4 : ℤ)
```

The in-tree reduction from `MainSquareLinearFour255` gave `c = 1/(√C+1)`, which
needs `C ≤ 1` for the half threshold.  Replaying the same chain with the sharper
bound `c = 1/√C` gives `√C ≤ 2` from `C ≤ 4`, hence `(1/2)·mainFour ≤ #adm ≤
nuSumFour` and `SignedEquidHypFour 4` via `signedEquidHypFour_iff_weakHalf168`.

## Source correction

The scout pointed to `#adm ≤ nuSumFour` at `Phase255:62`, but
`card_admLeFour_four_le_nuSumFour255` there is `private` and cannot be used
cross-file; the public equivalent `card_admLeFour_le_nuSumFour267`
(`Phase267SignedTail.lean:275`) is used instead.

## Verification

- Single-file: `lake env lean` exit 0, no warnings; marker scan 0 hits.
- Full gate: `lake build` exit 0, 19392 jobs, zero `sorry` warnings.
- Axiom audit: 27851 declarations, 0 non-standard; standard axioms only.

## Remaining obligations

This weakens the needed constant to `C ≤ 4` but does not prove
`MainSquareLinearFour255`; no infinitude follows.  Erdős 479 remains OPEN.
