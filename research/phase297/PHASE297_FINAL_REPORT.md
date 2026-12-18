# Phase 297 — Final Report

**Module:** [`Phase297SplitDensityUncond.lean`](../../ProofGen/Erdos479/Phase297SplitDensityUncond.lean)
**Plan:** terminal-master hypothesis audit (second local PIT shortcut).

## What was done

```lean
theorem tendsto_split_density_uncond (K : Type*) [Field K] [NumberField K]
    [IsGalois ℚ K] :
    Tendsto (fun X : ℕ => ((splitPrimesLe K X).card : ℝ) /
      (Nat.primeCounting X : ℝ)) atTop
      (𝓝 (1 / (Module.finrank ℚ K : ℝ))) :=
  tendsto_split_density K (primeIdealTheoremHyp_all220 K)
```

`tendsto_split_density` (`Phase45Isolation.lean:836`) took
`(hPIT : PrimeIdealTheoremHyp K)` as its only extra hypothesis beyond
`[IsGalois ℚ K]`.  Since `primeIdealTheoremHyp_all220 (K)` holds for every number
field (`Phase220SmallL.lean:151`), the split-prime density statement is now
unconditional for every Galois number field.

## Verification

- Single-file: `lake env lean ProofGen/Erdos479/Phase297SplitDensityUncond.lean` → exit 0, no warnings.
- Full gate: `lake build` → exit 0, 19330 jobs, zero errors, zero `sorry` warnings.
- Axiom audit: 27772 declarations, 0 non-standard; `tendsto_split_density_uncond` depends only on `[propext, Classical.choice, Quot.sound]`.
- Marker scan on the file: 0 hits.

## Remaining obligations

This is a density statement, not an infinitude result.  It is not uniform in the
level `ℓ`, so it does not close `UniformSplitPrimeUpperHypFour`; the signed,
Kummer, abc and `PPowHyp219` inputs remain open.  Erdős 479 remains OPEN.
