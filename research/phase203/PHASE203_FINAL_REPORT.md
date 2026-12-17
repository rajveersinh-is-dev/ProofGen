# Phase 203 — Eta lower bound and sharpened local count

**Date:** 2026-12-13
**Branch:** `erdos-479-phase9`, HEAD `f688ca8` (Phase 202,
18806 jobs, 21606 declarations).

## Results

| File | Tier | Content |
|---|---|---|
| `Phase203EtaLower.lean` | **C** (reduction complete) | η pair decomposition `η(s)=Σ_k[(2k+1)^{−s}−(2k+2)^{−s}]` (Re>0) proved; `‖η‖ ≥ 1/2` on `Re≥2, ‖s‖≤3`; `‖ζ‖ ≥ 1/3` there; real-segment `‖η(x)‖ ≥ 1−2^{−x}`. Named `EtaLowerBound203` (exactly equivalent to compact zero-freeness, header) ⟹ `CompactStripZeroFree201` proved conditionally; `‖ζ‖ ≥ c/3` on strip minus ball(1,1/4) from it. |
| `Phase203LocalCountSharp.lean` | **A** (documented limits) | Sharp centre bound without distance factor for the distinguished zero: `exp(−C(T+2)log(T+2)) ≤ ‖tail(ρ₀)‖`, `‖U(ρ₀)‖ ≥ (1/T)^{w₀}e^{w₀}exp(−C(T+2)log(T+2))` (separation needed only for other zeros — named). Affine-factorization upper side; exact Jensen bound `count ≤ w₀ + N(R)/log2`; sandwich showing the height term survives every radius; `not_localForm203`: for every radius and every `C′ < 1/2` the `h·log` target is missed. |

## Wall-1 assessment

- The compact strip input is now **equivalent** to the η lower bound (a single named fact), with no numerics needed for the reduction; closing it remains the numerical/hard part.
- The local count cannot be reached below constant `1/2` from the product bounds without an explicit zero-separation theorem (which the tree does not have).
- The unconditional endpoint remains the `(log)²`-width zero-free region.

## Verification evidence

- `lake build`: **exit 0**, **18810 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **21637** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase203_verify_suite.py`: **exit 0**, PASS (13 checks).
