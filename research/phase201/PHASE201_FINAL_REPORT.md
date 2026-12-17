# Phase 201 — Compact strip and zero repulsion attempts

**Date:** 2026-12-13
**Branch:** `erdos-479-phase9`, HEAD `9cc764d` (Phase 200,
18798 jobs, 21556 declarations).

## Results

| File | Tier | Content |
|---|---|---|
| `Phase201CompactStrip.lean` | **C** (with B-level pieces) | New: `ζ(iy) ≠ 0` (imaginary axis zero-free); zero-free ball around `s=1` with `‖ζ(s)‖·‖s−1‖ ≥ 1/2`; **mirror zero-free region** `Re s ≤ c/log² ⟹ ζ s ≠ 0` (`\|Im\|≥1/2`, via `ξ(1−s)=ξ(s)`). `CompactStripZeroFree201` packaged as `Prop`, proved equivalent to half-strip zero-freeness. |
| `Phase201ZeroRepulsion.lean` | **C** | Winding-kernel identities: `avg (z−c)/(z−ρ) = 1` inside / `0` outside; **route correction**: `avg 1/(z−ρ) = 0` inside (not 1); exact finite weighted identity `avg Re((z−c)Σ w(1/(z−ρ)+1/ρ)) = Σ_{inside} w`; count bound with exact error `Σ w ≤ r·sup‖…‖`; target comparison `r·M` vs `C·r·log T`; and the **first-moment obstruction** `not_forall_summable_div_of_summable_div_sq`: `Σ w/‖ρ‖²` summable does NOT imply `Σ w/‖ρ‖` summable (harmonic series), so termwise integration of the infinite zero sum is unavailable. |

## Blocker summary

- Compact strip: no positive lower bound for `|ζ|` on `{1/2≤Re≤1, |Im|≤2}`; product distance factors vanish at zeros; rigorous numerics (Turing) absent from the repo.
- Zero repulsion: the count is a winding number; any modulus-bounded kernel needs the first moment `Σ w/‖ρ‖ < ∞`, which is not available (and not implied by what we have).

## Verification evidence

- `lake build`: **exit 0**, **18802 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **21587** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase201_verify_suite.py`: **exit 0**, PASS (13 checks).
