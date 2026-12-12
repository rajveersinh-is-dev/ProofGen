# Phase 193 — Sharp tail bound and R log²R order theorem

**Date:** 2026-12-12
**Branch:** `erdos-479-phase9`, HEAD `8085066` (Phase 192,
18774 jobs, 21426 declarations).

## Results

| File | Tier | Content |
|---|---|---|
| `Phase193OrderPolyLogSq.lean` | **A** | `exists_affine_of_re_le_mul_log_sq193`: `Re g ≤ A + B·R·(log(R+2))²` on all circles ⟹ `g = a·z + b` (same BC+Cauchy route; limit via `Real.isLittleO_pow_log_id_atTop`). |
| `Phase193TailBound.lean` | **A** | Weighted tail `exp(−C(R+2)log(R+2)) ≤ ∏'_{ρ∉s} ‖factor(ρ)^{w}‖` for `‖z‖≤R`, middle set `s` within `2R`; `C=(15/2)·tailConst193`, `tailConst193=240·divisorWeightConst191+4·weightedSumBound191/log2`. Key: dyadic telescoping `Σ_{|Im ρ|≥2^K} w/‖ρ‖² ≤ 8D(K+2)2^{−K}`, geometric tail `Σ(k+2)2^{−k} ≤ 4(K+2)2^{−K}`. |

## Verification evidence

- `lake build`: **exit 0**, **18778 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **21442** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase193_verify_suite.py`: **exit 0**, PASS (13 checks).

## Next

1. Distance-factor dyadic product bound on the selected circle
   (`∏_{middle} ‖z−ρ‖/‖ρ‖ ≥ exp(−CRlogR)`), the last estimate.
2. Then `|h| ≤ exp(CRlogR)` on selected circles, max modulus to all
   radii, `g` affine (`exists_affine_of_re_le_mul_log_sq193`), so
   `Ξ = e^{a+bs}·P_w`.
3. `logDeriv ζ = logDeriv Ξ − 1/s − 1/(s−1) − (1/2)digamma(s/2) + (1/2)log π`
   ⟹ principal part ⟹ `SharpWidth173` assembly.
