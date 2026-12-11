# Phase 133 — Signed Hilbert Inequality (sharp large sieve)

**Outcome: sharp large sieve PROVED. No unconditional infinitude proved.**

New file `Phase133Hilbert.lean` (67 theorems). Mechanism:
Abel regularisation `(1/2)cot(πθ)=S_ρ(θ)+D_ρ(θ)` at
`ρ=1/(1+δ)`; regularised part expands over frequencies and is
bounded by the Poisson kernel (bucket-summable at scale δ);
remainder `|D_ρ|≲δ²/|θ|³`. Conversion cot(πθ)=1/(πθ)+E(θ),
`|E|≤1`. Line version by rescaling. Corollary via exact
geometric identity + Phase 132 duality/Gauss transfer:

- `hilbert_cot_le`: circle cotangent form, constant 5/δ.
- `hilbert_circDisp_le`: 7π/δ. `hilbert_signed_le_line`: 6π/δ.
- `dual_additive_sharp`, `additive_farey_sharp`.
- **`largeSieve_prim_sharp`**: primitive mean value
  `≤ 8·(N+Q²)·Σ‖a n‖²` — absolute constant, **no logarithm**.

Constants are explicit but not sharp (MV optimal is π/δ line /
1/δ csc forms) — not claimed. This removes the Phase 132 log
loss and supplies the sharp large sieve for downstream
Brun–Titchmarsh (136) and averaged Chebotarev (137) work.

Walls unchanged: UBAveraged intermediate range, AbcPow10,
SignedEquidHypFour.

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (9040 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **19746** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase133_verify_suite.py`: **exit 0**, `PASS` (73 checks).

## Recommendation

Commit Phase 133. Next: Phase 134 (averaged Chebotarev naming +
implication to UBAveraged, using sharp sieve infrastructure).
