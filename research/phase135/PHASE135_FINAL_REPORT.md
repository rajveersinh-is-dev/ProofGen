# Phase 135 — Brun–Titchmarsh Attempt (mean value + Vaughan; BT blocked)

**Outcome: Brun–Titchmarsh NOT proved. Partial infrastructure proved.**

New file `Phase135BrunTitchmarsh.lean` (20 theorems):
- `sum_prim_psiChi_norm_sq_le`: `Σ_{q≤Q}Σ_{prim χ}|ψ(X,χ)|² ≤ 96(X+Q²)X log X`
  (sharp sieve at aₙ=Λ(n), Chebyshev ΣΛ² bound).
- `vaughan_identity` (+apply, `psiChi_vaughan`): Vaughan
  decomposition of Λ in `ArithmeticFunction ℝ`.
- `vaughanTypeI1_abs_le`, `sum_prim_vaughanTypeI1_le`: weak Type-I₁.
- `psiAP_le_prime` / `piAP_le_prime`: prime-modulus AP bound
  `ψ(X;q,a) ≤ 12X/φ(q) + √(96(X+q²)X log X/φ(q))` — error
  dominates main term for large q (√φ(q) and √log X losses).

Why not BT (documented in file): saving-strength Type-II
(Bombieri–Vinogradov) estimates are the missing ingredient;
direct ΣΛ² input is sharp for plain large sieve. Assembly
restricted to prime modulus (general q needs
`Σ_{(n,q)>1}Λ(n) ≪ ω(q)log X` correction, not formalized);
mean bound unweighted (no q/φ(q) BV weight). Selberg-framework
route assessed and not pursued (no concrete
`Σ μ²(l)/φ(l) ≳ (φ(q)/q) log D` input in Mathlib).

Walls unchanged: AveragedChebotarev, AbcPow10, SignedEquid.

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (9044 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **19771** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase135_verify_suite.py`: **exit 0**, `PASS` (26 checks).

## Recommendation

Commit Phase 135. Next: Phase 136 Type-II bilinear estimates attempt.
