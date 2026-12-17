# Phase 131 — Parseval + Primitive Orthogonality (Roadmap 131a)

**Outcome: Phase 131a complete. No unconditional infinitude proved.**

New file `Phase131Parseval.lean` (12 theorems):
- `parseval_complex_pair` / `parseval_general`: fixed-modulus
  Parseval for arbitrary coefficients/finsets, correct form
  (sum over unit residue classes of ZMod q; non-unit classes
  contribute 0). Scout's draft RHS was false (double-counting);
  corrected here.
- `parseval_diagonal`: coprime + pairwise incongruent ⇒
  `φ(q)·Σ‖a n‖²`. `parseval_Icc` specialization.
  `sum_primitive_norm_sq_le_parseval`: primitive sub-sum ≤ RHS.
- `sum_conductor_filter_eq_sum_primitive`,
  `sum_char_eq_sum_primitive`: conductor-fibre decomposition
  via `changeLevel`.
- **`sum_primitive_char_mul_conj_eq`** (exact Möbius form, no
  deviation): primitive character sum mod q equals
  `Σ_{d∣q} μ(q/d)·φ(d)·[m≡n (mod d)]`.

This is infrastructure for 131b (large-sieve duality) and
132 (Brun–Titchmarsh); it does not by itself discharge any
master hypothesis. Walls unchanged: UBAveraged (intermediate
range), AbcPow10, SignedEquidHypFour.

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8992 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **19641** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase131_verify_suite.py`: **exit 0**, `PASS` (18 checks).

## Recommendation

Commit Phase 131a. Next: Phase 131b (duality ⇒ largeSieve_prim),
still parallel to Phase 130 numerics completion.
