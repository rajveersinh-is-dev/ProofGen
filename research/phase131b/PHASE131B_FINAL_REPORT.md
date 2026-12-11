# Phase 131b — Large Sieve, Weak Form (Roadmap 131b, partial)

**Outcome: weaker form proved; sharp form open. No unconditional
infinitude proved.**

New file `Phase131bLargeSieve.lean` (4 theorems):
- `card_filter_natCast_le`: residue fibre in Icc 1 N mod q has
  card ≤ N/q+1.
- `sum_primitive_Icc_norm_sq_le`: per-modulus primitive sum
  ≤ (N+q)·Σ‖a n‖² (via Phase 131a Parseval + Cauchy–Schwarz).
- `largeSieve_prim_weak`: summed over q≤Q:
  ≤ (Q·N+Q²)·Σ‖a n‖² (coefficient 1).
- `largeSieve_prim`: ≤ Q·(N+Q²)·Σ‖a n‖² (explicit C=Q).

Deviation (documented in file): sharp C·(N+Q²) with absolute C
not proved — loss is exactly summing per-modulus (N+q) over
q≤Q (QN vs N); cross-modulus Möbius/Farey cancellation via
dual form remains open. Downstream (132 BT, 134 SignedEquid)
must either accept the Q-loss form or name the sharp form.

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8994 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **19645** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase131b_verify_suite.py`: **exit 0**, `PASS` (10 checks).

## Recommendation

Commit Phase 131b (weak form). Next: Phase 130 gate integration
when numerics finish; then 132 decision (BT with Q-loss form vs
naming sharp large sieve).
