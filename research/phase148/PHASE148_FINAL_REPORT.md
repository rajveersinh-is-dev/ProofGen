# Phase 148 — Central Type-II Attempt (tier C: identity + localized loss)

**Outcome: exact expansion proved; sharp bound blocked on quantitative Mertens.**

New file `Phase148CentralTypeII.lean` (17 theorems):
- `typeII_double_expansion`: exact quadruple expansion with
  kernel `primKernel Q u v`.
- `primKernelMod_eq_zero_of_not_coprime`: non-coprime terms
  vanish identically.
- `primKernel_eq_mertens`: `K_Q(u,v) = Σ_{d≤Q} M_Q(d)·φ(d)·[u≡v (mod d)]`
  under uniform coprimality, M_Q(d)=Σ_{q≤Q/d}μ(q).
- `norm_primKernel_le(_mertens)`: kernel bounds; trivial Mertens
  `|M_Q(d)| ≤ Q/d` (`norm_mertensSum_le`).
- Counting: fibre bounds, `congPairSum_le_of_coprime`.
- Assembly: `typeII_bound_of_kernel_bound` (any kernel bound G(d)
  accepted), `typeII_central_bound_of_mertens_input` (conditional
  on |M_Q(d)|≤E(d)), coprime-support + merged forms.
  Dyadic merged bound: `Q·(4MN·H_Q + 2Q(M+N) + Q(Q+1)/2)·(Σ|α|²)(Σ|β|²)`.

Loss analysis: trivial Mertens composed with φ(d)≤d loses
≈Q·logQ on MN term and ≈Q on Q² term vs `(MN+Q²)` target.
Missing input pinpointed: quantitative `Σ_{q≤Q'}μ(q)` bound
(Mathlib: only pointwise |μ|≤1; PNT `ψ∼x` has no rate, even
M(x)=o(x) unformalized — Phase 149 attempts deriving it).
Secondary restriction: counting needs support coprime to all
d≤Q (unit classes), documented.

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (9070 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **20392** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase148_verify_suite.py`: **exit 0**, `PASS` (23 checks).

## Recommendation

Commit Phase 148. Next: Phase 149 Mertens M(x)=o(x) from Mathlib PNT.
