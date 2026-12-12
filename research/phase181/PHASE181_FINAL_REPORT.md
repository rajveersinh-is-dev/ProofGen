# Phase 181 — Wall 1 Assembly (Jensen zero-count)

**Outcome: `N(T) ≪ T log T` zero-count bound proved (disc form).
Zero isolation / sharp ZFR remain open.**

New file `Phase181ZeroCount.lean` (5 theorems + def):
- `riemannXi181` entire extension `((s(s−1))/2)Λ₀(s)+1/2`;
  `differentiable_riemannXi181`;
  `riemannXi181_eq_xi180_of_ne`;
  `riemannXi181_zero_iff` (strip zero ⟺ ζ zero);
  `riemannXi181_two_ne_zero`.
- `exists_riemannXi181_bound_on_sphere`: ∃A≥1 B≥0, ∀R≥3,
  on ‖z−2‖=R: ‖Ξ(z)‖ ≤ exp(A+B(R+4)log(R+4)).
- **Headline** `exists_sum_divisor_riemannXi181_le`:
  ∃C≥0 ∀R≥3, Σᶠ zeros (mult.) in closedBall 2 R ≤
  C·(2R+4)·log(2R+4).

Route: Mathlib `AnalyticOnNhd.sum_divisor_le` (Jensen inequality)
with c=2, r=R, R'=2R; strip zeros |Im|≤T lie in ball radius T+2,
so this is N(T) ≪ T log T up to the exact-N-corollary.

## Verification evidence

- `lake build`: **exit 0**, 9320 jobs, 0 `sorry` warnings.
- Axiom audit: **exit 0**, 21060 declarations, 0 non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase181_verify_suite.py`: **exit 0**, PASS (12 checks).

## Recommendation

Next (Wall 1 continued): zero isolation from the count
(#zeros in disc radius c/logT is < 1 for c small), then the
log-derivative bound via Borel–Carathéodory on a zero-free disc,
then Phase 177/179 assembly for the sharp ZFR.
