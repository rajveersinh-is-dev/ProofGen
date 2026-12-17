# Phase 90 — Self-Recursion Ledger (Counting Assembly)

Labels: [PROVED-LEAN].

## Step R0 — Stale check

[DATA] Clean at open.

## Step R1 — Summatory/class decomposition

[PROVED-LEAN] idealSummatory = Σ_C card_C (fiberwise);
class reduction card_mk_eq_card_principal_dvd (aux₁ replicated).

## Step R2 — Per-class quantitative bound

[PROVED-LEAN] class_abs_sub_le: card_isPrincipal (mixedSpace
direct) + Phase88 sandwich at t=(x·N(J))^{1/d} + Phase89 tube
⟹ |card_C(x) − κ_C·x| ≤ C_C·x^{1−1/d}; κ_C>0 termwise.

## Step R3 — Assembly

[PROVED-LEAN] idealCountingHyp_proved (∀K, θ=1−(finrank)⁻¹,
κ=Σκ_C>0); idealCountingHyp_KMN (Phase80 binder form).

## Step R4 — Capstone discharge

[PROVED-LEAN] A_six/ten_infinite_of_UBAvg_abc (counting fed
from R3; remaining hyps: UBAveragedHypFour, AbcConjecture, err).

## Fixpoint

Counting estimate DONE unconditionally. Remaining: averaged UB,
abc, err IsLittleO (Phase 91 scout: err derivability).
No unconditional claim; Erdős 479 open.
