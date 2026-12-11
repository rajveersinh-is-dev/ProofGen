# Phase 139 — AbcPow10 Bypass Attempt (Bang base 4 proved)

**Outcome: Tier A for even a. Infrastructure, not new coverage.**

New file `Phase139AbcBypass.lean` (25 theorems):
- `exists_prime_dvd_cycloFourNatAbs_not_dvd`: Bang for base 4 —
  ∃ prime q∣Φ_n(4), q∤n, ∀n≥1 (no exceptions; n=6 gives q=13).
  Via ordCompl classification, LTE valuation bound
  `v_q(Φ_n(4)) ≤ v_q(n)`, size `3^{φ(n)} < |Φ_n(4)|`,
  `n ≤ 2φ(n)²`. (Mathlib search: Zsigmondy/Bang 0 hits — proved here.)
- `exists_primitive_prime_dvd_four_pow_sub_one`.
- `omegaFour_pos_eventually_four_pow_of_even` {a} (Even a):
  ∃P₀ ∀p≥P₀ adm ⇒ 0<omegaFour ((4:ℤ)^a) p — unconditional.
  Parity kills t=1 obstruction (n=p−a odd ⇒ q≥2n+1>p).
- Corollary at k=16; `tendsto_mainFour_four_pow_even_...`
  (divergence transfer; sumInvTotient still hypothesized).

Honest scope: k=4^a already in {0,−1,±2^i} known family, so no
new k covered; value = Bang infrastructure + method template.
Odd a NOT proved eventually (n+1 may be prime, t=1 divisor ≤p
possible); computational evidence only (v_q(Φ_n(4))≤v_q(n) to
n≤200; k=4 divisors q>p to p<200, 0 counterexamples — labelled
evidence in file). AbcPow10 remains needed for general k.

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (9052 jobs)`;
  0 errors, 0 `sorry` warnings (haveI linter warnings only).
- Axiom audit: **exit 0**, **19848** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase139_verify_suite.py`: **exit 0**, `PASS` (31 checks).

## Recommendation

Commit Phase 139. Next: Phase 140 — DeltaBasePosFour 162 completion
(HrAll 162 now known via Phase 137; add k=162 to covered set).
