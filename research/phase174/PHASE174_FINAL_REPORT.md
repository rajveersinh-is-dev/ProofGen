# Phase 174 — Conductor Grouping (tier A: G2 closed)

**Outcome: G2 closed for general q (exact identity + bounds +
grouping). G1/G3 remain open.**

New file `Phase174ConductorGroup.lean` (22 theorems):
- `psiChi_changeLevel_eq_sub_correction174` (exact): for
  `hd : d ∣ q`, `ψ` mod d:
  `psiChi X (changeLevel hd ψ) = psiChi X ψ − Σ_{n≤X,¬(n,q)=1} Λ(n)·ψ(n)`.
- `correction_eq_primePowers174`:
  `correction174 q ψ X = Σ_{p∣q} Σ_{1≤a≤log_p X} log p · ψ(p)^a`
  (p∣d terms vanish: ψ(p)=0) — combined as
  `psiChi_changeLevel_eq_sub_primePowers174`.
- `correction_norm_le174`: `‖correction‖ ≤ ω(q)·log X` via
  `Σ_{n≤X,¬(n,q)=1}Λ n ≤ ω(q) log X` (fibrewise minFac grouping).
- Grouping `sum_eq_sum_primitive_of_lift174` (any summand):
  `Σ_{χ mod q} F χ = Σ_{d∣q} Σ_{ψ prim mod d} F (liftChar174 q d ψ)`;
  `sum_psiChi_eq_sum_primitive174`;
  `sum_card_primitive_eq_totient174` (`Σ_{d∣q}#ψ = φ(q)`).
- AP: `psiAP_one_eq_avg_sum_char174`, `psiAP_eq_grouped174`,
  `psiAP_eq_grouped_correction174`,
  `psiAP_sub_primitive_eq_neg_correction174`,
  `norm_sum_primitive_correction_le174` (`≤φ(q)ω(q)logX`).
- q=2ℓ: `primeFactors_two_mul_prime_card_le174` (ω≤3),
  `psiAP_two_mul_prime_eq_grouped174` (exact),
  `psiAP_two_mul_prime_correction_norm_le174`:
  `‖ψ(X;2ℓ,1) − φ(2ℓ)⁻¹Σ_{d∣2ℓ}Σ^*_{ψ mod d}ψ(X,ψ)‖ ≤ 3logX`.

G3 assessment (header): `piAP_le_of_psiAP_le` is one-sided
(`π ≤ √X + 2ψ/logX`); reverse is partial summation, reversible
given a ψ-rate, but needs AP-aware prime-power error
`O(√X logX)`, small-prime threshold and explicit two-sided
conversion (Phase 175).

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (9214 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **20902** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase174_verify_suite.py`: **exit 0**, `PASS` (28 checks).

## Recommendation

Commit Phase 174. Next: Phase 175 G3 two-sided π↔ψ conversion
(AP-aware prime-power error + explicit bound) with honest range.
