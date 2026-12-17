# Phase 163 — Perron Correction + Unconditional Mertens Rate

**Outcome: `PerronHyp157` refuted as stated; corrected Perron
proved; UNCONDITIONAL Mertens rate `|M(N)|≤C·N/(logN)^{1/3}`.
Phase 162 headline vacuous (hypothesis false) — use corrected163.**

New file `Phase163Perron.lean` (66 theorems):
- Kernel at 1: `K_T(1)=arctan(T/c)/π`, `‖K_T(1)−1/2‖≤c/(πT)`.
- Kernel bounds: `y<1`: `‖K_T(y)‖≤y^c/(T|log y|)` (rectangle
  closed right); `y>1`: `‖K_T(y)−1‖≤2y^c/(T log y)` (rectangle
  `[−c,c]×[−T,T]`, boundary of 1/s via arctan/log antiderivatives,
  dslope entire term vanishes, left edge = −(1/y)-kernel).
- Dirichlet series: `HasSum (fun n => term μC s n) (ζ s)⁻¹`
  (Mathlib `LSeriesSummable_moebius_iff` /
  `LSeries_one_mul_Lseries_moebius`, Phase 149 `LSeries_muC`).
- Interchange: Perron integral `= ∑' n, μ(n)·K_T(N/n)`
  (`integral_tsum_of_summable_integral_norm`).
- **Corrected Perron** `perron_corrected163` (constant 100):
  `‖(M(N)−μ(N)/2) − integral‖ ≤ 100·N(1+log N)/T`
  (sum split n<N far/near harmonic, n=N jump ≤1/T, N<n≤2N
  harmonic in n−N, n>2N integral test).
- **Refutation** `not_perronHyp157`: `∀Cp, ¬PerronHyp157 Cp`
  (N=3, T→∞: integral→−1/2 at distance 1/2 from M(3)=−1).
- **Headline unconditional rate**
  `exists_mertensReal_abs_le_div_log_rpow_v3_corrected163`:
  `∃Cd2 K C N0, 1≤Cd2 ∧ 0<K ∧ ∀N≥N0, |mertensReal N|≤C·N/(logN)^{1/3}`
  (Phase 162 assembly rerun; ‖μ(N)/2‖≤1/2 absorbed).

CORRECTION RECORD: Phase 162 headline
`exists_mertensReal_abs_le_div_log_rpow_v3_of_perron` is true
but vacuous (hypothesis refuted). Phase 157/159/161/162
conditional assemblies remain correct as conditional statements;
their PerronHyp157 inputs must be replaced by corrected163 for
downstream use. No other results are affected (strip/ZFR/
interpolation chains do not use PerronHyp157).

Mathlib inventory: no Perron/explicit formula, no Dirichlet
integral (re-verified); rectangle Cauchy + integral_tsum used.

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (9190 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **20705** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase163_verify_suite.py`: **exit 0**, `PASS` (72 checks).

## Recommendation

Commit Phase 163 (correction prominent). Next: Phase 164 uniform
Brun–Titchmarsh gate using unconditional Mertens rate + Vaughan
(Phase 135) + ε-Type-II (Phase 149), honest tiers.
