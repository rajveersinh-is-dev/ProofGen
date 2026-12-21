# Project A109905 — Proof Dependency DAG (After Wave 17)

```mermaid
flowchart TD
    S["VERIFIED: ProofGen.A109905 (157 Lean 4 theorems, zero sorry, std axioms only)"]
    PA1["PROVED: Theorem PD-PZ (W5): 1/8 = 12.5% global"]
    PA2["PROVED: Theorem PD-1D-BV (W6-W9): 1/4 = 25.0% global!\nVERIFIED No-Go: moment_no_go_two_atom kills ALL higher moments"]
    PA3["CANDIDATE / CITATION_GAP:\nTheorem PD-Effective (discard q1|n, q1|d -> 25.0%-o(1); (H-EffBV) constants open)\nChen 1978 (25.53%) | BFI 1986 Thm 10 (28.57%) | Wu 2004 (29.27%) | EH (50.0%)"]
    PA4["OPEN (Class 1 / Diff 5):\nUniform parity-free quadratic-prime theorem\nfor k(N-k)+1 in D = N^2+4"]

    PB_CORE["VERIFIED (Lean!): Brun Sieve + Exp/Stirling Envelopes\nbrun_weighted_multi_block_error_le, inv_prod_one_sub_le_exp_two_sum,\nbrun_exp_ratio_at_quarter_lt_one, brun_stirling_lower"]
    PB1["PROVED (Zero Black Box!): Theorem J2-Brun\ng_2(M;A) <= K r^{11} (log r)^{14} (11+1+2=14, all r>=2, uniform in A)"]
    PB2["PROVED (Cited DHR f_2(5)>0): Theorem J2\ng_2(M;A) <= K r^5 (log r)^8 (limit r^{beta_2+eps})"]
    PB3["VERIFIED (Lean!): no_zero_with_survFactor_le_nine (10 <= survFactor N!)\nP_even_eq_sq_sub_sq, a_even_eq_zero_iff, singular_series_factor_eq,\nconic_mod_prime_card, Q_out_prime_ge_seven, survivors_ge_div_of_window_cover"]
    PB4["OPEN (Class 1 / Diff 5):\nExplicit N > 10^9 (survFactor>=10, |S|>=5) with |Q_out| >> N^{1/5}/(log N)^{8/5}\n(q>=7) covering S(N) beyond Y <= log N CRT prescription"]

    S --> PA1 --> PA2 --> PA3 --> PA4 --> OUTB["TERMINAL B: noAdditionalZeros"]
    S --> PB_CORE --> PB1 --> PB2 --> PB3 --> PB4 --> OUTA["TERMINAL A: conjecture"]
```

## Wave 17 Summary of Verified vs Open Obligations

| Tier | Item | Discovery / Diff |
|---|---|---|
| **VERIFIED (Lean 4, 157 theorems)** | All W1–W16 (151) **plus W17 (6)**: `no_zero_with_survFactor_le_nine`, `survFactor_le_nine_mem_finset`, `P_even_eq_sq_sub_sq`, `a_even_eq_zero_iff`, `singular_series_factor_eq`, `a_pos_of_witness` | Class 2–3 / Diff 2–4 |
| **PROVED (prose + Lean backbones)** | `Theorem PD-1D-BV` (`25.0%` global + Higher-Moment No-Go), `Theorem J2-Brun` (`r^{11}(log r)^{14}`), `𝔖(m²+1) ≍ 1/L(1,χ_d)` + odd-`m` 2-adic `(m-1)/m`, exact `p-1=uv` divisor-sum identity (`≪ X`), `K=ℚ(√(N²+4))` norm/conjugation/counts, CRT prescription limit `Y ≲ log N`, `Theorem J2` (DHR `r⁵(log r)⁸`) | Class 2–3 / Diff 3–4 |
| **CANDIDATE / CITATION_GAP** | `Theorem PD-Effective` (`(H-EffBV)` explicit constants, discard route `25.0%-o(1)`), Chen 1978 `7.8342` (`25.53%`), BFI 1986 Thm 10 (`28.57%`), Wu 2004 (`29.27%`), `∑ R(N) ~ C X` (`C = ζ(2)ζ(3)/ζ(6)`), EH (`50.0%`) | Class 2–3 / Diff 4 |
| **BLOCKED / REFUTED** | Circle method `∑ |R_m(m²+1)|²` (`X³ log X` vs `X³`), smooth `p-1` divisors (`u+v=N`), higher-moment upper bounds, signed weights, truncation | Class 3 / Diff 3 |
| **OPEN (Terminal)** | Outcome A (`conjecture`: explicit `N > 10^9`, `survFactor N ≥ 10`) OR Outcome B (`noAdditionalZeros`: uniform quadratic-prime / parity-free theorem in `D = N² + 4`) | Class 1 / Diff 5 |
