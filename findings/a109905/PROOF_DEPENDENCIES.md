# Project A109905 — Proof Dependency DAG (After Wave 16)

```mermaid
flowchart TD
    S["VERIFIED: ProofGen.A109905 (151 Lean 4 theorems, zero sorry, std axioms only)"]
    PA1["PROVED: Theorem PD-PZ (W5): 1/8 = 12.5% global"]
    PA2["PROVED: Theorem PD-1D-BV (W6-W9): 1/4 = 25.0% global!\nVERIFIED No-Go: moment_no_go_two_atom kills ALL higher moments"]
    PA3["CANDIDATE / CITATION_GAP:\nTheorem PD-Effective (chi4/chi8 VERIFIED; explicit DH/BV open)\nChen switching (25.53%) | BFI 4/7 (28.57%) | Wu 2004 (29.27%) | EH (50.0%)"]
    PA4["OPEN (Class 1 / Diff 5):\nUniform parity-free quadratic-prime theorem\nfor k(N-k)+1 in D = N^2+4"]

    PB_CORE["VERIFIED (Lean!): Brun Sieve + Exp/Stirling Envelopes\nbrun_weighted_multi_block_error_le, inv_prod_one_sub_le_exp_two_sum,\nbrun_exp_ratio_at_quarter_lt_one, brun_stirling_lower"]
    PB1["PROVED (Zero Black Box!): Theorem J2-Brun\ng_2(M;A) <= K r^{11} (log r)^{14} (11+1+2=14, all r>=2, uniform in A)"]
    PB2["PROVED (Cited DHR f_2(5)>0): Theorem J2\ng_2(M;A) <= K r^5 (log r)^8 (limit r^{beta_2+eps})"]
    PB3["VERIFIED + PROVED: conic_mod_prime_card, Q_out_prime_ge_seven,\nsurvivors_ge_div_of_window_cover, survFactor_le_nine_imp_le_ninety (n<=90),\nquadNorm_one/step/b_recurrence_and_gcd, CRT limit Y <= log N"]
    PB4["OPEN (Class 1 / Diff 5):\nExplicit N > 10^9 (survFactor>=10, |S|>=5) with |Q_out| >> N^{1/5}/(log N)^{8/5}\n(q>=7) covering S(N) beyond Y <= log N CRT prescription"]

    S --> PA1 --> PA2 --> PA3 --> PA4 --> OUTB["TERMINAL B: noAdditionalZeros"]
    S --> PB_CORE --> PB1 --> PB2 --> PB3 --> PB4 --> OUTA["TERMINAL A: conjecture"]
```

## Wave 16 Summary of Verified vs Open Obligations

| Tier | Item | Discovery / Diff |
|---|---|---|
| **VERIFIED (Lean 4, 151 theorems)** | All W1–W15 (144) **plus W16 (7)**: `brun_stirling_lower`, `moment_no_go_two_atom`, `quadNorm_one`, `quadNorm_step`, `quadNorm_b_recurrence_and_gcd`, `N_surv_dvd_factor_bounds`, `survFactor_le_nine_imp_le_ninety` | Class 2–3 / Diff 2–4 |
| **PROVED (prose + Lean backbones)** | `Theorem PD-1D-BV` (`25.0%` global + Higher-Moment No-Go), `Theorem J2-Brun` (`r^{11}(log r)^{14}`), `survFactor ≤ 9` exact 31-element classification (`|S(N)| ≥ 5` for any new zero), `K = ℚ(√(N²+4))` norm/conjugation/counts (`min |b_m| ≥ 2` for `q < N`), CRT conic freedom & prescription limit `Y ≲ log N`, `Theorem J2` (DHR `r⁵(log r)⁸`), `2·3^b·5^c` periodic immunity | Class 2–3 / Diff 3–4 |
| **CANDIDATE / CITATION_GAP** | `Theorem PD-Effective` (explicit DH + log-free zero-density BV constants), Chen switching (`25.53%`, `(a,b,c)`-uniformity), BFI `θ = 4/7 → 28.57%`, Maynard 2020, Wu 2004 (`29.27%`), EH (`50.0%`) | Class 2–3 / Diff 4 |
| **OPEN (Terminal)** | Outcome A (`conjecture`: explicit `N > 10^9`, `survFactor N ≥ 10`) OR Outcome B (`noAdditionalZeros`: uniform quadratic-prime / parity-free theorem in `D = N² + 4`) | Class 1 / Diff 5 |
