# Project A109905 — Proof Dependency DAG (After Wave 18)

```mermaid
flowchart TD
    S["VERIFIED: ProofGen.A109905 (161 Lean 4 theorems, zero sorry, std axioms only)"]
    PA1["PROVED: Theorem PD-PZ (W5): 1/8 = 12.5% global"]
    PA2["PROVED: Theorem PD-1D-BV (W6-W9): 1/4 = 25.0% global!\nVERIFIED No-Go: moment_no_go_two_atom + delta=0 optimum (W18 A3)"]
    PA3["CANDIDATE / CITATION_GAP:\nTheorem PD-Effective (discard q1|n, q1|d -> 25.0%-o(1); (H-EffBV) constants open)\nChen 1978 (25.53%) | BFI 1986 Thm 10 (28.57%) | Wu 2004 (29.27%) | EH (50.0%)"]
    PA4["OPEN (Class 1 / Diff 5):\nUniform parity-free quadratic-prime theorem\nfor k(N-k)+1 in D = N^2+4"]

    PB_CORE["VERIFIED (Lean!): Brun Sieve + Exp/Stirling Envelopes\nbrun_weighted_multi_block_error_le, inv_prod_one_sub_le_exp_two_sum,\nbrun_exp_ratio_at_quarter_lt_one, brun_stirling_lower"]
    PB1["PROVED (Zero Black Box!): Theorem J2-Brun\ng_2(M;A) <= K r^{11} (log r)^{14} -> o(log N) gives K(log N)^11 (loglog N)^3"]
    PB2["PROVED (Cited DHR f_2(5)>0): Theorem J2\ng_2(M;A) <= K r^5 (log r)^8 -> K(log N)^5 (loglog N)^3"]
    PB3["VERIFIED (Lean!): no_zero_with_surv_half_lt_five (|S|>=5),\nprimorial_horn_one_bis (|Q_in|+|Q_ram|<=20 at 10^9),\neven_n_two_adic_count, Q_out_prime_ge_seven, conic_mod_prime_card"]
    PB4["OPEN (Class 1 / Diff 5):\nExplicit N > 10^9 (|S|>=5, |Q_in|+|Q_ram|<=20 at 10^9)\nwith Q_out subset {q>=7} covering S(N) beyond Y <= log N"]

    S --> PA1 --> PA2 --> PA3 --> PA4 --> OUTB["TERMINAL B: noAdditionalZeros"]
    S --> PB_CORE --> PB1 --> PB2 --> PB3 --> PB4 --> OUTA["TERMINAL A: conjecture"]
```

## Wave 18 Summary of Verified vs Open Obligations

| Tier | Item | Discovery / Diff |
|---|---|---|
| **VERIFIED (Lean 4, 161 theorems)** | All W1–W17 (157) **plus W18 (4)**: `survFactor_even_iff_four_dvd`, `no_zero_with_surv_half_lt_five`, `primorial_horn_one_bis`, `even_n_two_adic_count` | Class 2–3 / Diff 2–4 |
| **PROVED (prose + Lean backbones)** | CRT `survFactor n = N_n` (completing `5 ≤ |S(n)|`), primorial Horn I-bis `(3+o(1)) log N / loglog N` (`≤ 20` at `10⁹`), `δ = 0` optimality of `c₂(δ) = 4(1+δ)/(1-δ)`, `Theorem PD-1D-BV` (`25.0%`), `Theorem J2-Brun` (`r^{11}(log r)^{14}`), `𝔖(m²+1) ≍ 1/L(1,χ_d)` | Class 2–3 / Diff 3–4 |
| **CANDIDATE / CITATION_GAP** | `Theorem PD-Effective` (`(H-EffBV)` constants), Chen 1978 (`25.53%`), BFI 1986 Thm 10 (`28.57%`), Wu 2004 (`29.27%`), `∑ R(N) ~ C X` | Class 2–3 / Diff 4 |
| **BLOCKED / REFUTED** | Circle method `Q ~ X` (true cutoff `(log X)^B` misses `X³` by full `X/(log X)^{B-1}`), fix-`j` BV, smooth `p-1` divisors, higher-moment upper bounds | Class 3 / Diff 3 |
| **OPEN (Terminal)** | Outcome A (`conjecture`: explicit `N > 10⁹`) OR Outcome B (`noAdditionalZeros`: uniform quadratic-prime / parity-free theorem in `D = N² + 4`) | Class 1 / Diff 5 |
