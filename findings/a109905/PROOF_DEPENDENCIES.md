# Project A109905 — Proof Dependency DAG (After Wave 21)

```mermaid
flowchart TD
    S["VERIFIED: ProofGen.A109905 (174 Lean 4 theorems; module 6191 jobs / full-repo W20 19444 jobs exit 0)"]
    PA1["PROVED: Theorem PD-PZ (W5): 1/8 = 12.5% global"]
    PA2["PROVED: Theorem PD-1D-BV (W6-W9): 1/4 = 25.0% global!\nVERIFIED No-Go: moment_no_go_two_atom + delta=0 optimum"]
    PA3["CANDIDATE / CITATION_GAP:\nTheorem PD-Effective (discard q1|n, q1|d -> 25.0%-o(1); (H-EffBV) open)\nChen 1978 (25.53%) | BFI 1986 Thm 10 (28.57%) | Wu 2004 (29.27%) | EH (50.0%)"]
    PA4["OPEN (Class 1 / Diff 5):\nUniform-in-N 1-variable prime theorem for -k^2+Nk+1\n(FI / HB / Maynard 2020 / Merikoski: DOES_NOT_APPLY)"]

    PB_CORE["VERIFIED (Lean!): Brun Sieve + Unified Block Error Envelope\nbrun_weighted_multi_block_error_le, brun_block_error_envelope,\nbrun_block_ratio_lt_one_at_quarter, inv_prod_one_sub_le_exp_two_sum,\nbrun_exp_ratio_at_quarter_lt_one, brun_stirling_lower"]
    PB1["PROVED (Zero Black Box!): Theorem J2-Brun\ng_2(M;A) <= K r^{11} (log r)^{14} -> K(log N)^11 (loglog N)^3"]
    PB2["PROVED (Cited DHR f_2(5)>0): Theorem J2\ng_2(M;A) <= K r^5 (log r)^8 -> K(log N)^5 (loglog N)^3"]
    PB3["VERIFIED (Lean!): no_zero_with_card_S_lt_twelve (12<=|S(N)|!)\nprimorial_horn_one_bis, two_mul_three_pow_odd_ram_five/seventy_three,\nQ_out_prime_ge_seven, conic_mod_prime_card"]
    PB4["OPEN (Class 1 / Diff 5):\nExplicit N > 10^9 (|S|>=12, |Q_in|+|Q_ram|<=20 at 10^9)\nwith Q_out subset {q>=7} covering S(N) beyond Y <= log N"]

    S --> PA1 --> PA2 --> PA3 --> PA4 --> OUTB["TERMINAL B: noAdditionalZeros"]
    S --> PB_CORE --> PB1 --> PB2 --> PB3 --> PB4 --> OUTA["TERMINAL A: conjecture"]
```

## Wave 21 Summary of Verified vs Open Obligations

| Tier | Item | Discovery / Diff |
|---|---|---|
| **VERIFIED (Lean 4, 174 theorems)** | All W1–W20 (169) **plus W21 (5)**: `brun_block_error_envelope`, `brun_block_ratio_lt_one_at_quarter`, `N_surv_dvd_factor_bounds_twentythree`, `no_zero_with_survFactor_le_twentythree`, `no_zero_with_card_S_lt_twelve` | Class 2 / Diff 3–4 |
| **PROVED (prose + Lean backbones)** | Cyclotomic/Zsigmondy `|Q_ram(2·p^{2t+1})| ≥ τ(2t+1)`, `ω_N` fundamental in `O_N = ℤ[ω_N]` (`Cl⁺=Cl`, `rk₂ ≤ ω(D_N)-1`), `Q_in < √Q_out < Q_ram` per-prime covering order, Cross-family margin (`P_r#`: `0.2081/(log N loglog N)` beats `2·3^b·5^c` for `N ≳ 4,860`), `Theorem PD-1D-BV` (`25.0%`), `Theorem J2-Brun` (`r^{11}(log r)^{14}`), `𝔖(m²+1) ≍ 1/L(1,χ_d)` | Class 2–3 / Diff 3–4 |
| **CANDIDATE / CITATION_GAP** | `Theorem PD-Effective` (`(H-EffBV)` constants), Chen 1978 (`25.53%`: level `1/2-ε` ok, constant transfer gap), BFI 1986 Thm 10 (`28.57%`: `|a|`-uniformity gap), Wu 2004 (`29.27%`), `∑ R(N) ~ C X` | Class 2–3 / Diff 4 |
| **BLOCKED / DOES_NOT_APPLY** | FI (`x²+y⁴`), HB (`x³+2y³`), Maynard 2020, Merikoski, circle method `Q~X`/`Q=(log X)^B`, fix-`j` BV, smooth `p-1` divisors, higher-moment upper bounds | Class 3 / Diff 3 |
| **OPEN (Terminal)** | Outcome A (`conjecture`: explicit `N > 10⁹`) OR Outcome B (`noAdditionalZeros`: uniform-in-`N` quadratic-prime theorem in `D = N² + 4`) | Class 1 / Diff 5 |
