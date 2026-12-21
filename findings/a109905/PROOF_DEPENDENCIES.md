# Project A109905 — Proof Dependency DAG (After Wave 25)

```mermaid
flowchart TD
    S["VERIFIED: ProofGen.A109905 (189 Lean 4 theorems; module 6191 jobs, 0 long-line warnings)"]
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

## Wave 25 Summary of Verified vs Open Obligations

| Tier | Item | Discovery / Diff |
|---|---|---|
| **VERIFIED (Lean 4, 189 theorems)** | All W1–W24 (184) **plus W25 (5)**: `brun_s0_upper_bound_quarter`, `survFactor_le_half_of_even`, `survFactor_le_third_of_three_dvd`, `no_zero_ge_fortynine`, `no_zero_even_ge_fiftyeight` | Class 2–3 / Diff 3 |
| **PROVED (zero black box!)** | **Uniform-in-`N` `P_6` inside `S(N)`** (2-piece Brun–Richert `s=22, α=0.50, D=N/(log N)^4 ⇒ om=6.98138 < 7` at `c=1.05, η=0.01`; W25 A2 indep. `6.9871 < 7`; `ρ_N(p²)` closed; `≫ N/(log N)²` survivors hit `(1-o(1))` by `Q_out ∩ [N^{1/22}, N/2]`), `|S(n)|=0 ⇒ n` squarefree, `q > N-3` uniqueness, `Theorem PD-1D-BV` (`25.0%`), `Theorem J2-Brun` (`r^{11}(log r)^{14}`) | **Class 2 / Diff 4** |
| **CANDIDATE / CITATION_GAP** | Zero-black-box `P_5` (W26 test!), `Theorem PD-Effective` (`(H-EffBV)` constants), Chen 1978 (`25.53%`), BFI 1986 Thm 10 (`28.57%`), Wu 2004 (`29.27%`), `∑ R(N) ~ C X` | Class 2 / Diff 4 |
| **BLOCKED / DOES_NOT_APPLY** | FI (`x²+y⁴`), HB (`x³+2y³`), Maynard 2020, Merikoski, circle method `Q~X`/`Q=(log X)^B`, fix-`j` BV, smooth `p-1` divisors, higher-moment upper bounds | Class 3 / Diff 3 |
| **OPEN (Terminal)** | Outcome A (`conjecture`: explicit `N > 10⁹`) OR Outcome B (`noAdditionalZeros`: uniform-in-`N` quadratic-prime theorem in `D = N² + 4`) | Class 1 / Diff 5 |
