# Project A109905 — Proof Dependency DAG (After Wave 38p)

```mermaid
flowchart TD
    S["VERIFIED: ProofGen.A109905 (240 Lean 4 theorems; module 6193 jobs, 0 warnings beyond header style)"]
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

## Wave 38p Summary of Verified vs Open Obligations

| Tier | Item | Discovery / Diff |
|---|---|---|
| **VERIFIED (Lean 4, 240 theorems)** | All W1–W37p (236) **plus W38p (4)**: `exists_dvd_sq_add_four_iff_mod_four_ne_three`, `vieta_roots_mod_prime`, `five_dvd_P_thirty_mul_iff`, `eleven_dvd_P_iff_of_Q_out` | Class 2 / Diff 3 |
| **CANDIDATE (16-digit zero-table adjoint!)** | **DHR `κ=2` `P_5` inside `S(N)`** (`DHR_K2_P5_CERT.md`): exact `q₂(s)=s³-6s²+9s-8/3` + `Q₀(s)` independently solve **`α₂=5.357727445594462, β₂=4.266450284148642`** (`R_G=-3.8e-27, R_H=-1.0e-25`); `(8.5,1.4) ⇒ 5.0652494 < 6` (`I_dhr/I_ideal ≈ 1.1697 < 1.20`); `(5.5,1.95) ⇒ 5.81693105 < 6` (`z=N^{2/11}`); `0.06525` from `P_4` (`CITATION_GAP` pending interval Jacobian + uniform Buchstab proof) | **Class 2 / Diff 4** |
| **PROVED (zero black box!)** | **`Theorem P6-Brun-Richert`**, **`Theorem PD-1D-BV` in every fixed progression (`≥ 25.0%`)**, small-prime `Q_out` classification (`q ∈ {7,11,13,17,19}`, `30m` CRT `1156/5929`), `max{n : survFactor n ≤ B} = Θ(B(loglog B)²)` (`max_31 = 420`), `E_{HL}(X)` thin-sequence barrier (even GRH `X^{1/2+ε} ≫ √X`), divisor-pair sumset, Ford (2008) no-go, CRT-kills-`κ=1`, `PD-1D-BV + P_6` no-go, `Theorem J2-Brun` | **Class 2 / Diff 4** |
| **HEURISTIC (not proof)** | Primorial `(loglog N)²` CRT cancellation ⇒ `λ ~ c N/(log N · L(1, χ_{N²+4}))`, `Pr(a(N)=0) ≲ exp(-c' N/(log N)²)` (favors Outcome B strongly) | Class 3 / Diff 3 |
| **CANDIDATE / CITATION_GAP** | Uniform-in-`N` `P_5` (DHR `κ=2` DDE exact, table values unverified; `σ < e²-1`), `Theorem PD-Effective` (`(H-EffBV)` constants), Chen 1978 (`25.53%`), BFI 1986 Thm 10 (`28.57%`), Wu 2004 (`29.27%`), `∑ R(N) ~ C X` | Class 2 / Diff 4 |
| **BLOCKED / DOES_NOT_APPLY** | FI (`x²+y⁴`), HB (`x³+2y³`), Maynard 2020, Merikoski, circle method `Q~X`/`Q=(log X)^B`, fix-`j` BV, smooth `p-1` divisors, higher-moment upper bounds | Class 3 / Diff 3 |
| **OPEN (Terminal)** | Outcome A (`conjecture`: explicit `N > 10⁹`) OR Outcome B (`noAdditionalZeros`: uniform-in-`N` quadratic-prime theorem in `D = N² + 4`) | Class 1 / Diff 5 |
