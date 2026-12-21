# Project A109905 — Proof Dependency DAG (After Wave 28)

```mermaid
flowchart TD
    S["VERIFIED: ProofGen.A109905 (201 Lean 4 theorems; full-repo 19444 jobs exit 0, module 6191 jobs)"]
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

## Wave 28 Summary of Verified vs Open Obligations

| Tier | Item | Discovery / Diff |
|---|---|---|
| **VERIFIED (Lean 4, 201 theorems)** | All W1–W27 (197) **plus W28 (4)**: `gcd_P_add_one_dvd`, `odd_P_of_even_coprime`, `gcd_P_six_mul_step_dvd`, `P_six_mul_mid_eq` (full-repo `lake build`: `19444 jobs`, exit 0!) | Class 2 / Diff 3 |
| **PROVED (zero black box!)** | **`Theorem P6-Brun-Richert`** (`≥ c N/(log N)²` distinct `N^{1/22}`-rough `P_6` in `S(N)`), **`Theorem PD-1D-BV` in every fixed `n ≡ r (mod M)` (`≥ 25.0%`)**, `6∣N` distance-`6r` prime-repetition graph (`r=1`: only `q ∣ 9t²-8`, `≤ 44` large exceptional primes for `q ≥ N^{1/22}`, no union-bound gain), **no-go** for combining `PD-1D-BV + P_6` to beat `3/4` zero density, localized `∑_{q ∈ Q_out ∩ [z, N/2]} 1/q ≫ 1/(log N)²`, `ϖ_id,min(σ) = 2 log(σ+1) + 2` (plain Richert + Brun `P_5` no-go), bipartite graph no-go, `Theorem J2-Brun` (`r^{11}(log r)^{14}`) | **Class 2 / Diff 4** |
| **HEURISTIC (not proof)** | Primorial `(loglog N)²` CRT cancellation ⇒ `λ ~ c N/(log N · L(1, χ_{N²+4}))`, `Pr(a(N)=0) ≲ exp(-c' N/(log N)²)` (favors Outcome B strongly) | Class 3 / Diff 3 |
| **CANDIDATE / CITATION_GAP** | Uniform-in-`N` `P_5` (DHR `κ=2` DDE exact, table values unverified; `σ < e²-1`), `Theorem PD-Effective` (`(H-EffBV)` constants), Chen 1978 (`25.53%`), BFI 1986 Thm 10 (`28.57%`), Wu 2004 (`29.27%`), `∑ R(N) ~ C X` | Class 2 / Diff 4 |
| **BLOCKED / DOES_NOT_APPLY** | FI (`x²+y⁴`), HB (`x³+2y³`), Maynard 2020, Merikoski, circle method `Q~X`/`Q=(log X)^B`, fix-`j` BV, smooth `p-1` divisors, higher-moment upper bounds | Class 3 / Diff 3 |
| **OPEN (Terminal)** | Outcome A (`conjecture`: explicit `N > 10⁹`) OR Outcome B (`noAdditionalZeros`: uniform-in-`N` quadratic-prime theorem in `D = N² + 4`) | Class 1 / Diff 5 |
