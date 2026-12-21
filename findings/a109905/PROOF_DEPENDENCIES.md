# Project A109905 — Proof Dependency DAG

```mermaid
flowchart TD
    S["VERIFIED: Statement.lean (101 theorems total)"]
    PE["VERIFIED: PrimeExistence.lean\none_sub_two_div_eq, pair_density_E_lt_nat,\nlinear_form_elim, gcd_linear_form_elim, paley_zygmund"]
    D["VERIFIED: Divisibility.lean\nsurv_half_card_eq, surv_zero_small, neg_recip_of_dvd_P"]
    COV["VERIFIED: Covering.lean\nHorn I + I-bis, sum_legendreSym, odd_n_g2_shift_iff"]
    S --> D --> PE
    D --> COV

    subgraph PA["Programme A: Prime-Forcing (Target: noAdditionalZeros)"]
        PA1["PROVED: Theorem PD-PZ (W5): 1/8 = 12.5% global"]
        PA2["PROVED: Theorem PD-1D-BV (W6-W8): 1/4 = 25.0% global!"]
        PA3["CANDIDATE (W8 A2): Pan/Chen 28.1%, Wu BFI 29.27%"]
        PA4["OPEN (W8 A4): Conditional resolution map\n(GRH / EH / uniform Bateman-Horn)"]
        PA1 --> PA2 --> PA3 --> PA4
    end

    subgraph PB["Programme B: Interval Covering (Target: conjecture)"]
        PB1["PROVED (cited f_2(5)>0): Theorem J2\ng_2(M;A) <= K r^5 (log r)^8"]
        PB2["OPEN (W8 A3): Self-contained Brun COMBINATORIAL\nsieve bound g_2(M;A) << r^{C_0}(log r)^{D_0}"]
        PB3["VERIFIED + PROVED: Horn I-bis + Exact S(n)\n|Q_out| >> N^{1/5}/(log N)^{8/5}, |S(n)| >> n/(loglog n)^2"]
        PB4["PROVED: Q(sqrt(N^2+4)) splitting & valuation\nv_q = (1+chi_D(q))v_q((N-1)!) + O(log_q(N^2/4))"]
        PB5["OPEN: Explicit N > 10^9 + Lean certificate"]
        PB1 --> PB3 --> PB4 --> PB5
        PB2 --> PB1
    end

    PE --> PA1
    PE --> PA2
    COV --> PB1
    COV --> PB3
    D --> PB3
    PA4 --> OUTB["TERMINAL B: noAdditionalZeros"]
    PB5 --> OUTA["TERMINAL A: conjecture"]
```

## Wave 8 Active Unresolved Obligations

| Node | Exact Statement | Owner |
|---|---|---|
| **PA2** | Final error-free writeup of **Theorem PD-1D-BV** (`ρ(q)=1/(q-1)`, `Y=k₁X`, `A=28`) | W8 Agent 1 |
| **PA3** | Strict BFI `a₀` uniformity audit & Pan/Chen BV-only status (`25.0% → 28.1%–29.27%`) | W8 Agent 2 |
| **PB2** | Self-contained **Brun combinatorial sieve** bound `g₂(M; A) ≪ r^{C₀}(log r)^{D₀}` (fixed `s₀`, valid `r → ∞`) | W8 Agent 3 |
| **PA4** | Conditional resolution map (`GRH`, `EH`, `Cramér`, uniform Dickson / Bateman–Horn, `K`-unit) | W8 Agent 4 |
| **LEAN** | `surv_nonempty_of_four_dvd`, `legendre_split_of_dvd_P`, `a_zero_of_all_prime_dvd_lt`, `P_six_mul_four_mul_le`, `even_n_g2_eq` | W8 Agent 5 |
