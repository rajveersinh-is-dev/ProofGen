# Project A109905 — Proof Dependency DAG

```mermaid
flowchart TD
    S["VERIFIED: ProofGen.A109905 (106 Lean theorems, std axioms only)"]
    PA1["PROVED: Theorem PD-PZ (W5): 1/8 = 12.5% global"]
    PA2["PROVED: Theorem PD-1D-BV (W6-W8): 1/4 = 25.0% global!"]
    PA3["CANDIDATE: Pan/Chen BV-only 25.5%-28.1%"]
    PA4["CITATION_GAP: Wu 2004 BFI 29.27% | EH: 50.0%"]
    PA5["OPEN: Uniform Bateman-Horn / parity barrier"]
    PB1["PROVED (self-contained): Brun comb. g_2 << r^{11}(log r)^{14}"]
    PB2["PROVED (cited DHR f_2(5)>0): Theorem J2 g_2 << r^5(log r)^8"]
    PB3["VERIFIED + PROVED: Horn I-bis + Exact S(n) + K-splitting"]
    PB4["OPEN (W9 A4): Cyclotomic/Baker/smoothness invariants"]
    PB5["OPEN: Explicit N > 10^9 + Lean certificate"]

    S --> PA1 --> PA2 --> PA3 --> PA4 --> PA5 --> OUTB["TERMINAL B: noAdditionalZeros"]
    S --> PB1 --> PB2 --> PB3 --> PB4 --> PB5 --> OUTA["TERMINAL A: conjecture"]
```

## Wave 9 Active Unresolved Obligations

| Node | Exact Statement | Owner |
|---|---|---|
| **PB1** | Final line-by-line audit of self-contained Brun combinatorial sieve `g₂(M; A) ≪ r^{11}(log r)^{14}` (`p ∈ [C₁, z)`, `b=2, δ=0.25`) | W9 Agent 1 |
| **PA3** | Explicit 1-step Buchstab upper bound on `p ≡ 1 (mod k₁), (ap+b)/c` using BV only (`4 → < 4`?) | W9 Agent 2 |
| **PA2** | Self-contained proof of `∑_{d≤D} 9^{ω(d)}/φ(d) ≪ (log D)^9`, `E[S_p]²/E[g_p] → 1`, and exact `C_r` tail convergence | W9 Agent 3 |
| **PB4** | Smoothness of `∏ P_N(k)`, Baker/Thue–Mahler constraints on `N²+4 = 4P_N(k)+(N-2k)²`, and global synthesis | W9 Agent 4 |
| **LEAN** | `surv_nonempty_of_prime_ge_five`, `dvd_P_two_eq`, `a_pos_of_six_mul_prime`, `surv_card_mod_two_mul` | W9 Agent 5 |
