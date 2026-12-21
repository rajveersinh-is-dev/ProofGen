# Project A109905 — Proof Dependency DAG (After Wave 15)

```mermaid
flowchart TD
    S["VERIFIED: ProofGen.A109905 (144 Lean 4 theorems, zero sorry, std axioms only)"]
    PA1["PROVED: Theorem PD-PZ (W5): 1/8 = 12.5% global"]
    PA2["PROVED: Theorem PD-1D-BV (W6-W9): 1/4 = 25.0% global!\n(Sharp ceiling of ALL weighted PZ linear-form BV methods, W11 A3)"]
    PA3["CANDIDATE / CITATION_GAP:\nTheorem PD-Effective (chi4/chi8 partial sums VERIFIED in Lean;\nexplicit DH + log-free zero-density BV constants open)\nBFI 4/7 (28.57%) | Chen 1978 (25.5%) | Wu 2004 (29.27%) | EH (50.0%)"]
    PA4["OPEN (Class 1 / Diff 5):\nUniform parity-free quadratic-prime theorem\nfor k(N-k)+1 in D = N^2+4"]

    PB_CORE["VERIFIED (Lean!): Weighted Multi-Block Brun + Exp Envelope\nbrun_weighted_multi_block_error_le, inv_one_sub_le_exp_two_mul,\ninv_prod_one_sub_le_exp_two_sum, brun_exp_ratio_at_quarter_lt_one"]
    PB1["PROVED (Zero Black Box!): Theorem J2-Brun\ng_2(M;A) <= K r^{11} (log r)^{14} (11+1+2=14, all r>=2, uniform in A)"]
    PB2["PROVED (Cited DHR f_2(5)>0): Theorem J2\ng_2(M;A) <= K r^5 (log r)^8 (limit r^{beta_2+eps})"]
    PB3["VERIFIED + PROVED: conic_mod_prime_card, Q_out_prime_ge_seven,\nsurvivors_ge_div_of_window_cover, CRT prescription limit Y <= log N\n(>= cN/(loglog N)^2 survivors), K=Q(sqrt(N^2+4)) h(D)={1,2,8,12}"]
    PB4["OPEN (Class 1 / Diff 5):\nExplicit N > 10^9 with |Q_out| >> N^{1/5}/(log N)^{8/5} (q>=7)\ncovering S(N) beyond Y <= log N CRT prescription"]

    S --> PA1 --> PA2 --> PA3 --> PA4 --> OUTB["TERMINAL B: noAdditionalZeros"]
    S --> PB_CORE --> PB1 --> PB2 --> PB3 --> PB4 --> OUTA["TERMINAL A: conjecture"]
```

## Wave 15 Summary of Verified vs Open Obligations

| Tier | Item | Discovery / Diff |
|---|---|---|
| **VERIFIED (Lean 4, 144 theorems)** | All W1–W14 (136) **plus W15 (8)**: `conic_mod_prime_card`, `survivors_ge_div_of_window_cover`, `Q_out_prime_ge_seven`, `inv_one_sub_le_exp_two_mul`, `inv_prod_one_sub_le_exp_two_sum`, `brun_exp_ratio_at_quarter_lt_one`, `chi4_partial_sum_pos`, `chi8_partial_sum_pos` | Class 2–3 / Diff 2–4 |
| **PROVED (prose + Lean backbones)** | `Theorem PD-1D-BV` (`25.0%` global), `Theorem J2-Brun` (`r^{11}(log r)^{14}`, `11+1+2=14`), `Q_in ∪ Q_ram` survivor corollary, CRT conic freedom `A(q)=⌊(q-1)/4⌋` & prescription limit `Y ≲ log N`, `K=ℚ(√(N²+4))` genus/norm/recurrence, `Theorem J2` (DHR `r⁵(log r)⁸`), `2·3^b·5^c` periodic immunity | Class 2–3 / Diff 3–4 |
| **CANDIDATE / CITATION_GAP** | `Theorem PD-Effective` (explicit Deuring–Heilbronn + log-free zero-density BV constants), BFI `θ = 4/7 → 28.57%`, Chen 1978 (`25.5%`), Maynard 2020, Wu 2004 (`29.27%`), EH (`50.0%`) | Class 2–3 / Diff 4 |
| **OPEN (Terminal)** | Outcome A (`conjecture`: explicit `N > 10^9` composite covering) OR Outcome B (`noAdditionalZeros`: uniform quadratic-prime / parity-free theorem in `D = N² + 4`) | Class 1 / Diff 5 |
