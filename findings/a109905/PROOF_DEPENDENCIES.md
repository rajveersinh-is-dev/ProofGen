# Project A109905 — Proof Dependency DAG (After Wave 14)

```mermaid
flowchart TD
    S["VERIFIED: ProofGen.A109905 (136 Lean 4 theorems, zero sorry, std axioms only)"]
    PA1["PROVED: Theorem PD-PZ (W5): 1/8 = 12.5% global"]
    PA2["PROVED: Theorem PD-1D-BV (W6-W9): 1/4 = 25.0% global!\n(Sharp ceiling of ALL weighted PZ linear-form BV methods, W11 A3)"]
    PA3["CANDIDATE / CITATION_GAP:\nTheorem PD-Effective (chi4_pair_pos & chi8_quad_pos VERIFIED in Lean;\nT<q'<=X^{1/2} effective BV citation open)\nBFI 4/7 (28.57%) | Chen 1978 (25.5%) | Wu 2004 (29.27%) | EH (50.0%)"]
    PA4["OPEN (Class 1 / Diff 5):\nUniform parity-free quadratic-prime theorem\nfor k(N-k)+1 in D = N^2+4"]

    PB_CORE["VERIFIED (Lean!): Full Weighted Multi-Block Brun Sieve Core\nbrun_weighted_multi_block_error_le + single-block/esym/s0/rem/tau"]
    PB1["PROVED (Zero Black Box!): Theorem J2-Brun\ng_2(M;A) <= K r^{11} (log r)^{14} (all r>=2, uniform in A)"]
    PB2["PROVED (Cited DHR f_2(5)>0): Theorem J2\ng_2(M;A) <= K r^5 (log r)^8 (limit r^{beta_2+eps})"]
    PB3["VERIFIED + PROVED: Horn I-bis, Exact S(n), K-splitting,\nQ_in u Q_ram survivor corollary: Omega(N/((log N)^11 (loglog N)^14))\ncard_Icc_mod_eq_le, card_dvd_P_le_interval_bound, union_bound_covering_tradeoff"]
    PB4["OPEN (Class 1 / Diff 5):\nExplicit N > 10^9 with |Q_out| >> N^{1/5}/(log N)^{8/5}\ncovering S(N) against (log N)^{-2} entropy"]

    S --> PA1 --> PA2 --> PA3 --> PA4 --> OUTB["TERMINAL B: noAdditionalZeros"]
    S --> PB_CORE --> PB1 --> PB2 --> PB3 --> PB4 --> OUTA["TERMINAL A: conjecture"]
```

## Wave 14 Summary of Verified vs Open Obligations

| Tier | Item | Discovery / Diff |
|---|---|---|
| **VERIFIED (Lean 4, 136 theorems)** | All W1–W13 (130) **plus W14 (6)**: `brun_weighted_multi_block_error_le`, `card_Icc_mod_eq_le`, `union_bound_covering_tradeoff`, `chi4_pair_pos`, `chi8_quad_pos`, `card_dvd_P_le_interval_bound` | Class 2–3 / Diff 2–4 |
| **PROVED (prose + Lean backbones)** | `Theorem PD-1D-BV` (`25.0%` global, sharp BV+PZ ceiling), `Theorem J2-Brun` (`r^{11}(log r)^{14}`, zero black box), `Q_in ∪ Q_ram` survivor corollary (`Ω(N/((log N)^{11}(loglog N)^{14}))`), `Theorem J2` (cited DHR `r⁵(log r)⁸`), CRT entropy barrier, `L(s, χ₄), L(s, χ₈) > 0` for all `s > 0`, linear-value obstruction on structured families, `2·3^b·5^c` periodic immunity | Class 2–3 / Diff 3–4 |
| **CANDIDATE / CITATION_GAP** | `Theorem PD-Effective` (`T < q' ≤ X^{1/2}` effective zero-density BV citation), BFI `θ = 4/7 → 28.57%` (varying `r_d` & `a,b`-uniformity), Chen 1978 `7.8342 C₂` (`25.5%`), Maynard 2020, Wu 2004 (`29.27%`), EH (`50.0%`) | Class 2–3 / Diff 4 |
| **OPEN (Terminal)** | Outcome A (`conjecture`: explicit `N > 10^9` composite covering) OR Outcome B (`noAdditionalZeros`: uniform quadratic-prime / parity-free theorem in `D = N² + 4`) | Class 1 / Diff 5 |
