# Project A109905 — Proof Dependency DAG (After Wave 13)

```mermaid
flowchart TD
    S["VERIFIED: ProofGen.A109905 (130 Lean 4 theorems, zero sorry, std axioms only)"]
    PA1["PROVED: Theorem PD-PZ (W5): 1/8 = 12.5% global"]
    PA2["PROVED: Theorem PD-1D-BV (W6-W9): 1/4 = 25.0% global!\n(Sharp ceiling of ALL weighted PZ linear-form BV methods, W11 A3)"]
    PA3["CANDIDATE / CITATION_GAP:\nTheorem PD-Effective (Page + L(s,chi_8)>0 proved; T<q'<=X^{1/2} open)\nChen 1978 (25.5%) | Wu 2004 BFI (29.27%) | EH (50.0%)"]
    PA4["OPEN (Class 1 / Diff 5):\nUniform parity-free quadratic-prime theorem\nfor k(N-k)+1 in D = N^2+4"]

    PB_CORE["VERIFIED (Lean!): Brun Combinatorial Sieve Core\nbrun_binom_alternating_sum/le, brun_single_block_mobius_nonneg,\nbrun_multi_block_mobius_le, brun_weighted_single_block_bounds,\nbrun_esym_le_pow_div_fact, brun_s0_bound_rational(_b3),\ninterval_block_rem_abs_le, tau_eq_two_pow_card_primeFactors_of_squarefree"]
    PB1["PROVED (Zero Black Box!): Theorem J2-Brun\ng_2(M;A) <= K r^{11} (log r)^{14} (all r>=2, uniform in A)"]
    PB2["PROVED (Cited DHR f_2(5)>0): Theorem J2\ng_2(M;A) <= K r^5 (log r)^8 (limit r^{beta_2+eps})"]
    PB3["VERIFIED + PROVED: Horn I-bis, Exact S(n), K-splitting,\nCRT Entropy Barrier prod_{q<=N/2}(1-2/q) ~ (log N)^{-2}"]
    PB4["OPEN (Class 1 / Diff 5):\nExplicit N > 10^9 with |Q_out| >> N^{1/5}/(log N)^{8/5}\ncovering S(N) against (log N)^{-2} entropy"]

    S --> PA1 --> PA2 --> PA3 --> PA4 --> OUTB["TERMINAL B: noAdditionalZeros"]
    S --> PB_CORE --> PB1 --> PB2 --> PB3 --> PB4 --> OUTA["TERMINAL A: conjecture"]
```

## Wave 13 Summary of Verified vs Open Obligations

| Tier | Item | Discovery / Diff |
|---|---|---|
| **VERIFIED (Lean 4, 130 theorems)** | Exact `109905.lean` statement, Theorem C, Horn I & I-bis, `Q_in ⊔ Q_ram ⊔ Q_out`, `S(n)` symmetry & zeros `{1,2,3,6}`, `K`-splitting, `bonferroni`/`paley_zygmund`, `linear_form_elim`, `gcd_linear_form_elim`, `pair_density_E_lt_nat`, `selberg_bernoulli_factor_le`, `phi_mul_ge_mul_phi`, `brun_multi_block_mobius_le`, `brun_weighted_single_block_bounds`, `brun_esym_le_pow_div_fact`, `brun_s0_bound_rational(_b3)`, `interval_block_rem_abs_le`, `effective_omission_cost_le_two` | Class 2–3 / Diff 2–4 |
| **PROVED (prose + Lean backbones)** | `Theorem PD-1D-BV` (`25.0%` global, sharp BV+PZ ceiling), `Theorem J2-Brun` (`r^{11}(log r)^{14}`, zero black box incl. small-`r` `2·3^{r₀}/c(r₀)`), `Theorem J2` (cited DHR `r⁵(log r)⁸`), CRT entropy barrier, `L(s, χ₄) > 0, L(s, χ₈) > 0` for all `s > 0`, linear-value obstruction on structured families, `2·3^b·5^c` periodic immunity | Class 2–3 / Diff 3–4 |
| **CANDIDATE / CITATION_GAP** | `Theorem PD-Effective` (needs explicit zero-density BV for `T < q' ≤ X^{1/2}`), Chen 1978 `7.8342 C₂` (`25.5%`), Wu 2004 BFI (`29.27%`), EH (`50.0%`) | Class 2–3 / Diff 4 |
| **OPEN (Terminal)** | Outcome A (`conjecture`: explicit `N > 10^9` composite covering) OR Outcome B (`noAdditionalZeros`: uniform quadratic-prime / parity-free theorem in `D = N² + 4`) | Class 1 / Diff 5 |
