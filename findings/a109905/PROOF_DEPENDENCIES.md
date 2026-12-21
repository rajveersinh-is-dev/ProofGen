# Project A109905 — Proof Dependency DAG

```mermaid
flowchart TD
    S["VERIFIED: Statement.lean\nExact OeisA109905.a, conjecture, noAdditionalZeros"]
    B["VERIFIED: BasicLemmas.lean\nzero/pos iff, bounds, a_1..a_54, n^2+4 non-square,\nBezout, linear-sub discriminant, shift/pairing"]
    D["VERIFIED: Divisibility.lean\nParity, mod-3, 6|n, p|n => k^2==1, ZMod p QR iff,\nsurvivor char & surv_half_card_eq"]
    C["VERIFIED: Congruences.lean\nmod 36/72, exact 2/4/8-adic, 2*3^b suite,\nTheorem C: no_finite_covering / no_finite_covering_six_mul"]
    PE["VERIFIED: PrimeExistence.lean\nk=1..5, shifted-prime iff, bonferroni, paley_zygmund,\nlinear_form_elim, gcd_linear_form_elim, totient_primorial_mul_split"]
    COV["VERIFIED: Covering.lean\nexists_dvd_P_iff_legendreSym, lcm_covering_primes_gt,\nsum_legendreSym, Horn I + I-bis, S_two_class_density_le, odd_n_g2_shift_iff"]

    S --> B --> D
    D --> C
    D --> PE
    D --> COV

    subgraph PA["Programme A: Prime-Forcing (Target: noAdditionalZeros)"]
        PA1["PROVED: Theorem PD-PZ (W5)\nAll k: 8.844%, 6|k: 11.431%, P_r#|k: 1/8 = 12.5% global"]
        PA2["PROVED: Theorem PD-1D-BV (W6)\n1D Selberg + BV (4*S) => 1/4 = 25.0% global!"]
        PA3["OPEN (W7 A2): Chen/Pan/Fouvry-Grupp/Wu\n4 -> 3.416 => 25% -> 29.27%?"]
        PA4["OPEN: Bridge parity/Chowla barrier to 1 - o(1) & all n > 54"]
        PA1 --> PA2 --> PA3 --> PA4
    end

    subgraph PB["Programme B: Interval Covering (Target: conjecture)"]
        PB1["PROVED (cited f_2(5)>0): Theorem J2\ng_2(M;A) <= K r^5 (log r)^8 => |Q| >> N^{1/5}/(log N)^{8/5}"]
        PB2["VERIFIED (Lean) + PROVED: Horn I & Horn I-bis\n2^{|Q_in|}5^{|Q_ram|} <= N(N^2+4) => |Q_out| >> N^{1/5}/(log N)^{8/5}"]
        PB3["OPEN (W7 A3): Self-contained large-s elementary f_2(s)>=1/2\n(monotone increasing f_2 -> 1; no DHR black box)"]
        PB4["VERIFIED + PROVED: Exact Survivor Theorem\n|S(n)| = (N_n-1+1_{4|n})/2, zeros={1,2,3,6}, >> n/(loglog n)^2"]
        PB5["OPEN (W7 A4): Z[i] / negative-reciprocal valuations /\ncross-zero structural invariants"]
        PB6["OPEN: Explicit N > 10^9 + Lean certificate"]
        PB1 --> PB2 --> PB4 --> PB5 --> PB6
        PB3 --> PB1
    end

    PE --> PA1
    PE --> PA2
    COV --> PB1
    COV --> PB2
    D --> PB4
    PA4 --> OUTB["TERMINAL B: noAdditionalZeros"]
    PB6 --> OUTA["TERMINAL A: conjecture"]
```

## Wave 7 Active Unresolved Obligations

| Node | Exact Statement | Established Premises | Missing Implication / Obstacle | Owner |
|---|---|---|---|---|
| **PA2** | Complete gap-free proof audit of **Theorem PD-1D-BV** (`liminf #{n ≤ X : a(n) > 0}/X ≥ 1/4`) | `paley_zygmund_card_biUnion_ge`, `linear_form_elim`, `gcd_linear_form_elim`, `G(z)` slope `0.7577` | Check `q ∣ k₁, q ∤ k₂` tail product, exact BV Cauchy–Schwarz exponents `A, B`, and `2K` shift | W7 Agent 1 |
| **PA3** | Unconditional `4 → 3.416` (`25% → 29.27%`) via Pan/Chen/Fouvry–Grupp/Wu | `PD-1D-BV`, `gcd_linear_form_elim` | Verify uniformity of BFI / well-factorable bilinear estimates over `|b| ≤ (log X)^6`, `k₁ ≤ (log X)^2` | W7 Agent 2 |
| **PB3** | Elementary self-contained `f₂(s₀) ≥ 1/2` (no DHR numerical root!) giving `g₂(M; A) ≪ r^{C₀}(log r)^{D₀}` | `S_two_class_density_le`, `odd_n_g2_shift_iff` | Use true monotone-increasing `f₂(s) → 1` and explicit IK fundamental-lemma inequality | W7 Agent 3 |
| **PB5** | Untested global invariants of `N > 54`: `ℤ[i]` factorizations, negative-reciprocal valuations, divisibility non-closure | `surv_half_card_eq`, `horn_one_bis_combined_bound` | New algebraic/analytic obstructions beyond Waves 1–6 | W7 Agent 4 |
| **LEAN** | `neg_recip_of_dvd_P`, `one_sub_two_div_eq`, `pair_density_E_lt`, `pair_density_E_lt_nat`, `surv_zero_small` | `Divisibility.lean`, `Covering.lean` | Compile & axiom-audit in ProofGen (Mathlib v4.36.0, zero `sorry`) | W7 Agent 5 |
