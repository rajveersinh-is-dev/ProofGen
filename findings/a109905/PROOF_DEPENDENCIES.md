# Project A109905 — Proof Dependency DAG

```mermaid
flowchart TD
    S["VERIFIED: ProofGen.A109905 (111 Lean theorems, std axioms only)"]
    PA1["PROVED: Theorem PD-PZ (W5): 1/8 = 12.5% global"]
    PA2["PROVED: Theorem PD-1D-BV (W6-W9): 1/4 = 25.0% global!\n(Lemmas A, B, C complete)"]
    PA3["PROVED: 1-step Buchstab flat at 4 (theta=1/2)\nCANDIDATE: Chen 1978 switching 25.5%"]
    PA4["CITATION_GAP: Wu 2004 BFI 29.27% | EH: 50.0%"]
    PA5["OPEN: Uniform Bateman-Horn / parity barrier"]
    PB1["PROVED (self-contained): J2-Brun g_2 << r^{11}(log r)^{14}\n(T_j=2j+1: E=0.1085 < 0.5, s_0=10.04 < 11)"]
    PB2["PROVED (cited DHR f_2(5)>0): Theorem J2 g_2 << r^5(log r)^8"]
    PB3["VERIFIED + PROVED: Horn I-bis + Exact S(n) + K-splitting"]
    PB4["REJECTED: Smoothness/Baker (rho(2)=0.3069, P_30(12)=7*31)"]
    PB5["OPEN: Explicit N > 10^9 + Lean certificate"]

    S --> PA1 --> PA2 --> PA3 --> PA4 --> PA5 --> OUTB["TERMINAL B: noAdditionalZeros"]
    S --> PB1 --> PB2 --> PB3 --> PB5 --> OUTA["TERMINAL A: conjecture"]
    PB3 --> PB4
```

## Wave 10+ Open Frontier

| Node | Exact Statement | Discovery / Diff | Status |
|---|---|---|---|
| **PA5** | `∀ N > 54, ∃ k ∈ [1, ⌊N/2⌋], Prime(k(N-k)+1)` (equivalently uniform Bateman–Horn lower bound in `D = N² + 4`) | Class 1 / Diff 5 | OPEN |
| **PA3** | Unconditional `25.0% → 25.5%` via Chen 1978 switching (level `1/2` only, no BFI) | Class 3 / Diff 4 | CANDIDATE |
| **PA4** | Unconditional `25.5% → 29.27%` via Wu 2004 + BFI `4/7` well-factorable uniformity | Class 3 / Diff 4 | CITATION_GAP |
| **PB1** | Lean-checkable formalization of Brun combinatorial sieve (`HR Thm 2.1`) | Class 2 / Diff 4 | PROVED (prose) |
| **PB5** | Constructive `N > 10^9` with `|Q_out| ≫ N^{1/5}/(log N)^{8/5}` covering `|S(N)| ≫ N/(loglog N)²` | Class 1 / Diff 5 | OPEN |
