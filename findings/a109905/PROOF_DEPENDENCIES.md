# Project A109905 — Proof Dependency DAG

```mermaid
flowchart TD
    S["VERIFIED: Statement.lean\nExact OeisA109905.a, conjecture, noAdditionalZeros"]
    B["VERIFIED: BasicLemmas.lean\nzero/pos iff, bounds, a_1..a_54, n^2+4 non-square,\nBezout, linear-sub discriminant, shift/pairing"]
    D["VERIFIED: Divisibility.lean\nParity, mod-3, 6|n, p|n => k^2==1, ZMod p QR iff"]
    C["VERIFIED: Congruences.lean\nmod 36/72, exact 2/4/8-adic, dvd_P_iff_sq_modEq_one_of_dvd,\nTheorem C: no_finite_covering / no_finite_covering_six_mul"]
    PE["VERIFIED: PrimeExistence.lean\nk=1 (n prime), k=2 (2n-3 prime), k=3 (3n-8 prime)"]
    COV["VERIFIED: Covering.lean\nexists_dvd_P_iff_legendreSym (p <= n)"]

    S --> B --> D
    D --> C
    D --> PE
    D --> COV

    subgraph CLOSED["REFUTED / INCONCLUSIVE ROUTES (Wave 1)"]
        X1["REFUTED: All-Z covering class (Theorem C)"]
        X2["REFUTED: Residue-class / poly factorization (Thm 4.1, 4.3)"]
        X3["INCONCLUSIVE: Singular-series suppression S(n) >> 1/log n"]
        X4["INCONCLUSIVE: Chebyshev/Bertrand on M_n (+0.27n margin)"]
        X5["INCONCLUSIVE: Bare 2nd-moment quantifier swap (28/27 > 1)"]
    end
    C --> X1
    B --> X2

    subgraph PA["Programme A: Prime-Forcing (Target: noAdditionalZeros)"]
        PA1["OPEN: Shifted-prime divisor-pair covering\nexists p prime, u+v=n, uv=p-1 (Wave 2 Agent 3)"]
        PA2["OPEN: Real quadratic field K=Q(sqrt(n^2+4))\nunit / class-number / norm constraints (Wave 2 Agent 1)"]
        PA3["OPEN: Global contradiction beyond P_2 parity barrier"]
        PA1 --> PA3
        PA2 --> PA3
    end

    subgraph PB["Programme B: Interval Covering (Target: conjecture)"]
        PB1["OPEN: lcm(Q u {2}) > N and forall k, gcd(M, P_N(k)) > 1\n(Wave 2 Agent 2 & Agent 5 Lean)"]
        PB2["OPEN: Scaling obstruction / exact min-cover theory\nfor symmetric-pair interval coverings (Wave 2 Agent 2)"]
        PB3["OPEN: Parametric families (e.g. 2*3^b, M*m)\n& small-k simultaneous constraints (Wave 2 Agent 4)"]
        PB4["OPEN: Explicit N > 10^9 + Lean certificate"]
        PB1 --> PB2 --> PB4
        PB3 --> PB4
    end

    COV --> PB1
    PE --> PA1
    PA3 --> OUTB["TERMINAL B: noAdditionalZeros"]
    PB4 --> OUTA["TERMINAL A: conjecture"]
```

## Wave 2 Active Unresolved Obligations

| Node | Exact Statement | Established Premises | Missing Implication / Obstacle | Owner |
|---|---|---|---|---|
| **PA1** | Density / universality of $\{u+v : uv = p-1,\ p\text{ prime}\}$ (Ford/Tenenbaum/Fouvry/BFI shifted-prime factorizations) | `a_pos_iff` | Prove exact equivalence in Lean; determine if *almost all* $n$ (or all large $n$) are unconditionally hit | Wave 2 Agent 3 + Agent 5 |
| **PA2** | Connections between `a(n) = 0` and real quadratic field $K = \mathbb{Q}(\sqrt{n^2+4})$ (norm $-1$ unit $\varepsilon$, continued fractions, small split primes, class number) | `P_bezout_int`, `not_isSquare_n_sq_add_four`, `exists_dvd_P_iff_legendreSym` | Does `∀ k ∈ [1, n/2], N(ε - k) composite` constrain $h_K$, regulator, or continued-fraction period? | Wave 2 Agent 1 |
| **PB1** | `lcm(Q ∪ {2}) > N` and `card_survivor_classes` | `no_finite_covering`, `dvd_P_iff_sq_modEq_one_of_dvd` | Formalize both in Lean; investigate exact minimum covering size $c(N)$ | Wave 2 Agent 2 + Agent 5 |
| **PB2** | Scaling obstruction for CRT interval coverings ($N \mapsto qN$ scales interval length by $q$) vs Erdős–Rankin | `no_finite_covering_six_mul`, Agent 4 §2.3 | Rigorously bound max gap of symmetric-pair CRT uncovered set $U(Q, N)$ vs $N/2$ | Wave 2 Agent 2 |
| **PB3** | Exact survivor/divisor analysis for structured families ($n = 2\cdot 3^b$, $n = 2\cdot 3^b\cdot 5^c$, simultaneous small-$k$ composites) | `a_six_mul_eq_zero_iff`, `P_six_mul_mod_72_eq_37_iff` | Prove whether any structured family yields an infinite/parametric obstruction or a constructive zero | Wave 2 Agent 4 |
