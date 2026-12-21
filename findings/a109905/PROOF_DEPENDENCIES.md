# Project A109905 — Proof Dependency DAG

```mermaid
flowchart TD
    S["VERIFIED: Statement.lean\nExact OeisA109905.a, conjecture, noAdditionalZeros"]
    B["VERIFIED: BasicLemmas.lean\nzero/pos iff, bounds, a_1..a_54, n^2+4 non-square,\nBezout, linear-sub discriminant, shift/pairing"]
    D["VERIFIED: Divisibility.lean\nParity, mod-3, 6|n, p|n => k^2==1, ZMod p QR iff"]
    C["VERIFIED: Congruences.lean\nmod 36/72, exact 2/4/8-adic, 2*3^b suite,\nTheorem C: no_finite_covering / no_finite_covering_six_mul"]
    PE["VERIFIED: PrimeExistence.lean\nk=1..5, shifted-prime iff, coprime_k_sq_sub_one,\ndet_pair_linear_forms, bonferroni, paley_zygmund"]
    COV["VERIFIED: Covering.lean\nexists_dvd_P_iff_legendreSym, lcm_covering_primes_gt,\nsum_legendreSym, Horn I + I-bis, S_two_class_density_le, odd_n_g2_shift_iff"]

    S --> B --> D
    D --> C
    D --> PE
    D --> COV

    subgraph PA["Programme A: Prime-Forcing (Target: noAdditionalZeros)"]
        PA1["PROVED: Theorem PD-PZ (W5)\nAll k: 8.844%, 6|k: 11.431%, P_r#|k: 1/8 = 12.5% global!"]
        PA2["OPEN (W6 A1): Bombieri-Davenport 8 -> 4\nvia k1*P_n(k2) = k2*p + (k1-k2)(1+k1*k2) -> 25% global!"]
        PA3["OPEN (W6 A2): Shifted-prime u+v=n, uv=p-1\n& Maynard/higher-moment push toward 1 - o(1)"]
        PA4["OPEN: Bridge parity barrier to all n > 54"]
        PA1 --> PA2 --> PA4
        PA3 --> PA4
    end

    subgraph PB["Programme B: Interval Covering (Target: conjecture)"]
        PB1["PROVED (cited f_2(5)>0): Theorem J2\ng_2(M;A) <= K r^5 (log r)^8 => |Q| >> N^{1/5}/(log N)^{8/5}"]
        PB2["VERIFIED (Lean) + PROVED: Horn I & Horn I-bis\n|Q_in|+|Q_ram| <= 1.8614 log_2 N => |Q_out| >> N^{1/5}/(log N)^{8/5}"]
        PB3["OPEN (W6 A3): Self-contained elementary g_2(M;A) << r^C\n(remove black-box f_2(5)>0 citation)"]
        PB4["OPEN (W6 A4): Primorial/smooth survivor bounds\n& Horn II CRT cost ~2^{-r} vs interval covering"]
        PB5["OPEN: Explicit N > 10^9 + Lean certificate"]
        PB1 --> PB2 --> PB4 --> PB5
        PB3 --> PB1
    end

    PE --> PA1
    COV --> PB1
    COV --> PB2
    PA4 --> OUTB["TERMINAL B: noAdditionalZeros"]
    PB5 --> OUTA["TERMINAL A: conjecture"]
```

## Wave 6 Active Unresolved Obligations

| Node | Exact Statement | Established Premises | Missing Implication / Obstacle | Owner |
|---|---|---|---|---|
| **PA2** | `liminf #{n ≤ X : a(n) > 0}/X ≥ 1/4 = 25%` unconditionally (or `>25%` via Wu/Chen) | `paley_zygmund_card_biUnion_ge`, `k₁P_n(k₂) = k₂p + (k₁-k₂)(1+k₁k₂)` | Prove uniform Bombieri–Davenport / Montgomery–Vaughan large-sieve bound for `ap + b` with `p ≡ 1 (mod k₁)`, `k₁, k₂ ≤ (log X)²`; audit W5 global `P_r# ∣ k` `1/8` proof | W6 Agent 1 |
| **PA3** | Density toward `1 - o(1)` via shifted-prime factorizations `u+v=n, uv=p-1` or weighted/higher-moment sieves | `a_pos_iff_exists_shifted_prime_factorization` | Literature check on Ford/Tenenbaum/Koukoulopoulos/Maynard–Tao; verify exact barrier vs parity problem | W6 Agent 2 |
| **PB3** | Self-contained unconditional `g₂(M; A) ≪ r^C` (with explicit `C`, no black-box DHR `f₂(5)>0` citation) | `S_two_class_density_le`, `odd_n_g2_shift_iff` | Exact DHR κ=2 Volterra integral / finite rational lower bound on `f₂(s)` or explicit elementary Rosser–Iwaniec weights | W6 Agent 3 |
| **PB4** | Smooth/primorial survivor lower bound & Horn II covering obstruction for `Q_out` | `horn_one_bis_combined_bound`, `no_finite_covering` | Prove exact CRT survivor count for `n = P_r#` and analyze whether `Q_out` density `~2^{-r}` admits any structured construction vs impossibility | W6 Agent 4 |
| **LEAN** | Formalize `primorial_survivor_count`, `linear_form_elim`, `gcd_linear_form_elim`, `totient_primorial_mul` | `Covering.lean`, `PrimeExistence.lean` | Clean Lean 4 code blueprints (Mathlib v4.36.0, zero `sorry`, zero `native_decide`) | W6 Agent 5 |
