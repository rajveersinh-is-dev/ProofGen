# Project A109905 — Current Status

- **Branch:** `a109905-research`
- **Resolution Status:** OPEN
- **Completed Waves:** 7 (all 35 reports received across Waves 1–7 and audited line-by-line by Antigravity)
- **Active Wave:** Wave 8 (`task-654`, 5 parallel OpenCode `subquadratic/subq-savant-1.4#high` agents)
- **Authoritative Lean 4 Build:** PASS (`lake build ProofGen.A109905.Main`, exit 0, 5915 jobs, 0 errors, 0 `sorry`)
- **Axiom Audit:** PASS (**101** audited theorems in `ProofGen.A109905.*`, all using only `[propext, Classical.choice, Quot.sound]`; zero forbidden markers in code)

## Headline Unconditional Results Established (Waves 1–7)

| Result | Exact Statement | Status |
|---|---|---|
| **Lean 4 Library** | **101** audited theorems in `ProofGen/A109905/` (exact `109905.lean` statement, zero `sorry`, zero `native_decide`, std axioms only) | **VERIFIED** |
| **Theorem PD-1D-BV (Global!)** | `liminf_{X→∞} #{n ≤ X : a(n) > 0} / X ≥ 1/4 = 25.0%` (**all `n ≤ X`**, even and odd!), via `k = P_r#·m ≤ (log X)²`, exact elimination `k₁P_n(k₂) = k₂p + (k₁-k₂)(1+k₁k₂)`, 1D Selberg + BV (`z = X^{1/4}/(log X)^{B/2}`, slope `0.757718` vs `1/(2C₂) = 0.757389`), Paley–Zygmund, and Lean-verified strict monotonicity (`pair_density_E_lt_nat`) | **PROVED** (prose + Lean backbone; W8 A1 final clean writeup) |
| **Post-BV Density Push** | Pan/Chen BV-only `3.56 → 28.1%`, Fouvry–Grupp `3.454 → 28.95%`, Wu 2004 BFI `3.416 → 29.27%`, EH ceiling `50.0%` | **CANDIDATE** (W8 A2 auditing BFI `a₀` uniformity) |
| **Exact Survivor Theorem `S(n)`** | `|S(n)| = (N_n - 1 + 1_{4∣n})/2` (Lean-verified `surv_half_card_eq`!), zero set `{1, 2, 3, 6}` (Lean-verified `surv_zero_small`!), `1 - 2/p = (1 - 1/p)²(1 - 1/(p-1)²)` (Lean-verified `one_sub_two_div_eq`!) | **VERIFIED** + **PROVED** |
| **Quadratic-Field Splitting & Valuation** | Every odd `q ∤ 2D` dividing `∏_{k<N} P_N(k)` splits in `ℚ(√(N²+4))`, with `v_q = (1+χ_D(q))v_q((N-1)!) + O(log_q(N²/4))` (verified `N=30, 54`) | **PROVED** (prose; W8 A5 Lean `legendre_split_of_dvd_P`) |
| **Theorem J2 & Horn I-bis** | `g₂(M; A) ≪ r⁵ (log r)⁸` (modulo cited DHR `f₂(5) > 0`; W8 A3 constructing self-contained Brun *combinatorial* sieve bound), `2^{|Q_in|}·5^{|Q_ram|} ≤ N(N²+4)` (Lean-verified!), forcing `|Q_out| ≫ N^{1/5}/(log N)^{8/5}` at CRT density `~2^{-r}` | **VERIFIED** (Horn I-bis) + **PROVED** (J2) |
| **Closed / Refuted Routes** | All-`ℤ` coverings (Thm C), poly/residue-class factorization, singular-series suppression, naive Chebyshev on `M_n`, Kanold `3^r`, Brun *pure* sieve for `g₂`, bare 2nd moment (`28/27`), `2·3^b` `{5,7,11,13}` immunity, `Var = √2`, divisibility closure (`6∣210`, `30∣210`) | **REFUTED / INCONCLUSIVE** |

## Open Terminal Frontier
- **Outcome A (`conjecture`):** `∃ n > 0, a(n) = 0 ∧ n ∉ {1,6,30,54}` — requires `N > 10^9` with `|Q_out| ≫ N^{1/5}/(log N)^{8/5}` primes NOT dividing `N(N²+4)` covering `|S(N)| ≫ N/(loglog N)²` survivors at CRT density `~2^{-r}`.
- **Outcome B (`noAdditionalZeros`):** `∀ n > 0, a(n) = 0 → n ∈ {1,6,30,54}` — W8 A4 maps the exact weakest conditional conjecture (GRH vs EH vs Cramér vs uniform Dickson/Bateman–Horn).
