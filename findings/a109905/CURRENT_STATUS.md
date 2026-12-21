# Project A109905 — Current Status

- **Branch:** `a109905-research`
- **Resolution Status:** OPEN
- **Completed Waves:** 8 (all 40 reports received across Waves 1–8 and audited line-by-line by Antigravity)
- **Next Wave:** Wave 9 (5 parallel OpenCode `subquadratic/subq-savant-1.4#high` agents) + MathMind knowledge persistence
- **Authoritative Lean 4 Build:** PASS (`lake build ProofGen.A109905.Main`, exit 0, 5915 jobs, 0 errors, 0 `sorry`)
- **Axiom Audit:** PASS (**106** audited theorems in `ProofGen.A109905.*`, all using only `[propext, Classical.choice, Quot.sound]`; zero forbidden markers in code)

## Headline Unconditional Results Established (Waves 1–8)

| Result | Exact Statement | Status |
|---|---|---|
| **Lean 4 Library** | **106** audited theorems in `ProofGen/A109905/` (exact `109905.lean` statement, zero `sorry`, zero `native_decide`, std axioms only) | **VERIFIED** |
| **Theorem PD-1D-BV (Global!)** | `liminf_{X→∞} #{n ≤ X : a(n) > 0} / X ≥ 1/4 = 25.0%` (**all `n ≤ X`**, even and odd!), via `k = P_r#·m ≤ (log X)²`, exact elimination `k₁P_n(k₂) = k₂p + (k₁-k₂)(1+k₁k₂)`, 1D Selberg + BV (`A = 28, B = B₀(28)+2`, `z = X^{1/4}/(log X)^{B/2}`, slope `0.757718` vs `1/(2C₂) = 0.757389`), Paley–Zygmund, and Lean-verified strict monotonicity (`pair_density_E_lt_nat`) | **PROVED** (prose + Lean backbone; Wave 8 A1 audited error-free) |
| **Post-BV Density Push** | Pan/Chen BV-only `3.56 → 28.1%`, Fouvry–Grupp `3.454 → 28.95%`, Wu 2004 BFI `3.416 → 29.27%`, EH ceiling `50.0%` | **CANDIDATE / CITATION_GAP** (W8 A2 audit; varying residue class `gcd(a,b)=1` PROVED) |
| **Theorem J2-Brun (Self-Contained!)** | `g₂(M; A) ≪ r^{11} (log r)^{14}` via Brun's *combinatorial* sieve (`κ = 2, b = 2, δ = 0.25`, `E_bound = 0.0186 < 0.5`, `s₀ = 10.04 < 11`, NO numerical DHR root-finding!), plus sharper cited DHR `r⁵(log r)⁸` (`f₂(5) > 0`) | **PROVED** (W9 A1 final audit of `p ∈ [C₁, z)` cutoff) |
| **Exact Survivor Theorem `S(n)`** | `|S(n)| = (N_n - 1 + 1_{4∣n})/2` (Lean-verified `surv_half_card_eq`!), `4 ∣ n ⇒ S(n) ≠ ∅` (Lean-verified `surv_nonempty_of_four_dvd`!), zero set `{1, 2, 3, 6}`, `1 - 2/p = (1-1/p)²(1-1/(p-1)²)` (Lean-verified!) | **VERIFIED** + **PROVED** |
| **Horn I-bis & `K`-Splitting** | `2^{|Q_in|}·5^{|Q_ram|} ≤ N(N²+4)` (Lean-verified!), `legendre_split_of_dvd_P` (Lean-verified!), `v_q = (1+χ_D(q))v_q((N-1)!) + O(log_q(N²/4))`, forcing `|Q_out| ≫ N^{1/5}/(log N)^{8/5}` at CRT density `~2^{-r}` | **VERIFIED** (Lean) + **PROVED** (with J2) |
| **Conditional Resolution Map** | GRH, EH, and Cramér alone do NOT prove `a(N) > 0` for all large `N`; weakest standard sufficient conjecture is uniform Bateman–Horn for `k(N-k)+1` in `D = N² + 4`; `K`-splitting/Brauer–Siegel/Siegel zeros do not break the GRH error-term barrier | **PROVED** (logical audit, W8 A4) |
| **Closed / Refuted Routes** | All-`ℤ` coverings (Thm C), poly/residue-class factorization, singular-series suppression, naive Chebyshev on `M_n`, Kanold `3^r`, Brun *pure* sieve for `g₂`, bare 2nd moment (`28/27`), `2·3^b` `{5,7,11,13}` immunity, `Var = √2`, divisibility closure (`6∣210`, `30∣210`) | **REFUTED / INCONCLUSIVE** |

## Open Terminal Frontier
- **Outcome A (`conjecture`):** `∃ n > 0, a(n) = 0 ∧ n ∉ {1,6,30,54}` — requires `N > 10^9` with `|Q_out| ≫ N^{1/5}/(log N)^{8/5}` primes NOT dividing `N(N²+4)` covering `|S(N)| ≫ N/(loglog N)²` survivors at CRT density `~2^{-r}`.
- **Outcome B (`noAdditionalZeros`):** `∀ n > 0, a(n) = 0 → n ∈ {1,6,30,54}` — faces the uniform quadratic-prime / parity barrier.
