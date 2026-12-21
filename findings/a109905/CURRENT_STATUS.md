# Project A109905 — Current Status

- **Branch:** `a109905-research`
- **Resolution Status:** **OPEN** (neither `conjecture` nor `noAdditionalZeros` is unconditionally proved)
- **Completed Waves:** **13** (all **65/65** OpenCode `subquadratic/subq-savant-1.4#high` reports received and audited line-by-line by Antigravity)
- **Authoritative Lean 4 Build:** PASS (`lake build ProofGen.A109905.Main`, exit 0, 5915 jobs, 0 errors, 0 `sorry`; last full-repo `lake build` at W9 passed 19444 jobs exit 0)
- **Axiom Audit:** PASS (**130** audited theorems in `ProofGen.A109905.*`, all using only `[propext, Classical.choice, Quot.sound]`; zero forbidden markers in code)
- **MathMind DB:** 7/7 A109905 Waves 1–8 knowledge records persisted in `a109905.db`

## Headline Unconditional Results Established (Waves 1–13)

| Result | Exact Statement | Discovery / Diff | Status |
|---|---|---|---|
| **Lean 4 Library** | **130** audited theorems in `ProofGen/A109905/` (exact `109905.lean` statement, zero `sorry`, zero `native_decide`, std axioms only) | Class 2–3 / Diff 3–4 | **VERIFIED** |
| **Multi-Block Brun Combinatorial Sieve** | `brun_binom_alternating_sum`, `brun_binom_alternating_le`, `brun_single_block_mobius_nonneg`, `brun_multi_block_mobius_le`, `brun_weighted_single_block_bounds`, `brun_esym_le_pow_div_fact`, `brun_s0_bound_rational`, `brun_s0_bound_rational_b3`, `interval_block_rem_abs_le`, `tau_eq_two_pow_card_primeFactors_of_squarefree` | Class 2 / Diff 4 | **VERIFIED** (Lean!) |
| **Theorem J2-Brun (Zero-Black-Box!)** | `g₂(M; A) ≪ r^{11} (log r)^{14}` for ALL odd squarefree `M` (`r = ω(M) ≥ 2`), uniform in `A ∈ ℤ`. Small-`r` (`r ≤ r₀`) closed uniformly by `g₂(M; A) ≤ 2·3^{r₀}/c(r₀)` (`effective_small_r_bound_ineq`); large-`r` closed by `E_total/V(z) ≤ 0.023881 < 0.5`, `s₀ ≤ 91/9 < 11` | Class 2 / Diff 4 | **PROVED** (full prose + Lean core) |
| **Theorem J2 (DHR β-sieve)** | `g₂(M; A) ≪ r⁵ (log r)⁸` (`f₂(5) > 0`, `β₂ ≈ 4.2665`); limit form `r^{β₂+ε}` gives `|Q_out| ≫_δ N^{0.2343-δ}/(log N)^A` | Class 2–3 / Diff 4 | **PROVED** (cited DHR) |
| **Theorem PD-1D-BV (Global `25.0%`!)** | `liminf_{X→∞} #{n ≤ X : a(n) > 0} / X ≥ 1/4 = 25.0%` (all `n ≤ X`, even and odd, true unweighted density). Sharp ceiling of all weighted PZ linear-form methods under BV + 1D Selberg | Class 2 / Diff 4 | **PROVED** (prose + Lean backbone) |
| **Theorem PD-Effective (Page Zero Check)** | `L(s, χ₄) > 0` and `L(s, χ₈) > 0` for all `s > 0` (2-line elementary proof!), `q₁ = 2^e q₁'` gives `q₁' ≥ 3`, `k = 2m` with `p* ∤ m` and `p*` omitted from `P(z)` excludes `q₁` from all moduli `k₁ d` (cost `≤ 2`). Remaining gap: citing explicit effective zero-density BV for `T < q' ≤ X^{1/2}` | Class 2 / Diff 4 | **CANDIDATE / CITATION_GAP** |
| **Exact Survivor Theorem `S(n)` & Horn I-bis** | `|S(n)| = (N_n - 1 + 1_{4∣n})/2`, zero set `{1, 2, 3, 6}`, `2^{|Q_in|}·5^{|Q_ram|} ≤ N(N²+4)` (Lean-verified), `n ∈ {6,30,54}` pass Horn I-bis with slack `≥ 3.8`, `2·3^b·5^c` mod `7, 13` (Lean-verified) | Class 3 / Diff 2–3 | **VERIFIED** (Lean) + **PROVED** |
| **Refuted / Blocked Routes** | Theorem C, poly factorization, smoothness/Baker (`ρ(2)=0.3069`, `P_30(12)=7·31`), divisibility closure (`6∣210`, `30∣210`), Kanold `3^r`, Brun pure sieve, 3-variable `W(n)` variance, fixed-`k` Maynard–Tao (weighted only), GRH/EH/Cramér alone, structured families (`P_r#, 2^a, m!+1`) | Class 3 / Diff 3 | **PROVED / REFUTED** |

## Exact Open Terminal Frontier
- **Outcome A (`conjecture`):** `∃ n > 0, a(n) = 0 ∧ n ∉ {1,6,30,54}` — requires `N > 10^9` with `|Q_out| ≫ N^{1/5}/(log N)^{8/5}` primes NOT dividing `N(N²+4)` covering `|S(N)| ≫ N/(loglog N)²` survivors at CRT density `~2^{-r}` (against `∏_{q≤N/2}(1-2/q) ≍ (log N)^{-2}`).
- **Outcome B (`noAdditionalZeros`):** `∀ n > 0, a(n) = 0 → n ∈ {1,6,30,54}` — requires breaking the uniform quadratic-prime / parity barrier for `k(N-k)+1` over `1 ≤ k ≤ ⌊N/2⌋` (Discovery Class 1, Difficulty 5).
