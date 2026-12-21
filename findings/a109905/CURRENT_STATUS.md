# Project A109905 — Current Status

- **Branch:** `a109905-research`
- **Resolution Status:** **OPEN** (neither `conjecture` nor `noAdditionalZeros` is unconditionally proved)
- **Completed Waves:** **17** (all **85/85** OpenCode `subquadratic/subq-savant-1.4#high` reports received and audited line-by-line by Antigravity)
- **Authoritative Lean 4 Build:** PASS (`lake build ProofGen.A109905.Main`, exit 0, 6191 jobs, 0 errors, 0 `sorry`; last full-repo `lake build` at W9 passed 19444 jobs exit 0)
- **Axiom Audit:** PASS (**157** audited theorems in `ProofGen.A109905.*`, all using only `[propext, Classical.choice, Quot.sound]`; zero forbidden markers in code)
- **MathMind DB:** 16/16 A109905 Waves 1–16 knowledge records persisted in `a109905.db` (Wave 17 sync next)

## Headline Unconditional Results Established (Waves 1–17)

| Result | Exact Statement | Discovery / Diff | Status |
|---|---|---|---|
| **Lean 4 Library** | **157** audited theorems in `ProofGen/A109905/` (exact `109905.lean` statement, zero `sorry`, zero `native_decide`, std axioms only) | Class 2–3 / Diff 3–4 | **VERIFIED** |
| **Unconditional Infinite-Family Elimination** | `no_zero_with_survFactor_le_nine` (**Lean!**): `∀ n > 0, a n = 0 → n ∉ {1, 6, 30, 54} → 10 ≤ survFactor n` (via `N_surv_dvd_factor_bounds`, `survFactor_le_nine_mem_finset`, and 27 kernel-`norm_num` prime witnesses!) | Class 2 / Diff 3 | **VERIFIED** (Lean!) |
| **Even `m² + 1 = p + j²` Duality & Singular Series** | `P_even_eq_sq_sub_sq`, `a_even_eq_zero_iff`, `singular_series_factor_eq` (**Lean!**). `𝔖(m²+1) = c₂/(C·L(1,χ_d)) = c₂√d/(2 h(d) log ε_d C) ≫ 1/log m` (`≫ 1/loglog m` GRH); odd-`m` finite 2-adic factor `c₂ = (m-1)/m` | Class 2–3 / Diff 3–4 | **VERIFIED** (Lean!) + **PROVED** |
| **Higher-Moment No-Go Theorem** | `moment_no_go_two_atom` (**Lean!**): `{0, c₂}` saturates `E[Y]=1, E[Y²]=c₂, E[Y^k]=c₂^{k-1} ≤ c_k`; kills all higher-moment upper bounds, truncation, signed weights against `25.0%` | Class 2 / Diff 3 | **VERIFIED** (Lean!) |
| **Multi-Block Brun Sieve + Analytic Envelope** | `brun_weighted_multi_block_error_le`, `inv_one_sub_le_exp_two_mul`, `inv_prod_one_sub_le_exp_two_sum`, `brun_exp_ratio_at_quarter_lt_one`, `brun_stirling_lower` (**Lean!**) | Class 2 / Diff 4 | **VERIFIED** (Lean!) |
| **Theorem J2-Brun (Zero-Black-Box!)** | `g₂(M; A) ≪ r^{11} (log r)^{14}` for ALL odd squarefree `M` (`r = ω(M) ≥ 2`), uniform in `A ∈ ℤ` (`D ≤ (r log r)^{11}`, `11+1+2 = 14`). Small-`r` closed by `2·3^{r₀}/c(r₀)` | Class 2 / Diff 4 | **PROVED** (full prose + Lean core + exp/Stirling) |
| **`Q_in ∪ Q_ram` Survivor Corollary + `Q_out ≥ 7`** | `survivors_ge_div_of_window_cover` & `Q_out_prime_ge_seven` (**Lean!** — `2, 3, 5 ∉ Q_out`). Forces `Ω(N / ((log N)^{11} (loglog N)^{14}))` survivors onto `Q_out ⊆ {q ≥ 7}` | Class 2–3 / Diff 3–4 | **VERIFIED** (Lean!) + **PROVED** |
| **Exact Conic & CRT-Entropy Limit** | `conic_mod_prime_card` (**Lean!**), `A(q) = ⌊(q-1)/4⌋`; CRT prescription holds only for `Y ≲ log X`, leaving `≥ c N/(loglog N)²` survivors | Class 2–3 / Diff 3–4 | **VERIFIED** (Lean!) + **PROVED** |
| **Multiplicative–Additive Duality `p-1 = uv`** | Exact divisor-sum identity `∑_{N≤X} R(N) = ∑_{p ≤ X²/4+1} #{d∣p-1 : d ≤ (p-1)/d, d+(p-1)/d ≤ X}` (**PROVED**); true order `≪ X`, heuristic `C X` with `C = ζ(2)ζ(3)/ζ(6) ≈ 1.9436` (not `X²/log X`!) | Class 3 / Diff 3 | **PROVED** / **CANDIDATE** |
| **Theorem PD-1D-BV (Global `25.0%`!)** | `liminf_{X→∞} #{n ≤ X : a(n) > 0} / X ≥ 1/4 = 25.0%` (all `n ≤ X`, even and odd, true unweighted density). Sharp ceiling of all weighted PZ & higher-moment methods under BV + 1D Selberg | Class 2 / Diff 4 | **PROVED** (prose + Lean backbone) |
| **Theorem PD-Effective (Page Zero Check)** | `chi4_pair_pos`, `chi8_quad_pos`, `chi4_partial_sum_pos`, `chi8_partial_sum_pos`, `effective_omission_cost_le_two` (**Lean!**). **Discard route** (`q₁ ∤ n` AND `q₁ ∤ d` for `q₁ > T`) preserves `25.0% - o(1)`, cleaner than omission (`12.5%`). Exact missing input: `(H-EffBV)` explicit constants (Landau–Page + DH + Gallagher 1970) | Class 2 / Diff 4 | **CANDIDATE / CITATION_GAP** (`q₁'=1` **VERIFIED**!) |
| **Post-BV Density Push** | Chen 1978 double-sieve (`7.8342 Θ(N) → 25.53%`, `k₁,k₂` free, `(a,b,c)`-uniformity `CITATION_GAP`), BFI 1986 Thm 10 (`Q = x^{4/7-ε} → 28.57%`), Wu 2004 (`29.27%`) | Class 2–3 / Diff 4 | **CANDIDATE / CITATION_GAP** |
| **Blocked / Refuted Routes** | Circle method `∑_{m≤X} |R_m(m²+1)|²` (`X³ log X` misses `X³` main energy by `log X`; Miech/BP `X^{2-2δ}` fails unless `δ>1/2`), smooth `p-1` divisors (`u+v=N` collapses window), Higher-moment upper bounds (`{0,c₂}`), signed weights, truncation, Theorem C, poly factorization, smoothness/Baker, divisibility closure, Kanold `3^r`, Brun pure sieve, 3-var `W(n)` variance, fixed-`k` Maynard–Tao, GRH/EH/Cramér alone, structured families | Class 3 / Diff 3 | **BLOCKED / REFUTED** |

## Exact Open Terminal Frontier
- **Outcome A (`conjecture`):** `∃ n > 0, a(n) = 0 ∧ n ∉ {1,6,30,54}` — requires `N > 10^9` with `survFactor N ≥ 10` (`|S(N)| ≥ 5`, **Lean-verified!**) and `|Q_out| ≫ N^{1/5}/(log N)^{8/5}` primes `q ≥ 7` covering `S(N)` beyond the CRT-prescription limit `Y ≲ log N`.
- **Outcome B (`noAdditionalZeros`):** `∀ n > 0, a(n) = 0 → n ∈ {1,6,30,54}` — requires breaking the uniform quadratic-prime / parity barrier for `k(N-k)+1` over `1 ≤ k ≤ ⌊N/2⌋` in `D = N² + 4` (Discovery Class 1, Difficulty 5).
