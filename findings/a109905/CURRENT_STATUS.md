# Project A109905 — Current Status

- **Branch:** `a109905-research`
- **Resolution Status:** **OPEN** (neither `conjecture` nor `noAdditionalZeros` is unconditionally proved)
- **Completed Waves:** **18** (all **90/90** OpenCode `subquadratic/subq-savant-1.4#high` reports received and audited line-by-line by Antigravity)
- **Authoritative Lean 4 Build:** PASS (`lake build ProofGen.A109905.Main`, exit 0, 6191 jobs, 0 errors, 0 `sorry`; last full-repo `lake build` at W9 passed 19444 jobs exit 0)
- **Axiom Audit:** PASS (**161** audited theorems in `ProofGen.A109905.*`, all using only `[propext, Classical.choice, Quot.sound]`; zero forbidden markers in code)
- **MathMind DB:** 18/18 A109905 Waves 1–17 knowledge records persisted in `a109905.db` (Wave 18 sync next)

## Headline Unconditional Results Established (Waves 1–18)

| Result | Exact Statement | Discovery / Diff | Status |
|---|---|---|---|
| **Lean 4 Library** | **161** audited theorems in `ProofGen/A109905/` (exact `109905.lean` statement, zero `sorry`, zero `native_decide`, std axioms only) | Class 2–3 / Diff 3–4 | **VERIFIED** |
| **End-to-End `|S(N)| ≥ 5` & Parity** | `no_zero_with_survFactor_le_nine`, `survFactor_even_iff_four_dvd`, `no_zero_with_surv_half_lt_five` (**Lean!**): every positive zero outside `{1, 6, 30, 54}` has `survFactor N ≥ 10` AND `(survFactor N - 1 + 1_{4∣N})/2 ≥ 5` (CRT proof `survFactor n = N_n` complete in prose!) | Class 2 / Diff 3 | **VERIFIED** (Lean!) + **PROVED** (CRT) |
| **Primorial Horn I-bis Tightening** | `primorial_horn_one_bis` (**Lean!**): `(∏_{Q_in} p)(∏_{Q_ram} q) ≤ N(N²+4)`. At `N = 10⁹`: `|Q_in| ≤ 9`, `|Q_ram| ≤ 11`, **`|Q_in| + |Q_ram| ≤ 20`** (vs old Horn I-bis `55`!). Asymptotically `(3 + o(1)) log N / loglog N = o(log N)`, saving `(loglog N)^{11}` in `J2-Brun` (`K(log N)^{11}(loglog N)^3`) and `(loglog N)^5` in DHR `J2`! | Class 2 / Diff 3 | **VERIFIED** (Lean!) + **PROVED** |
| **Even `m² + 1 = p + j²` Duality & 2-adic Factor** | `P_even_eq_sq_sub_sq`, `a_even_eq_zero_iff`, `singular_series_factor_eq`, `even_n_two_adic_count` (**Lean!**). `𝔖(m²+1) = c₂/(C·L(1,χ_d)) ≫ 1/log m` (`≫ 1/loglog m` GRH); odd-`m` finite 2-adic factor `c₂ = (m-1)/m` | Class 2–3 / Diff 3–4 | **VERIFIED** (Lean!) + **PROVED** |
| **Theorem PD-1D-BV (Global `25.0%`!) & Optimality** | `liminf_{X→∞} #{n ≤ X : a(n) > 0} / X ≥ 1/4 = 25.0%`. **Higher-Moment No-Go** (`moment_no_go_two_atom`, **Lean!**) kills all higher-moment upper bounds; W18 A3 proves `K` sub-polynomial (`δ = 0`) is the **unique global optimum** of `c₂(δ) = 4(1+δ)/(1-δ)` | Class 2 / Diff 4 | **VERIFIED** (No-Go) + **PROVED** |
| **Multi-Block Brun Sieve + `Theorem J2-Brun`** | `brun_weighted_multi_block_error_le`, `inv_one_sub_le_exp_two_mul`, `inv_prod_one_sub_le_exp_two_sum`, `brun_exp_ratio_at_quarter_lt_one`, `brun_stirling_lower` (**Lean!**); `g₂(M; A) ≪ r^{11} (log r)^{14}` zero black box | Class 2 / Diff 4 | **VERIFIED** (Lean!) + **PROVED** |
| **`Q_in ∪ Q_ram` Survivor Corollary + `Q_out ≥ 7`** | `survivors_ge_div_of_window_cover`, `Q_out_prime_ge_seven` (**Lean!**), `conic_mod_prime_card` (**Lean!**); CRT prescription stops at `Y ≲ log N`, leaving `≥ c N/(loglog N)²` survivors | Class 2–3 / Diff 3–4 | **VERIFIED** (Lean!) + **PROVED** |
| **Theorem PD-Effective & Post-BV Density** | `chi4_pair_pos`, `chi8_quad_pos`, `chi4_partial_sum_pos`, `chi8_partial_sum_pos`, `effective_omission_cost_le_two` (**Lean!**). Discard route (`q₁ ∤ n, q₁ ∤ d`) preserves `25.0%-o(1)` pending `(H-EffBV)` constants; Chen 1978 (`25.53%`), BFI 1986 Thm 10 (`28.57%`), Wu 2004 (`29.27%`) | Class 2 / Diff 4 | **CANDIDATE / CITATION_GAP** |
| **Blocked / Refuted Routes** | Circle method `Q ~ X` (**FALSE**; true cutoff `Q=(log X)^B` misses `X³` by full `X/(log X)^{B-1}`!), fix-`j` BV, smooth `p-1` divisors, higher-moment upper bounds, signed weights, truncation, Theorem C, poly factorization, smoothness/Baker, divisibility closure, Kanold `3^r`, Brun pure sieve, 3-var `W(n)`, fixed-`k` MT, GRH/EH/Cramér alone, structured families | Class 3 / Diff 3 | **BLOCKED / REFUTED** |

## Exact Open Terminal Frontier
- **Outcome A (`conjecture`):** `∃ n > 0, a(n) = 0 ∧ n ∉ {1,6,30,54}` — requires `N > 10⁹` (`CITED_COMPUTATIONAL`), `survFactor N ≥ 10` (`|S(N)| ≥ 5`, **Lean!**), `|Q_in| + |Q_ram| ≤ 20` at `10⁹` (`o(log N)` asymptotically, **Lean!**), `Q_out ⊆ {q ≥ 7}` (**Lean!**), covering `S(N)` beyond `Y ≲ log N`.
- **Outcome B (`noAdditionalZeros`):** `∀ n > 0, a(n) = 0 → n ∈ {1,6,30,54}` — requires breaking the uniform quadratic-prime / parity barrier for `k(N-k)+1` over `1 ≤ k ≤ ⌊N/2⌋` in `D = N² + 4` (Discovery Class 1, Difficulty 5).
