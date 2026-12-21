# Project A109905 — Current Status

- **Branch:** `a109905-research`
- **Resolution Status:** **OPEN** (neither `conjecture` nor `noAdditionalZeros` is unconditionally proved)
- **Completed Waves:** **19** (all **95/95** OpenCode `subquadratic/subq-savant-1.4#high` reports received and audited line-by-line by Antigravity)
- **Authoritative Lean 4 Build:** PASS (`lake build ProofGen.A109905.Main`, exit 0, 6191 jobs, 0 errors, 0 `sorry`, flexible-`simp` warning in `Divisibility.lean` eliminated!)
- **Axiom Audit:** PASS (**166** audited theorems in `ProofGen.A109905.*`, all using only `[propext, Classical.choice, Quot.sound]`; zero forbidden markers in code)
- **MathMind DB:** 20/20 A109905 Waves 1–18 knowledge records persisted in `a109905.db` (Wave 19 sync next)

## Headline Unconditional Results Established (Waves 1–19)

| Result | Exact Statement | Discovery / Diff | Status |
|---|---|---|---|
| **Lean 4 Library** | **166** audited theorems in `ProofGen/A109905/` (exact `109905.lean` statement, zero `sorry`, zero `native_decide`, std axioms only) | Class 2–3 / Diff 3–4 | **VERIFIED** |
| **End-to-End `5 ≤ |S(N)|` (Zero Gaps!)** | `survFactor_eq_card_survivors` + `no_zero_with_card_S_lt_five` (**Lean!**): `∀ n > 0, a n = 0 → n ∉ {1, 6, 30, 54} → 5 ≤ |S(n)|` (exact CRT bridge to actual `S(n)`!). W19 A1 also enumerated all 14 odd supports for `survFactor ≤ 15` (`50` integers, `max n = 210`, ready for `8 ≤ |S(n)|`) | Class 2 / Diff 3 | **VERIFIED** (Lean!) |
| **Universal `2·3^{2t+1}` Ramification** | `two_mul_three_pow_odd_ram_five`, `two_mul_three_pow_six_add_three_ram_seventy_three`, `two_mul_three_pow_odd_ram_five_j` (**Lean!**): for all `t`, `5 ∈ Q_ram` killing `j ≡ 3·(-1)^t (mod 5)`; `73 ∈ Q_ram` for `t ≡ 1 (mod 3)`; `{7,11,13,17,19}` never divide `N_t²+4` | Class 2–3 / Diff 3 | **VERIFIED** (Lean!) + **PROVED** |
| **Primorial Horn I-bis & `P_{10}#` Budget** | `primorial_horn_one_bis` (**Lean!**). At `N = 10⁹`: `|Q_in|+|Q_ram| ≤ 20` (vs `55`). At `P_{10}# = 6,469,693,230`: `|S| = 107,354,362` (`1.659%`), `|Q_ram| ≤ 10`, `Q_out` must cover `9.23×10⁷–1.074×10⁸` (`~1.45×10⁷` expected uncovered even after all split `q ≤ N/2`!) | Class 2 / Diff 3 | **VERIFIED** (Lean!) + **PROVED** |
| **Even `m² + 1 = p + j²` Duality & 2-adic Factor** | `P_even_eq_sq_sub_sq`, `a_even_eq_zero_iff`, `singular_series_factor_eq`, `even_n_two_adic_count` (**Lean!**). `𝔖(m²+1) = c₂/(C·L(1,χ_d)) ≫ 1/log m` (`≫ 1/loglog m` GRH); odd-`m` finite 2-adic factor `c₂ = (m-1)/m` | Class 2–3 / Diff 3–4 | **VERIFIED** (Lean!) + **PROVED** |
| **Theorem PD-1D-BV (Global `25.0%`!) & Optimality** | `liminf_{X→∞} #{n ≤ X : a(n) > 0} / X ≥ 1/4 = 25.0%`. **Higher-Moment No-Go** (`moment_no_go_two_atom`, **Lean!**) + `δ = 0` global optimum of `c₂(δ) = 4(1+δ)/(1-δ)` | Class 2 / Diff 4 | **VERIFIED** (No-Go) + **PROVED** |
| **Multi-Block Brun Sieve + `Theorem J2-Brun`** | `brun_weighted_multi_block_error_le`, `inv_one_sub_le_exp_two_mul`, `inv_prod_one_sub_le_exp_two_sum`, `brun_exp_ratio_at_quarter_lt_one`, `brun_stirling_lower` (**Lean!**); `g₂(M; A) ≪ r^{11} (log r)^{14}` zero black box | Class 2 / Diff 4 | **VERIFIED** (Lean!) + **PROVED** |
| **`Q_in ∪ Q_ram` Survivor Corollary + `Q_out ≥ 7`** | `survivors_ge_div_of_window_cover`, `Q_out_prime_ge_seven`, `conic_mod_prime_card` (**Lean!**); CRT prescription stops at `Y ≲ log N`, leaving `≥ c N/(loglog N)²` survivors | Class 2–3 / Diff 3–4 | **VERIFIED** (Lean!) + **PROVED** |
| **Theorem PD-Effective & Post-BV Density** | `chi4_pair_pos`, `chi8_quad_pos`, `chi4_partial_sum_pos`, `chi8_partial_sum_pos`, `effective_omission_cost_le_two` (**Lean!**). Discard route preserves `25.0%-o(1)` pending `(H-EffBV)` constants; Chen 1978 (`25.53%`), BFI 1986 Thm 10 (`28.57%`), Wu 2004 (`29.27%`) | Class 2 / Diff 4 | **CANDIDATE / CITATION_GAP** |
| **Blocked / Refuted Routes** | 2-var prime theorems (FI `x²+y⁴`, HB `x³+2y³`, Maynard 2020, Merikoski: `DOES_NOT_APPLY`), circle method `Q~X` (full `X/(log X)^{B-1}` gap), fix-`j` BV, smooth `p-1`, higher-moment upper bounds, signed weights, truncation, W19 A4 `3-t` typo (`3·(-1)^t` exact), W19 A5 `3²≡1, 3⁶≡1` typos (`-1` exact), Theorem C, poly factorization, smoothness/Baker, divisibility closure, Kanold `3^r`, Brun pure sieve, 3-var `W(n)`, fixed-`k` MT, GRH/EH/Cramér alone, structured families | Class 3 / Diff 3 | **BLOCKED / REFUTED** |

## Exact Open Terminal Frontier
- **Outcome A (`conjecture`):** `∃ n > 0, a(n) = 0 ∧ n ∉ {1,6,30,54}` — requires `N > 10⁹` (`CITED_COMPUTATIONAL`), **`5 ≤ |S(N)|`** (**Lean!**), `|Q_in| + |Q_ram| ≤ 20` at `10⁹` (`o(log N)` asymptotically, **Lean!**), `Q_out ⊆ {q ≥ 7}` (**Lean!**), covering `S(N)` beyond `Y ≲ log N`.
- **Outcome B (`noAdditionalZeros`):** `∀ n > 0, a(n) = 0 → n ∈ {1,6,30,54}` — requires breaking the uniform quadratic-prime / parity barrier for `k(N-k)+1` over `1 ≤ k ≤ ⌊N/2⌋` in `D = N² + 4` (Discovery Class 1, Difficulty 5).
