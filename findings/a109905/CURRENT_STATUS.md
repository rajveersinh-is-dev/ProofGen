# Project A109905 — Current Status

- **Branch:** `a109905-research`
- **Resolution Status:** **OPEN** (neither `conjecture` nor `noAdditionalZeros` is unconditionally proved)
- **Completed Waves:** **16** (all **80/80** OpenCode `subquadratic/subq-savant-1.4#high` reports received and audited line-by-line by Antigravity)
- **Authoritative Lean 4 Build:** PASS (`lake build ProofGen.A109905.Main`, exit 0, 6189 jobs, 0 errors, 0 `sorry`; last full-repo `lake build` at W9 passed 19444 jobs exit 0)
- **Axiom Audit:** PASS (**151** audited theorems in `ProofGen.A109905.*`, all using only `[propext, Classical.choice, Quot.sound]`; zero forbidden markers in code)
- **MathMind DB:** 14/14 A109905 Waves 1–15 knowledge records persisted in `a109905.db` (Wave 16 sync next)

## Headline Unconditional Results Established (Waves 1–16)

| Result | Exact Statement | Discovery / Diff | Status |
|---|---|---|---|
| **Lean 4 Library** | **151** audited theorems in `ProofGen/A109905/` (exact `109905.lean` statement, zero `sorry`, zero `native_decide`, std axioms only) | Class 2–3 / Diff 3–4 | **VERIFIED** |
| **Higher-Moment No-Go Theorem** | `moment_no_go_two_atom` (**Lean!**): the two-atom law `{0, c₂}` saturates `E[Y] = 1, E[Y²] = c₂, E[Y^k] = c₂^{k-1} ≤ c_k` for all `k ≥ 1`, so NO finite family of upper bounds on `E[Y^k]` (nor truncation, nor signed weights) can beat Paley–Zygmund's `1/c₂ = 25.0%` | Class 2 / Diff 3 | **VERIFIED** (Lean!) |
| **Small-Survivor Unconditional Classification** | `N_surv_dvd_factor_bounds` & `survFactor_le_nine_imp_le_ninety` (**Lean!**): `survFactor n ≤ 9 ⇒ p ≤ 11, v₂ ≤ 4, v₃ ≤ 3, v₅ ≤ 1, v₇ ≤ 1, v₁₁ ≤ 1 ⇒ n ≤ 90` (exact 31 integers; only zeros `{1, 6, 30, 54}`!). Thus EVERY additional zero of A109905 satisfies `survFactor N ≥ 10` (`|S(N)| ≥ 5`)! | Class 2–3 / Diff 3 | **VERIFIED** (Lean!) |
| **Multi-Block Brun Sieve + Analytic Envelope** | `brun_weighted_multi_block_error_le`, `inv_one_sub_le_exp_two_mul`, `inv_prod_one_sub_le_exp_two_sum`, `brun_exp_ratio_at_quarter_lt_one`, `brun_stirling_lower` (**Lean!**) | Class 2 / Diff 4 | **VERIFIED** (Lean!) |
| **Theorem J2-Brun (Zero-Black-Box!)** | `g₂(M; A) ≪ r^{11} (log r)^{14}` for ALL odd squarefree `M` (`r = ω(M) ≥ 2`), uniform in `A ∈ ℤ` (`D ≤ (r log r)^{11}`, `log D ≪ log r`, `1/V(U) ≪ (log r)²`, exact `11+1+2 = 14`!). Small-`r` closed by `2·3^{r₀}/c(r₀)` | Class 2 / Diff 4 | **PROVED** (full prose + Lean core + exp/Stirling envelope) |
| **`Q_in ∪ Q_ram` Survivor Corollary + `Q_out ≥ 7`** | `survivors_ge_div_of_window_cover` & `Q_out_prime_ge_seven` (**Lean!** — `2, 3, 5 ∉ Q_out`). Forces `Ω(N / ((log N)^{11} (loglog N)^{14}))` survivors onto `Q_out ⊆ {q ≥ 7}` (`Ω(N / ((log N)^5 (loglog N)^8))` under DHR `J2`) | Class 2–3 / Diff 3–4 | **VERIFIED** (Lean!) + **PROVED** |
| **Exact Conic & CRT-Entropy Limit** | `conic_mod_prime_card` (**Lean!**), `A(q) = ⌊(q-1)/4⌋` nonzero attainable pairs; CRT prescription holds only for `Y ≲ log X`, leaving `≥ c N/(loglog N)²` survivors (`c₂/2 = e^{-2γ}C₂ ≈ 0.2081`) even under optimal 2-class choice | Class 2–3 / Diff 3–4 | **VERIFIED** (Lean!) + **PROVED** |
| **Real Quadratic `K = ℚ(√(N²+4))`** | `quadNorm_one`, `quadNorm_step`, `quadNorm_b_recurrence_and_gcd` (**Lean!**). `k ↔ N-k` is *conjugation* (`-(k-ε)'`); `min_m |b_m| ≥ 2` for every principal prime ideal of norm `q < N`; counts `Θ(N)` (`|b|=1`), `Θ(N²/log N)` (split prime ideals), `Θ(N log N)` (all elements mod units); narrow class numbers `h(5)=1, h(40)=2, h(904)=8, h(2920)=12` | Class 2–3 / Diff 3 | **VERIFIED** (Lean!) + **PROVED** |
| **Theorem PD-1D-BV (Global `25.0%`!)** | `liminf_{X→∞} #{n ≤ X : a(n) > 0} / X ≥ 1/4 = 25.0%` (all `n ≤ X`, even and odd, true unweighted density). Sharp ceiling of all weighted PZ & higher-moment methods under BV + 1D Selberg | Class 2 / Diff 4 | **PROVED** (prose + Lean backbone) |
| **Theorem PD-Effective (Page Zero Check)** | `chi4_pair_pos`, `chi8_quad_pos`, `chi4_partial_sum_pos`, `chi8_partial_sum_pos`, `effective_omission_cost_le_two` (**Lean!**). Discard route (`q₁ > T`) preserves `25.0%`; omission route preserves `12.5%`. Remaining gap: explicit DH + log-free zero-density BV constants | Class 2 / Diff 4 | **CANDIDATE / CITATION_GAP** (`q₁'=1` **VERIFIED**!) |
| **Post-BV Density Push** | Chen switching `C ≤ 3.9171 → 25.53%` (`k₁,k₂` uniformity free in BV; `(a,b,c)`-uniformity `CITATION_GAP`), BFI `θ=4/7 → 28.57%`, Wu `29.27%` | Class 2–3 / Diff 4 | **CANDIDATE / CITATION_GAP** |
| **Refuted / Blocked Routes** | Higher-moment upper bounds (`{0,c₂}` extremal law), signed weights, truncation, W15 A1 `gcd(b₀,b₁)>1`, W14 A3/A4 errors, W16 prompt miscounts (`33→31`, `k↔N-k` assoc→conj, `Θ(N²/log N)→Θ(N log N)`), Theorem C, poly factorization, smoothness/Baker, divisibility closure, Kanold `3^r`, Brun pure sieve, 3-var `W(n)` variance, fixed-`k` Maynard–Tao, GRH/EH/Cramér alone, structured families | Class 3 / Diff 3 | **PROVED / REFUTED** |

## Exact Open Terminal Frontier
- **Outcome A (`conjecture`):** `∃ n > 0, a(n) = 0 ∧ n ∉ {1,6,30,54}` — requires `N > 10^9` with `survFactor N ≥ 10` (`|S(N)| ≥ 5`) and `|Q_out| ≫ N^{1/5}/(log N)^{8/5}` primes `q ≥ 7` covering `S(N)` beyond the CRT-prescription limit `Y ≲ log N`.
- **Outcome B (`noAdditionalZeros`):** `∀ n > 0, a(n) = 0 → n ∈ {1,6,30,54}` — requires breaking the uniform quadratic-prime / parity barrier for `k(N-k)+1` over `1 ≤ k ≤ ⌊N/2⌋` in `D = N² + 4` (Discovery Class 1, Difficulty 5).
