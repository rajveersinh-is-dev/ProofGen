# Project A109905 — Current Status

- **Branch:** `a109905-research`
- **Resolution Status:** **OPEN** (neither `conjecture` nor `noAdditionalZeros` is unconditionally proved)
- **Completed Waves:** **15** (all **75/75** OpenCode `subquadratic/subq-savant-1.4#high` reports received and audited line-by-line by Antigravity)
- **Authoritative Lean 4 Build:** PASS (`lake build ProofGen.A109905.Main`, exit 0, 6189 jobs, 0 errors, 0 `sorry`; last full-repo `lake build` at W9 passed 19444 jobs exit 0)
- **Axiom Audit:** PASS (**144** audited theorems in `ProofGen.A109905.*`, all using only `[propext, Classical.choice, Quot.sound]`; zero forbidden markers in code)
- **MathMind DB:** 12/12 A109905 Waves 1–14 knowledge records persisted in `a109905.db` (Wave 15 sync next)

## Headline Unconditional Results Established (Waves 1–15)

| Result | Exact Statement | Discovery / Diff | Status |
|---|---|---|---|
| **Lean 4 Library** | **144** audited theorems in `ProofGen/A109905/` (exact `109905.lean` statement, zero `sorry`, zero `native_decide`, std axioms only) | Class 2–3 / Diff 3–4 | **VERIFIED** |
| **Multi-Block Brun Sieve + Analytic Envelope** | `brun_weighted_multi_block_error_le` + `inv_one_sub_le_exp_two_mul`, `inv_prod_one_sub_le_exp_two_sum`, `brun_exp_ratio_at_quarter_lt_one` (`exp(1/2)·(e/8)² < 1` at `c=2, δ=1/4`, needing only `q ≥ 5`!) | Class 2 / Diff 4 | **VERIFIED** (Lean!) |
| **Theorem J2-Brun (Zero-Black-Box!)** | `g₂(M; A) ≪ r^{11} (log r)^{14}` for ALL odd squarefree `M` (`r = ω(M) ≥ 2`), uniform in `A ∈ ℤ` (`D ≤ (r log r)^{11}`, `log D ≪ log r`, `1/V(U) ≪ (log r)²`, exact `11+1+2 = 14`!). Small-`r` closed by `2·3^{r₀}/c(r₀)` | Class 2 / Diff 4 | **PROVED** (full prose + Lean core + exp envelope) |
| **`Q_in ∪ Q_ram` Survivor Corollary + `Q_out ≥ 7`** | `survivors_ge_div_of_window_cover` (**Lean!**) + `Q_out_prime_ge_seven` (**Lean!** — `2, 3, 5` can NEVER lie in `Q_out`!). Forces `Ω(N / ((log N)^{11} (loglog N)^{14}))` survivors onto `Q_out ⊆ {q ≥ 7}` (`Ω(N / ((log N)^5 (loglog N)^8))` under DHR `J2`) | Class 2–3 / Diff 3–4 | **VERIFIED** (Lean!) + **PROVED** |
| **Exact Conic & CRT-Entropy Limit** | `conic_mod_prime_card` (**Lean!** — `#{(N,r): N²-r²=-4} = q-1`), `A(q) = ⌊(q-1)/4⌋` nonzero attainable pairs; CRT prescription holds only for `Y ≲ log X`, leaving `≥ c N/(loglog N)²` survivors (`c₂/2 = e^{-2γ}C₂ ≈ 0.2081`) even under optimal 2-class choice! | Class 2–3 / Diff 3–4 | **VERIFIED** (Lean!) + **PROVED** |
| **Theorem PD-1D-BV (Global `25.0%`!)** | `liminf_{X→∞} #{n ≤ X : a(n) > 0} / X ≥ 1/4 = 25.0%` (all `n ≤ X`, even and odd, true unweighted density). Sharp ceiling of all weighted PZ linear-form methods under BV + 1D Selberg | Class 2 / Diff 4 | **PROVED** (prose + Lean backbone) |
| **Theorem PD-Effective (Page Zero Check)** | `chi4_pair_pos`, `chi8_quad_pos`, `chi4_partial_sum_pos`, `chi8_partial_sum_pos` (**Lean!**), `effective_omission_cost_le_two` (**Lean!**). Discard route (`q₁ > T`, density cost `1/q₁ ≤ 1/T`) preserves `25.0%`; omission route preserves `12.5%`. Remaining gap: explicit Deuring–Heilbronn + log-free zero-density BV constants | Class 2 / Diff 4 | **CANDIDATE / CITATION_GAP** (`q₁'=1` **VERIFIED**!) |
| **Real Quadratic `K = ℚ(√(N²+4))`** | `N(k-ε) = -P_N(k)`, `N(ε) = -1 ⇒ Cl⁺ = Cl`, `2^{ω(D)-1} ∣ h(D)`. Exact narrow class numbers for known zeros: `h(5)=1 (N=1)`, `h(40)=2 (N=6)`, `h(904)=8 (N=30)`, `h(2920)=12 (N=54)`. Associate recurrence `b_{m+2} = N b_{m+1} + b_m` (note `gcd(b₀,b₁) = gcd(a₀,b₀) = 1` for prime `π`!) | Class 3 / Diff 3 | **PROVED** (norm/recurrence) |
| **Exact Survivor Theorem `S(n)` & Horn I-bis** | `|S(n)| = (N_n - 1 + 1_{4∣n})/2`, zero set `{1, 2, 3, 6}`, `2^{|Q_in|}·5^{|Q_ram|} ≤ N(N²+4)` (Lean), `card_dvd_P_le_interval_bound` & `union_bound_covering_tradeoff` (Lean) | Class 3 / Diff 2–3 | **VERIFIED** (Lean) + **PROVED** |
| **BFI `θ=4/7 → 28.57%` / Wu `29.27%`** | Scaling factor `2θ = 8/7` conditional on well-factorable level-`4/7` with varying `r_d (mod k₁d)` & `a,b`-uniformity | Class 2–3 / Diff 4 | **CANDIDATE / CITATION_GAP** |
| **Refuted / Blocked Routes** | W15 A1 `gcd(b₀,b₁)>1` for prime `π` (`=gcd(a₀,b₀)=1`), W15 A5 `chi8_partial_sum_pos` sign typo (fixed in Lean), W14 A3 Lemma 1 & A4 §2(a,b), Theorem C, poly factorization, smoothness/Baker, divisibility closure, Kanold `3^r`, Brun pure sieve, 3-var `W(n)` variance, fixed-`k` Maynard–Tao, GRH/EH/Cramér alone, structured families (`P_r#, 2^a, m!+1`) | Class 3 / Diff 3 | **PROVED / REFUTED** |

## Exact Open Terminal Frontier
- **Outcome A (`conjecture`):** `∃ n > 0, a(n) = 0 ∧ n ∉ {1,6,30,54}` — requires `N > 10^9` with `|Q_out| ≫ N^{1/5}/(log N)^{8/5}` primes `q ≥ 7` NOT dividing `N(N²+4)` covering `|S(N)| ≫ N/(loglog N)²` survivors (and `Ω(N/((log N)^{11}(loglog N)^{14}))` escaping `Q_in ∪ Q_ram`), beyond the CRT-prescription limit `Y ≲ log N`.
- **Outcome B (`noAdditionalZeros`):** `∀ n > 0, a(n) = 0 → n ∈ {1,6,30,54}` — requires breaking the uniform quadratic-prime / parity barrier for `k(N-k)+1` over `1 ≤ k ≤ ⌊N/2⌋` in `D = N² + 4` (Discovery Class 1, Difficulty 5).
