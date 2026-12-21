# Project A109905 — Current Status

- **Branch:** `a109905-research`
- **Resolution Status:** **OPEN** (neither `conjecture` nor `noAdditionalZeros` is unconditionally proved)
- **Completed Waves:** **14** (all **70/70** OpenCode `subquadratic/subq-savant-1.4#high` reports received and audited line-by-line by Antigravity)
- **Authoritative Lean 4 Build:** PASS (`lake build ProofGen.A109905.Main`, exit 0, 6189 jobs, 0 errors, 0 `sorry`; last full-repo `lake build` at W9 passed 19444 jobs exit 0)
- **Axiom Audit:** PASS (**136** audited theorems in `ProofGen.A109905.*`, all using only `[propext, Classical.choice, Quot.sound]`; zero forbidden markers in code)
- **MathMind DB:** 10/10 A109905 Waves 1–13 knowledge records persisted in `a109905.db` (Wave 14 sync next)

## Headline Unconditional Results Established (Waves 1–14)

| Result | Exact Statement | Discovery / Diff | Status |
|---|---|---|---|
| **Lean 4 Library** | **136** audited theorems in `ProofGen/A109905/` (exact `109905.lean` statement, zero `sorry`, zero `native_decide`, std axioms only) | Class 2–3 / Diff 3–4 | **VERIFIED** |
| **Multi-Block Brun Combinatorial Sieve** | `brun_weighted_multi_block_error_le` (full weighted multi-block lower-bound error theorem!) + `brun_binom_alternating_sum/le`, `brun_single_block_mobius_nonneg`, `brun_multi_block_mobius_le`, `brun_weighted_single_block_bounds`, `brun_esym_le_pow_div_fact`, `brun_s0_bound_rational(_b3)`, `interval_block_rem_abs_le`, `tau_eq_two_pow_card_primeFactors_of_squarefree` | Class 2 / Diff 4 | **VERIFIED** (Lean!) |
| **Theorem J2-Brun (Zero-Black-Box!)** | `g₂(M; A) ≪ r^{11} (log r)^{14}` for ALL odd squarefree `M` (`r = ω(M) ≥ 2`), uniform in `A ∈ ℤ`. Small-`r` (`r ≤ r₀`) closed uniformly by `g₂(M; A) ≤ 2·3^{r₀}/c(r₀)` (`effective_small_r_bound_ineq`); large-`r` closed by `E_total/V(z) ≤ 0.023881 < 0.5`, `s₀ ≤ 91/9 < 11` | Class 2 / Diff 4 | **PROVED** (full prose + Lean weighted multi-block core) |
| **`Q_in ∪ Q_ram` Survivor Corollary** | Since `|Q_in ∪ Q_ram| ≤ 1.862 log₂ N`, `Theorem J2-Brun` implies `Ω(N / ((log N)^{11} (loglog N)^{14}))` elements of `[1, ⌊N/2⌋]` escape `Q_in ∪ Q_ram` and MUST be killed by `Q_out` (`Ω(N / ((log N)^5 (loglog N)^8))` under DHR `J2`). Verified exact sets: `S(6)=[]`, `S(30)=[12]` (`min_fac=7`), `S(54)=[6,12,18,24]` (`min_fac={6:17,12:5,18:11,24:7}`) | Class 2–3 / Diff 3–4 | **PROVED** (from J2-Brun / J2) |
| **Small-vs-Large Covering Tradeoff** | `card_Icc_mod_eq_le`, `card_dvd_P_le_interval_bound`, `union_bound_covering_tradeoff` (exact Lean union-bound tradeoff on `Q_ram`, `Q_small`, `Q_large`) | Class 3 / Diff 2–3 | **VERIFIED** (Lean!) |
| **Theorem J2 (DHR β-sieve)** | `g₂(M; A) ≪ r⁵ (log r)⁸` (`f₂(5) > 0`, `β₂ ≈ 4.2665`); limit form `r^{β₂+ε}` gives `|Q_out| ≫_δ N^{0.2343-δ}/(log N)^A` | Class 2–3 / Diff 4 | **PROVED** (cited DHR) |
| **Theorem PD-1D-BV (Global `25.0%`!)** | `liminf_{X→∞} #{n ≤ X : a(n) > 0} / X ≥ 1/4 = 25.0%` (all `n ≤ X`, even and odd, true unweighted density). Sharp ceiling of all weighted PZ linear-form methods under BV + 1D Selberg | Class 2 / Diff 4 | **PROVED** (prose + Lean backbone) |
| **Theorem PD-Effective (Page Zero Check)** | `chi4_pair_pos` & `chi8_quad_pos` **Lean-verified** (`L(s, χ₄) > 0`, `L(s, χ₈) > 0` for all `s > 0`!), `q₁ = 2^e q₁'` gives `q₁' ≥ 3`, `k = 2m` with `p* ∤ m` and `p*` omitted from `P(z)` excludes `q₁` from all moduli `k₁ d` (cost `≤ 2`). Remaining gap: citing explicit effective zero-density BV for `T < q' ≤ X^{1/2}` | Class 2 / Diff 4 | **CANDIDATE / CITATION_GAP** (`q₁'=1` **VERIFIED**!) |
| **Exact Survivor Theorem `S(n)` & Horn I-bis** | `|S(n)| = (N_n - 1 + 1_{4∣n})/2`, zero set `{1, 2, 3, 6}`, `2^{|Q_in|}·5^{|Q_ram|} ≤ N(N²+4)` (Lean-verified), `n ∈ {6,30,54}` pass Horn I-bis with slack `≥ 3.8`, `2·3^b·5^c` mod `7, 13` (Lean-verified) | Class 3 / Diff 2–3 | **VERIFIED** (Lean) + **PROVED** |
| **BFI `θ=4/7 → 28.57%` / Wu `29.27%`** | Scaling factor `2θ = 8/7` is exact conditional on applying a `θ = 4/7` well-factorable theorem with varying CRT residue `r_d (mod k₁d)` and uniformity in `a ≤ (log X)²`, `|b| ≤ (log X)⁶` | Class 2–3 / Diff 4 | **CANDIDATE / CITATION_GAP** |
| **Refuted / Blocked Routes** | W14 A3 Lemma 1 (`p∣P_N(k) ⟺ p∣k` false: `N=6,p=3,k=1`), W14 A4 §2(a,b) (`|S(N)|=φ(N)/2`, `q∈Q_ram ⇒ ν_q=2` both false), Theorem C, poly factorization, smoothness/Baker (`ρ(2)=0.3069`, `P_30(12)=7·31`), divisibility closure (`6∣210`, `30∣210`), Kanold `3^r`, Brun pure sieve, 3-variable `W(n)` variance, fixed-`k` Maynard–Tao (weighted only), GRH/EH/Cramér alone, structured families (`P_r#, 2^a, m!+1`) | Class 3 / Diff 3 | **PROVED / REFUTED** |

## Exact Open Terminal Frontier
- **Outcome A (`conjecture`):** `∃ n > 0, a(n) = 0 ∧ n ∉ {1,6,30,54}` — requires `N > 10^9` with `|Q_out| ≫ N^{1/5}/(log N)^{8/5}` primes NOT dividing `N(N²+4)` covering `|S(N)| ≫ N/(loglog N)²` survivors at CRT density `~2^{-r}` (against `∏_{q≤N/2}(1-2/q) ≍ (log N)^{-2}`).
- **Outcome B (`noAdditionalZeros`):** `∀ n > 0, a(n) = 0 → n ∈ {1,6,30,54}` — requires breaking the uniform quadratic-prime / parity barrier for `k(N-k)+1` over `1 ≤ k ≤ ⌊N/2⌋` in `D = N² + 4` (Discovery Class 1, Difficulty 5).
