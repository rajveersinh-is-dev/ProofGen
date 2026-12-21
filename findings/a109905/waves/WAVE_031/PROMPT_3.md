Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp Programme A analytic number theory report for Project A109905 Wave 31 Agent 3:
**Blueprint for a Zero-Black-Box, Interval-Certified DHR `κ = 2` Proof of `P_5` Inside `S(N)`.**
Recall:
- In Waves 25–26 we proved **`Theorem P6-Brun-Richert`** uniformly for all `N ≥ N_0` with **zero black box** (pure Brun combinatorial sieve, explicit `lgamma` certificate!).
- In Wave 29 A3 we saw plain Richert + **DHR `κ = 2`** (`α_2 ≈ 5.357727, β_2 ≈ 4.266450`, Table 17.1) gives **`P_5`** conditionally on the DHR table (`CITATION_GAP`).
**Question:** What is the **EXACT** self-contained mathematical proof structure of Diamond–Halberstam–Richert's `κ = 2` sieve (JNT 1988, Vol. 28, pp. 306–346; *A Higher-Dimensional Sieve Method*, 2008) needed to certify `f_2(s)` and `F_2(s)` **without trusting any printed table**?
1. State the exact **DDE system** for `σ_2(u)` (Ankeny–Onishi function, initial condition on `(0, 2]`), and the exact **continuous solutions `F_2(u), f_2(u)`** defined on `(0, ∞)` by:
   - `(u^2 F_2(u))' = 2 u f_2(u - 1)` for `u > α_2`
   - `(u^2 f_2(u))' = 2 u F_2(u - 1)` for `u > β_2`
   - `F_2(u) = 1/σ_2(u)` for `0 < u ≤ α_2`, `f_2(u) = 0` for `0 < u ≤ β_2`
   (WAIT: verify whether the boundary condition at `α_2, β_2` is `1/σ_2(u)` OR `A_2 / u^2`! In DHR 1988, `F_2(u) = 1/σ_2(u)` for `0 < u ≤ α_2` — Wait: check `σ_2(2) = 2^{-2} e^{-2γ} / 2! * 4 = e^{-2γ}/2 ≈ 0.1576`, whereas in DHR `F_κ(u) = 1/σ_κ(u)` for `0 < u ≤ α_κ` IS the Ankeny–Onishi Selberg upper bound? Check `u → ∞` and state the EXACT DHR eq. (2.1)–(2.7)!).
2. Explain the **exact adjoint polynomials `p_2(u), q_2(u)`** (or Laplace-integral representations) used by DHR to uniquely determine `(α_2, β_2)` and prove **rigorously** that ANY pair `(α, β)` satisfying the two adjoint sign inequalities brackets `(α_2, β_2)`!
3. Give the **exact Richert weighted-sieve inequality** with `κ = 2`, `μ = 2` (`P_N(k) ≤ N^2/4 = D^{2+o(1)}`), **keeping the `2/t` measure factor** (fixing W29 A3's omission!):
   `W_2(u, α) := ∫_α^1 (F_2(u(1 - t)) / f_2(u)) · (1 - α/t) · (2 / t) dt`
   (Wait: check the upper limit `1` vs `1 - 1/u` and `α = 1/u` vs free `α ∈ [1/u, 1]`, AND check `λ = μ / α = 2 / α`! For `P_5`, we need `2/α + W_2(u, α) < 6`, or with standard `Ω ≤ 1/δ_y + 1/λ` — check the exact exponent relation carefully so there is NO factor-of-2 bug!).
4. State clearly which single step in converting DHR's continuous `f_2, F_2` theorem into a **finite-`N` theorem** requires the most formalization work (the Buchstab induction / Rosser–Iwaniec cutoff error term!).
End with a 3-line summary.