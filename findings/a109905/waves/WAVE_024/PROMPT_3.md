Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp analytic sieve report for Project A109905 Wave 24 Agent 3:
**Can Uniform-in-`N` `P_7` (from `κ = 2` Richert Weights) Be Pushed to `P_6` or `P_5`?**
In Wave 23 Agent 3, `κ = 2`, `D = N^{0.99}`, `M = N^2/4`, Richert weights with `s = 16, α = 1/2, λ = 3.8` gave `Ω(P_N(k)) < 3.8 + 4.0404 = 7.8404`, hence uniform **`P_7`** (using cited `f_2(16) >= 0.82, F_2(8) <= 1.22`).
1. **Optimize `(s, α, λ)` in Richert's simple logarithmic weight `w(k) = 1 - (1/λ) sum_{z <= p < y} (1 - log p / log y)`:**
   Specifically test `y = D^α` with `α ∈ {0.5, 0.6, 0.65, 0.7, 0.75}` and `s ∈ {10, 12, 14, 16, 20}`!
   Recall the EXACT integral:
   `I_bare(s, α) = int_{1/s}^{α} (1 - t/α) (2/t) dt = 2 (log(s*α) - 1 + 1/(s*α))`.
   And the exact `Ω` bound is `λ + 2 / (α * (1 - eps))`.
   For `P_6`, we need `λ + 2/α < 7` (e.g., at `α = 0.65`, `2/α = 3.077`, leaving budget `λ < 3.92`; check `s = 10` where `s*α = 6.5`, `I_bare = 2*(ln 6.5 - 1 + 1/6.5) = 2.051`!).
   For `P_5`, we need `λ + 2/α < 6` (e.g., at `α = 0.75`, `2/α = 2.667`, leaving `λ < 3.33`; check `s*α` and `s' = s(1-α)` vs `α_2 ≈ 4.3`!).
2. **Test Greaves / Halberstam–Richert weighted sieve (Ch. 10) for `κ = 2`:**
   What gain does adding a second cutoff / upper weight (dropping primes `p >= z_2` or using `1 - (1/λ) sum (1 - log p / log y)`) give for `κ = 2, u = 2`? Remember in `α = 0.75`, `s' = s(1-0.75) = s/4` — at `s = 20`, `s' = 5 > β_2 ≈ 4.2665`, so `F_2(s')` is finite and bounded!
3. **Strict honesty audit:** Explicitly separate (i) exact analytic algebra (`I_bare`, `2/α`, `s'`), (ii) cited DHR `f_2(s), F_2(u)` values (flag every single cited value as `CITATION_GAP`!), and (iii) exact smallest `r` justified. Never fabricate a table value!
End with a 3-line summary.