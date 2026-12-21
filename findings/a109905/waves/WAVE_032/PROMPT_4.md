Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous certification-architecture report for Project A109905 Wave 32 Agent 4:
**Turning DHR `κ = 2` `P_5` (`u = 8.5, v = 1.4 → 5.06502 < 6`) Into a Fully Unconditional, Zero-Black-Box Theorem!**
We just verified numerically that `(α_2, β_2) = (5.357727, 4.266450)` gives `F_2(16) = f_2(16) = 1.000160` and **`5.06502 < 6` (a massive `0.935` margin!)**!
To upgrade `P_5` from `CITATION_GAP` to **`PROVED` (zero black box)** like Wave 25–26's `P_6`:
1. List the **exact 4 self-contained components** required:
   - **(C1) Rigorous DHR `κ = 2` existence/uniqueness / bracketing theorem** (Diamond–Halberstam–Richert 1988, *J. Number Theory* 28, Thm 1–2): given ANY `(α, β)` with the exact adjoint inequalities `p_2` / `q_2` verified by interval arithmetic (say `α = 5.36, β = 4.27`!), prove that the resulting `F_2^+, f_2^-` satisfy `F_2(s) ≤ F_2^+(s)` and `f_2(s) ≥ f_2^-(s)`. (Double-check: are `(5.36, 4.27)` guaranteed admissible or do we need the exact `q_2` / `p_2` equations?)
   - **(C2) Rigorous interval enclosure of `σ_2(u), F_2(u), f_2(u)` on `[1, 8.5]`** using exact rational/interval quadrature (`mpmath.iv`) with explicit truncation error bounds (e.g., Euler–Maclaurin / Lipschitz bounds on each unit interval `[n, n+1]`).
   - **(C3) Rosser–Iwaniec / DHR combinatorial sieve main-term theorem** (`S(A, z) ≥ X V(z) (f_2(u) - ε)` and `S(A_p, z) ≤ X (ρ(p)/p) V(z) (F_2(u(1-t)) + ε)` uniformly for `u ∈ [1, 8.5]`, `D = N / (log N)^A` — note exact `ε` needed since our margin is a **huge `0.935`**!).
   - **(C4) `S(N)` specialization & `E_N` error term** (already **Lean-verified** in Wave 24–26: `card_non_survivor_dvd_ge_z_le`, `not_dvd_P_sq_of_ram_simple`, `richert_omega_bound_real`!).
2. Estimate the **exact `ε` tolerance**: if `|F_2 - F_2^+| ≤ ε` and `|f_2 - f_2^-| ≤ ε`, what is the maximum `ε` that keeps `2v + I(u, v) < 6` at `(u, v) = (8.5, 1.4)`? (Show the clean first-order sensitivity derivative!)
3. Conclude honestly: compare how realistic it is to formalize **(C2)+(C4)** in Lean 4 vs **(C1)+(C3)** (Rosser–Iwaniec `κ = 2` sieve proof in Lean 4!).
End with a 3-line summary.