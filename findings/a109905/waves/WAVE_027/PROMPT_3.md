Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a crisp analytic sieve report for Project A109905 Wave 27 Agent 3:
**Auditing `P_5` Uniformly in `N` via DHR / Ankeny–Onishi (`κ = 2`) Beyond Wave 26's Brun Floor `6.8847`.**
In Wave 26 Agent 2, we proved (Lean-verified `richert_ideal_min_eq`):
`ϖ_id,min(σ) = 2 log(σ + 1) + 2` at `α* = (σ + 1)/(2σ + 1), s* = 2σ + 1`.
- For zero-black-box Brun (`σ ≥ 10.5`), the floor is `6.8847 > 6` (`P_5` impossible for plain Richert + Brun).
- For DHR (`β_2 ≈ 4.2665`), the floor drops to `5.3229 < 6`, leaving error allowance `≤ 0.677` at `σ = 4.2665` (`0.590` at `4.5`, `0.256` at `5.5`, `0.108` at `6.0`), and requiring `σ < e^2 - 1 ≈ 6.3890`!
1. **State the exact DHR (`κ = 2`) differential-delay equations** for `f_2(s), F_2(s)` (Diamond–Halberstam–Richert 1988/2008):
   `(s^2 F_2(s))' = 2 s f_2(s - 2)` and `(s^2 f_2(s))' = 2 s F_2(s - 2)` for `s > α_2, β_2` respectively, with `s^2 F_2(s) = A_2` on `0 < s ≤ α_2` and `f_2(s) = 0` on `0 < s ≤ β_2` (verify the exact `α_2, β_2` system!).
2. **Recall Ankeny–Onishi (1964) / Selberg `κ = 2` upper bound `F_2^{AO}(s) = 1 / σ_2(s)`:**
   where `u σ_2'(u) = 2 σ_2(u) - 2 σ_2(u - 2)` (`σ_2(u) = (u/2)^2 / Γ(3)` for `0 < u ≤ 2`, multiplied by `e^{2γ}`!).
   Check honestly: at `σ = 5.5` (`F_2(5.5) ≈ ?`, `f_2(12) ≈ ?`) vs `σ = 6.0`, **does DHR give `P_5` uniformly in `N`** (remember we also know `P_6` is already **100% zero-black-box**)?
3. **Give an honest verdict (`PROVED` / `CITATION_GAP` / `OPEN`)**: clearly distinguish exact DDE equations from unverified numerical table values of `f_2, F_2` (never fabricate a decimal!).
End with a 3-line summary.