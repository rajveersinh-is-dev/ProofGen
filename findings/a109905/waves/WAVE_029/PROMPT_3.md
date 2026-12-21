Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp Programme A analytic number theory report for Project A109905 Wave 29 Agent 3:
**Can DHR `κ = 2` Weighted Sieves (Richert vs Greaves / Diamond–Halberstam) Push Uniform-in-`N` `P_N(k)` From `P_6` to `P_5` or `P_4`?**
Recall our verified baseline:
- **Zero-black-box Brun combinatorial sieve** (`κ = 2, D = N^{1-ε}`, `P_N(k) ≤ N^2/4`, so `μ = 2`): Wave 25–26 proved **`P_6`** inside `S(N)` (`s = 22, α = 0.50`).
- **Plain Richert + Brun `P_5` is impossible:** Lean-verified `richert_ideal_min_eq` gives `ϖ_id,min(σ) = 2 log(σ+1) + 2 = 6.8847 > 6` at `σ ≥ 10.5`.
- **DHR `κ = 2`** (Diamond–Halberstam–Richert, *A Higher-Dimensional Sieve Method*, Table 17.1) has published constants **`α_2 ≈ 5.357727, β_2 ≈ 4.266450`**.
1. Check **plain Richert weights** with DHR `κ = 2` (`s = 2(β_2 + η) ≈ 8.6` or optimal `s* = 2σ + 1`? WAIT: check carefully! For `D = N^{1-ε}`, `P_N(k) ≤ N^2/4 = D^{2+ε'}`: with `z = D^{1/s}`, `P_N(k) ≤ z^{2s + ε''}`, and the DHR lower bound requires `u = s ≥ β_2 ≈ 4.2665`, so `σ = s/2`? NO — check exact variable normalization `v = 1/u` vs `s` so we don't confuse `μ s` and `s`!).
   Compute cleanly the exact `λ = μ s / ...` and `∫_α^1 (F_2(s(1-t))/f_2(s)) (1 - α/t) dt` (Wait: remember `P_N(k) ≤ D^{2+ε'}` gives `α_max = 1` and `s_min > β_2`!), and report whether plain Richert + DHR `κ = 2` yields **`P_5`** (`Ω ≤ 5`) or even **`P_4`** (`Ω ≤ 4`)!
2. Compare against **Greaves' / Diamond–Halberstam's weighted sieve** (piecewise linear / logarithmic weight replacing `1 - α/t` with `g(t) = ...`): in `κ = 2`, degree `2` (or degree `1` linear pairs), does replacing plain Richert weights by Greaves/DH weights gain a full integer (from `P_5` to `P_4`, or `P_6` to `P_5` under Brun)?
3. Clearly tag every DHR constant used as `CITATION_GAP` unless derivable from the DDE system `u F_2'(u) = 2 f_2(u-1)`, `u f_2'(u) = 2 F_2(u-1)` (and write down the EXACT boundary/normalization equations for `f_2, F_2`!).
End with a 3-line summary.