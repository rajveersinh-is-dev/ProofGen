Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous Programme B report for Project A109905 Wave 32 Agent 2:
**Exact Consequence of `P_5` at `z = N^{2/11}` vs `P_6` at `z = N^{1/22}` for `Q_out(N)` When `a(N) = 0`.**
Antigravity just numerically verified the exact DHR `κ = 2` DDE system (`σ_2, F_2, f_2`, `F_2(16) = f_2(16) = 1.000160` at `α_2 = 5.357727, β_2 = 4.266450`) and computed:
- At **`u = 8.5, v = 1.4`** (`z = D^{1/8.5} = N^{2/17}`, `y = D^{5/7}`): `2v + I(u, v) = 5.06502 < 6` (`0.935` margin for **`P_5`**!)
- At **`u = 5.5, v = 1.95`** (`z = D^{1/5.5} = N^{2/11}`, `y = D^{1/1.95}`): `2v + I(u, v) = 5.81614 < 6` (`0.184` margin for **`P_5`**!)
(Still tagged `CITATION_GAP` until `(α_2, β_2)` are interval-certified via adjoints + uniform Buchstab error!)
Assuming this `P_5` lower bound inside `S(N)` (`|H_5| ≥ c_5 N / (log N)^2` distinct `z`-rough `k ∈ S(N)` with `Ω(P_N(k)) ≤ 5`, `z = N^{2/11}`):
1. Derive the **exact localized reciprocal-sum lower bound**:
   `∑_{q ∈ Q_out ∩ [N^{2/11}, N/2]} 1/q ≥ (1 - o(1)) (c_5 / 2) / (log N)^2`
   (using our Lean-verified `card_hit_le_sum_inv_bound`!).
2. Derive the **exact lower bound on `|Q_out ∩ [N^{2/11}, N/2]|`**:
   compare `∑_{q ∈ Q_out^*} 1/q ≤ |Q_out^*| / z` ⇒ `|Q_out ∩ [N^{2/11}, N/2]| ≫ N^{2/11} / (log N)^2`!
   (Wait: check carefully! Since `P_5` uses `z = N^{2/11}` and `∑_{q ∈ Q_out^*} 1/q ≥ c'/ (log N)^2`, simply bounding `1/q ≤ 1/z` gives **`|Q_out^*| ≥ c' N^{2/11} / (log N)^2`**, NO `(log N)^{24/11}` loss — wait, why did W26 A3 have `(log N)^{24/11}`? Because `z = N^{1/22} / (log N)^{2/11}` from `D = N / (log N)^4`! Redo that exact `D = N / (log N)^4` exponent for `u = 5.5` and `u = 8.5`!)
3. Check the **exact `Ω`-pattern sharpening**: if `a(N) = 0` and `k ∈ H_5`, then `Ω(P_N(k)) ∈ {2, 3, 4, 5}`, and `minFac(P_N(k)) ≥ z = N^{2/11}` ⇒ `maxFac(P_N(k)) ≥ P_N(k)^{1/5}` (actually `maxFac ≥ z` and at least one factor `≤ N/2`). Does `P_5` vs `P_6` change the bipartite-graph no-go from W26 A4? (Be honest!)
End with a 3-line summary.