# A109905 Wave 18, Agent 4 — Anatomy of a Hypothetical Fifth Zero `N`

**Setting.** Let `N` be a zero of A109905 with `N ∉ {1, 6, 30, 54}`. Write `S(N)` for the surviving set, `survFactor N = |S(N)|`, and let `Q = Q_in ⊔ Q_ram ⊔ Q_out` partition the primes by whether they divide `N`, divide `N²+4`, or neither.

## Unified necessary-conditions theorem

Any such `N` satisfies all of:

1. **`N > 10^9`** — OEIS computational bound, labelled **`CITED_COMPUTATIONAL`**, *not* Lean-verified; it must be carried as an explicit hypothesis, never as a proved fact.
2. **`survFactor N ≥ 10`**, i.e. `|S(N)| ≥ 5` after the W18 A1 parity refinement. Recorded as Lean-verified (`no_zero_with_survFactor_le_nine`).
3. **Disjoint partition** `Q = Q_in ⊔ Q_ram ⊔ Q_out` (Lean-verified, `Q_disjoint_partition`).
4. **Horn I-bis:** `2^{|Q_in|} · 5^{|Q_ram|} ≤ N(N²+4)` (Lean-verified, `horn_one_bis_combined_bound`); hence `|Q_in| + |Q_ram| ≤ (1 + 2/log₂5) log₂N + o(1) ≈ 1.8614 log₂N`.
5. **`Q_out ⊆ {q prime : q ≥ 7}`** (Lean-verified, `Q_out_prime_ge_seven`).
6. **Major-arc count on the ram/unramified part:** `g₂(M;A) ≤ K r¹¹ (log r)¹⁴` (`Theorem J2-Brun`, external black-box estimate), and `≤ K r⁵ (log r)⁸` (DHR `Theorem J2`).
7. **A killed tail:** `|S(N) \ covered(Q_in ∪ Q_ram)| ≥ Ω(N/((\log N)¹¹(\log\log N)¹⁴))`; every such point is accounted for by `Q_out`.
8. **CRT prescription limit** `Y ≤ (1+o(1)) log N`, leaving `≥ c N/(\log\log N)²` survivors.
9. **In `K = Q(√(N²+4))`:** `min_m |b_m| ≥ 2` for every principal prime ideal of norm `q < N`.

## Quantitative cross-check at `N = 10^9`

Constants: `log₂N = 29.89735`, `ln N = 20.72327`, `ln ln N = 3.03126`.

- **Plain Horn I-bis:** `|Q_in| ≤ 29.897`, `|Q_ram| ≤ log₅(10^18) = 25.752`, so the sum is `≤ 55.65`, i.e. **`≤ 55`**; equivalently `floor(1.8614·29.89735 + 0.86135) = floor(56.51) = 56` from the rounded coefficient, so `55` is the honest figure.
- **Primorial tightening (decisive):** `2·3·5·7·11·13·17·19·23 = 223,092,870 ≤ 10^9 < 6.469·10^9 = 223,092,870·29`, hence **`|Q_in| ≤ 9`**, not 29. Likewise `5·13·17·29·37·41·53·61·73·89·97 ≈ 9.9·10^16 ≤ 10^18 < 10^18·101`, giving **`|Q_ram| ≤ 11`** on the `≡ 1 (mod 4)` test set. Therefore **`|Q_in| + |Q_ram| ≤ 20`**, far below 55.
- **Asymptotically:** `θ(x) ~ x` gives `|Q_in| ≤ (1+o(1)) log N/\log\log N` and `|Q_ram| ≤ (2+o(1)) log N/\log\log N`, so the sum is **`(3+o(1)) log N/\log\log N = o(log N)`**.
- **Consequence for the counting input:** with `r = log N/\log\log N` (not `log N`), `Theorem J2-Brun` yields `W = K (log N)¹¹(\log\log N)³`, a saving of `(\log\log N)¹¹`; DHR `Theorem J2` yields `K (log N)⁵(\log\log N)³`, saving `(\log\log N)⁵`. At `N = 10^9` the first saving is `≈ 3.03¹¹ ≈ 2.0·10^5`, and the survivor floor is `c·10^9/9.19 ≈ 1.09·10^8 c`.

## Summary

1. Every hypothetical fifth zero must have `N > 10^9` (cited computation, not Lean), `|S(N)| ≥ 5`, and a disjoint `Q_in/Q_ram/Q_out` split with `Q_out`-primes `≥ 7`.
2. Horn I-bis is dramatically improvable by primorial counting: `|Q_in| + |Q_ram| ≤ 20` at `N = 10^9`, and `o(log N)` asymptotically, not `1.8614 log₂N`.
3. Feeding `r = log N/\log\log N` into J2-Brun/J2 saves `(\log\log N)¹¹` resp. `(\log\log N)⁵`; the `K`-side condition (9) remains necessary and unquantified.