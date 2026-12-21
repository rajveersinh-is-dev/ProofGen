Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete Lean 4 code blueprints (Mathlib v4.36.0, NO `sorry`, NO `native_decide`) for:
1. `conic_mod_prime_card`: for any odd prime `q` (`Fact q.Prime`, `hq : 2 < q`) and `c : ZMod q` with `hc : c != 0`, prove:
   `((Finset.univ : Finset (ZMod q × ZMod q)).filter (fun p => p.1 ^ 2 - p.2 ^ 2 = c)).card = q - 1`.
   (Use the bijection `(x, y) ↦ (x - y, x + y)` with inverse `(u, v) ↦ ((u + v) * (2 : ZMod q)⁻¹, (v - u) * (2 : ZMod q)⁻¹)`, mapping to `{(u, v) | u * v = c}` which is in bijection with `{u : ZMod q | u != 0}` via `u ↦ (u, c * u⁻¹)`!)
2. `inv_one_sub_le_exp_two_mul`: for all `x : ℝ` with `0 ≤ x` and `x ≤ 1 / 2`, prove:
   `(1 - x)⁻¹ ≤ Real.exp (2 * x)`.
   (Use `1 + 2 * x ≤ Real.exp (2 * x)` via `Real.add_one_le_exp`, and show `(1 - x) * (1 + 2 * x) = 1 + x * (1 - 2 * x) ≥ 1`!)
3. `survivors_ge_div_of_window_cover`: for any `N W : ℕ` with `0 < W` and any predicate `hit : ℕ → Prop` such that every window `Icc (a + 1) (a + W)` contains some `k` with `¬ hit k`:
   prove `((Finset.Icc 1 (N / 2)).filter (fun k => ¬ hit k)).card ≥ (N / 2) / W`.
   (Partition `Finset.range ((N / 2) / W)` into disjoint windows `a = j * W`, map each `j` to a chosen survivor `k_j ∈ Icc (j * W + 1) (j * W + W)` using `Classical.choose`, and show `k_j` is injective because `j * W < k_j ≤ (j + 1) * W`!)
4. `chi4_partial_sum_pos` and `chi8_partial_sum_pos`: given `chi4_pair_pos` and `chi8_quad_pos`, prove for all `s : ℝ` (`0 < s`) and `m : ℕ` (`0 < m`):
   `0 < ∑ k ∈ Finset.range m, (((4 * k + 1 : ℕ) : ℝ) ^ (-s) - ((4 * k + 3 : ℕ) : ℝ) ^ (-s))`
   and the exact analogous `chi8_partial_sum_pos`.
Conclude with a 3-line summary.