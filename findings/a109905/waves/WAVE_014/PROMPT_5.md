Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete Lean 4 code blueprints (Mathlib v4.36.0, NO sorry, NO native_decide) for:
1. chi4_pair_pos: for all `s : ℝ` with `0 < s` and all `k : ℕ`,
   `0 < ((4 * k + 1 : ℕ) : ℝ) ^ (-s) - ((4 * k + 3 : ℕ) : ℝ) ^ (-s)`.
2. chi8_quad_pos: for all `s : ℝ` with `0 < s` and all `k : ℕ`,
   `0 < (((8 * k + 1 : ℕ) : ℝ) ^ (-s) - ((8 * k + 3 : ℕ) : ℝ) ^ (-s)) - (((8 * k + 5 : ℕ) : ℝ) ^ (-s) - ((8 * k + 7 : ℕ) : ℝ) ^ (-s))`.
   (Hint: use strict convexity of `x ↦ x ^ (-s)` on `(0, ∞)` or `f(x) = x^(-s) - (x+2)^(-s)` has derivative `-s * (x^(-s-1) - (x+2)^(-s-1)) < 0`, via `StrictAntiOn` / `HasDerivAt`!)
3. card_dvd_P_le_interval_bound: for any `n q : ℕ` with `0 < q` and `q ∣ P n k` having at most `2` residue classes mod `q` (specifically `q` odd prime, `q ≤ n`, `q ∤ n ^ 2 + 4`), prove:
   `((Finset.Icc 1 (n / 2)).filter (fun k => q ∣ P n k)).card ≤ 2 * (n / (2 * q) + 1)`.
   (Or cleanly for any residue class `r mod q`: `((Finset.Icc 1 M).filter (fun k => k % q = r)).card ≤ M / q + 1`!)
4. union_bound_covering_tradeoff: given finite sets `S Q_ram Q_small Q_large : Finset ℕ` and `N : ℕ` such that
   `S ⊆ (Q_ram.biUnion (hit N)) ∪ (Q_small.biUnion (hit N)) ∪ (Q_large.biUnion (hit N))`,
   with `∀ q ∈ Q_ram, (hit N q).card ≤ N / (2 * q) + 1`,
   `∀ q ∈ Q_small, (hit N q).card ≤ 2 * (N / (2 * q) + 1)`,
   `∀ q ∈ Q_large, (hit N q).card ≤ 2`,
   prove:
   `S.card ≤ (∑ q ∈ Q_ram, (N / (2 * q) + 1)) + (∑ q ∈ Q_small, 2 * (N / (2 * q) + 1)) + 2 * Q_large.card`.
Conclude with a 3-line summary.