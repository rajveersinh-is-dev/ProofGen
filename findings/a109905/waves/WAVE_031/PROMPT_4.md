Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous literature-and-barrier report for Project A109905 Wave 31 Agent 4:
**The Hardy–Littlewood `n = p + k^2` Reformulation of Even A109905 (`a(2m) = 0 ⟺ m^2 + 1 ≠ p + r^2`).**
Recall our clean exact identity for even `N = 2m` (`m ≥ 1`):
`a(2m) = 0 ⟺ ∀ r : ℕ, ∀ p prime, p + r^2 ≠ m^2 + 1`.
(Since `P_{2m}(k) = (m^2 + 1) - (m - k)^2`, setting `r = |m - k| ∈ [0, m - 1]` gives `p + r^2 = m^2 + 1`; and if `r ≥ m`, then `p + r^2 ≥ 2 + m^2 > m^2 + 1`!)
1. Connect this directly to the **classical Hardy–Littlewood (1923) problem `n = p + k^2`**, specifically the exceptional set:
   `E_{HL}(X) := #{n ≤ X : n ≠ p + k^2 for all primes p and integers k ≥ 0}`.
   State accurately the known unconditional history (**be conservative and exact — do NOT invent unverified decimal exponents!**):
   - Davenport–Heilbronn (1937): `E_{HL}(X) = o(X)`
   - Miech (1968): `E_{HL}(X) ≪ X (log X)^{-A}` for any `A > 0`
   - Brünner–Perelli–Pintz (1989): `E_{HL}(X) ≪ X^{1 - δ}` for some small effective `δ > 0` (also under GRH: `≪ X^{1/2 + ε}`!)
   - Modern circle-method improvements (e.g., Li, Wang, Baker–Li — state only the structural threshold without guessing unverified digits!).
2. **The thin-sequence barrier:** `{m^2 + 1 : m ≤ Y}` has size `Y = √X` inside `[1, X]`.
   - Even **GRH** gives only `E_{HL}(X) ≪ X^{1/2 + ε}`, which is **larger than `Y = X^{1/2}` by `X^ε`**!!
   - Therefore **neither unconditional `E_{HL}(X) ≪ X^{1 - δ}` nor even GRH for `E_{HL}(X)`** suffices to rule out `m^2 + 1 ∈ E_{HL}(X)` for all large `m`!
3. **Wait — what about the *direct* `m`-averaged count** `#{m ≤ Y : m^2 + 1 ≠ p + r^2}`?
   That is literally our even-`n` restriction of `PD-1D-BV` (`≥ 25.0%` of `m ≤ Y` satisfy `a(2m) > 0`, i.e., `≤ 75.0%` exceptions — **NO** `o(Y)` bound is known!).
   Explain why the circle method for `∑_{m ≤ Y} |R_{p+r^2}(m^2 + 1)|^2` (even averaged over `m ≤ Y`!) runs into the exact same minor-arc / `X^ε` barrier we identified in Waves 17–18.
4. Contrast this honestly with the **Hardy–Littlewood singular series** `𝔖(m^2 + 1) ≫ 1/log m` (unconditional) and `≫ 1/loglog m` (GRH): heuristically `Pr(a(2m) = 0) ≲ exp(-c m / log m)` (strongly favoring Outcome B), yet no known unconditional theorem rules out infinitely many zeros.
End with a 3-line summary.