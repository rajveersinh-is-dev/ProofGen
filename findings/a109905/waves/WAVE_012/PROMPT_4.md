Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, rigorous Markdown report for Project A109905 Wave 12 Agent 4:
**Multi-Exponent Periodic Immunity on `n = 2^a 3^b 5^c` & Refined Programme B Barriers.**
Waves 2–3 proved completely (and Lean-verified) that on `n = 2 · 3^b`, the primes `{5, 7, 11, 13}` can NEVER all be simultaneously immune (since `7` and `13` are complementary mod 3), and `q = 5` is immune iff `b` is even.
Generalize this rigorously to the two-parameter family `n = 2 · 3^b · 5^c` (`b, c ≥ 1`):
1. Compute the exact congruence `n^2 + 4 ≡ 4 · 9^b · 25^c + 4 (mod q)` for `q ∈ {7, 11, 13, 17, 19}`!
   - Check the exact multiplicative orders `ord_q(9)` and `ord_q(25)` mod each `q` (note: `ord_7(9) = 3, ord_7(25) = 3`; `ord_11(9) = 5, ord_11(25) = 5`; `ord_13(9) = 3, ord_13(25) = 2`; `ord_17(9) = 8, ord_17(25) = 8`; `ord_19(9) = 9, ord_19(25) = 9` — verify each one by hand!).
2. Prove (by exact residue arithmetic mod `3` and mod `2`, no search!) whether `7` and `13` remain impossible to kill simultaneously for some `(b, c)` — OR whether the extra factor `25^c` breaks the `7`-vs-`13` complementarity!
   (Check `q = 7`: `9 ≡ 2, 25 ≡ 4 = 2^2 (mod 7)` so `9^b · 25^c ≡ 2^{b + 2c} (mod 7)`! Check `q = 13`: `9 ≡ 9, 25 ≡ -1 (mod 13)` so `4 · 9^b · (-1)^c + 4 (mod 13)` — compute explicitly for `c = 0, 1` and `b = 0, 1, 2 (mod 3)`!)
3. Derive a clean general theorem on when `2^a 3^b 5^c` can be a zero of A109905 via Horn I-bis:
   `Q_in = {2, 3, 5}` (size 3!), so `|Q_ram| ≤ log_5(n^2 + 4) = O(log n)` while `|Q_out| ≫ n^{1/5} / (log n)^{8/5}` (DHR) or `≫ n^{1/11} / (log n)^{14/11}` (self-contained Brun!).
   Hence NO fixed prime-support family `S = {p_1, ..., p_t}` can rely on `Q_in` or `Q_ram` for more than `O(log n)` covering primes!
End with a 3-line summary.