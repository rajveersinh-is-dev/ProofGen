Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous, honest literature/hypothesis audit report for Project A109905 Wave 14 Agent 2:
**Iwaniec's Well-Factorable Linear Sieve + BFI (1986) / Maynard (2020) Level `theta > 1/2` for A109905 Global Density `25.0% -> 28.57%`!**
Recall **Theorem PD-1D-BV** achieves `25.0%` (`1/4`, `2/theta` at `theta = 1/2`) unconditionally using standard BV on:
  `#{p <= k_1 X : p == 1 (mod k_1), (a p + b) / c prime}`
with `g = gcd(k_1, k_2)`, `a = k_2/g <= (log X)^2`, `c = k_1/g <= (log X)^2`, `b = (k_1 - k_2)(1 + k_1 k_2)/g` (`|b| <= (log X)^6`), `gcd(a, b) = 1`.
Now check with ruthless precision:
1. **Iwaniec (1980, Acta Arith. 36:171-202):** The upper-bound linear sieve (`kappa = 1`) admits **well-factorable** remainder weights `lambda_d` (`|lambda_d| <= 1`, supported on `d <= D`, such that for every `D_1, D_2 >= 1` with `D_1 D_2 = D`, `lambda` is a sum of `O_eps(1)` convolutions `alpha * beta` supported on `D_1, D_2`). With `z = D^{1/2}` (`s = 2`), the upper bound is `(2 + o(1)) V(z) e^gamma = (2/theta + o(1)) / log X`!
   - At `theta = 1/2` (BV): `2/theta = 4 -> 25.0%`.
   - At `theta = 4/7` (BFI 1986, Acta Math. 156:161-252): `2/theta = 7/2 = 3.5 -> 2/7 = 28.57%`!
2. **EXACT hypothesis audit of BFI (1986, Theorem 10 / Theorem 3) for `p <= k_1 X`, `p == 1 (mod k_1)`, `a p + b == 0 (mod d)`:**
   Notice we have **TWO** conditions on `p`: (i) `p == 1 (mod k_1)` (`k_1 <= (log X)^2`) and (ii) `a p + b == 0 (mod d)` (`d <= D`).
   Write `p == r_d (mod k_1 d)` by CRT (for `gcd(k_1, d) = 1`, `gcd(a b, d) = 1`): here **`r_d` depends on `d`**, NOT a fixed integer `a_0`!
   **DOES BFI (1986) allow `a_0 = r_d` varying with `d`, OR does BFI Theorem 1/10 strictly require a *fixed* integer `a_0`?**
   (Recall: in BFI 1986, the bilinear dispersion method works for `p == a_0 (mod q)` with `a_0` FIXED nonzero integer, `q <= x^{4/7 - eps}` — specifically for `p + 2 == 0 (mod d)`, `a_0 = -2` is FIXED! Here `a p + b == 0 (mod d)` gives `p == -b a^{-1} (mod d)`, which IS a fixed ratio `-b/a`, **compatible with BFI's Theorem 9/10 for rational shifts `a p + b`**, OR does it require Maynard 2020 / Bombieri-Friedlander-Iwaniec 1986 Theorem 10 for `a_1 p == a_2 (mod d)`?)
3. Check the EXACT status label (`PROVED` / `CANDIDATE` / `CITATION_GAP` / `REFUTED`) for `theta = 4/7 -> 28.57%`, and explain the clean difference from Wu's `29.27%`.
End with a 3-line summary.