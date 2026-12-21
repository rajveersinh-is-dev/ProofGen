Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp analytic number theory report for Project A109905 Wave 22 Agent 3:
**Mechanism of the `|a|`-Dependence in BFI (1986) Theorem 10 and Modern `theta > 1/2` Improvements.**
Recall our exact pair-elimination congruence:
`k_1 P_n(k_2) = k_2 p + (k_1 - k_2)(1 + k_1 k_2)` with `k_1, k_2 <= (log X)^2`, `|b| = |(k_1 - k_2)(1 + k_1 k_2)| <= (log X)^6`, and `a = -(k_2^{-1}) b (mod q)`.
1. **Explain the exact mechanism of `a`-dependence in the dispersion method (Bombieri–Friedlander–Iwaniec 1986, Acta Math.):**
   In BFI Theorem 10, the error term controls `sum_{q <= Q} lambda_q (pi(x; q, a) - pi(x)/phi(q))` for `Q = x^{4/7 - eps}` and a fixed nonzero integer `a`. Where exactly does `|a|` enter the Kloosterman-sum / Weil / Deshouillers–Iwaniec dispersion estimates? Distinguish carefully between:
   - `a` fixed (as stated in BFI 1986 Thm 10),
   - `a` fixed *independent* of `q`, growing slowly (`|a| <= (log x)^C`),
   - `a = a(q) = -k_2^{-1} b mod q` where `a` **depends on `q`** (note: in our problem, **`b` is independent of `q`**, and `k_2` is independent of `q` — the congruence is **`k_2 p == -b (mod q)`**, NOT `p == a_0 (mod q)` with arbitrary `a_0`!! Check whether BFI handles `c p == -b (mod q)` with fixed small `c = k_2, b`!).
2. **State honestly what is proved vs `CITATION_GAP`:** Check whether replacing `a = -k_2^{-1} b mod q` by the fixed-integer congruence `k_2 p == -b (mod q)` changes the dispersion analysis (it multiplies the residue inside the exponential `e(a m / q)` by `k_2^{-1}`, or shifts to `m`!). Identify clearly whether `28.57%` (`4/7`) and `29.27%` (Wu 2004) remain `CITATION_GAP` until the exact source paper (BFI 1986 / Fouvry 1987 / Maynard 2020) is checked line-by-line!
3. **Also note clearly:** Any positive-density bound `< 1` leaves Outcome B (`100%`) open.
End with a 3-line summary.