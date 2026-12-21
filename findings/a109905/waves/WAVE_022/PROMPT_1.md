Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, rigorous algebraic number theory report for Project A109905 Wave 22 Agent 1:
**Exact Congruence Characterization of `q in Q_ram(N)` and Generalization Beyond `2 * 3^{2t+1}`.**
Recall: `q in Q_ram(N)` iff `q` is an odd prime dividing `N^2 + 4` (which requires `q == 1 (mod 4)` and `N == +/- r_q (mod q)` where `r_q^2 == -4 (mod q)`).
1. **Exact membership for `q in {5, 13, 17, 29, 37}`:**
   Give the exact residue pairs `N mod q in {+/- r_q}` (`5: {1,4}`, `13: {3,10}`, `17: {2,15}`, `29: {12,17}`, `37: {12,25}` — verify every single square `r_q^2 + 4 == 0 mod q`!).
2. **Analyze `N = 2 * 3^b * 7^c` (primes `p == 3 mod 4`) and `N = 2 * prod p_i^{a_i}`:**
   Prove that for any `q == 1 (mod 4)` with `q notin Q_in(N)`, `q in Q_ram(2 * 3^b * 7^c)` defines a periodic congruence condition on `(b mod ord_q(3), c mod ord_q(7))`.
   Verify for `q = 5`: `2 * 3^b * 7^c == +/- 1 (mod 5) <==> 3^b * 2^c == +/- 3 (mod 5) <==> 3^{b+1} * 2^c == +/- 1 (mod 5)` — since `2 == -3 (mod 5)`, simplify to exact parity of `b + c`! (`b + c` odd!)
   Check at `(b, c) = (1, 0)` (`N = 54`): `b + c = 1` odd -> `5 in Q_ram(54)`! Check `(b, c) = (0, 1)` (`N = 14`): `14^2+4 = 200`, `5 | 200`!
3. **Explain the structural obstruction for `P_r#`:** For any `r >= 3`, `5 | P_r#`, so `5 in Q_in(P_r#)` (and `13, 17, ... in Q_in` once `p_r >= q`), meaning no small prime can be in `Q_ram(P_r#)`. Contrast with the Wave 21 Zsigmondy bound `|Q_ram(2 * p^{2t+1})| >= tau(2t+1)`.
End with a 3-line summary.