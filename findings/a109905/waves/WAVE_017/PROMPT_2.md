Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous, exact literature & dependency audit for Project A109905 Wave 17 Agent 2:
**Effective Positive Density (`PD-Effective`): Exact Roadmap to Computable `X_0` Beyond `q_1' = 1`.**
Context already established:
- In ProofGen (Lean 4, std axioms only): `chi4_pair_pos`, `chi8_quad_pos`, `chi4_partial_sum_pos`, `chi8_partial_sum_pos` eliminate `q_1' = 1` (`q_1 in {1, 2, 4, 8}`); `effective_omission_cost_le_two` bounds the `p*`-omission density loss by factor `<= 2`.
- Classic Bombieri–Vinogradov is ineffective only because of a potential single exceptional real zero `beta_1` of a primitive real character `chi_1 (mod q_1)`.
- Modern literature provides explicit/effective variants isolating a single exceptional modulus `q_*` via **Deuring–Heilbronn repulsion** + **log-free zero-density estimates** (Gallagher 1970, Linnik, Pintz, Heath-Brown, Bombieri, Ram Murty, Ford, Thorner–Zaman).
Now construct a **minimal, gap-free logical blueprint** proving:
  `exists explicit X_0, c > 0 : forall X >= X_0, #{n <= X : a(n) > 0} >= c * X`!
1. Compare the two ways of handling an exceptional modulus `q_1 in (T, X^{1/2}]`:
   - **Omission route** (`k = 2m`, `p* nmid m`, `p* not in P(z)`): uses Lean-verified `effective_omission_cost_le_two`, yielding `c = 1/8 = 12.5%` (or `(1 - 1/p*)/4 >= 1/6`). What exact error estimate is needed on `q_1 nmid d` moduli?
   - **Discard route** (delete `q_1 | n`, cost `<= X / q_1 <= X / T`): preserves `c = 1/4 = 25.0%`. Wait — **CHECK:** in `PD-1D-BV`, we sieve `p = P_n(k_1) == 1 (mod k_1)` with `(a p + b)/c` prime; if `q_1` is excluded from `n`, does `q_1 | d` still appear in `a p + b == 0 (mod d)`? **YES! CHECK `q_1 | d` vs `q_1 | n`!!** (If `q_1 | d` is skipped in the sieve, you STILL lose the local factor at `q_1` — wait, `1 - 1/(q_1-1) >= 1 - 1/T = 1 - o(1)` if `q_1 > T`, whereas removing `q_1 | n` does NOT remove `q_1 | d`!)
2. **State the exact minimal effective BV hypothesis** required by `PD-Effective` (moduli `q <= Q` with `q_1 nmid q`, `q_1 > T`), and check whether standard **Gallagher (1970)** + **Landau–Page** + **Deuring–Heilbronn** supplies it with computable constants (marking unverified exact constants `CITATION_GAP`, never inventing theorem numbers!).
3. State whether the omission route (`12.5%`) or discard-`q_1`-from-`P(z)` route (`25.0% - o(1)` when `q_1 > T`!) is strictly simpler and cleaner!
End with a 3-line summary.