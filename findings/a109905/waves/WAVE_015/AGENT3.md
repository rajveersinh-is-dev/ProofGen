**Project A109905 Wave 15 Agent 3**
**Theorem PD-Effective: closing the `T < q_1 <= X^{1/2}` gap**

**Goal.** `N(X) := #{n <= X : a(n) > 0} >= c X` for every `X >= X_0`, with `X_0` explicitly computable. `PD-1D-BV` reaches `c = 1/4 = 25.0%` only inexplicitly, because the exceptional-modulus step in BV invokes Siegel. The remaining gap is `q_1 in (T, X^{1/2}]`, `T = (log X)^{A_0}`, `A_0 = 2B + 10`. (`q_1 = 1` is dead: `chi4_pair_pos`, `chi8_quad_pos` are Lean-verified.)

**1. The two regimes.**

*Regime I, `q_1 <= T`.* An explicit zero-free region for `L(s, chi_1)` at conductance `T` gives `beta_1 <= 1 - c_1/log T`, `c_1` numerical. Then
`X^{beta_1-1} <= exp(-c_1 log X/(A_0 log log X))`,
which beats `(log X)^{-A}` once `log X >= (A A_0/c_1)(log log X)^2`. The progression `n ≡ 0 (mod q_1)` is deficient by at most `X^{beta_1}`, so no omission is needed. Status: **PROVED** given explicit `c_1`.

*Regime II, `T < q_1 <= X^{1/2}`.* Here `beta_1` can stay within a constant of 1, so `X^{beta_1-1}` does *not* decay: this is precisely the Siegel obstruction. Two effective repairs:
- **(a) Discard.** Multiples of `q_1` have density `1/q_1 <= 1/T`, so deleting every `n` divisible by `q_1` costs at most `X/(log X)^{A_0} << X/(log X)^A`. On moduli `d` with `q_1 ∤ d`, Deuring–Heilbronn repulsion plus a log-free density estimate give BV with an explicit error. Density preserved: `1/4`.
- **(b) Omit.** The verified `effective_omission_cost_le_two` (`k = 2m`, `p* ∤ m`, `p* ∉ P(z)`, `p* | q_1'`) removes all multiples of `q_1` from `k_1 d` at multiplicative cost `<= 2`. Density: `1/8`.

Route (b) is only necessary when `q_1' ∤ Q_r`. The claim `q_1 <= 2Q_r` is "constant in `X`" only if `p_r` (hence `z`) is fixed; if `z = X^{1/u}` then `Q_r = exp(X^{1/u}) >= X^{1/2}` for `u >= 2`. The conclusion `q_1' | Q_r` survives for `z`-smooth squarefree `q_1`, but the "constant" remark is false and should be corrected.

**2. Exact chain, labelled.**
1. Landau–Page at `T_max = X^{1/2}`: at most one primitive real `chi_1 (mod q_1)` with `beta_1 > 1 - c_0/log(X^{1/2})`. **PROVED** (classical); explicit `c_0`: **CANDIDATE**.
2. Explicit Vinogradov–Korobov region: **PROVED** with explicit constants (Ford; Kadiri; Mossinghoff–Trudgian).
3. Deuring–Heilbronn repulsion: **PROVED**; explicit form **CITATION_GAP**.
4. Log-free zero-density estimate plus Gallagher's lemma, yielding BV for `q_1 ∤ d`: **PROVED**; explicit constants **CITATION_GAP**.
5. Standard Bombieri–Vinogradov: **PROVED**, effective; explicit-constant form **CANDIDATE**.
6. Siegel–Walfisz: **PROVED but INEFFECTIVE**; it cannot enter `X_0`.
7. Assembling `X_0 = max(X_1, X_2)` from (1)–(5): **CANDIDATE** until constants are pinned.

**3. Surviving density.** `1/4 · 1/2 = 1/8 = 12.5%` under the verified omission bound. Since `p* >= 3`, sharper bookkeeping gives `(1 - 1/p*) >= 2/3`, i.e. `>= 16.7%`, tending to `25.0%` for large `p*` (**CANDIDATE**, unverified). The discard route keeps `25.0%`.

**Summary.**
- `q_1 <= T` costs nothing beyond the BV error; `q_1 > T` is handled by discarding density `<= 1/T` or by `p*`-omission.
- The omission route is Lean-backed and yields `12.5%`; the discard route preserves `25.0%` but needs explicit Deuring–Heilbronn/BV constants.
- `X_0` is computable in principle; the blocking item is explicit constants (**CITATION_GAP**), not a mathematical gap.