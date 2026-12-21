**Scope.** OEIS A109905 only. Every constant below is either Lean-certified in ProofGen (`chi4_pair_pos`, `chi8_quad_pos`, `chi4_partial_sum_pos`, `chi8_partial_sum_pos`, `effective_omission_cost_le_two`) or explicitly marked `CITATION_GAP`. No theorem numbers are asserted.

**§1. Omission route vs. discard route.**

*Omission route* (`k = 2m`, `p* ∤ m`, `p* ∉ P(z)`): the local factor at `p*` is deleted from `P(z)` and the moduli with `p* | d` are deleted from the sieve sum. `effective_omission_cost_le_two` charges a multiplicative factor `≤ 2`, so `c = 1/8 = 12.5%` (sharper: `(1 − 1/p*)/4 ≥ 1/6`). The exact error needed on the remaining moduli is, uniformly in `(a,d) = 1`,
  `Σ_{d ≤ Q, p* ∤ d} max_a |ψ(X;d,a) − X/φ(d)| ≤ C·X/(log X)^A`, with `A > 1`, `Q ≥ X^{1/2}(log X)^{−B}`.
`A = 1 + δ` already beats the `1/8`-scaled main term; the exact `A` is `CITATION_GAP`.

*Discard route*: delete `q_1 | n` from the `n`-range. Separate the two losses:
(i) discarded density `≤ 1/q_1 + o(1) ≤ 1/T + o(1)`;
(ii) the singular-series factor at `q_1`, `1 − 1/(q_1−1) ≥ 1 − 1/T`.

The check matters: `q_1 | n` and `q_1 | d` are logically independent. Deleting `n` does **not** delete `q_1` from a modulus `d`; if `q_1 | d` is also skipped in the BV sum, one pays (ii). Both losses are `o(1)` when `q_1 > T`, so `c = 1/4 − o(1) = 25.0% − o(1)`. For `q_1 ≤ T` there are finitely many moduli; `L(1,χ_1)` is numerically bounded below and the zero-free region is effective, so the same `c` survives for `X ≥ X_0(T)` (numerical constant `CITATION_GAP`).

**§2. Minimal effective BV hypothesis.**

`(H-EffBV)` There exist computable `A > 1`, `B ≥ 0`, `C < ∞` such that for every `X ≥ 2`, every `Q = X^{1/2}(log X)^{−B}`, every `d ≤ Q` with `q_1 ∤ d`, and every `a` coprime to `d`,
  `|ψ(X;d,a) − X/φ(d)| ≤ C·X/(log X)^A`,
where `q_1` is the exceptional (Landau–Page) modulus. The condition is `q_1 ∤ d`, not `q_1 | d`, and it must hold uniformly in `q_1`.

Dependency check: Landau–Page gives at most one such `q_1`; Deuring–Heilbronn gives repulsion `1 − β ≫ log(1/(1−β_1))/log q` for every other real `χ mod q`, `q ≠ q_1`; Gallagher's 1970 large-sieve density estimate converts repulsion into the `q_1`-free bound. Whether Gallagher's constants are fully explicit, and the values of `A, B, C`, are `CITATION_GAP`. No theorem number is claimed.

**§3. Verdict.** The discard route is strictly simpler and cleaner: it reuses the same `q_1`-free BV hypothesis, avoids the factor-2 omission cost, and loses only `o(1)` for `q_1 > T` plus a finite effective check for `q_1 ≤ T`. The omission route is a fallback with `12.5%`.

**Summary**
1. Discarding `q_1 | n` and skipping `q_1 | d` costs only `o(1)` when `q_1 > T`, preserving `25.0% − o(1)`; the omission route pays factor `2`, giving `12.5%`.
2. The minimal input is `(H-EffBV)` for moduli `q_1 ∤ d`; Landau–Page + Deuring–Heilbronn + Gallagher 1970 plausibly supply it, with exact constants `CITATION_GAP`.
3. The discard route is preferred; no infinitude or conditional claim is made without naming these hypotheses.