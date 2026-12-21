# Project A109905 Wave 13 Agent 1
**Final Closure of `Theorem J2-Brun` — Weighted Multi-Block `V(z_j)` Cancellation & Small-`r` Explicit Constant `K`**

## Verified base (input to this wave)
Lean-verified in the ProofGen tree, zero `sorry`, standard axioms only: `brun_binom_alternating_sum`, `brun_binom_alternating_le`, `brun_single_block_mobius_nonneg`, `brun_multi_block_mobius_le` (the full arbitrary-`J` multi-block Möbius inequality), `brun_s0_bound_rational` (`s_0 ≤ 91/9 < 11`), `tau_eq_two_pow_card_primeFactors_of_squarefree`, `interval_block_rem_abs_le`. Everything below is a paper argument on top of that base; none of it is yet formalized or built in this session.

## 1. Weighted multi-block bound
Write `S_j = S_{j-1} + X_j`, `T_j = t_j + 1 = 2b + 2j` (0-indexed `j`), and for `A ⊆ {0,…,j-2}` set `K(A) = T_j - |A|`, `w(A) = ∏_{a∈A} p_a`, `e_m = Σ_{|A|=m} w(A) = e_m(P_{<j})`. Since `t_{j-1} = T_j - 2`, grouping `goodLt` by `|A| = m` gives exactly

`Σ_{A∈goodLt} w(A)·X_j^{K(A)}/K(A)! = Σ_{m=0}^{t_{j-1}} e_m·X_j^{T_j-m}/(T_j-m)!`.

Extending the range to `m ≤ T_j` only adds nonnegative terms (all `e_m ≥ 0`, `X_j > 0`), and the binomial identity `Σ_{m=0}^{T_j} C(T_j,m) S_{j-1}^m X_j^{T_j-m} = (S_{j-1}+X_j)^{T_j}` together with `C(T_j,m)/T_j! = 1/(m!(T_j-m)!)` gives the *exact* Cauchy-product chain

`≤ Σ_{m=0}^{T_j} (S_{j-1}^m/m!)(X_j^{T_j-m}/(T_j-m)!) = S_j^{T_j}/T_j!`.

No error term is lost in the last step: it is an identity, and the only inequalities are `0 ≤ T_K(R) ≤ e_K(R) ≤ (Σ p_q)^K/K!` and the nonnegative tail. The lower bound `0 ≤ …` needs `w(A) ≥ 0` in aggregate, which is precisely `brun_multi_block_mobius_le` plus `brun_single_block_mobius_nonneg`. Formalization cost: one bookkeeping lemma identifying `Σ_{|A|=m} w(A)` with `e_m`, then `Finset.sum_le_sum` and a `mul_add` rewrite.

## 2. Small-`r` range: what is sound and what is not
The two ingredients quoted are correct: `Σ_{d|M} μ(d)ρ(d)/d = ∏_{q|M}(1-ρ(q)/q) ≥ ∏_{q ≤ p_{r_0}}(1-2/q) =: c(r_0) > 0`, and `R ≤ Σ_{d|M} 2^{ν(d)} = 3^r ≤ 3^{r_0}`.

They do **not** imply `g_2(M;A) ≤ 3^{r_0}` uniformly in `M`. Density plus a bounded numerator controls a *count average*, not a *gap*: for `r = 1`, `M = q` a huge prime and `A` a quadratic residue, the solutions are `±a (mod q)` and the gap between them is `q - 2a`, unbounded in `q`; a single prime admits no equidistribution error term. So `3^{r_0}` is refuted as stated, and the earlier elementary `g_2(M;A) ≤ M` is the only bound that survives for arbitrary `M`.

The sound closure is the `K_0` route, with a stated restriction: if `z = max(p_{r+1}, C_1)` and, for `r ≤ r_0`, all prime factors of `M` are `≤ z`, then `M | P_{r_0}#` and hence `g_2(M;A) ≤ M ≤ P_{r_0}# =: K_0`, an absolute constant. If `M` keeps factors above `z`, no absolute constant follows from these inputs and that range must be carried by the `V(z_j)` machinery with `z ≥ C_1`.

The numerical value of `C_1` is **not** verified here. It requires a scripted exact-arithmetic check (`uv run`, `Fraction`/`sympy`) against the Rosser–Schoenfeld/Mertens bounds and a Mathlib lemma for those bounds; no number is asserted in this report.

## Summary
Weighted multi-block cancellation is closed modulo one `e_m` bookkeeping lemma; `0 ≤ ≤ S_j^{T_j}/T_j!` is exact. The `3^{r_0}` uniformity claim is refuted (single huge prime, `r = 1`); the defensible constant is `K_0 = P_{r_0}#` under `M | P_{r_0}#`, else the `z ≥ C_1` cutoff. `C_1` remains to be evaluated and formalized.