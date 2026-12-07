Let `m = oddPart(n)`, `e_p = v_p(n)`, `o_m = ord_m(2)`, `o_p = ord_p(2)`. For odd `p`, `p ∤ o_p` since `o_p | p-1`; also `o_m = lcm_{q^a || m} o_{q^a}`.

[PROVED] If `o_m | C n^d` then `v_p(o_m) ≤ v_p(C) + d·e_p` for every `p | m`.

[PROVED] Chain lemma: if `p_1 < ... < p_r`, `p_i | m`, and `p_i^2 | o_{p_{i+1}}`, then `p_i^2 | o_m`. Hence `2 ≤ v_{p_i}(C) + d·e_{p_i}` for every link.

1. [PROVED] `d=1`: `2 ≤ v_{p_i}(C) + e_{p_i}`. For squarefree `n` (`e=1`), every chain prime satisfies `p_i | C`, so `r ≤ ω(C)+1`. That is the entire order-theoretic collapse; the stronger `p | k^C-1` uses the `A(k)` congruence beyond order data and bounds the support of `n`, not merely chain length. `d=2`: `2 ≤ v_{p_i}(C) + 2e_{p_i}` already holds with `e_{p_i}=1`, `p_i ∤ C`: `n^2` pays exactly one `p_i` per link. No length bound follows. [PROVED] `ord_p(k) | C n` is only a support statement: it permits every `q < p` with `q | n`, so it cannot cap `r`.

2. [PROVED] Replacing `n^2` by `nB` with `B` bounded is `d=1` with `C ← CB`; the same argument gives `r ≤ ω(CB)+1`, and phase 5 then gives finiteness (provided its `A(k)` collapse applies with `CB`).
[OPEN] `v_q(o_p) ≤ v_q(n)` for `q | n`: every link then needs `e_{p_i} ≥ 2`, i.e. `∏ p_i^2 | n`; this caps no chain length by itself. If imposed for all `q | o_m`, it gives `o_m | C'n` and reduces to `d=1`.
[OPEN] Bounding `X(n)` depends on its definition: a height bound is `ω_o(n) ≤ R` (phase 4, [PROVED]); a max-prime bound also caps `r` since `p_{i+1} > p_i^2`; a mere size bound on `n` does not.

3. [PROVED] Obstruction: for every `r` there is a chain `p_1 < ... < p_r` with `p_i^2 | o_{p_{i+1}}`: take `p_1=3` and `p_{i+1}` a primitive prime divisor of `2^{p_i^2 t}-1` (Zsigmondy, `t` large). The `d=2` valuation inequalities hold at every link with `e=1`, `C=1`. Hence elementary order bounds cannot distinguish `r=1` from arbitrary `r`.
[REFUTED] Finiteness for `d=2` by the `d=1` mechanism: the latter needs `p | C` at every chain prime, which `d=2` does not supply.
Sharper theorem: [PROVED] squarefree `n` plus order-tree height `≤ R` ⇒ finite (phase 4); `d=1`, or `nB` with bounded `B` ⇒ finite (phase 5). [OPEN] `d ≥ 2` unconditionally: any proof must use an `A(k)`-specific exclusion of these chains (or bound their cofactors `p_i^2 t_i`), not a sharper valuation argument.
