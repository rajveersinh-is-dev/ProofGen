# Programme B, Wave 22 Agent 2: the *minimizing* covering-family theorem (A109905)

**Sign correction.** Programme B wants `a(N) = 0`, i.e. an empty survivor set. The predicted survivor fraction Φ is a product of factors in (0,1], so a **smaller** Φ is **better**. An earlier draft ranked families by *larger* Φ, which optimises the opposite objective. Everything below is stated in the minimizing direction.

**Per-prime profiles** (q odd prime; `m` = classes removed mod q; factor `1 - m/q`):
Q_in (`q | N`): m = 2, `s_in = 1 - 2/q`; Q_out split/inert geometric mean: `s_geo = sqrt(1 - 2/q)`; Q_ram (`q | N²+4`, `q ≡ 1 mod 4`): m = 1, `s_ram = 1 - 1/q`; Q_out inert: `s_inert = 1`. The class counts are the model's inputs; what is proved here are the exact inequalities and the reduction.

**Lemma 1.** For every prime q ≥ 5, with `t = 1/q ∈ (0, 1/5]`:
`1 - 2t < sqrt(1 - 2t) < 1 - t < 1` and `(1 - 2t) < (1 - t)²`.
*Proof.* Since `0 < 1 - 2t < 1` and `sqrt x > x` on (0,1), the first inequality holds. Squaring the second (both sides positive): `1 - 2t < (1 - t)² = 1 - 2t + t²`, i.e. `t² > 0`; the same identity gives the fourth inequality. The third is `t > 0`. ∎
(The argument needs only `0 < t < 1/2`, so it also covers q = 3.) The order of merit is `Q_in < Q_out(geo) < Q_ram < inert`.

**Corollary (log-survival per bit).** Let `rate = -log s / log q`. By Lemma 1 and monotonicity of `-log`,
`-log(1 - 2t) > -2 log(1 - t) > -log(1 - t)`, so `rate(Q_in) > 2·rate(Q_ram)` and `rate(Q_out) = ½ rate(Q_in) > rate(Q_ram)`. In fact `rate(Q_in)/rate(Q_ram) = 2 + t + O(t²)`: Q_in beats Q_ram by *strictly more* than a factor 2 for every q ≥ 5, with excess about `1/q`.

**Lemma 2 (squarefree optimality).** Let `N = 2^a ∏ p^{e_p}` (a ≥ 1) and `rad N = 2 ∏ p`. The survivor set `S(N)` is a union of classes mod N, and reduction mod `rad N` maps it onto `S(rad N)` with exactly `N/rad N` fibres per class, hence
`|S(N)| = (N/rad N)·|S(rad N)|`.
Checking powers: with the model's 2-adic convention `|S(2^a)| = 2^{a-1}`, each extra factor of 2 doubles the count; for odd p each extra exponent multiplies by p. So the density `|S(N)|/N = (1/2)∏_{p ∈ Q_in, p odd}(1 - 2/p)` depends only on `Q_in`, while the number of classes to cover is multiplied by `N/rad N ≥ 1`. Replacing N by `rad N` is never worse and is strict unless N is squarefree.

**Correction to the brief's illustration.** For `N = 54 = 2·3³`, `54² + 4 = 2920 = 2³·5·73`, so `Q_ram(54) ⊇ {5, 73}`, not `{5}`. And by Lemma 2, `|S(54)| = 9·|S(6)|`: the pair "4 survivors for 54, 0 for 6" is impossible, since emptiness of one forces emptiness of the other. The valid point is that 54 and 6 share the same density, but 54 has 9 times as many classes to cover.

**What this proves.** Within the model, for a fixed modulus budget `B = Σ log q`, Φ is minimized by making `Q_in` as large as possible with N squarefree. Any family containing a ramified prime is strictly dominated, by more than a factor 2 per bit, by a pure `Q_in` family of the same size; split-out primes are dominated at exactly half the `Q_in` rate. Asymptotically, no mixed CRT forcing with `Q_ram` beats extending `P_r#` to `P_s#` of comparable size. This is a **heuristic dominance theorem** only: for a finite N, accidental hits by split and ramified primes are not ruled out, so it does not disprove the conjecture.

**Summary.**
1. `s_in < s_geo < s_ram < 1` for every q ≥ 5, and `rate(Q_in) > 2·rate(Q_ram)` strictly.
2. Squarefree N is optimal for fixed `Q_in`: same density, `N/rad N` times fewer survivors.
3. Dominance is asymptotic only; finite accidental covers remain possible, so `a(N) = 0` is not settled.