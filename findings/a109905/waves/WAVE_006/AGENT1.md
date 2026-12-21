# A109905 Wave 6 Agent 1 — Global 1/8 Audit and the 8 → 4 Question

## Part A

**Range condition.** `K = (log X)^2`, `M = ⌊K/Q_r⌋`, so `Q_r m ≤ Q_r M ≤ K`. For every `n ≥ 2K` this gives `Q_r m ≤ K ≤ n/2`. So `1 ≤ k = Q_r m ≤ n/2` is automatic, and all moduli in the Selberg–Walfisz step are `≤ K = (log X)^2`, with `M ≤ (log X)^2` terms.

**Uniform Siegel–Walfisz.** SW is uniform for moduli `≤ log^A X` with error `X/log^B X`. Since `Q_r` is fixed and `m ≤ K`, every modulus is `≤ log^A X` for `A ≥ 2` once `X` is large; choosing `B ≥ 3` makes `M · X/log^B X = o(MX/log X)`. This step is sound.

**2D Selberg uniformity.** This is the real crux. The sieve needs the remainder uniform for all pairs `k_1,k_2 ≤ K`, i.e. for `(log X)^4` pairs, over moduli `k_1k_2 d ≤ K^2 z`. Bombieri–Vinogradov is uniform only while `K^2 z ≤ X^{1/2-ε}`. Since here `z` is logarithmic in `X`, this is satisfied for large `X`, but the claim is rigorous *only* if the quoted sieve theorem explicitly carries this range condition. That is where a hidden flaw would live.

**Local factors.** For `p ≤ p_r`: `p | k`, so `1 + k(n-k) ≡ 1 (mod p)`; no root, and the pair density factor is `(1-1/p)^{-2} = (p/(p-1))^2` ✓. For `p > p_r` the condition is linear, so generically one root; averaging over pairs gives `1 + O(1/p)`, and `E[S_p]^2/E[g_p] = 1 + O(1/p^2)`. Hence the Euler product converges to `L_r`, and `L_r → 1` as `r → ∞` because the tail is `∏(1 + O(p^{-2}))` ✓. The stated formula for `E[g_p]` depends on the exact root count `z` of `P_n(k) mod p`; I can confirm its structure but not its value without the definition of `P_n`.

**Paley–Zygmund.** The diagonal `m_1 = m_2` is `∑|A_m| = o((X/log X)^2)`, so it drops out, and `P(X>0) ≥ E[X]^2/E[X^2] → (PZ-prefactor) · L_r`. The text writes `(1/8) · L_r → 1/8`; this is consistent **only if** `L_r → 1` and the PZ parameter supplies `(1-θ)^2 = 1/8` (i.e. `θ = 1 - 1/(2√2)`). With the usual `θ = 1/2` one would get `1/4 · L_r`. This normalization is the one step I cannot confirm from the text and must be pinned down.

**Fixed `r`, then `r → ∞`.** Rigorous by a diagonal limit: for each fixed `r`, `liminf_X ≥ c_r`; then `sup_r c_r` equals the limit, provided the tail factors are `≥ 1` so that `c_r` is monotone. That monotonicity needs checking.

## Part B

**Algebra.** The identity `k_1 P_n(k_2) = k_2 p + (k_1-k_2)(1+k_1k_2)` with `p ≡ 1 (mod k_1)` is a direct expansion; e.g. `k_1=1,k_2=2`: `7 = 10 - 3` ✓. Also `gcd(k_2, 1+k_1k_2) = gcd(k_2,1) = 1` and `gcd(k_2, k_1-k_2) = gcd(k_1,k_2)`, so `gcd(k_2,(k_1-k_2)(1+k_1k_2)) = g`; checking `gcd(a,b)=1` with `a=k_2/g`, `b=(k_1-k_2)(1+k_1k_2)/g`, `c=k_1/g` is correct.

**The constant: 8, not 4.** The pair `(p, (ap+b)/c)` is a dimension-2 sifting of the primes `p ≡ 1 (mod k_1)`. BV gives level `D = X^{1/2-ε}/k_1`; the optimal Selberg limit is `z = D^{1/2} = X^{1/4-ε}`, i.e. `s = log D/log z = 2`, and the upper bound is `(8+o(1)) C_2 X/(log X)^2 = 4·(2C_2) X/(log X)^2`. Note `8C_2 ≠ 16C_2`: the twin singular series is `2C_2`, so `8C_2 = 4·S`. Getting `4C_2 = 2·S` (hence `1/4`) requires `z = X^{1/2-ε}`, i.e. level `D = X^{1-ε}`. No large-sieve or Bombieri–Davenport trick converts level `1/2` into level `1` for primes: the 4-vs-8 gap *is* the level-of-distribution gap (Elliott–Halberstam type). Hence

**25% is not unconditionally proved; the specific gap is prime level of distribution beyond `1/2`.** 12.5% is what BV yields.

**Summary.**
1. Part A's 12.5% holds modulo (i) the explicit BV range `K^2 z ≤ X^{1/2-ε}` in the 2D sieve, and (ii) the PZ normalization, which must be `(1-θ)^2 = 1/8`.
2. The exact sieve constant with BV is `8C_2 = 4·(2C_2)`; `4C_2` needs level `X^{1-ε}`.
3. No hidden proof of 25%; the only fixable item is the PZ parameter bookkeeping.