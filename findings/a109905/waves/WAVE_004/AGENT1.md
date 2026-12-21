# Project A109905 — Wave 4, Agent 1: Proof Report

**Theorem.** For `1 ≤ k1 < k2`, with `Δ(k1,k2) = (k2-k1)(1+k1k2)` and
`S(k1,k2) = ∏_p (1 - ν(p)/p)/(1 - 1/p)²`, there is an absolute `C_S > 0` with
`Σ_{1≤k1<k2≤K} S(k1,k2) ≤ C_S K²` for all `K ≥ 2`.

**Status: PROVED unconditionally, zero gaps.** (This does not by itself settle Erdős 479.)

## 1. Notation
`g(m) := ∏_{p|m} p/(p-1) = ∏_{p|m}(1 + 1/(p-1))`, `g(1) := 1`. Every Euler product below is `1 + O(p^{-2})` apart from finitely many factors, hence absolutely convergent and positive.

## 2. Lemma 1 (pointwise bound). `S(k1,k2) ≤ g(k1)² g(k2) g(k2-k1) g(1+k1k2)`.

Fix `p`, `ν = ν(p)`. Each condition `p | k_i n + 1 - k_i²` is a linear congruence `k_i n ≡ k_i² - 1 (mod p)`.
- If `p | k_i` there is **no** solution (left side `≡ 0`, right side `≡ -1`); if `p ∤ k_i` there is **exactly one** (a unit times `n` equals a fixed residue). This holds verbatim for `p = 2`.
- Hence: `p | gcd(k1,k2)` ⇒ `ν = 0`, factor `(p/(p-1))²`; `p` divides exactly one ⇒ `ν = 1`, factor `p/(p-1)`; `p ∤ k1k2` ⇒ solutions `n_i = (k_i²-1)/k_i`, and `n_1 - n_2 = (k1-k2)(k1k2+1)/(k1k2)`, so `ν = 1` iff `p | (k2-k1)(1+k1k2)` (factor `p/(p-1)`), otherwise `ν = 2` and the factor `1 - 1/(p-1)²` is `≤ 1` (it is `0` for `p = 2`).

Since `p/(p-1) > 1 ≥` every remaining factor,
`S ≤ ∏_{p | k1k2(k2-k1)(1+k1k2)} p/(p-1) · ∏_{p | gcd} p/(p-1)`.
Each prime of the first set occurs in at least one of `k1, k2, k2-k1, 1+k1k2`, and `g(gcd) ≤ g(k1)`; this gives Lemma 1.

## 3. Lemma 2 (divisor expansion)
For squarefree `d`, `φ(d) = ∏_{p|d}(p-1)`, so
`g(m) = ∑_{d|m, μ²(d)=1} 1/φ(d)`.
Consequently the four-fold expansion in the brief is valid; since `(1+c_p)^4 ≥ 1+c_p`, the four-fold product dominates the single product.

## 4. Lemma 3. For each fixed `A ≥ 1` there is `C_A` with `∑_{m≤X} g(m)^A ≤ C_A X`.

`g^A` is multiplicative with `g^A(p^a) = (1-1/p)^{-A}` for all `a ≥ 1`; hence `g^A = 1 * f_A` with `f_A(p^a) = 0` for `a ≥ 2` and `0 ≤ f_A(p) = (1-1/p)^{-A} - 1 ≤ A_A/p`. Then `∑_{m≤X} g^A(m) = X∑_d f_A(d)/d + O(∑_{d≤X} f_A(d))`; the first sum converges (`∏(1+A_A/p²)`), and the error is `≪ (log X)^{A_A} ≪ X`. Absorbing small `X` gives `C_A`.

## 5. Lemma 4. For `k1 ≥ 1`, `X ≥ 1`: `∑_{k≤X} g³(1+k1k) ≤ C_3' X`.

Expanding with `f_3`: `∑_{k≤X} g³(1+k1k) = ∑_e f_3(e) N(e)`, `N(e) = #{k ≤ X : e | 1+k1k}`. If `(e,k1) ≠ 1` then `N(e) = 0`; else `N(e) ≤ X/e + 1`. So the sum is
`≤ X∑_{(e,k1)=1} f_3(e)/e + ∑_{e≤1+k1X} f_3(e) ≤ C_3 X + O((log(1+k1X))^B)`.
For `k1 ≤ K`, `X = K`: `log(1+k1X) ≤ 2log(K+1)`, so `(log K)^B ≪ K`, giving `C_3'`.

## 6. Assembly
Fix `k1`. Hölder with exponents `3,3,3`:
`∑_{k1<k2≤K} g(k2)g(k2-k1)g(1+k1k2)`
`≤ (∑_{k≤K} g³(k))^{1/3}(∑_{k≤K} g³(k-k1))^{1/3}(∑_{k≤K} g³(1+k1k))^{1/3}`
`≤ (C_3K)^{1/3}(C_3K)^{1/3}(C_3'K)^{1/3} = C_H K`, with `C_H := (C_3²C_3')^{1/3}`.
By Lemmas 1 and 3 (`A = 2`):
`Σ_{k1<k2≤K} S(k1,k2) ≤ C_H K ∑_{k1≤K} g(k1)² ≤ C_H C_2 K²`.
So `C_S := C_2(C_3²C_3')^{1/3}` works: an explicit product of finite suprema, effective and independent of `K`.

## 7. On the suggested alternatives
- **Primes in `[K/2,K]`:** unnecessary; the general range already works. (It would also not be enough alone: `∑_{K/2<p≤K} p/φ(p) ≍ K/log K`, so one would still need `S ≪ (log K)²` on that set.)
- **`d4 ≤ K` vs `d4 > K` split:** unnecessary here. The `d4 > K` regime is exactly the `+1` in `K/L + 1`; Lemma 4 absorbs it, because `e | 1+k1k2` forces `e ≤ 1+k1K` and `(log K)^B ≪ K`.
- **`p = 2`** was checked: if `ν(2) = 2` the factor is `0` and the inequality is trivial; all other cases fall under the unit/non-unit dichotomy.

## Summary
1. For each prime, `ν(p)` is `0,1,2` according to whether `p` divides both, exactly one, or neither of `k1,k2`, with the "neither" case refined by `p | (k2-k1)(1+k1k2)`; this yields `S ≤ g(k1)²g(k2)g(k2-k1)g(1+k1k2)`.
2. `g^A` has bounded average (`≪ X`), and `g³(1+k1k)` has bounded average along the progression mod `k1`, since a unit congruence has one solution class.
3. Hölder on the three `g`-factors costs `K` per `k1`, and `∑_{k1≤K} g(k1)² ≪ K`, so `Σ S ≤ C_S K²` with `C_S = C_2(C_3²C_3')^{1/3}`.