# A109905 Wave 3 Agent 5 audit (A109905 only)

## Result 1 — Bonferroni positive density

**Siegel-Walfisz scope: OK.** `k ≤ K = α log X ≤ (log X)^{1+δ}`, and modulus `kX` has `log(kX) ~ log X`, so SW applies uniformly; summing the per-`k` error gives `K·kX·e^{-c√log X}`, negligible versus the main term `(X/log X)·Σ_{k≤K} k/φ(k) ~ C α X`. Positivity is plausible.

**Off-by-one (real flaw).** The lower term `π(k²+1; k, 1)` double-subtracts when `k²+1` is prime (k = 1, 2, 4, 6, 10, 14, 16, …); since `m ≥ k ⟺ km+1 ≥ k²+1`, the correct cutoff is `π(k²; k, 1)` (or strict inequalities). `k=1` also collides with `π(2)`.

**Overlap / independence (real flaw).** `A_k` are sets of `n`; for `k1 ≠ k2` the events share the same `n`, so Bonferroni needs the *pair* count `S(k1,k2)`, not marginal densities. Overlap is worst for `k = 1,2,3` where the ranges `[2k, X]` are asymmetric.

**Δ ≤ K³:** true but crude (`k2-k1 ≤ K`, `1+k1k2 ≤ K²`); the number of pairs with `Δ ≤ D` is `~ D log D`, so the truncated sum is dominated by small `Δ` — state the actual level `D` used, not just the worst-case `K³`.

**`S(k1,k2)` shape:** the four φ-factors are consistent with the resultant identity `k2 p1 - k1 p2 = (k2-k1)(1+k1k2)`, so this is a same-`n` pair series. But local factors must be recomputed at `p | k1k2(k2-k1)(1+k1k2)`; especially `p=2` with `k1,k2` both odd (`ω_2 = 0` ⟹ factor 2), and `p | 1+k1k2`, `p | k2-k1` forces `p ≡ 1 mod 4` or `p=2`.

**Bounded average `C_S`:** all moments of `m/φ(m)` have linear mean (`Σ_{m≤M}(m/φ(m))^j ~ C_j M`), so Hölder needs no decay. But `(1+k1k2)/φ(1+k1k2)` is *correlated* with `(k2-k1)/φ(k2-k1)` for fixed `h = k2-k1`; Hölder gives `(Σ k/φ)² · max(...)`, which is **not** bounded. A genuine joint mean over `Δ ≤ K³` pairs is required.

## Result 2 — Horn I + 2D beta-sieve

**Remainder: OK and tight.** With `ρ(d) ≤ 2^{ω(d)}`, `Σ_{d≤D} ρ(d)² ≤ Σ 4^{ω(d)} ~ C D (log D)³` exactly. (If `ρ(d) = (d/φ(d))²`, the sum is `~ C D`; pin the convention.)

**Singular case `p | A`, `ν_p = 1`:** the factor `p/(p-1) > 1` injects `A/φ(A)` into `V(z)`; uniformity of `g_2 ≪ r^{β₂+ε}` then needs `A/φ(A) ≪ r^ε`. For `ν_p = p` the sieve is empty: the upper bound is trivial, but any lower-bound conclusion must be excluded.

**Exponent direction (serious).** `β₂ ≈ 4.266` (not 4.27). An *upper* bound `g_2 ≪ r^{β₂+ε}` cannot yield an existence statement `max Q ≫ …` without a lower-bound Horn sieve (parity barrier). If `Q` is a prime factor, the rigorous output is `> z` with `z = D^{1/β₂}`; `N^{1/(β₂+ε)}` is strictly weaker and follows only when `D ≥ N^{β₂/(β₂+ε)} ≈ N^{0.81}`. State `D`.

## Summary
1. Result 1 is salvageable, but the `π(k²+1)` cutoff is wrong when `k²+1` is prime, and the bounded-average claim for `C_S` is unproved by Hölder alone (correlation).
2. Result 2's remainder bound is correct and sharp; the `p | A` singular case needs the explicit `A/φ(A) ≪ r^ε` hypothesis.
3. `max Q ≫ N^{1/(β₂+ε)}` does **not** follow from an upper-bound sieve; it requires a lower-bound argument or an explicit level `D ≫ N^{0.81}`.