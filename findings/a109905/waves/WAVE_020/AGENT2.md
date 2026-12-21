## Programme B report — A109905 Wave 20 Agent 2
### Quantitative covering anatomy of `N_t = 2·3^{2t+1}` for `t ≥ 2`

**§1. Exact survivor fraction after `{2,3,5}`.**

*Size.* For `t ≥ 1`, `|S(N_t)| = (3^{2t}-1)/2`; concretely `4, 40, 364, …` for `t = 1,2,3`. Since `N_t = 6·3^{2t}`, the density is `|S|/N_t = (1-3^{-2t})/12 → 1/12`.

*The mod-5 class.* By `two_mul_three_pow_odd_ram_five_j`, `5 | P_{N_t}(6j) ⟺ j ≡ 3·(-1)^t (mod 5)` (using `3^{2t} ≡ (-1)^t mod 5`). Because `2` is invertible mod 5, `|S| = (3^{2t}-1)/2 ≡ 0 (mod 5)` exactly when `t` is even, and `|S| ≡ (4-1)/2 ≡ 4 (mod 5)` when `t` is odd. Hence the removal is **exactly** `|S|/5` for even `t`, and `⌊|S|/5⌋ = (|S|-4)/5` or `⌈|S|/5⌉ = (|S|+1)/5` for odd `t` (the alignment decides which). In all cases

`|S \ {5-class}| = (4/5)(3^{2t}-1)/2 + O(1) = (2/5)·3^{2t} + O(1) = N_t/15 + O(1) ≈ 0.0667·N_t`.

*Correction.* Substituting `3^{2t} = N_t/6` gives `(2/5)·3^{2t} = N_t/15`, not `(2/45)N_t`: the constant is `1/15 ≈ 0.0667`, the `2/45 ≈ 0.0444` figure is off by a factor `2/3`. The qualitative conclusion is unchanged: a **constant positive fraction** of `N_t` survives.

**§2. Budget against `Q_out`.**

`Q_in = {2,3}` is fixed — two primes, independent of `t`. So the survivor set does **not** shrink like `1/(loglog N_t)^2`; it stays `Theta(N_t)`. Available covering primes: `5` always (`Q_ram` always); `73` whenever `t ≡ 1 (mod 3)` (`two_mul_three_pow_six_add_three_ram_seventy_three`); and every split prime `q` with `chi_D(q) = +1`. The primes `{7,11,13,17,19}` never divide `N_t^2+4` for any `t`, so they are never forced `Q_ram` members; when split they remain usable covering primes, when inert they cover nothing.

Heuristic expected uncovered count:

`U(N_t) ≈ |S| · prod_{7 ≤ q ≤ N_t/2, chi_D(q)=+1} (1 - 2/q)`.

Since half the primes are split, `sum_{split q ≤ x} 2/q ≈ 2·(1/2)·loglog x = loglog x`, so the product is `≈ 1/log N_t` and

`U(N_t) ≈ N_t/(15·log N_t) = Omega(N_t/log N_t)`.

The `73` phenomenon contributes only a bounded factor `(1-2/73)` on one third of the `t` values: it cannot move the exponent.

**§3. Comparison with `N = P_r#`.**

For a primorial, `log N ≈ y` and `loglog N ≈ log y`. Its survivor set is already thinned by the small primes, producing **two** independent Euler suppressions of size `1/loglog N` each, so the expected uncovered count is

`U(P_r#) ≈ c' · N / (log N · (loglog N)^2)`.

Ratio: `U(P_r#)/U(N_t) ≈ (loglog N)^{-2}`·(const) — the `N_t` family is **worse by a full factor `(loglog N)^2`**. This is heuristic, not proved; only the exact survivor counts of §1 are formal. It explains the record: `N_1 = 54` has `|S| = 4`, and four residues were hit by `5, 7, 11, 17`; for `t ≥ 2` one would need `prod (1-2/q) ≈ 1/N_t`, i.e. essentially the entire split-prime budget up to `N_t`, and even a complete budget leaves `Theta(N_t/log N_t)` expected survivors.

---
**Summary.** (1) Survivors after `{2,3,5}` are `N_t/15 + O(1)` — a constant fraction, exact mod-5 counts as in §1. (2) With `Q_in` fixed at two primes, the family never gains the `(loglog N)^{-2}` suppression a primorial gets, so expected coverage is only `Theta(N_t/log N_t)`. (3) `N_1 = 54` is a small-`|S|` accident; large `t` is strictly less favourable than `P_r#`.