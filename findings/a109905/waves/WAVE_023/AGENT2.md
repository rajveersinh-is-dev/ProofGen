# Programme B Report — Project A109905, Wave 23, Agent 2
**Target:** best *purely theoretical* (zero-brute-force) lower bound on an additional zero `N` of A109905.

## 1. Exact bound from `24 ≤ survFactor N` alone

The quoted data are reproduced exactly by
`survFactor N = ∏_{p^a ‖ N} f_p(a)`, with `f_2(a) = 2^{a-1}` and `f_p(a) = p^{a-1}(p-2)` for odd `p`
(`96 → 16`, `240 → 24`, `25 → 15`, `49 → 35`, `64 → 32`, `58 → 27`, `29 → 27`).

Recomputing the small range honestly corrects the prompt's guesswork: `25 → 15`, `26 → 11`, `27 → 9`, `28 → 10`, and **`29 → 27`**. Every `N < 29` has `survFactor N < 24` (the runner-ups are `23 → 21`, `19 → 17`, `17 → 15`). Hence the exact Lean-verified bound is

- **all `N`: `N ≥ 29`;**
- **even `N`: `N ≥ 58`** (`58 = 2·29`, `sf = 27`; no even `N < 58` qualifies).

This is a hard fact, not an estimate, but it is also *nearly vacuous*: `survFactor` grows at most linearly in `N`, so a constant threshold buys only a constant bound.

## 2. Adding the `Q_out` / `P_N(k)` size constraint (`N` even, `|S(N)| ≥ 12`)

Honest status: **no numeric improvement is currently machine-verified.** `primorial_horn_one_bis` (`2^{|Q_in|}·5^{|Q_ram|} ≤ N(N^2+4)`) is an *upper* bound on the primorial content, so on its own it constrains `N` from below only once `|Q_in| + |Q_ram|` is bounded below. The divisibility fact (every `k ∈ S(N)` has `P_N(k)` divisible by some prime `q ≤ N/2+1`, with `q ≥ 7` on `Q_out` and `q ≥ 5` on `Q_ram`) plus `12 ≤ |S(N)|` is a *covering* statement; turning it into `N ≥ 100` or `N ≥ 240` requires a verified covering argument that does not yet exist. I will not claim either.

| Bound | Value | Status |
|---|---|---|
| `survFactor ≥ 24` | `N ≥ 29` | Lean-verified (`no_zero_with_card_S_lt_twelve`) |
| same, even `N` | `N ≥ 58` | Lean-verified + elementary arithmetic |
| `Q_in ∪ Q_ram` covering + `|S(N)| ≥ 12` | **not established** | OPEN |
| cited OEIS computational | `N > 10^9` | CITED_COMPUTATIONAL |

## 3. What separates theory from `N > 10^9`

For a prime `p`, `survFactor p = p - 2 ~ p`: one large prime already reaches threshold `B` at `N ≈ B`. For a primorial `P_r#`, each prime contributes `(p-2)/p`, so `survFactor(P_r#) ~ N/(log N)^2` (not `log log N`). In all cases `survFactor N < N` for `N > 1`, so `survFactor ≥ B` can force at best `N ≳ B`, up to a squared-log factor. To reach `N ≥ 10^k` from `survFactor` alone you would need `B ~ 10^k` — the threshold must grow exponentially in the target. The computational `10^9` bound comes instead from exhaustive exclusion of small `N` using the full `S(N)`/prime-covering structure, which is exactly the structural input the theory track still lacks.

## Summary
1. Pure `survFactor ≥ 24` gives only `N ≥ 29` (even: `N ≥ 58`); the prompt's `26/28` guesses are refuted by direct recomputation.
2. The `Q_out` covering + `|S(N)| ≥ 12` route yields no verified bound yet; `N ≥ 100`/`N ≥ 240` remain OPEN.
3. The only proven pure-theory bound is `N ≥ 29`; `N > 10^9` is CITED_COMPUTATIONAL, not theoretical.