# Project A109905 · Wave 11 · Agent 4

**Question:** can `g_2(M; A)` be pushed below `r^5` toward `r^{4.27}`, and where exactly is the frontier of Programme B?

## 1. Arbitrary `s > beta_2`: what the DHR sieve gives immediately

The dimension-2 beta-sieve (Diamond–Halberstam–Richert) is a theorem for every fixed `s = log X / log z` with `f_2(s) > 0`. Since `f_2(beta_2) = 0` and `f_2 > 0` on `(beta_2, ∞)`, every `s = beta_2 + eps` with `0 < eps < 5 - beta_2` is admissible and yields

`g_2(M; A) <= K_eps r^{beta_2+eps} (log r)^{L(eps)}`, `K_eps = K / f_2(beta_2+eps)`.

So **yes, formally**: the exponent `4.27` (or any `s > beta_2`) is obtained from DHR with no new mathematics, and in `N` it gives `|Q_out| >> N^{1/(beta_2+eps)} / (log N)^{...}`, i.e. `N^{0.23433 - c eps}`. Three caveats are essential.

- **The log power is not improved.** In the DHR conversion the factor `W(z) = prod_{p<z}(1 - 2/p) ~ c_2 (log z)^{-2} = c_2 s^2 (log X)^{-2}` fixes the log exponent through the sieve dimension; the only further `s`-dependence is the multiplicative constant `F_2(s)`, bounded on `[beta_2, 5]`. Lowering `s` from 5 to 4.27 therefore cannot beat the published bookkeeping `(log r)^8`, `(log N)^{8/5}`; at best it matches it with a larger constant. The exact exponent at `s = 4.27` must be read off the `F_2` table, not guessed.
- **`K_eps` blows up**: `f_2` vanishes linearly at `beta_2`, so `K_eps ~ C/eps`.
- **`s = beta_2` is unavailable** (`f_2(beta_2) = 0`).

Hence the honest statement is a limit form: for every `delta > 0`, `|Q_out| >>_delta N^{1/beta_2 - delta}/(log N)^{A}`, with no uniformity in `delta`.

## 2. Iwaniec's shifted sieve: dimension 1 vs dimension 2

In dimension 1, `beta_1 = 2` (`f_1(2) = 0`). Iwaniec's 1978 optimization of the Rosser–Iwaniec linear sieve attains `g(M) << r^2 (log r)^2`**, exactly the parity-barrier exponent `beta_1`**, with a near-optimal log power. The improvement was in the log power and in the admissible range of the weights, never in the exponent below `beta_1`: no pure sieve can cross `s = 2` in dimension 1.

In dimension 2 the parity barrier sits at `beta_2 = 4.2665`. A bound `g_2(M; A) << r^2 (log r)^C` would lie far below it and would amount to positive-proportion twin-prime-type information; sieves cannot separate numbers with an even number of prime factors from those with an odd number, however the weights are optimized. **No such theorem exists** in DHR, Heath-Brown, Maynard, or Iwaniec's descendants; Ford–Konyagin's method is not of sieve type and does not transfer. The frontier of Programme B is exactly `r^{beta_2 + o(1)} = r^{4.2665...}`: proved (DHR), sharp for pure sieve, and breakable only with Type-II/parity-breaking input. That is proved; everything below is open.

## 3. The zeros `N` in `{6, 30, 54}`

Data: `N = 6`: `Q_in = {2,3}`, `Q_ram = {}`, `Q_out = {}`, count `2`. `N = 30`: `Q_in = {2,3,5}`, `Q_ram = {}`, `Q_out = {7}`, count `3`. `N = 54 = 2·3^3`: `Q_in = {2,3}`, `Q_ram = {5}`, `Q_out = {7,11,17}`, count `3`.

With `c = 1 + 2/log_2 5 = log_5 20 = 1.861353...`:

| `N` | `log_2 N` | `c·log_2 N + 1` | `|Q_in|+|Q_ram|` |
|---|---|---|---|
| 6 | 2.584963 | 5.81156 | 2 |
| 30 | 4.906891 | 10.13346 | 3 |
| 54 | 5.754888 | 11.71188 | 3 |

All three satisfy `|Q_in| + |Q_ram| <= (1 + 2/log_2 5) log_2 N + 1`, with slack at least `3.8`. Equivalently `2^{|Q_in|+|Q_ram|} <= 2 N^{log_5 20}`, since each listed prime is `>= 2`: the products `6, 30, 30` are all below `2 N^{log_5 20}` (`56.2, 1152, 3352`). Consistency with J2/J2-Brun is automatic: for `N = 6, 54` the odd squarefree part is `M = 3`, so `r = 1` and the hypothesis `r >= 2` is not met; for `N = 30`, `M = 15`, `r = 2`, and the asymptotic lower bound has an unspecified constant, so it carries no content at these sizes. Only Horn I-bis has content here, and it holds.

---
1. DHR gives `r^{beta_2+eps}` for every `eps > 0` at once, with worse constants and no better log power; `r^{4.2665}` is the limit.
2. The parity barrier blocks `r^2 (log r)^C` in dimension 2; Programme B's frontier is exactly `r^{beta_2+o(1)}`.
3. The three zeros satisfy Horn I-bis with wide margin, and J2's hypotheses are vacuous or non-quantitative there.