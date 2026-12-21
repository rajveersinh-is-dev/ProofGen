# Programme B — Cross-family covering-margin comparison (A109905, Wave 20 Agent 4)

**Conventions.** Density is a fraction of `N`. Local factors: `1/2` at `2`; `(1-2/p)` for odd `p | N`; `(1-2/q)^{1/2} ~ (1-1/q)` for `q ∤ N`, `q <= N/2`.

## Table (fraction of `N`)

```
Family              Q_in density        split factor          at N=10^9    N -> inf
1. 2^a              N/4   = 0.2500      log 3 / log N          1.33e-2      0.275  / log N
2. 2*3^{2t+1}       N/12  = 0.0833      log 5 / log N          6.47e-3      0.134  / log N
   (with 5 factor)  N/15  = 0.0667      log 7 / log N          5.18e-3      0.130  / log N
3. 2*3^b*5^c        N/20  = 0.0500      log 7 / log N          4.70e-3      0.0973 / log N
4. P_r#             0.4162/(loglog N)^2  log p_{r+1}/log N    7.6e-3       0.416/(log N loglog N)
```

## Checks

**A. Family 2: `N/12`, not `N/18`.** `N_n = 3^{2t} = N/6`; with the 2-part `(N/2)(1/2)(1/3) = N/12 = 0.0833 N`. The `N/18` entry was off by `2/3`. With the 5-condition: `(1-2/5)(N/12) = N/20 = 0.050 N`, i.e. the *same* density as Family 3, not `0.0444 N`. The quoted `(4/5)(N/12) = N/15` uses the single-power convention `(1-1/p)`; that convention must then also replace `3/5` by `4/5` in Family 3. Two conventions cannot coexist silently.

**B. Family 3: `N/20` is correct.** `(N/2)(1/2)(1/3)(3/5) = N/20 = 0.050 N`.

**C. Cancellation: `1/(log N loglog N)` is correct.** `(log p_r)^{-2} * (log p_r/log N) = 1/(log N log p_r)`, and `log p_r ~ loglog N`. Exponent of `loglog` is **1**.

**But the consequence is the opposite of the claim.** Comparing all four families, `P_r#` does *not* beat the others: `F4/F1 = 1.51/loglog N`, `F4/F2 = 3.1/loglog N`, `F4/F3 = 4.3/loglog N`. So `F4 > F1` only for `N <~ 44`, `F4 > F2` only for `N <~ 4e9`, `F4 > F3` for `N <~ 2e31`. The "beats by `loglog N`" statement compares `Q_in` factors alone and forgets that the competitors' split products start at `3, 5, 7` (constants `log 3, log 5, log 7`) while `P_r#`'s starts at `p_{r+1} ~` the `loglog N` region. That `loglog N` gain is exactly what the correction restores, and nothing more.

**D. Constants.** `(1/2) prod_{3 <= p <= y}(1-2/p) ~ (C_2/2)e^{-2gamma}/(log y)^2 = 0.185/(log y)^2`. At `P_10#`: `0.185/(log 29)^2 = 0.0163`, consistent with the quoted exact `0.01659` (and my direct product `0.0332` is exactly twice it, so the exact entry carries one extra halving). `0.4162` is not reproducible: `2C_2 e^{-2gamma} = 0.7413`, halved `0.371`.

## Summary

1. Confirmed: Family 2 is `N/12 = 0.0833 N` (not `N/18`); Family 3 is `N/20`; the `loglog` exponent after cancellation is **1**, not 2.
2. At `N = 10^9`: `2^a` (0.0133) > `P_r#` (0.0076) > `2*3^{2t+1}` (0.0065) > `2*3^b*5^c` (0.0047).
3. Asymptotically `2^a > 2*3^{2t+1} > 2*3^b*5^c > P_r#`; the corrected exponent removes `P_r#`'s claimed advantage over `2^a`, and the `0.4162` constant should be re-derived (best current value `0.185`).