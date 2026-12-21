# Project A109905 Wave 21 Agent 1
## Cyclotomic & Zsigmondy Ramification for `N_t = 2·3^{2t+1}` (and `2·p^{2t+1}`)

**Setting.** Put `m = 2t+1` (odd), `N_t = 2·3^{m}`, so `N_t² + 4 = 4(3^{2m} + 1)`. Let `Q_ram(N)` denote the odd primes dividing `N² + 4`.

### 1. Cyclotomic identity

**Lemma 1.** For odd `m` and any `x`: `x^{2m} + 1 = ∏_{d | m} Φ_{4d}(x)`.

*Proof.* `x^{4m} − 1 = ∏_{e | 4m} Φ_e(x) = (∏_{e | 2m} Φ_e(x))·(∏_{e | 4m, e ∤ 2m} Φ_e(x)) = (x^{2m} − 1)·∏_{e | 4m, e ∤ 2m} Φ_e(x)`. Now `e | 4m` but `e ∤ 2m` exactly when `v₂(e) = 2`, i.e. `e = 4d` with `d | m`. Dividing by `x^{2m} − 1` gives `x^{2m} + 1 = ∏_{d | m} Φ_{4d}(x)`. ∎

At `x = 3`: `3^{4t+2} + 1 = ∏_{d | 2t+1} Φ_{4d}(3)`. Checks: `t=0`: `Φ₄(3)=10=2·5`; `t=1`: `10·73=730=3⁶+1`; `t=2`: `10·5905=59050=3^{10}+1`, and `5905=5·1181`.

### 2. Zsigmondy: one new prime per divisor

**Lemma 2.** For each `d | m`, there is a prime `q_d | Φ_{4d}(3)` with `ord_{q_d}(3) = 4d`; hence `q_d ≡ 1 (mod 4d)` and `q_d ≥ 4d+1`.

*Proof.* Apply Zsigmondy to `3^{4d} − 1` with `n = 4d ≥ 4`. The exceptions are `n = 2` (impossible) and `(a,n) = (2,6)` (base is `3`; also `4d ≠ 6`). So a primitive prime `q_d` exists; primitivity gives `q_d | Φ_{4d}(3)` and `ord_{q_d}(3)=4d`. ∎

**Membership.** `4d | 4m` but `4d ∤ 2m` (since `v₂(2m)=1`), so `q_d | 3^{4m}−1` yet `q_d ∤ 3^{2m}−1`; thus `3^{2m} ≡ −1` and `q_d ∈ Q_ram(N_t)`.

**Distinctness.** `ord_{q_d}(3) = 4d`, so `d ≠ d′ ⟹ q_d ≠ q_{d′}`. Since `ord₅(3) = 4`, a primitive `q_d` can equal `5` only for `d = 1` (indeed `Φ₄(3)=2·5`). For `d = 5`: `Φ₂₀(3) = 5905 = 5·1181`, so `gcd(Φ_{4d}(3),4d)` can be `5`; but `ord₅(3)=4≠20`, while `1181 ≡ 1 (mod 20)` is primitive, so `q₅ = 1181`. In general only primes dividing `4d` can be non-primitive, and none of them has order `4d` for `d > 1`.

### 3. Lower bound and why it is insufficient

**Theorem 3.** `|Q_ram(2·3^{2t+1})| ≥ τ(2t+1)` unconditionally. More generally, for every odd prime `p`, `|Q_ram(2·p^{2t+1})| ≥ τ(2t+1)`: the same factorization `p^{2m}+1 = ∏_{d|m} Φ_{4d}(p)` holds, and Zsigmondy for `p^{4d}−1` has no exception (`n = 4d ≥ 4`, `n ≠ 6`, `p` odd).

**Insufficiency.** The post-`{2,3,5}` sieve leaves `N_t/15 + O(1) = Θ(N_t)` survivors. Meanwhile `τ(2t+1) ≤ exp(O(log(2t+1)/log log(2t+1))) = (log N_t)^{o(1)}`. Even the total prime count is small: each odd prime divisor is `≥ 5` and `v₂(N_t²+4)=2`, so `|Q_ram(N_t)| ≤ log₅(N_t²+4) = O(log N_t)`. Thus `τ(2t+1) ≤ |Q_ram| ≤ O(log N_t)`, while survivors are `Θ(N_t)`; the covered fraction is at most `O(log N_t / N_t) → 0`. The Zsigmondy bound proves `|Q_ram| → ∞` but cannot account for a positive proportion of survivors; a Θ(N)-scale (analytic/averaged) input is required.

---
**Summary.** Cyclotomy gives `3^{2m}+1 = ∏_{d|m} Φ_{4d}(3)` exactly.
Zsigmondy yields distinct `q_d ≡ 1 (mod 4d)`, so `|Q_ram| ≥ τ(2t+1)` for `2·p^{2t+1}`.
But `τ(2t+1) = (log N_t)^{o(1)}` cannot cover `Θ(N_t)` survivors.