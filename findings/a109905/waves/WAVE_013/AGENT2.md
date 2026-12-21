# A109905 Wave 13 Agent 2
## Can `k(n-k)+1` be resolved on ANY infinite structured family `n = f(t)` unconditionally?

**Answer: no.** No infinite family is known in which `a(f(t)) > 0` is proved for *all* large `t` unconditionally, apart from families defined by primality itself (`{n prime}`, `{2n-3 prime}`, …).

### Setting
Write `P_n(k) = k(n-k)+1` with `1 ≤ k ≤ n-1`, and `a(n) = #{k : P_n(k) prime}`. Since `P_n(k) = P_n(n-k)`, take `k ≤ n/2`. For fixed `k`, `P_n(k) = kn + (1-k^2)` is linear in `n` with `gcd(k, 1-k^2) = 1`, so Dirichlet yields infinitely many prime values **inside one arithmetic progression**, a density-zero set of `n`.

### 1. Primorial family `n = P_r#`
*Parity.* For `r ≥ 1`, `n` is even. If `k` is odd, `P_n(k)` is even, and `P_n(k) = 2` forces `n = 2`. Hence for `r ≥ 1` every witness has `k` even.

*Fixed-`k` obstruction.* If `q | n` and `k ≡ ±1 (mod q)`, then `P_n(k) ≡ 1 - k^2 ≡ 0 (mod q)`, and `P_n(k) > q` for large `r`. So a fixed `k` fails for all large `r` (`k = 2` dies at `q = 3`, `k = 6` at `q = 5`).

*Varying `k`.* For `k = Q_s` (`s < r`) one gets `P_n(k) ≡ 1 (mod q)` for `q ≤ P_s`; the only small-prime risks are `q ∈ (P_s, P_r]` with `Q_s ≡ ±1 (mod q)` — i.e. `Q_s ± 1` must be `P_r`-rough. Sieving counts `k` avoiding all `±1` classes (about `n ∏(1-2/q) ≍ n/log² n`), but that is only a **necessary** condition: a `P_2`-style sieve produces candidates, not primes. Linnik (`p ≪ Q^L` for the least prime in a class) does not close the gap, because `P_n(k)` is a sparse quadratic form: forcing `P_n(k) = p` needs `p - 1 = k(n-k)`, a divisor pair summing to `n`, which no progression theorem supplies. Even `a(P_r#) > 0` for infinitely many `r` is not implied by the 25% global bound, since primorials have density zero.

### 2. Smooth family `n = 2^a`
For `a ≥ 2`, parity again forces `k` even. `k = 2` gives `2^{a+1} - 3`: prime at `a = 5` (61), composite at `a = 6` (125). `k = 2^{a-1}` gives `2^{2a-2} + 1`, a Fermat-number pattern, not always prime. Each fixed `k` yields one exponential form with no infinitude theorem.

### 3. Factorial family `n = m!` or `m! + 1`
`P_{m!+1}(1) = m! + 1` already fails (`4! + 1 = 25`). No mechanism forces a prime for all `m`.

### 4. General linear-value obstruction
Let `f(t) → ∞` and `k(t)` be any witness; then `P_{f(t)}(k(t)) = k(t)f(t) + 1 - k(t)^2`.
- If `k(t) = k` is bounded, this is a polynomial in `t` of degree `deg f`. For `deg f ≥ 2` it is a Bunyakovsky-type statement, and **no polynomial of degree ≥ 2** is known to take infinitely many prime values. For `deg f = 1` we are back to primes in a single AP, density 0.
- If `k(t)` grows, the value is an unstructured sequence; nothing forces every term prime.

The 25% global bound, and its AP-localised form `PD-1D-BV` (positive density inside `n = cm + d`, `gcd(c,d) = 1`), gives `a(n) > 0` on a **positive proportion** of each AP, never on all of it: density cannot be upgraded to "all" without excluding every remaining composite.

### Summary
- No non-tautological infinite family has `a(f(t)) > 0` for all large `t` unconditionally.
- Fixed `k` dies on primorials via `k ≡ ±1 (mod q)`; varying `k` yields sieve candidates, not primes.
- 25% positive density is the strongest unconditional "all-but-a-set" result; "all `t`" remains open.