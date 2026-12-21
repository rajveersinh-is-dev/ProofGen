## A109905 Wave 22 Agent 3: Mechanism of the `|a|`-Dependence in BFI Theorem 10

### 1. Where `|a|` actually enters the dispersion method

In BFI (Acta Math. 1986) Theorem 10 one bounds

`S(Q) = Σ_{q≤Q} λ_q (π(x;q,a) − π(x)/φ(q))`, `Q = x^{4/7−ε}`, `(a,q)=1`, `a ≠ 0` fixed.

The dispersion step is Cauchy–Schwarz over `q`, which reduces the problem to counting pairs `n_1 ≡ n_2 ≡ a (mod q)` and, after completing sums, to Kloosterman sums `K(m, an; q) = Σ_{t mod q, (t,q)=1} e((mt + an t̄)/q)` with the Weil bound `|K(m,an;q)| ≤ (m,an,q)^{1/2} q^{1/2} τ(q)`. This is the *only* place `a` enters:

- **`a` fixed (BFI Thm 10 as stated).** Since `(a,q)=1`, `(m, an, q) = (m, n, q)`: `|a|` cancels out of the gcd, the main term `x/φ(q)` is `a`-independent, and `a` merely rotates the character. The exponent `4/7` is insensitive to the value of `a`.
- **`|a| ≤ (log x)^C`.** The gcd is now at most `|a|`, so Weil degrades by `|a|^{1/2} = (log x)^{C/2}`, absorbed into `x^ε`. The exponent `4/7` survives unchanged.
- **`a = a(q) = −k_2^{-1} b mod q`.** Here the family is `q | k_2 n + b`. For pairs, `q | k_2(n_1 − n_2)`, hence `q | (n_1 − n_2)` whenever `q ∤ k_2`: the off-diagonal shape is *unchanged*. `a(q)` enters (i) as the shift `n = mq + a(q)` producing `e(−k_2^{-1} b m / q)`, a fixed additive character once `b` is fixed and independent of `q`, and (ii) through `gcd(m, b, q) ≤ |b k_2|`, a loss `(log X)^3 ⊂ x^ε` since `|b| ≤ (log X)^6`. The exceptional `q | k_2` are confined to the fixed finite set of primes dividing `k_2 ≤ (log X)^2`, contributing `≪ x Σ_{q|k_2} 1/q ≪ x log log log X = o(x log Q)`. So the varying residue costs nothing beyond `x^ε`.

### 2. Proved vs `CITATION_GAP`

What is *structurally* clear: `k_2 p ≡ −b (mod q)` with fixed small integers `k_2, b` is a linearly-twisted family, not an arbitrary `a_0(q)`; the dispersion analysis multiplies the residue by `k_2^{-1}` (`gcd(k_2,q)=1` almost always) or shifts `m`, and the `|b|`-loss is polylogarithmic. What is **not** proved: that BFI's Theorem 10, as printed, covers this twisted congruence with `Q = x^{4/7−ε}`. Accordingly `28.57%` (`2/7`, the BFI normalisation of `4/7`) and `29.27%` (Wu 2004) remain **`CITATION_GAP`** until BFI 1986, Fouvry 1987, and Maynard 2020 are checked line-by-line for a `c p ≡ −b (mod q)` formulation.

### 3. Density caveat

Any positive-density bound `< 1` leaves Outcome B (`100%`) open; only a full-density theorem would close it.

---
**Summary.** `|a|` enters only through `gcd(m, an, q)` in Weil; fixed or polylogarithmic `a` is harmless, and `a(q) = −k_2^{-1} b mod q` reduces to the twisted family `q | k_2 n + b` with polylogarithmic loss.
The mechanism is understood; the constants `28.57%` and `29.27%` remain `CITATION_GAP` pending line-by-line source verification.
Any density `< 1` leaves Outcome B (`100%`) open.