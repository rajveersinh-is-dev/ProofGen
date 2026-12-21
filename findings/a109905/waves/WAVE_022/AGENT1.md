# A109905 Wave 22 Agent 1
## Exact Congruence Characterization of `q ∈ Q_ram(N)` and Generalization Beyond `2 · 3^{2t+1}`

### 1. Exact membership for `q ∈ {5, 13, 17, 29, 37}`

For odd `q`, `q ∈ Q_ram(N)` iff `q ∤ N` and `N² ≡ -4 (mod q)`. Since `-4 = 4·(-1)` and `4` is a square, a root exists iff `-1` is a quadratic residue, i.e. iff `q ≡ 1 (mod 4)`; the two roots are `±r_q`. I verified every supplied pair by squaring:

| `q` | supplied `±r_q` | check | verdict |
|---|---|---|---|
| 5 | {1,4} | `1+4=5`, `16+4=20=4·5` | ✓ |
| 13 | {3,10} | `9+4=13`, `100+4=104=8·13` | ✓ |
| 17 | {2,15} | `4+4=8`, `225+4=229 ≡ 8` | ✗ |
| 29 | {12,17} | `144+4=148 ≡ 3`, `289+4=293 ≡ 3` | ✗ |
| 37 | {12,25} | `144+4=148=4·37`, `625+4=629=17·37` | ✓ |

Two entries are wrong. Solving `r² ≡ -4`: for `q = 17`, `8²+4=68=4·17` and `9²+4=85=5·17`, so the correct pair is **{8,9}**; for `q = 29`, `5²+4=29` and `24²+4=580=20·29`, so the correct pair is **{5,24}**.

### 2. `N = 2 · 3^b · 7^c` and the general periodic criterion

Let `q ≡ 1 (mod 4)` with `q ∉ Q_in(N)` (i.e. `q ∤ N`). Pick `s` with `s² ≡ -1 (mod q)`; then `r_q = ±2s` and `±r_q = {2s, -2s}`. Hence
`q ∈ Q_ram(N) ⟺ 2·3^b·7^c ≡ ±2s ⟺ 3^b·7^c ≡ ±s (mod q)`,
since `2` is invertible. The left side depends only on `b mod ord_q(3)` and `c mod ord_q(7)`, so membership is periodic; squaring removes the sign: `(3^b 7^c)² ≡ -1 (mod q)`.

**`q = 5`.** Here `s = 2` (`2² ≡ -1`), `r_5 = ±1`. From `2·3^b·2^c ≡ ±1` and `2⁻¹ ≡ 3 (mod 5)`: `3^b·2^c ≡ ±3`. Using `2 ≡ -3` gives `(-1)^c 3^{b+c} ≡ ±3`. Since `ord_5(3) = 4` and `{±3} = {3, 2} = {3¹, 3³}`, the condition is `b + c ≡ 1 or 3 (mod 4)` when `c` is even, and the same set when `c` is odd; both collapse to **`b + c` odd**.

Checks: `(b,c) = (1,0)`, `N = 54`: `54² + 4 = 2920 = 5·584`, and `54 ≡ 4 ≡ -1 (mod 5)`. `(b,c) = (0,1)`, `N = 14`: `14² + 4 = 200 = 5·40`, and `14 ≡ 4 ≡ -1 (mod 5)`.

**General `N = 2 · ∏ p_i^{a_i}`.** Membership is `∏ p_i^{a_i} ≡ ±s (mod q)`: a congruence condition on the vector `(a_i mod ord_q(p_i))`, with period dividing `lcm_i ord_q(p_i)`, which divides `q - 1`.

### 3. Structural obstruction for `P_r#`

`P_r# = ∏_{i ≤ r} p_i`. For `r ≥ 3`, `5 = p_3 ∣ P_r#`, so `5 ∈ Q_in(P_r#)`; likewise every `q ≤ p_r` lies in `Q_in(P_r#)`. Since `Q_ram` and `Q_in` are disjoint, `Q_ram(P_r#) ⊆ {primes q > p_r}`: the primorial saturates the small-prime range and forces every ramified prime above `p_r`. Contrast `N = 2·p^{2t+1}`, which has one odd prime factor, leaving most `q` outside `Q_in(N)`; there the Wave 21 Zsigmondy bound gives `|Q_ram(2·p^{2t+1})| ≥ τ(2t+1)`. The primorial's abundance of small factors is exactly what kills small ramified primes.

---

**Summary**
- `q ∈ Q_ram(N)` iff `q ≡ 1 (mod 4)`, `q ∤ N`, and `N ≡ ±r_q (mod q)` with `r_q² ≡ -4`.
- Two supplied pairs fail (`q = 17, 29`); the correct pairs are `{8,9}` and `{5,24}`.
- For `N = 2·3^b·7^c`, `q = 5` reduces to `b + c` odd; generally the criterion is periodic modulo `ord_q(p_i)`, and primorials push all ramified primes above `p_r`.