# Project A109905 — Wave 7, Agent 3

## 1. Wave 6 correction: accepted

In DHR / Halberstam–Richert / Iwaniec–Kowalski the *lower*-bound function is monotone **increasing**: `f_κ(s) = 0` for `0 < s ≤ β_κ`, `f_κ(s) > 0` for `s > β_κ`, `lim_{s→∞} f_κ(s) = 1`. It is the *upper* function that decreases, `F_κ(s) ≥ 1`, `F_κ(s) → 1` from above. Note also `f_κ` is decreasing in `κ`, so `f_2 ≤ f_1`; hence the value `f_1(4) = 2e^γ log 3 / 4 ≈ 0.978` does **not** transfer to `f_2(4) ≥ 1/2`. No value of `β_2` is used anywhere below.

## 2. Fundamental lemma for κ = 2 (exact form)

Let `A ⊆ ℤ`, `|A| = X`, `P` a set of primes, `z ≥ 2`, `D ≥ 1`,
`V(z) = ∏_{p|P, p<z}(1 − ω(p)/p)`, `s = log D / log z`, and
`R = Σ_{d|P(z), d≤D} |A_d − ω(d)X/d|`.
Then (IK Thm 6.1/6.9; HR Thm 2.5)

```
S(A,P,z) ≥ X V(z) f_2(s) − R .
```

This is unconditional once `R` is controlled; the whole task is to replace `f_2` by an explicit elementary bound.

## 3. Explicit elementary bound `E_2(s) ≤ 1/2`

Brun's pure sieve with even truncation `2t` gives, for `P(z) = ∏_{p∈P, p<z} p`,

```
S(A,P,z) ≥ X V(z) (1 − E_2(s)) − R,   E_2(s) ≤ Σ_{j≥2t} e_j / V,
```

where `e_j = Σ_{d|P(z), ω(d)=j} 1/d ≤ (Σ_{p|P, p<z} ω(p)/p)^j / j!`. With `ω(p) ≤ 2` and `Σ_{p<z} 1/p ≤ log log z + 1`, we get `e_j ≤ u^j/j!` with `u = 2(log log z + 1)`. Using `u^j/j! ≤ (eu/j)^j` and the auxiliary hypothesis `log log z ≤ log s` (automatic when `log D ≤ s²`), set `u = 2(log s + 1)` and `2t = ⌈8(log s + 1)⌉ = ⌈4u⌉`. Then `eu/2t ≤ e/4`, so

```
E_2(s) ≤ (e/4)^{2t} / (1 − e/5) ≤ 2 (e/4)^{2t} .
```

At `s_0 = 20`: `log 20 ≈ 2.996`, `u ≈ 7.99`, `2t = 32`, and `2(e/4)^{32} ≈ 2e^{−12.4} < 10^{−5} ≪ 1/2`. Even `s_0 = 8` gives `2t = 25` and `< 10^{−4}`. So `E_2(20) ≤ 1/2` holds with a huge margin, and no numerical root-finding of a differential equation is involved.

## 4. Substitution into Theorem J2

The exact level `D`, the remainder bound `R ≤ ¼ L V(z)`, and the constants `K, C_0, D_0` live in the Theorem J2 statement of the repository, which I do not have in this session. Symbolically, once `g_2(M;A) ≤ K r^{C_0}(log r)^{D_0}` (odd squarefree `M`, `r = ω(M) ≥ 2`, uniform in `A`) is established, and `r = O(log N)`, the Horn I elimination yields `g_2 ≪ (log N)^{C_0}(log log N)^{D_0}`, hence `max Q ≫ N^{1/C_0}(log N)^{−D_0/C_0}`. **This is conditional on the J2 bound and on the relation between `Q` and `N`; it is not a proof of anything about A109905.**

## 5. Constants flagged for Python verification

- `u ≤ 2 log s + 2`, i.e. the auxiliary hypothesis `log log z ≤ log s`.
- `Σ_{p<z} 1/p ≤ log log z + 1` (true constant ≈ 0.261 + 1).
- `(e/4)^{2t}/(1−e/5)` at `s = 8, 20`.
- `D`, `R ≤ ¼ L V(z)`, `K`, `C_0`, `D_0`, and the `Q`–`N` exponent relation from J2.

**Summary.** (1) `f_κ` is increasing, `f_κ → 1`; `F_κ` is the decreasing one. (2) With `P(z)` truncated at `2t = ⌈8(log s+1)⌉`, `E_2(s) ≤ 2(e/4)^{2t} < 10^{−5}` at `s_0 = 20`, so `f_2(s_0) ≥ 1/2` elementarily. (3) The explicit exponents `C_0, D_0` and the `max Q` bound follow only conditionally from J2 and must be checked against the repository statement.