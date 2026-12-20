# AGENT 1 — Wave 1: Algebraic Structure and Theorem Reduction

**Project A109905 (OEIS A109905).** Agent 1 of 5.
**Scope:** centered form, prime-factor forcing, shift/gcd identities, irreducibility/splitting,
ranked lemma table, Lean 4 signatures.
**Rules honoured:** no brute force, no integer scanning for zeros; all computations below are
exact symbolic identity checks (`uv run --with sympy`, identities only). No file under
`ProofGen/` was edited.

## 0. Executive summary and honest status

| Item | Status |
|---|---|
| Terminal question (Outcome A vs B) | **OPEN** — untouched by this report |
| n²+4 never a square; P_n irreducible over ℚ | **PROVED** (§1) |
| Splitting field of P_n is ℚ(√(n²+4)); over ℚ(√D) iff D ≡ n²+4 (mod squares) | **PROVED** (§4) |
| No residue-class substitution `k = a·j+b` ever factors P_n over ℚ (n ≥ 1, a ≥ 1) | **PROVED** (§4) |
| Parametric `n = g(m)`, g ∈ ℚ[m]: factors over ℚ(m) only for g ∈ {0, ±3/2} | **PROVED** (§4) |
| Killed / surviving residue sets for general `M = ∏ p_i^{e_i}`, exact count `M·δ(M)` | **PROVED** (§2) |
| Exact congruences of `f_m(j) = 36j(m-j)+1` mod 8, 9, 16, 36, 72 and 2-/3-adic valuations | **PROVED** (§2) |
| Exact QR criterion `q ∣ f_m(j) ⟺ 9(m-2j)² ≡ 9m²+1 (mod q)` | **PROVED** (§2) |
| Bézout identity and resultant gcd bound | **PROVED** (§3) |
| No full-period covering is possible (density `∏(1-2/q) > 0`) | **PROVED** (§5) |
| Every zero > 1 is `≡ 6 (mod 12)` | **CANDIDATE** (3 data points, no proof) |
| Existence/uniqueness of further zeros | **OPEN** |

The reductions below *sharpen* the problem but do not decide it. Both terminals remain gated by a
Bunyakovsky-type prime-existence question for the quadratic `36j(m-j)+1` (Programme A) or by an
explicit interval covering (Programme B).

---

## 1. Deep analysis of the centered form

Throughout, `P_n(k) = k(n-k)+1` for `n, k ∈ ℕ`, and `d := n - 2k` (so `d ≡ n (mod 2)`).

### Lemma 1.1 (centered identity, exact)
For `0 ≤ k ≤ n`:
```
4·P_n(k) = n² + 4 − d²,   d = n − 2k.
```
Equivalently `P_n(k) + k(n-k) = ... ` in the form `P_n(k) = d²/... ` no: the exact content is
`4k(n-k)+4 = n²+4−(n−2k)²`.
**Proof.** `n²+4−(n−2k)² = n²+4−n²+4nk−4k² = 4nk−4k²+4 = 4(k(n−k)+1)`. ∎
(Already kernel-verified in `BasicLemmas.four_mul_P_add_sq` / `four_mul_P_int`.)

Because `k ≤ n/2` forces `0 ≤ d ≤ n−2`, the centered form says `P_n(k)` is determined by the
single distance `d` from the "center" `n/2`, and `P_n` is strictly decreasing in `d`.

### Lemma 1.2 (n²+4 is never a square)
For every `n ≥ 1` and every `s ∈ ℚ`, `s² ≠ n² + 4`.
**Proof.** First for integers. If `n ≥ 2`, then `n² < n²+4 < (n+1)² = n²+2n+1`
(the right inequality is `4 < 2n+1`, true for `n ≥ 2`), so `n²+4` lies strictly between two
consecutive squares. For `n = 1`, `4 < 5 < 9`. Now suppose `(p/q)² = n²+4` with `p,q ∈ ℤ`,
`q ≠ 0`, `gcd(p,q) = 1`. Then `p² = q²(n²+4)`, so `q² ∣ p²`, hence `q ∣ p`, hence `q = ±1`.
Thus `n²+4` would be an integer square, contradiction. ∎
**Corollary.** For `n ≥ 2`, `⌊√(n²+4)⌋ = n`; the nearest square `n²` is exactly `4` below and the
next square `(n+1)²` is exactly `2n−3` above.

### Lemma 1.3 (near-square exact relations)
For `n ≥ 2`:
```
n² + 4 = (n+1)² − P_n(2)        (since P_n(2) = 2n−3),
n² + 4 = (n+2)² − 4·P_n(1)      (since P_n(1) = n).
```
**Proof.** `(n+1)² − (2n−3) = n²+2n+1−2n+3 = n²+4`; `(n+2)² − 4n = n²+4n+4−4n = n²+4`. ∎
So the "distance to the nearest square" is itself one of the sequence values: the excess of
`(n+1)²` over `n²+4` is exactly `P_n(2)`. This is the precise sense in which `n²+4` is "one
sequence value below a square". It gives no factorization of `P_n(k)` because `n²+4` itself is
not a square (Lemma 1.2).

### Lemma 1.4 (even n)
For `n = 2t` and `0 ≤ k ≤ 2t`:
```
P_{2t}(k) = t² + 1 − (t−k)².
```
**Proof.** `4P = 4t²+4−(2t−2k)² = 4(t²+1−(t−k)²)`. ∎
Moreover `t²+1` is never a square for `t ≥ 1` (same proof as Lemma 1.2), so `P_{2t}` is
irreducible over ℚ for every `t ≥ 1` (as a polynomial in `k`).

### Lemma 1.5 (n = 6m, centered on 9m²+1)
For `n = 6m`, `k = 6j` with `0 ≤ j ≤ m`:
```
P_{6m}(6j) = 9m² + 1 − 9(m−2j)² = 9(m−r)(m+r) + 1,   r = m − 2j.
```
**Proof.** `36j(m−j)+1 = 9m²+1 − 9(m−2j)²` (expanded: `9m²+1−9(m²−4mj+4j²) = 36mj−36j²+1`);
and `9(m²−r²)+1 = 9(m−r)(m+r)+1`. ∎
`9m²+1` is never a square for `m ≥ 1`: `(3m)² < 9m²+1 < (3m+1)²` since `6m+1 > 1`.
So the "center value" `P_{6m}(3m) = 9m²+1` (when `m` is even) is always strictly between `(3m)²`
and `(3m+1)²`.

### Theorem 1.6 (norm interpretation)
Let `n ≥ 1`, `K = ℚ(√(n²+4))`, `α = (n+√(n²+4))/2 ∈ K`. Then for all `k`:
```
P_n(k) = −N_{K/ℚ}(k − α) = N_{K/ℚ}(α − k).
```
For `n = 6m`, with `s = √(9m²+1)` and `K = ℚ(s)`:
```
P_{6m}(6j) = N_{K/ℚ}(s + 6j − 3m) = (s+6j−3m)(s−6j+3m).
```
**Proof.** `N(k−α) = (k−α)(k−ᾱ) = k² − (α+ᾱ)k + αᾱ = k² − nk − 1 = −P_n(k)`, using
`α+ᾱ = n`, `αᾱ = (n²−(n²+4))/4 = −1`. For `n = 6m`, `n²+4 = 4(9m²+1)` so `K = ℚ(s)`,
`α = 3m+s`, and `(s+6j−3m)(s−6j+3m) = s² − (6j−3m)² = 9m²+1 − 36j²+36jm−9m² = 36j(m−j)+1`. ∎
**Consequence.** Every prime divisor `q` of `P_n(k)` is a norm divisor, hence is **split or
ramified** in `K`; equivalently `(n²+4 | q) ≠ −1` (i.e. `q ∣ n²+4` or `n²+4` is a quadratic
residue mod `q`). This is exactly `Divisibility.not_dvd_P_of_not_isSquare`, now with the
norm-theoretic meaning.

---

## 2. Exact prime-factor forcing reductions

### 2.1 General `p ∣ n`: exact value mod p
**Lemma 2.1.** If `p ∣ n` and `k ≤ n`, then `P_n(k) ≡ 1 − k² (mod p)`.
**Proof.** `P = k(n−k)+1 ≡ k(0−k)+1 = 1−k² (mod p)`. ∎

**Lemma 2.2 (killed classes).** For `p ∣ n` and `p < P_n(k)` (true whenever `k ≥ 1`, `p < n`,
since `P_n(k) ≥ n`), `p ∣ P_n(k) ⟺ k² ≡ 1 (mod p)`. Explicitly:
- `p = 2`: killed set `K_2 = {1}` (k odd); surviving `S_2 = {0}`.
- `p` odd: killed `K_p = {1, p−1}`; surviving `S_p = ℤ/p ∖ {±1}`, `|S_p| = p−2`.
**Proof.** `p ∣ P ⟺ 1−k² ≡ 0`. For odd prime `p`, `k² ≡ 1 ⟺ (k−1)(k+1) ≡ 0 ⟺ k ≡ ±1`.
For `p = 2`, `k² ≡ 1 ⟺ k` odd. ∎

### 2.2 Counting survivors for `M = ∏ p_i^{e_i}`
**Theorem 2.3.** Let `M ≥ 1`. The surviving set mod `M`
```
S(M) = { k mod M : ∀ p^e ∥ M,  p ∤ P_M(k) }
```
is a CRT product `∏_{p^e ∥ M} S(p^e)`, where the condition depends only on `k mod p`:
```
|S(p^e)| = p^{e−1}(p−2)  (p odd),     |S(2^e)| = 2^{e−1}.
```
Hence
```
|S(M)| = M · δ(M),   δ(M) = (1/2 if 2 ∣ M else 1) · ∏_{odd p ∣ M} (p−2)/p.
```
**Proof.** `p ∤ P` depends only on `k mod p` (Lemma 2.1), and each residue mod `p` lifts to
`p^{e−1}` residues mod `p^e`. Multiplicativity is CRT. ∎

Examples (exact, by CRT):
```
M = 6   : S = {0} mod 6,        δ = 1/6.
M = 30  : S = {0, 12, 18} mod 30, δ = 1/10.
M = 54  : S = {0,6,12,…,48} mod 54, δ = 1/6.
M = 210 : |S| = 15,             δ = 1/14.
```
**Reading.** The more small odd primes divide `n`, the thinner the surviving candidate set. A zero
`n` must make *every* survivor `P_n(k)` composite; the survivors for `n = 6m` are exactly
`k = 6j`, `1 ≤ j ≤ ⌊m/2⌋`.

### 2.3 The case `p = 5`
For `5 ∣ n`, `P_n(k) ≡ 1−k² (mod 5)`:
```
k mod 5 :  0   1   2   3   4
P mod 5 :  1   0   2   2   0
```
So `k ≡ ±1` is killed; `k ≡ 0` gives `P ≡ 1`; `k ≡ ±2` gives `P ≡ 2`. In particular a prime
`P_n(k)` with `5 ∣ n` must satisfy `P ≡ 1 or 2 (mod 5)`. More generally, on the surviving set the
value `1−k²` ranges over `{1} ∪ {1−s : s ∈ QR_p^*, s ≠ 1}`, exactly `(p−1)/2` distinct nonzero
values: for `p = 7` they are `{1,4,6}`, for `p = 11` `{1,3,7,8,9}`.

### 2.4 Exact congruences of `f_m(j) = 36j(m−j)+1 = P_{6m}(6j)`
All follow from `f_m(j) − 1 = 36j(m−j) = 2²·3²·j(m−j)`. Verified symbolically; the exact
statements:
```
f ≡ 1 (mod 4),  f ≡ 1 (mod 9),  f ≡ 1 (mod 36)            for all m, j.
f ≡ 5 (mod 8)  iff  2 ∣ m and j odd;   else f ≡ 1 (mod 8).
f ≡ 37 (mod 72) iff  2 ∣ m and j odd;  else f ≡ 1 (mod 72).
v₂(f−1) = 2 + v₂(j) + v₂(m−j),      v₃(f−1) = 2 + v₃(j) + v₃(m−j).
f ≡ 1 (mod 27) if 3 ∣ j(m−j); ≡ 10 if j(m−j) ≡ 1; ≡ 19 if j(m−j) ≡ 2 (mod 3).
```
Mod 16 table (`f ≡ 4·(j(m−j) mod 4) + 1`), rows `m mod 4`, columns `j mod 4`:
```
m≡0 : 1 13  1 13
m≡1 : 1  1  9  9
m≡2 : 1  5  1  5
m≡3 : 1  9  9  1
```
**Consequences.**
- `f_m(j)` is always odd and `≡ 1 (mod 3)`, so `2, 3 ∤ f_m(j)`; every prime divisor is `≠ 2,3`.
- When `m` is odd, `f ≡ 1 (mod 72)` for all `j`; when `m` is even and `j` odd, `f ≡ 37 (mod 72)`.

### 2.5 Exact QR criterion (m = 6 case of the general lemma)
**Theorem 2.4.** For all `m, j, q` with `2j ≤ m`:
```
q ∣ f_m(j)  ⟺  9(m−2j)² ≡ 9m²+1  (mod q).
```
For `q ∤ 6`, as `j` ranges, `3(m−2j)` ranges over all of `ℤ/q`; hence
```
q ∣ f_m(j) for some j  ⟺  9m²+1 is a square mod q (including 0).
```
The number of killed classes `j mod q` is `2` if `9m²+1` is a nonzero QR, `1` if `q ∣ 9m²+1`,
and `0` if `9m²+1` is a non-residue.
**Proof.** `9(m−2j)² + f_m(j) = 9m²+1` (expanding `9m²−36mj+36j² + 36jm−36j²+1 = 9m²+1`).
So `q ∣ f ⟹ 9(m−2j)² ≡ 9m²+1`; conversely if `9(m−2j)² ≡ 9m²+1` then `q ∣ f` (as `f` is the
difference). For `q ∤ 6`, `j ↦ 3(m−2j)` is a bijection of `ℤ/q`. ∎
This is the exact analogue of `dvd_P_iff_zmod_sq`/`not_dvd_P_of_not_isSquare` for `n = 6m`, with
`9m²+1` playing the role of `n²+4`. It also says: **if `9m²+1` is a quadratic non-residue mod `q`
(`q ∤ 6`), then `q` divides no `f_m(j)`.**

### 2.6 Forced congruence classes for zeros
What the reductions actually force is a condition on `k` given `n`, never on `n` itself beyond
compositeness:
- If `a(n) = 0` and `n ≥ 2`, then `n` is composite (proved in `BasicLemmas`).
- If `6 ∣ n` and `n ≥ 6`, any prime candidate has `6 ∣ k` (proved in `Divisibility`).
- There is **no** proved congruence restriction on a zero `n` mod `12`, `24`, `36`, … beyond
  compositeness. The `f ≡ 1 (mod 36)` facts give no information on `m`, because they hold for
  every `(m,j)`.

**CANDIDATE (not proved, Difficulty 5, Discovery Class 4).** Every known zero `> 1` satisfies
`n ≡ 6 (mod 12)` (equivalently `n = 6m` with `m` odd), and in fact `n ≡ 6 (mod 24)` (`m ≡ 1 mod 4`)
for `n ∈ {6,30,54}`. This is supported by exactly three data points and by nothing else; it must be
treated as unproved.

**Known zeros explained by the survivor reduction.**
```
n = 1  : ⌊n/2⌋ = 0, range empty.
n = 6  : m = 1, ⌊m/2⌋ = 0, no j survives the range.
n = 30 : m = 5, survivors k ∈ {12} in [1,15];  P = 217 = 7·31.
n = 54 : m = 9, survivors k ∈ {6,12,18,24};  289=17², 505=5·101, 649=11·59, 721=7·103.
```
Thus `n` with few small prime factors (e.g. `54 = 2·3³`) has many survivors and needs all of
them composite, whereas `n` with many (e.g. `210 = 2·3·5·7`) has few.

### 2.7 Covering reformulation (the exact target of Programme B)
Let `R_m = { r : r ≡ m (mod 2), 0 ≤ r ≤ m−2 }` (`r = m−2j`, so `|R_m| = ⌊m/2⌋`). Then
```
a(6m) = 0  ⟺  ∀ r ∈ R_m, 36·((m²−r²)/4)+1 ... is composite,
```
and a prime `q ∤ 6` divides the value at `r` iff `r² ≡ 9m²+1 (mod q)`. So **a zero `m` is exactly a
choice of `m` such that the interval `R_m` is covered by the symmetric class pairs
`r ≡ ±r_q (mod q)`**, one pair per prime `q` with `9m²+1` a QR mod `q` (or the single class
`r ≡ 0` when `q ∣ 9m²+1`). This is the precise statement behind PB2.

---

## 3. Shift, difference, pairing, and gcd identities

For `k, k+h, k−h ∈ [0, n]` (stated in ℤ to avoid truncation).

### Lemma 3.1 (difference)
`P_n(k+h) − P_n(k) = h·(n − 2k − h)`.
**Proof.** `(k+h)(n−k−h) − k(n−k) = h(n−k) − k h − h² = h(n−2k−h)`. ∎
(Verified symbolically.)

### Lemma 3.2 (reflection / pairing)
`P_n(k+h) + P_n(k−h) = 2·P_n(k) − 2h²`.
**Proof.** Expanding both terms and adding: the `∓2hk` terms cancel, leaving
`2k(n−k)+2−2h² = 2P_n(k)−2h²`. ∎
In particular `P_n(n−k) = P_n(k)` (the reflection `k ↦ n−k`), which is `BasicLemmas.P_symm`.

### Lemma 3.3 (gcd reduction)
`gcd(P_n(k), P_n(k+h)) = gcd(P_n(k), h·(n−2k−h))`.
**Proof.** `gcd(A,B) = gcd(A, B−A)` and `B−A = h(n−2k−h)` (Lemma 3.1). ∎
The right-hand factor vanishes exactly at `h = n−2k`, i.e. `k+h = n−k`: the reflection case, where
`P_n(k+h) = P_n(k)` and the gcd is just `P_n(k)`.

### Theorem 3.4 (Bézout identity and resultant bound)
For `n, k, h ∈ ℕ` with `k+h ≤ n`:
```
h(2k+3h−n)·P_n(k)  −  h(2k−n−h)·P_n(k+h)  =  h²·(n² + 4 − h²).
```
Consequently, for every common divisor `g` of `P_n(k)` and `P_n(k+h)`:
```
g ∣ h²(n²+4−h²),      i.e.  gcd(P_n(k),P_n(k+h)) ∣ h²·|n²+4−h²|.
```
**Proof.** The identity is a polynomial identity in `n,k,h`; expanding the left side gives
`h²(n²+4−h²)` (verified symbolically). If `g ∣ P_n(k)` and `g ∣ P_n(k+h)` then `g` divides the
left side, hence `h²(n²+4−h²)`. ∎
**Cross-check.** The resultant of `−X²+nX+1` and `−(X+h)²+n(X+h)+1` in `X` is
`h²(h²−n²−4)` (verified symbolically), and any common divisor of the two values divides the
resultant; the Bézout identity exhibits the same divisibility directly over ℤ.

### Corollary 3.5 (coprime refinement)
If additionally `gcd(P_n(k), h) = 1`, then
```
gcd(P_n(k), P_n(k+h)) = gcd(P_n(k), n−2k−h)  ∣  n²+4−h².
```
**Proof.** From Lemma 3.3 and coprimality,
`gcd(P_n(k),P_n(k+h)) = gcd(P_n(k), n−2k−h)`. Put `d = n−2k` and `g = gcd(P_n(k), d−h)`. Then
`g ∣ P_n(k)` and `d ≡ h (mod g)`, so `d² ≡ h² (mod g)`. But `4P_n(k) = n²+4−d²`, hence
`n²+4−h² ≡ 4P_n(k) ≡ 0 (mod g)`, i.e. `g ∣ n²+4−h²`. ∎

**Divisor-forcing consequence.** If `P_n(k) ∣ P_n(k+h)` for some `k < k+h ≤ n/2`, then
`P_n(k) ∣ h²(n²+4−h²)` (Theorem 3.4). Since `P_n(k) ≥ n`, this forces
`n ≤ h²|n²+4−h²|`. For `h = 1` this is `n ≤ n²+3` (vacuous), so the identity alone does not
exclude `P_n(k) ∣ P_n(k+h)`; but whenever it holds, `P_n(k+h)` is composite. In particular a
zero `n` is *strengthened*, not contradicted, by such divisor relations: it needs every survivor
composite, and `P_n(k) ∣ P_n(k+h)` would supply one.

---

## 4. Polynomial irreducibility, reducibility, and splitting fields

### 4.1 Discriminant of any linear substitution
**Theorem 4.1.** For `n, a, b ∈ ℕ`, the quadratic in `j`
```
Q(j) = P_n(a j + b) = −a² j² + a(n−2b) j + (bn − b² + 1)
```
has discriminant `a²(n²+4)`. If `a ≥ 1` and `n ≥ 1`, `Q` is irreducible over ℚ (indeed over any
subfield of ℝ, and over ℚ_p for `p` where `n²+4` is a non-square), and its roots lie in
`ℚ(√(n²+4))`.
**Proof.** The discriminant is `a²(n−2b)² + 4a²(bn−b²+1) = a²((n−2b)²+4bn−4b²+4) = a²(n²+4)`
(verified symbolically). A quadratic over a field (char ≠ 2) with nonzero leading coefficient is
reducible iff its discriminant is a square; `a²(n²+4)` is a square in ℚ iff `n²+4` is (as `a ≠ 0`),
which is impossible for `n ≥ 1` (Lemma 1.2). The roots are
`((n−2b) ± √(n²+4))/(2a)`. ∎
**Consequence.** No "residue-class factorization" `P_n(aj+b) = (linear)·(linear)` over ℤ or ℚ
exists for any fixed `n ≥ 1`, any step `a ≥ 1`, any offset `b`. The earlier note "factors iff
`n²+4` is a square" is the `a = 1` case and holds for all `a`.

### 4.2 Splitting field and the ℚ(√D) criterion
**Theorem 4.2.** For `n ≥ 1` and a field `F ⊇ ℚ` (char 0), the quadratic `P_n` splits over `F`
iff `n²+4 ∈ F²`. Its splitting field over ℚ is `ℚ(√(n²+4))`, of degree 2.
For `D ∈ ℚ` not a square, `P_n` splits over `ℚ(√D)` iff `D` and `n²+4` lie in the same square
class of `ℚ*/ℚ*²`.
**Proof.** Roots `(n ± √(n²+4))/2`; a quadratic splits over `F` iff its discriminant is a square
in `F` (char ≠ 2). Write `n²+4 = (u+v√D)²` with `u,v ∈ ℚ`. Then `2uv = 0`. If `v = 0`, `n²+4` is a
rational square, impossible (Lemma 1.2). So `u = 0` and `n²+4 = v²D`, i.e. `D = (n²+4)/v²`; the
converse is immediate since `(v√D)² = n²+4`. ∎
For `n = 6m`: `n²+4 = 4(9m²+1)`, so the splitting field is `ℚ(√(9m²+1))`, and the local condition
`q ∣ f_m(j) ⟹ 9m²+1` is a QR mod `q` (Theorem 2.4) is exactly "`q` splits in the splitting field".

### 4.3 Parametric `n = g(m)`
**Theorem 4.3.** Let `g ∈ ℚ[m]`. The polynomial `P_{g(m)}(j) ∈ ℚ(m)[j]` factors over `ℚ(m)` iff
`g(m)²+4` is a square in `ℚ(m)`. For `g` a polynomial this happens iff
`g ∈ {0, 3/2, −3/2}` (constants); for integer-valued `g` (i.e. `g` taking values in ℕ) only `g = 0`.
**Proof.** By Theorem 4.2 the factor criterion is `g²+4 = q²` for some `q ∈ ℚ(m)`. Then
`(q−g)(q+g) = 4`. Put `u = q+g`; then `g = (u − 4/u)/2`. Write `u = p/q'` in lowest terms. For `g`
to be a polynomial, `p q'` divides `p² − 4q'²`. Since `gcd(p,q')=1`, `p ∣ 4q'²` gives `p ∣ 4`, and
`q' ∣ p²` gives `q' = 1`. Thus `u ∈ {±1, ±2, ±4}` and `g = (u−4/u)/2 ∈ {0, 3/2, −3/2}`. ∎
In particular `n = 6m` never makes `P_{6m}(6j)` factor over `ℚ(m)`, and `9m²+1` is never a square
in `ℚ(m)`.

---

## 5. A structural obstruction to full-period coverings

**Proposition 5.1.** Fix `m` and a finite set `Q` of primes (any, including 2). For each `q ∈ Q`
let `K_q ⊆ ℤ/q` be the set of classes with `q ∣ f_m(j)` (so `|K_q| ≤ 2`, and `K_2 = ∅`). Then
```
ℤ ∖ ⋃_{q∈Q} K_q ≠ ∅,
```
indeed the density of uncovered integers is `∏_{q∈Q}(1 − |K_q|/q) ≥ ∏_{q∈Q}(1 − 2/q) > 0`.
**Proof.** By CRT the conditions are independent; the number of uncovered classes mod `Q'=∏q` is
`∏(q−|K_q|) ≥ ∏(q−2) ≥ 1` (for `q = 2`, `q−|K_2| = 2`). A finite product of positive factors is
positive. ∎

**Consequence (route selection).** A zero-producing covering **cannot** cover all integers: the
surviving density is always positive. Any successful Programme-B construction must cover only the
short interval `R_m = {r : r ≡ m mod 2, 0 ≤ r ≤ m−2}` of length `m/2`, exploiting that `m/2` is
small compared with `∏ q`. This is exactly the "bounded interval, not all ℤ" caveat recorded in
PB2, now proved rather than asserted. It also means the classical distinct-covering-system
minimum-modulus bounds (Hough; Balister–Bollobás–Morris–Sahasrabudhe–Tiba) do not apply verbatim:
the object here is an interval covering with *two* symmetric classes per prime.

---

## 6. Ranked table of proved lemmas

Legend: *Class* = Discovery Class (1 = paper-worthy … 5 = glue); *Diff* = Difficulty (1 … 5).
Status `PROVED` means a complete proof is given above; `CANDIDATE` means unproved.

| Rank | Result | Exact statement (short) | Hypotheses / exceptions | Status | Class | Diff |
|---|---|---|---|---|---|---|
| 1 | Thm 4.2 splitting field | `P_n` splits over `F` iff `n²+4 ∈ F²`; over `ℚ(√D)` iff `D ≡ n²+4` mod squares | `n ≥ 1`, char 0 | PROVED | 3 | 2 |
| 2 | Thm 4.1 no residue-class factorization | `P_n(aj+b)` irreducible over ℚ | `n ≥ 1`, `a ≥ 1` | PROVED | 3 | 2 |
| 3 | Prop 5.1 no full covering | uncovered density `≥ ∏(1−2/q) > 0` | any finite prime set | PROVED | 3 | 1 |
| 4 | Thm 4.3 parametric | `P_{g(m)}(j)` factors over `ℚ(m)` iff `g²+4` square; only `g ∈ {0,±3/2}` | `g ∈ ℚ[m]` | PROVED | 4 | 3 |
| 5 | Thm 3.4 Bézout/resultant | `h(2k+3h−n)P(k) − h(2k−n−h)P(k+h) = h²(n²+4−h²)`, so `gcd ∣ h²(n²+4−h²)` | `k+h ≤ n` | PROVED | 4 | 2 |
| 6 | Thm 2.4 QR criterion | `q ∣ f_m(j) ⟺ 9(m−2j)² ≡ 9m²+1 (mod q)`; kills 2/1/0 classes per `q` | `2j ≤ m`; `q ∤ 6` for the count | PROVED | 4 | 2 |
| 7 | Thm 2.3 survivor count | `|S(M)| = M·δ(M)`, `δ(M) = (1/2 \text{ if } 2\mid M)·∏_{p \text{ odd}}(p−2)/p` | any `M ≥ 1` | PROVED | 4 | 1 |
| 8 | Thm 1.6 norm | `P_n(k) = −N_{K/ℚ}(k−α)`; prime divisors are split/ramified | `K = ℚ(√(n²+4))` | PROVED | 4 | 2 |
| 9 | §2.4 congruence table | `f ≡ 1 (mod 4,9,36)`; mod 8/16/72 and `v₂`, `v₃` formulas | all `m,j` | PROVED | 5 | 1 |
| 10 | Lemma 2.2 killed classes | odd `p`: `{±1}`; `p=2`: `{1}`; `S_p` values `(p−1)/2` distinct | `p ∣ n` | PROVED | 5 | 1 |
| 11 | Lemma 1.2–1.3 centered | `n²+4` never a square; `n²+4 = (n+1)²−P_n(2) = (n+2)²−4P_n(1)` | `n ≥ 1` (`n ≥ 2` for floor √) | PROVED | 5 | 1 |
| 12 | §2.6 known zeros | `1,6,30,54` via survivors `∅,∅,{12},{6,12,18,24}` | — | PROVED (finite) | 5 | 1 |
| 13 | Zero class | every zero `> 1` is `n ≡ 6 (mod 12)` (`n ≡ 6 mod 24` for the 3 known) | data only | CANDIDATE | 4 | 5 |

No result moves the terminal question. Ranks 1–8 are structural reductions; 9–12 are exact
bookkeeping; 13 is an unproved pattern.

---

## 7. Lean 4 signatures ready for formalization

Names follow the existing `ProofGen.A109905` namespace and reuse `P`. None of these has been
compiled here; they are type-level targets for `lean-prover`, stated to be provable from §1–§5.

```lean
namespace ProofGen.A109905

/-- §1.2: n²+4 is never a perfect square (integer and rational). -/
theorem sq_ne_nat (n : ℕ) (hn : 1 ≤ n) : ∀ s : ℕ, n ^ 2 + 4 ≠ s ^ 2
theorem sq_ne_rat (n : ℕ) (hn : 1 ≤ n) : ∀ r : ℚ, ((n : ℚ) ^ 2 + 4) ≠ r ^ 2

/-- §1.3: near-square exact relations. -/
theorem P_two_eq_centered (n : ℕ) (hn : 2 ≤ n) : n ^ 2 + 4 = (n + 1) ^ 2 - P n 2
theorem four_mul_P_one_centered (n : ℕ) (hn : 1 ≤ n) : n ^ 2 + 4 = (n + 2) ^ 2 - 4 * P n 1

/-- §1.4: even n. -/
theorem P_two_t_eq (t k : ℕ) (hk : k ≤ 2 * t) :
    (P (2 * t) k : ℤ) = (t : ℤ) ^ 2 + 1 - ((t : ℤ) - k) ^ 2

/-- §1.5: n = 6m centered on 9m²+1. -/
theorem P_six_mul_centered (m j : ℕ) (hj : 2 * j ≤ m) :
    P (6 * m) (6 * j) = 9 * m ^ 2 + 1 - 9 * (m - 2 * j) ^ 2

/-- §2.1: value mod p for p ∣ n. -/
theorem P_mod_of_dvd_n {p n k : ℕ} (hpn : p ∣ n) (hle : k ≤ n) :
    P n k ≡ 1 - k ^ 2 [MOD p]

/-- §2.2: survivors mod p^e. -/
theorem card_survivors_prime_pow (p : ℕ) (hp : p.Prime) (e : ℕ) (he : 1 ≤ e) :
    ((Finset.range (p ^ e)).filter (fun k => ¬ p ∣ P (p ^ e) k)).card =
      if p = 2 then 2 ^ (e - 1) else p ^ (e - 1) * (p - 2)
theorem card_survivors_squarefree (M : ℕ) (hM : Squarefree M) :
    ((Finset.range M).filter (fun k => ∀ p ∈ M.primeFactors, ¬ p ∣ P M k)).card =
      ∏ p in M.primeFactors.filter (fun p => p ≠ 2), (p - 2)

/-- §2.3: p = 5. -/
theorem P_mod_five {n k : ℕ} (hn : 5 ∣ n) (hle : k ≤ n) : P n k % 5 = (1 - k ^ 2) % 5

/-- §2.4: exact congruences and valuations of f_m(j). -/
theorem P_six_mul_sub_one (m j : ℕ) (hj : j ≤ m) : P (6 * m) (6 * j) - 1 = 36 * j * (m - j)
theorem P_six_mul_mod_9  (m j : ℕ) : P (6 * m) (6 * j) % 9  = 1
theorem P_six_mul_mod_36 (m j : ℕ) : P (6 * m) (6 * j) % 36 = 1
theorem P_six_mul_mod_8  (m j : ℕ) :
    P (6 * m) (6 * j) % 8 = if 2 ∣ m ∧ ¬ 2 ∣ j then 5 else 1
theorem P_six_mul_mod_72 (m j : ℕ) :
    P (6 * m) (6 * j) % 72 = if 2 ∣ m ∧ ¬ 2 ∣ j then 37 else 1
theorem eight_dvd_sub_one_iff (m j : ℕ) :
    8 ∣ P (6 * m) (6 * j) - 1 ↔ ¬ (2 ∣ m ∧ ¬ 2 ∣ j)

/-- §2.5: exact QR criterion for f_m. -/
theorem dvd_f_iff_sq (q m j : ℕ) (hj : 2 * j ≤ m) :
    q ∣ 36 * j * (m - j) + 1 ↔ (3 * (m - 2 * j)) ^ 2 ≡ 9 * m ^ 2 + 1 [MOD q]
theorem not_dvd_f_of_not_isSquare (q m : ℕ) (hq : 2 ≤ q)
    (h : ¬ IsSquare ((9 * m ^ 2 + 1 : ℕ) : ZMod q)) (j : ℕ) :
    ¬ q ∣ 36 * j * (m - j) + 1

/-- §3: shift, pairing, gcd. -/
theorem P_shift_sub (n k h : ℕ) (hk : k + h ≤ n) :
    (P n (k + h) : ℤ) - (P n k : ℤ) = (h : ℤ) * ((n : ℤ) - 2 * k - h)
theorem P_shift_add_sub (n k h : ℕ) (h1 : h ≤ k) (h2 : k + h ≤ n) :
    (P n (k + h) : ℤ) + (P n (k - h) : ℤ) = 2 * (P n k : ℤ) - 2 * (h : ℤ) ^ 2
theorem P_bezout (n k h : ℕ) (hk : k + h ≤ n) :
    (h : ℤ) * (2 * k + 3 * h - n) * (P n k : ℤ)
      - (h : ℤ) * (2 * k - n - h) * (P n (k + h) : ℤ)
      = (h : ℤ) ^ 2 * ((n : ℤ) ^ 2 + 4 - (h : ℤ) ^ 2)
theorem gcd_P_shift_eq (n k h : ℕ) (hk : 2 * (k + h) ≤ n) :
    Nat.gcd (P n k) (P n (k + h)) = Nat.gcd (P n k) (h * (n - 2 * k - h))
theorem dvd_of_dvd_P_shift (n k h : ℕ) (hk : k + h ≤ n) (hdvd : P n k ∣ P n (k + h)) :
    (P n k : ℤ) ∣ (h : ℤ) ^ 2 * ((n : ℤ) ^ 2 + 4 - (h : ℤ) ^ 2)

/-- §4.1: discriminant and root criterion for `k = a*j + b`. -/
theorem discr_P_comp (n a b : ℕ) :
    (a * ((n : ℤ) - 2 * b)) ^ 2 + 4 * (a : ℤ) ^ 2 * ((b : ℤ) * n - (b : ℤ) ^ 2 + 1) =
      (a : ℤ) ^ 2 * ((n : ℤ) ^ 2 + 4)
theorem P_comp_hasRoot_iff (n a b : ℕ) (hn : 1 ≤ n) (ha : a ≠ 0)
    {F : Type} [Field F] [CharZero F] :
    (∃ j : F, (a * j + b) * ((n : F) - (a * j + b)) + 1 = 0) ↔
      ∃ r : F, r ^ 2 = (n : F) ^ 2 + 4

/-- §4.3: parametric classification over ℚ(m). -/
theorem sq_add_four_square_poly (g : Polynomial ℚ) :
    (∃ q : Polynomial ℚ, g ^ 2 + 4 = q ^ 2) →
      g = 0 ∨ g = Polynomial.C (3 / 2) ∨ g = Polynomial.C (-(3 / 2))

end ProofGen.A109905
```

---

## 8. Open items and exact missing implications

1. **PA1 (must `6 ∣ n` for zeros?).** Not proved. The reductions only say: if `6 ∣ n` then `6 ∣ k`
   for candidates. No reduction forces `6 ∣ n`. To prove it one would need an unconditional prime
   among `P_n(k)` when `2 ∤ n` or `3 ∤ n`, which is a Bunyakovsky-type statement. Status OPEN.
2. **PA2 (prime existence for `f_m(j)`).** `a(6m) = 0 ⟺ ∀ j ∈ [1,⌊m/2⌋], 36j(m−j)+1` composite.
   Proving a prime exists for all `m > 9` is the quadratic-prime barrier. The exact target is
   `∃ j, ¬ ∃ q, q ∣ 36j(m−j)+1 ∧ 1 < q < 36j(m−j)+1`. Status OPEN.
3. **PB2 (interval covering).** By Prop 5.1 a full-period covering is impossible, so the only
   constructive hope is covering `R_m = {r ≡ m mod 2, 0 ≤ r ≤ m−2}`. Exact target: choose `m` and
   primes `q_i` with `9m²+1` a QR mod each `q_i` such that the pairs `r ≡ ±r_{q_i}` cover `R_m`.
   Status OPEN (belongs to Agents 2/4).
4. **Zero class pattern.** `n ≡ 6 (mod 12)` (even `n ≡ 6 mod 24`) is CANDIDATE with three data
   points; no proof and no counterexample.

**Bottom line.** Wave 1 Agent 1 produced nine complete structural theorems (splitting field,
no residue-class factorization, parametric classification, survivor count, QR criterion, norm
interpretation, Bézout/resultant gcd bound, congruence table, covering obstruction) and one
proved route-selection fact. The terminal question remains **OPEN**; no claim of Outcome A or B is
made.




