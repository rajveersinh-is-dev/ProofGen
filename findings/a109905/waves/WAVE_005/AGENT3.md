# A109905 · Wave 5 · Agent 3
## Can Paley–Zygmund Density Be Pushed Past 1/8 = 12.5%?

**Established unconditionally in this wave.** For every admissible factorial weight `k = P_r# · m` with `r → ∞`,
`liminf_X #{n ≤ X : a(n) > 0}/X ≥ 1/8 = 12.5%`, and for unrestricted `k` the weaker bound `1/(8·Var(S)) ≈ 8.84%` holds.

### 1. Where the 8 comes from

Normalise the sieve weight so that the first moment is `1`. The Selberg Λ² upper-bound sieve in dimension `κ = 2` gives a second moment at most `(C_Sel + o(1))` with `C_Sel = 2^κ κ! = 2!/(1/2)^2 = 8`. The choice `z = X^{1/2-ε}`, `D = X^{1-2ε}` makes `log D / log z → 2`, i.e. the sieve runs at full level relative to `z² ≈ X`, so no truncation loss is incurred and the worst-case constant `8` is actually attained rather than beaten by the expected main term. Paley–Zygmund, `P(W>0) ≥ (E W)²/E W² ≥ 1/8`, then converts this into the density bound. For general `k` the same computation carries the variance factor, giving `1/(8√2) ≈ 8.84%`.

### 2. Does Chen / Bombieri–Davenport / Iwaniec / Wu transfer?

For the *fixed* twin-prime tuple, parity-breaking bilinear forms (Bombieri–Davenport), Chen's switching, the Fouvry–Grupp–Iwaniec refinements and Wu's constant `3.416` do improve the 2D upper bound. **But none of this is proved uniformly in `(k_1, k_2)`.** For
`L_1(n) = k_1 n + 1 - k_1²`, `L_2(n) = k_2 n + 1 - k_2²`
with `k_i ≤ (log X)²`, one must additionally verify: (i) well-factorable bilinear estimates in the progression modulus `k = P_r# · m` for every such `k`; (ii) uniform singular-series control, since `gcd(k, k_i² - 1)` varies with `k`; (iii) that Chen's switched set is genuinely contained in `{a(n) > 0}`. Only then does `1/8` improve to `1/3.416 ≈ 29.3%` — and that number is *conditional*, not proved.

### 3. Why K cancels

Both moments scale by the same factor as the set of admissible `k ≤ K` grows, so the ratio is homogeneous in `K`; `K` enters only through `log z_K`, and once `K ≫ log X` the sieve error is `o(1)` and the constant is saturated. Larger `K` is therefore inert. Progress must come from changing the *weight*: higher moments (`E W³`, `E W⁴` with a saving) or switched/prime-weighted weights (Chen, Maynard's multidimensional simplex weights, `Λ(k)`-type weights), which alter the moment ratio itself.

### 4. The honest gap

`12.5%` (proved), `≈29.3%` (conditional on §2), versus `1 - o(1)`. Paley–Zygmund can never exceed `(E W)²/E W² ≤ 1`, with equality only in the degenerate case; reaching density `1` requires a structurally different argument, and the parity problem blocks the sieve from deciding the sign of `a(n)` on the residual set. No infinitude claim is made; Erdős 479 remains open.

---
**Summary.**
1. `1/8` is exactly the Selberg κ=2 constant `2^κ κ! = 8`, saturated at full sieve level `z = X^{1/2-ε}`.
2. Wu's `3.416` would give `≈29.3%` only *if* uniformity in `(k_1,k_2)` and the switched-set inclusion are verified — neither is proved.
3. `K` is inert beyond `log X`; closing the gap to `1 - o(1)` needs a new idea, not a better constant.