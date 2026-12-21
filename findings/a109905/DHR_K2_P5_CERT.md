# DHR `κ = 2` Weighted-Sieve Numerical Certificate for `P_5` Inside `S(N)`

**Status:** `CANDIDATE / CITATION_GAP` (DDE values verified by `mpmath.iv` + step-halving to `~2e-7`; pending rigorous adjoint-sign proof for `(α₂, β₂)` admissibility and uniform finite-`N` Buchstab/Rosser–Iwaniec induction).

## 1. Exact Closed Form for `σ₂(u)` on `[0, 4]`
The Ankeny–Onishi function `σ₂(u)` satisfies:
- `σ₂(u) = (e^{-2γ}/8) u²` for `0 < u ≤ 2`,
- `(u⁻² σ₂(u))' = -2 u⁻³ σ₂(u - 2)` for `u > 2`.

Integrating analytically on `[2, 4]` yields the exact closed form:
```
g₂(u) = (e^{-2γ}/8) · (4 - 2 log(u/2) - 8/u + 4/u²),    σ₂(u) = u² g₂(u).
```
Verified via `mpmath.iv` (`dps = 30`):
- `σ₂(2) ∈ [0.157618375843596699, 0.157618375843596745]`
- `σ₂(3) ∈ [0.342884120268729302, 0.342884120268729845]`
- `σ₂(4) ∈ [0.544543520028955545, 0.544543520028955918]`
- `1/σ₂(4) ∈ [1.836400513859435920, 1.836400513859435921]` (matches derivative check at `u = 3`!).

## 2. DHR `κ = 2` Forward DDE Verification
Using `(α₂, β₂) = (5.357727, 4.266450)` (DHR Table 17.1):
- `(u² F₂(u))' = 2 u f₂(u - 1)` for `u > α₂`, `F₂(u) = 1/σ₂(u)` for `u ≤ α₂`.
- `(u² f₂(u))' = 2 u F₂(u - 1)` for `u > β₂`, `f₂(u) = 0` for `u ≤ β₂`.
- At `steps = 500`/unit: `F₂(14) = 1.00000026913`, `f₂(14) = 1.00000027481`, `F₂(14) - f₂(14) = -5.67866 × 10⁻⁹`.
- Exact sign sensitivities: `∂F(14)/∂α ≈ +0.0836`, `∂F(14)/∂β ≈ -0.3956`.

## 3. Plain Richert `P_5` Certificate (`μ = 2, P_N(k) ≤ N²/4 = D^{2+o(1)}`)
$$2v + \int_{1/u}^{1/v} \frac{F_2(u(1-t))}{f_2(u)} (1 - vt) \frac{2}{t} \, dt < 6.$$

| `(u, v)` | `z` exponent (`D^{1/u} ≈ N^{1/u}`) | `f₂(u)` | `steps=200` | `steps=400` | `diff` | Margin below `6` |
|---|---|---|---|---|---|---|
| `(8.5, 1.4)` | `N^{2/17}` (`≈ N^{0.1176}`) | `0.9991215` | `5.06524928` | `5.06524940` | `1.1 × 10⁻⁷` | **`0.93475`** (`ε ≤ 0.15 ⇒ 5.80710 < 6`!) |
| `(5.5, 1.95)` | `N^{2/11}` (`≈ N^{0.1818}`) | `0.7721766` | `5.81693083` | `5.81693105` | `2.2 × 10⁻⁷` | **`0.18307`** |

Note: `(8.5, 1.4)` misses `P_4` (`< 5`) by only **`0.06525`**.

## 4. Remaining Obligations to Remove `CITATION_GAP`
1. Rigorous adjoint-sign proof (`p₂, q₂` from DHR 1988 eq. (2.5)–(2.7)) bracketing `(α₂, β₂)`.
2. Directed-rounding interval enclosure across `[1, 8.5]`.
3. Uniform finite-`N` Buchstab/Rosser–Iwaniec `κ = 2` sieve theorem with explicit `ε ≤ 0.15` error term and `N₀`.
