# Programme B Report — A109905, Wave 19, Agent 4
## Exact Cunningham/Period Structure of the Family `N_t = 2·3^{2t+1}`

**Setting.** `N_t = 2·3^{2t+1}` (`N_0 = 6`, `N_1 = 54`), `Q_in = {2,3}`, `S(N_t) = {6j : 1 ≤ j ≤ (3^{2t}-1)/2}`, `P_{N_t}(6j) = 36j(3^{2t}-j)+1`, `N_t^2+4 = 4(3^{4t+2}+1)`. Edge case, stated honestly: at `t = 0`, `|S| = 0`; all `j`-statements are vacuous there and meaningful for `t ≥ 1`.

**1. `5 ∈ Q_ram` for all `t` (PROVED).** Since `3^2 = 9 ≡ -1 (mod 5)`, for every `t ≥ 0`:
`3^{4t+2} = 9^{2t+1} ≡ (-1)^{2t+1} = -1 (mod 5)`.
Hence `5 | 3^{4t+2}+1`, so `5 | N_t^2+4 = 4(3^{4t+2}+1)`.
*Exact killed class:* `5 | P_{N_t}(6j) ⇔ j(3^{2t}-j) ≡ -1 ⇔ j(j-(-1)^t) ≡ 1 (mod 5)` (using `36 ≡ 1`, `3^{2t} = 9^t ≡ (-1)^t`). The discriminant is `1+4 = 5 ≡ 0`, a double root: **`j ≡ 3 (mod 5)` for `t` even, `j ≡ 2 (mod 5)` for `t` odd**; compactly `j ≡ 3-t (mod 5)`.
*Sharper (LTE):* `v_5(9^{2t+1}+1) = v_5(10)+v_5(2t+1) = 1+v_5(2t+1)`, so `25 | N_t^2+4` exactly when `t ≡ 2 (mod 5)` (check `t=2`: `59050 = 2·5^2·1181`).

**2. Factorization of `3^{4t+2}+1 = 9^{2t+1}+1`.** Because `2t+1` is odd, `9^{2t+1}+1 = 10·∑_{i=0}^{2t}(-9)^i`, so `10 = 2·5` always divides (and `v_2 = 1` exactly, since `9^m ≡ 1 mod 8`). When `3 | 2t+1`, i.e. `t ≡ 1 (mod 3)`, write `2t+1 = 3m` (`m` odd): `9^{3m}+1 = (9^m+1)(9^{2m}-9^m+1)`, and `9^3 = 729 ≡ -1 (mod 73)` forces `73 | 9^m+1`. Hence **`73 ∈ Q_ram` for all `t ≡ 1 (mod 3)`**, with `v_73 = 1 + v_73((2t+1)/3)` (check `t=1`: `73 | 2920`).
*Aurifeuillean?* **No.** For base `3` it requires exponent `≡ 3 (mod 6)`: `3^{6k+3}+1 = (3^{2k+1}+1)(3^{2k+1}+3^{k+1}+1)(3^{2k+1}-3^{k+1}+1)`. Here the exponent `4t+2` is even (`≡ 0,2,4 mod 6`), so no such splitting exists. The guaranteed factors are only the geometric `10`, plus the `x^3+1` factor `730` when `t ≡ 1 (mod 3)`.

**3. Period table mod `q ∈ {7,11,13,17,19}`.** Since `3^{4t+2}+1 = 9·81^t+1`, divisibility by `q` is periodic with period `ord_q(81)`:

| `q` | `81 mod q` | `ord_q(81)` | `9·81^t+1 mod q` (`t = 0,1,2,…`) |
|---|---|---|---|
| 7 | 4 | 3 | 3, 2, 5 |
| 11 | 4 | 5 | 10, 4, 2, 5, 6 |
| 13 | 3 | 3 | 10, 2, 4 |
| 17 | 13 | 4 | 10, 16, 9, 3 |
| 19 | 5 | 9 | 10, 8, 17, 5, 2, 6, 7, 12, 18 |

No entry is `0`: `-1` never lies in the coset `9·⟨81⟩` for these five primes. So none of `7, 11, 13, 17, 19` ever divides `N_t^2+4`; all stay in `Q_out` for every `t`, never ramified.

**Blocked or open?** Not blocked. For `t ≥ 1`, `5` removes only one class `j mod 5` (of at least four admissible `j`), and `73` at most one class mod `73`; survivors persist for every `t`. `N_t` remains an **open infinite candidate family**.

**Summary**
- `5 ∈ Q_ram` for every `t`, killing exactly `j ≡ 3-t (mod 5)`; `25 | N_t^2+4` iff `t ≡ 2 (mod 5)`.
- `73 ∈ Q_ram` exactly for `t ≡ 1 (mod 3)`; no Aurifeuillean factorization exists since `4t+2 ≢ 3 (mod 6)`.
- `7, 11, 13, 17, 19` never divide `N_t^2+4` → the family is not blocked and stays open.