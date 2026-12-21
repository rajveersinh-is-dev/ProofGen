# Project A109905 · Wave 12 · Agent 4
## Multi-Exponent Periodic Immunity on `n = 2·3^b·5^c` and Refined Programme B Barriers

**Setting.** `n = 2·3^b·5^c` (`b, c ≥ 1`), so `n² + 4 ≡ 4·9^b·25^c + 4 (mod q)` for every odd `q`. For odd `q ∉ {3,5}` let `H_q = ⟨9, 25⟩ ≤ F_q^×` and `h_q = |H_q|`. Say `q` **kills** `(b,c)` when `q | n² + 4`, i.e. `9^b 25^c ≡ −1 (mod q)`.

### 1. Exact orders (all five verified by hand)

| q | ord_q(9) | ord_q(25) | certificate |
|---|---|---|---|
| 7 | 3 | 3 | 9≡2, 2³≡1; 25≡4=2² |
| 11 | 5 | 5 | 9²≡4, 9⁵≡16·9≡1; 25≡3, 3⁵≡1 |
| 13 | 3 | 2 | 9²≡3, 9³≡1; 25≡−1 |
| 17 | 8 | 8 | 9²≡13, 9⁴≡−1; 25≡8, 8²≡13, 8⁴≡−1 |
| 19 | 9 | 9 | 9³≡7, 7³≡1; 25≡6, 6³≡7, 7³≡1 |

Minimality holds because each properly smaller divisor was tested (e.g. `9³ ≡ 7 ≢ 1` mod 19). The brief's values are all correct.

### 2. The 7–13 pair: the incompatibility persists, but 7 is inert

**q = 7.** `9 ≡ 2` and `25 ≡ 4 = 2²`, so `9^b 25^c ≡ 2^{b+2c}`. The condition `4·2^{b+2c} + 4 ≡ 0` reads `2^{b+2c} ≡ −1 ≡ 6`, impossible since `⟨2⟩ = {1,2,4}`. Hence `7 ∤ n² + 4` for every `(b,c) ≥ 0`.

**q = 13.** Here `ord(9) = 3` and `25 ≡ −1`, so `4·9^b(−1)^c + 4` equals:

| c \ b mod 3 | 0 | 1 | 2 |
|---|---|---|---|
| 0 | 8 | 1 | 3 |
| 1 | 0 | 7 | 5 |

Thus `13 | n² + 4 ⟺ c odd and b ≡ 0 (mod 3)`, density `1/6`.

So 7 and 13 are **never simultaneously killed** (7 never is) and both are immune whenever `c` is even: the complementarity is not broken. What `25^c` changes is that 13 now lives on the sublattice `(b ≡ 0 mod 3, c odd)`, which is empty in the `c = 0` slice of Waves 2–3. For `c ≥ 1` also `5 ∤ n² + 4`, since `n² + 4 ≡ 4 (mod 5)`.

### 3. Multi-exponent periodic immunity (general theorem)

**Theorem.** For odd `q ∉ {3,5}`, the map `φ : Z² → H_q`, `(b,c) ↦ 9^b 25^c`, is onto, and every fibre in a period `P = ord_q(9)·ord_q(25)` has exactly `P/h_q` points. Consequently `q` kills some `(b,c)` **iff** `−1 ∈ H_q`; then the killing set is a union of residue classes modulo `(ord_q(9), ord_q(25))` with density exactly `1/h_q`; otherwise `q` is immune on the whole family.

Applying: `h_7 = 3`, `h_11 = 5`, `h_13 = 6`, `h_17 = 8`, `h_19 = 9`, and `−1 ∈ H_q` only for `q = 13` (density `1/6`) and `q = 17` (density `1/8`). Hence 7, 11, 19 are permanently immune.

### 4. Programme B barrier

**Lemma (Q_in is void).** If `q | n` and `q | n² + 4`, then `q | 4`. Of `Q_in = {2,3,5}` only 2 ever divides `n² + 4`.

**Ramified part.** As `∏_{q∈Q_ram} q | n² + 4` with odd members `≥ 5`, `|Q_ram| ≤ log_5(n² + 4) = 2 log_5 n + O(1)`.

**Density barrier.** A fixed `S` covers only if `Σ_{q∈S} 1/h_q ≥ 1` (union bound over the classes of §3); since `h_q ≥ 3`, at least three split primes are needed and `Q_in` contributes nothing. The split population is controlled by DHR (`≫ n^{1/5}/(log n)^{8/5}`) or elementary Brun (`≫ n^{1/11}/(log n)^{14/11}`), far beyond any fixed `S`, while ramified primes have vanishing total density `Σ_{q≤X} 1/(q−1) = O(log log X)`. This is a barrier, not a proof that no `S` covers: the density test is necessary, not sufficient.

### Summary
- All orders in the brief check out; `h = 3, 5, 6, 8, 9` for `q = 7, 11, 13, 17, 19`.
- 7 is never killed; 13 is killed exactly when `c` is odd and `b ≡ 0 mod 3`; 17 on density `1/8`; 11, 19 immune.
- `Q_in = {2,3,5}` contributes only `q = 2`, `|Q_ram| = O(log n)`, so any covering must live in `Q_out`, subject to `Σ 1/h_q ≥ 1`.