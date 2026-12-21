Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a complete, gap-free algebraic proof report for Project A109905 Wave 25 Agent 4:
**Zero-Enumeration Proof of `∀ n > 0, a n = 0 → n ∉ {1, 6, 30, 54} → 49 ≤ n ∧ ¬ n.Prime` (and `58 ≤ n` for Even `n`).**
Using our **Lean-verified** theorems:
- `no_zero_with_card_S_lt_twelve` (`24 ≤ survFactor n`)
- `no_zero_of_prime` (`¬ n.Prime`)
Prove completely with ZERO enumeration of `n = 1..48`:
1. **`Ω(n) = 1`:** `n` is prime — contradicted by `no_zero_of_prime`!
2. **`Ω(n) = 2`:** write `n = p * q` with primes `p ≤ q`:
   - `p = 2`: `survFactor(2 * q) = (q - 2)` (if `q` odd) or `2` (if `q = 2`). `24 ≤ q - 2 ==> 26 ≤ q ==> 29 ≤ q` (since `26, 27, 28` composite) `==> 58 ≤ n`!
   - `p = 3`: if `q = 3`, `sf = 3 < 24`; if `q > 3`, `sf = 1 * (q - 2) >= 24 ==> q >= 29 ==> n = 3 * q >= 87`!
   - `p = 5`: if `q = 5`, `sf = 5 * 3 = 15 < 24`; if `q > 5`, `sf = 3 * (q - 2) >= 24 ==> q >= 10 ==> q >= 11 ==> n = 5 * q >= 55`!
   - `p = 7`: `q >= 7 ==> n = p * q >= 49`!
   - `p >= 11`: `q >= 11 ==> n >= 121`!
3. **`Ω(n) >= 3`:**
   - Case `2 ∣ n`: write `n = 2 * m` with `Ω(m) >= 2`.
     - If `2 ∣ m`: `n = 4 * k`, `k >= 2` (`Ω(k) >= 1`). Check `k = 2` (`sf=4`), `k = 4` (`sf=8`), `k = 8` (`sf=16`), `k = 3` (`sf=2`), `k = 9` (`sf=6`), `k = 5` (`sf=6`), `k = 7` (`sf=10`), `k = 11` (`sf=18`), `k = 13` (`sf=22`), `k >= 15` (`n >= 60`)! Wait — even simpler for ALL even `n`: use `survFactor(n) <= n / 2` (for even `n >= 2`: `sf(2^a) = 2^{a-1} = n/2`, odd factors multiply by `(p-2)/p < 1`), so `24 <= n / 2 ==> 48 <= n`! Check `48 = 16 * 3 -> sf = 8 < 24`, hence **`49 ≤ n`**, AND for even `n`: check `50 (15), 52 (22), 54 (known zero!), 56 (20) ==> 58 ≤ n`!!
   - Case `n` odd, `Ω(n) >= 3`:
     - If `3 ∣ n`: `survFactor n <= n / 3` (since `p = 3` gives `(3-2)/3 = 1/3` and every other factor `<= 1`), so `24 <= n / 3 ==> 72 <= n`!
     - If `3 ∤ n`: every prime factor of `n` is `>= 5`, so `Ω(n) >= 3 ==> n >= 5^3 = 125`!
4. **Verify every single line** has zero hidden gaps (check `Ω(n) = 0`, i.e., `n = 1` excluded by `n ∉ {1, 6, 30, 54}`!).
End with a 3-line summary.