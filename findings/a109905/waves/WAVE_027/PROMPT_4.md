Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp Programme A report for Project A109905 Wave 27 Agent 4:
**Congruence-Class Refinement of `Theorem PD-1D-BV` (`25.0%` in Every Fixed Residue Class `n ≡ r (mod M)`!).**
Recall our `Theorem PD-1D-BV` (Waves 6–9, Lean-verified backbone `paley_zygmund_card_biUnion_ge`, `linear_form_elim`, `gcd_linear_form_elim`):
Using `k = P_r# · m ≤ (log X)^2`, we proved `liminf_{X → ∞} #{n ≤ X : a(n) > 0} / X ≥ 1/4 = 25.0%` unconditionally for ALL `n ≤ X`.
1. **Check every residue class `n ≡ r (mod M)`** for ANY fixed `M ≥ 1` and `r mod M` (especially `M = 2`: even vs odd; `M = 4`: `0, 2 mod 4`; `M = 6`: **`6m`**, the exact class containing `{6, 30, 54}`!!):
   Does fixing `n ≡ r (mod M)` preserve `liminf #{n ≤ X, n ≡ r (mod M) : a(n) > 0} / (X / M) ≥ 1/4 = 25.0%`?
   **Check `p | M` carefully!**
   - For `M = 6, r = 0` (`n = 6m`): `k = P_r# · m` (with `r ≥ 3`, so `6 | k`) has `P_{6m}(6j) = 36 j(m - j) + 1`, which is **automatically coprime to `2` and `3`** (`p ∈ {2, 3}` factors of `E[S_p]` become `1`, same as the `r → ∞` limit!).
   - What about **`M = 2, r = 1` (odd `n`)**? Since `k = P_r# · m` is even, `P_n(k)` is ALWAYS odd (`2 ∤ P_n(k)`!) — same `2`-adic factor `1`!
   - What about **`M = 4, r = 0` vs `r = 2`** (`n = 4t` vs `n = 4t + 2`)? Check the `2`-adic factor of `E[S_2]` and `E[g_2]` when `k` is even!
   - What about a general fixed `M` and `r mod M` with `p | M`? Choose `k` divisible by `P_r#` with `r` large enough that `M | rad(k)` (so `p | M ==> p | k ==> P_n(k) ≡ 1 (mod p)` identically — **no local factor loss at `p | M`!**).
   - **Check Bombieri–Vinogradov!** Does adding the fixed congruence `n ≡ r (mod M)` (with `M` fixed, `M = O(1)`) change the level `1/2 - ε` of BV? NO (`M * q` is still `≤ X^{1/2} / (log X)^B`!).
2. **State the exact theorem cleanly:** *For every fixed `M ≥ 1` and `r ∈ ℤ`, `liminf_{X → ∞} #{n ≤ X : n ≡ r (mod M), a(n) > 0} / (X / M) ≥ 1/4`!*
   (Check whether ANY residue class `r mod M` gets strictly **above** `25.0%` — remember `r → ∞` already absorbs all small primes into `k`, so the limit is `1/4` uniformly for every `(M, r)`!)
End with a 3-line summary.