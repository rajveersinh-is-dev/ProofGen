Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp algebraic report for Project A109905 Wave 29 Agent 1:
**Exact Structure of `6 | N` Distance-`6r` Collisions & Even-`N` Quadratic-Form Genus Obstructions.**
Recall our Lean-verified theorems (201 total):
- `gcd_P_shift_dvd`: `gcd(P_N(k), P_N(k+d)) | d^2 (N^2 + 4 - d^2)` in `Z`.
- `gcd_P_six_mul_step_dvd`: for `N = 6t`, `gcd(P_{6t}(6j), P_{6t}(6(j+1))) | 9t^2 - 8`.
- `P_six_mul_mid_eq`: `P_{6(2t+1)}(6t) = P_{6(2t+1)}(6(t+1)) = 9(2t+1)^2 - 8`.
1. For `N = 6t`, `k = 6j`, `d = 6r` (`0 <= j <= j + r <= t`), prove cleanly:
   - `P_{6t}(6(j+r)) - P_{6t}(6j) = 36 r (t - 2j - r)`.
   - Writing `M_r = 9 t^2 + 1 - 9 r^2`, show exactly when a prime `q | r` can divide `g_{j,r} = gcd(P_{6t}(6j), P_{6t}(6(j+r)))` (recall our W28 counterexample `t=12, r=7, j=2`: `P_{72}(12)=721, P_{72}(54)=973, gcd=7, M_7=856, gcd(r,t)=1`!). Specifically derive the exact congruence criterion on `(q, t, j, r)` for `q | r` AND `q | g_{j,r}` (Hint: `q | P_{6t}(6j) = 36j(t-j)+1` requires `χ_{9t^2+1}(q) = +1` and `q ∤ 6t`!).
2. For even `N = 2m`, `P_{2m}(k) = (m^2 + 1) - (m - k)^2`. Derive the exact **quadratic reciprocity / mod-8 / genus-character** restriction on odd primes `q | P_{2m}(2j)` (for `4 | N` vs `N ≡ 2 (mod 4)`):
   - When `m` is odd (`N ≡ 2 (mod 4)`), `P_{2m}(2j) ≡ 1 (mod 4)` (Wait: verify `m^2 + 1 - (m - 2j)^2`: `m^2 + 1 ≡ 2 (4)`, `(m-2j)^2 ≡ 1 (4)`, so `2 - 1 ≡ 1 (4)`! Check `mod 8` too!).
   - When `m` is even (`4 | N`), `P_{2m}(2j) ≡ 1 (mod 4)` AND check `mod 8`!
   - Does `P_{2m}(2j) ≡ 1 (mod 4)` restrict the *individual* prime factors `q | P_{2m}(2j)`? (No — pairs of `3 mod 4` primes multiply to `1 mod 4` — prove the exact parity constraint on the number of `3 mod 4` prime factors of `P_{2m}(2j)` counted with multiplicity!)
End with a 3-line summary.