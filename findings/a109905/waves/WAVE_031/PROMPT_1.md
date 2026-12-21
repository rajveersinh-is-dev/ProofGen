Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp algebraic report for Project A109905 Wave 31 Agent 1:
**Small-Prime `Q_out` Classification (`q ∈ {7, 11, 13, 17, 19}`) & Parity-Lattice Resonance for `N = 6t`.**
Recall: `P_N(k) = k(N - k) + 1`, `Q_ram ⊆ {q prime : q ≡ 1 (mod 4)}`, `Q_out ⊆ {q prime : q ≥ 7}`.
1. For each prime `q ∈ {7, 11, 13, 17, 19}`, compute the exact partition of `N mod q` into:
   - `Q_in`: `N ≡ 0 (mod q)`
   - `Q_ram`: `N^2 + 4 ≡ 0 (mod q)` (only `q ∈ {13, 17}` here!)
   - `Q_out`: `((N^2 + 4)/q) = +1` (and list the exact two roots `k_1, k_2 mod q` for `P_N(k) ≡ 0 (mod q)` in each `Q_out` class!)
   - `inert`: `((N^2 + 4)/q) = -1`.
   Verify every single residue class sums to `q`!
2. Notice the **trivial zero-root phenomenon** for `q ∈ Q_out`:
   **Wait!! When does `q ∣ P_N(k)` have root `k ≡ 0 (mod q)`?!**
   `P_N(0) = 1 ≢ 0 (mod q)` — NEVER! (My earlier quick check had a slip; verify explicitly: `k_1 k_2 ≡ -1 (mod q)`, so neither root is EVER `0 mod q`!)
   What IS the exact **arithmetic constraint** on the two roots `{k_1, k_2} mod q`?
   Prove: `k_1 + k_2 ≡ N (mod q)` AND `k_1 k_2 ≡ -1 (mod q)`!
   Consequently, if `q = 7` is in `Q_out` (`N ≡ ±2 mod 7`), what is the EXACT unordered pair `{k_1, k_2} mod 7`?
   Check: `k(2-k)+1 ≡ 0 (7) ⇒ k^2 - 2k - 1 ≡ 0 (7) ⇒ (k-1)^2 ≡ 2 (7) ⇒ k-1 ≡ ±3 (7) ⇒ k ∈ {4, 5}`!
   So at `N = 30 ≡ 2 (7)`, `k ≡ 4, 5 (7)`: `k = 12 ≡ 5 (7)` gives `P_30(12) = 217 = 7 · 31`!
3. For `N = 6t` with `k = 6j`, rewrite the root condition as `6j ≡ k_1, k_2 (mod q)` (since `gcd(6, q) = 1` for `q ≥ 7`). Check whether any choice of `(N mod q)` allows `q = 7` (or `{7, 11}`) to cover **more** than `2/q` of the `6`-sublattice residues (exact asymptotic & exact finite-period counts for `N = 30m`!).
End with a 3-line summary.