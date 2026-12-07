# Phase 8 — Reciprocal-Prime Pairs & Legendre Constraints (`Track C`)

## 1. Audit of Phase 7 Constraints

In [Phase7UnboundedLiftAndTrackE.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase7UnboundedLiftAndTrackE.lean):
- `legendre_two_mul_k_eq_one_of_odd_dvd_mem_A`: For odd `k : ℤ` (`k % 2 = 1`), any odd prime `p ∣ n ∈ A k` satisfies `((2 * k : ℤ) : ZMod p) ^ ((p - 1) / 2) = 1` (by Euler's criterion, Legendre symbol $\left(\frac{2k}{p}\right) = +1$).
  - Soundness: Exact; `k % 2 = 1` is genuinely necessary because even $n \in A(k)$ satisfy $\left(\frac{k}{p}\right) = +1$ instead (formalized in Phase 8 as `even_mem_A_legendre_k_eq_one`; e.g., $k = 4, n = 6, p = 3$ has $(8/3) = -1$ while $(4/3) = +1$).
- `legendre_two_mul_k_eq_one_of_reciprocal_pair`: For ANY `k : ℤ` and odd primes `p, q` with `(q : ℤ) ∣ 2^p - k` and `(p : ℤ) ∣ 2^q - k`, both `r ∈ {p, q}` satisfy `((2 * k : ℤ) : ZMod r) ^ ((r - 1) / 2) = 1`.
  - Soundness: Exact; `p ≠ q` is not needed for the quadratic residue conclusion, and `p * q ∈ A k` follows whenever `p ≠ q` (`trackF_pair_mem_A`).

---

## 2. New Phase 8 Order-Refinement Theorems (`Phase8SeedAndObstructions.lean`)

Phase 8 proved four new theorems sharpening the necessary and sufficient theory of reciprocal pairs:

1. **`reciprocal_smaller_prime_orderOf_eq`**:
   For odd prime `p` and ANY prime `q > p` with `(p : ℤ) ∣ 2^q - k`, since $\mathrm{ord}_p(2) \mid p - 1 < q$, we have $\gcd(\mathrm{ord}_p(2), q) = 1$, forcing:
   $$\mathrm{ord}_p(k) = \mathrm{ord}_p(2).$$
2. **`legendre_two_mul_k_eq_one_of_orderOf_eq`**:
   For odd prime `p` (`p ∤ k`), $\mathrm{ord}_p(k) = \mathrm{ord}_p(2)$ implies $\left(\frac{2k}{p}\right) = +1$ directly! Combined with (1), this strictly refines `legendre_two_mul_k_eq_one_of_reciprocal_pair` on the smaller prime $p < q$.
3. **`odd_exp_dvd_prime_iff_orderOf_quot_odd`**:
   For odd prime `p` (`p ∤ k`), there exists an odd integer $q$ with $p \mid 2^q - k$ **if and only if**:
   $$\mathrm{ord}_p(k) \mid \mathrm{ord}_p(2) \quad\land\quad \mathrm{Odd}\!\left(\frac{\mathrm{ord}_p(2)}{\mathrm{ord}_p(k)}\right).$$
4. **`even_mem_A_legendre_k_eq_one`**:
   Companion law for even solutions $2 \mid n \in A(k)$: every odd prime $p \mid n$ satisfies `((k : ℤ) : ZMod p) ^ ((p - 1) / 2) = 1`.

---

## 3. Computational Search & Adversarial Counterexamples

Using [reciprocal_pair_probe.py](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase8/computational/reciprocal_pair_probe.py) (`p, q ≤ 3000`, `55` candidate $k$ values; output in [reciprocal_pair_results.json](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase8/computational/reciprocal_pair_results.json)):
- **34 parameters** exhibited reciprocal pairs for $p, q \le 3000$, including `k = -54` (7 pairs: `(7, 13), (13, 19), (13, 31), (19, 67), (31, 1123), ...`), `k = 18` (4 pairs), `k = -3, -5, -17, -19, 53` (3 pairs each), and **`k = 21` (`(1069, 2971)` giving `3175999 ∈ A(21)`, formalized in `gap_twenty_one_second_witness`)**.
- **0 pairs** appeared for $k = 3$ or $k = 10$ with $\min(p, q) \le 67$.

### Explicit Counterexamples Refuting Sufficiency Claims
1. **Legendre $\left(\frac{2k}{p}\right) = +1$ does NOT eliminate classes when $2k$ is a square** (e.g., $k = 18, 50 \in K_{\mathrm{remaining}}$ satisfy $\left(\frac{2k}{p}\right) = +1$ for all $p \nmid 2k$), and even for non-square $2k$ it fails to guarantee $k \in \langle 2 \rangle \pmod p$ or odd-exponent solvability:
   - Subgroup failure: $k = 3, p = 43$ has $(6/43) = +1$, $\mathrm{ord}_{43}(2) = 14$, $\mathrm{ord}_{43}(3) = 42$ ($3 \notin \langle 2 \rangle$).
   - 2-adic parity lock: $k = 3, p = 193$ has $(6/193) = +1$, $\mathrm{ord}_{193}(2) = 96$, $\mathrm{ord}_{193}(3) = 16$ (even quotient $6$, so $2^q \equiv 3 \pmod{193}$ forces $q$ even).
   - Odd quotient lock: $k = 6, p = 37$ has $\mathrm{ord}_{37}(2) = 36$, $\mathrm{ord}_{37}(6) = 4$ (quotient $9$, forcing $9 \mid q$, impossible for prime $q$).
   - Global failure: $k = -2$ satisfies $(-4/p) = +1$ for all $p \equiv 1 \pmod 4$, yet has **zero odd** reciprocal pairs (`mem_A_neg_two_of_odd_eq_one`; only the even-including pair `(2, 3)` gives $6 \in A(-2)$).
2. **One-way divisibility + both Legendre $= +1$ does NOT imply reciprocal pair**: `reciprocal_pair_probe.py` recorded 15 explicit counterexamples where $\left(\frac{2k}{p}\right) = \left(\frac{2k}{q}\right) = 1$ and $q \mid 2^p - k$, yet $p \nmid 2^q - k$ (and $pq \notin A(k)$).
3. **Directed $r$-prime cycles ($r \ge 3$) do NOT imply $\prod p_i \in A(k)$**:
   - $k = 11$, $(7, 13, 101)$: $13 \mid 2^7 - 11$, $101 \mid 2^{13} - 11$, $7 \mid 2^{101} - 11$, yet $7 \cdot 13 \cdot 101 \notin A(11)$ (`2^{7\cdot 13\cdot 101} \equiv 2947 \pmod{9191}`).
   - $k = -7$, $(3, 5, 13)$: $5 \mid 2^3 + 7$, $13 \mid 2^5 + 7$, $3 \mid 2^{13} + 7$, yet $195 \notin A(-7)$ (`2^{195} + 7 \equiv 15 \pmod{195}`).

---

## 4. Unresolved Prime-Existence Lemma

Producing infinitely many reciprocal pairs for a fixed $k_0 \in K_{\mathrm{remaining}}$ (`TrackFPairHypothesis k_0` for odd $k_0$, or the newly formalized `anchored_reciprocal_two_implies_infinite` condition $p \mid 2^{2q} - k_0 \land q \mid 2^{2p} - k_0$ for even $k_0$) remains open: because $2^p - k_0$ is non-cyclotomic for $k_0 \ne \pm 2^i$, there is no known unconditional mechanism guaranteeing that $2^p - k_0$ (or $2^{2p} - k_0$) has a prime factor $q$ in the congruence class $q \equiv e_p \pmod{\mathrm{ord}_p(2)}$ (or $\mathrm{ord}_p(4)$).
