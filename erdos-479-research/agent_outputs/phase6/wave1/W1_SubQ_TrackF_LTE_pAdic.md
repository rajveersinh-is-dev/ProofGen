# Track F / Perspective 3 — p-adic methods & LTE on `2^n - k`

**Task:** `W1_SubQ_TrackF_LTE_pAdic`
**Scope:** independent p-adic approach, *not* relying on Phase 5 reductions.
**Target:** `A(k) = {n ≥ 1 : n ∣ 2^n - k}`, `K_remaining = ℤ \ ({0,-1,1} ∪ {±2^i : i ≥ 1})`.

---

## 0. Summary of results

| # | Result | Status |
|---|--------|--------|
| 1 | Base congruence: for odd `p ∣ n ∈ A(k)`, `p ∤ k`, `k ∈ ⟨2⟩ mod p`, and `n ≡ m_p (mod r_p)` where `r_p = ord_p(2)`, `2^{m_p} ≡ k (mod p)` | **[PROVED]** |
| 2 | p-adic root `n*_p = log_p(k^{r_p}) / log_p(2^{r_p}) ∈ ℚ_p`, and the exact identity `v_p(k^{r_p} - 1) = v_p(2^{r_p} - 1) + v_p(n*_p)` | **[PROVED]** |
| 3 | **Exact valuation law:** for every `n ≡ m_p (mod r_p)`, either `v_p(2^n - k) = v_p(k - 2^{m_p})` (non-root case), or `v_p(2^n - k) = v_p(2^{r_p} - 1) + v_p(n - n*_p)` (root case) | **[PROVED]** |
| 4 | **Exponent cap:** `p ∣ n ∈ A(k) ⟹ p^{v_p(n)} ∣ k^{r_p} - 1`, i.e. `v_p(n) ≤ v_p(k^{ord_p(2)} - 1) ≤ v_p(k^{p-1} - 1)` | **[PROVED]** |
| 5 | **Root vanishing:** `n*_p = 0 ⟹ k ∈ {1, -1}`; hence for `k ∈ K_remaining` every `n*_p ≠ 0` and every lifting height `h_p = v_p(n*_p)` is finite | **[PROVED]** |
| 6 | **Tower obstruction:** for `k ∉ {-1, 1}`, `p` odd, `p ∣ n₀`: `{t ≥ 0 : n₀ p^t ∈ A(k)}` is finite, with `t ≤ v_p(k^{r_p} - 1) - v_p(n₀)` | **[PROVED]** |
| 7 | No new infinite family for `k ∈ K_remaining` was constructed; every single-prime p-adic tower is provably finite | **[PROVED local obstruction / no construction]** |

**Verdict for item 1 of the task (construct a new infinite family):** not achieved; the report proves the local obstruction that blocks the p-adic route (Theorem 6.2 + §7). **Item 2 (exact p-adic valuation theorem):** achieved in Theorems 5.1, 6.1.

---

## 1. Setting and notation

`v_p : ℚ_p^× → ℤ` is the p-adic valuation normalized by `v_p(p) = 1`, extended by `v_p(0) = +∞`. `log_p` is the p-adic logarithm, defined on `1 + pℤ_p ⊂ ℤ_p^×` for odd `p`, with `v_p(log_p x) = v_p(x - 1)` for `x ∈ 1 + pℤ_p`.

For an odd prime `p` and `k ∈ ℤ`, `p ∤ k`, put

- `r_p := ord_p(2) = orderOf (2 : ZMod p)` (so `r_p ∣ p - 1`),
- `s_p := v_p(2^{r_p} - 1) ≥ 1`,
- `m_p ∈ {0, …, r_p - 1}` the discrete logarithm, when it exists: `2^{m_p} ≡ k (mod p)`.

`A(k) = {n ≥ 1 : n ∣ 2^n - k}`. Standing hypothesis for §2–§6: `p` odd prime, `n ∈ A(k)`, `p ∣ n`. Note this forces `p ∤ k` (Lemma 2.1), so all valuations of `k` below are finite.

---

## 2. Base congruence

**Lemma 2.1 [PROVED].** Let `p` be an odd prime, `n ∈ A(k)`, `p ∣ n`. Then `p ∤ k`, `k ∈ ⟨2⟩ ⊆ (ℤ/pℤ)^×`, and `n ≡ m_p (mod r_p)`.

*Proof.* If `p ∣ k` then from `p ∣ 2^n - k` we get `p ∣ 2^n`, impossible for odd `p`. So `k` is a unit mod `p`, and `2^n ≡ k (mod p)`, i.e. `k ∈ ⟨2⟩`. Let `m_p` be its discrete log; then `2^{n-m_p} ≡ 1 (mod p)`, so `r_p ∣ n - m_p`. ∎

In particular, the set of `n ∈ A(k)` divisible by `p` is contained in the residue class `m_p mod r_p`.

---

## 3. LTE core

**Lemma 3.1 (LTE on one residue class) [PROVED].** Let `p` be odd, `r = r_p`, `s = s_p`, and `n, n' ≥ 0` with `n ≡ n' (mod r)`, `n ≠ n'`. Then

```
v_p(2^n - 2^{n'}) = s + v_p(n - n').
```

*Proof.* WLOG `n > n'`. Then `2^n - 2^{n'} = 2^{n'}(2^{n-n'} - 1)`, and `2^{n'} ` is a p-adic unit. Since `r ∣ n - n'`, the standard LTE lemma for a difference of like powers (`p ∣ 2^r - 1`, `p ∤ 2^r`) gives

`v_p(2^{n-n'} - 1) = v_p((2^r)^{(n-n')/r} - 1) = v_p(2^r - 1) + v_p((n-n')/r) = s + v_p(n - n')`,

because `p ∤ r` (`r ∣ p - 1`). ∎

This is the only place where LTE applies directly to `2^n - k`: `2^n - k` is **not** a difference of like powers unless `k` itself is a power of `2`. That is the structural reason the naive LTE formula `v_p(2^{nQ} - k) = v_p(2^n - k) + v_p(Q)` is **false** (it was already refuted in the project, `C-029`). The correct approach compares `2^n` with a p-adic *root*, not with `k` directly.

---

## 4. The p-adic root `n*_p`

**Lemma 4.1 [PROVED].** Let `p` be odd, `p ∤ k`, `k ∈ ⟨2⟩ mod p`, `r = r_p`, `s = s_p`, `m = m_p`, `u := 2^r ∈ 1 + pℤ_p`, `c := k·2^{-m} ∈ 1 + pℤ_p`. Then:

1. The map `x ↦ u^x = exp_p(x log_p u)` is an isomorphism `ℤ_p → 1 + p^sℤ_p`.
2. `q* := log_p(c)/log_p(u) ∈ ℚ_p`, and with
   ```
   n*_p := m + r·q* ∈ ℚ_p
   ```
   one has `u^{n*_p} = k^r`. (This `n*_p` is the `m_0` of the task statement.)
3. `n*_p ∈ ℤ_p ⟺ q* ∈ ℤ_p ⟺ v_p(k - 2^m) ≥ s ⟺ v_p(k^r - 1) ≥ s`.
4. **Exact identity:** `v_p(k^r - 1) = s + v_p(n*_p)`.

*Proof.* (1) `u ∈ 1 + pℤ_p`, `log_p u` has valuation `s`; `x ↦ x log_p u` is an isomorphism `ℤ_p → p^sℤ_p`, and `exp_p` is an isomorphism `pℤ_p → 1 + pℤ_p` (inverse `log_p`). (2) `u^{n*} = u^m·(u^{q*})^r = 2^{mr}·c^r = (2^m c)^r = k^r`. (4) `v_p(k^r - 1) = v_p(u^{n*} - 1) = v_p(exp_p(n* log_p u) - 1) = v_p(n* log_p u) = v_p(n*_p) + s`, where `v_p(exp_p y - 1) = v_p(y)` applies because `v_p(n* log_p u) = v_p(n*_p) + s = v_p(log_p(k^r)) = v_p(k^r - 1) ≥ 1`. (3) Since `p ∤ r` and `p ∤ m` whenever `m ≠ 0` (as `m < r ≤ p - 1`), one has `v_p(n*_p) ≥ 0 ⟺ v_p(q*) ≥ 0`; and `v_p(q*) = v_p(c - 1) - s = v_p(k - 2^m) - s` when `v_p(c - 1) ≠ s`, while for `v_p(c - 1) = s` both are `≥ 0`. Hence `q* ∈ ℤ_p ⟺ v_p(k - 2^m) ≥ s`, and by (4) this is equivalent to `v_p(k^r - 1) ≥ s`. ∎

Note `n*_p` is canonical (`n*_p = log_p(k^{r_p})/log_p(2^{r_p})`) and `n*_p ≡ m_p (mod r_p)` in `ℤ_p` by construction.

---

## 5. Exact valuation law

**Theorem 5.1 [PROVED].** Let `p` be an odd prime with `p ∤ k` and `k ∈ ⟨2⟩ mod p` (e.g. whenever `p ∣ n ∈ A(k)`), `r = r_p`, `s = s_p`, `m = m_p`, and `n' ≡ m (mod r)`.

- **(non-root case)** If `v_p(k - 2^m) < s`, then
  ```
  v_p(2^{n'} - k) = v_p(k - 2^m)   (< s).
  ```
- **(root case)** If `v_p(k - 2^m) ≥ s`, then `n*_p ∈ ℤ_p` and
  ```
  v_p(2^{n'} - k) = s + v_p(n' - n*_p).
  ```

*Proof.* Write `n' = m + rq`, `q ∈ ℤ`, and `2^{n'} - k = 2^m(u^q - c)` with `u = 2^r`, `c = u^{q*}`.

*Non-root:* `u^q - c = (u^q - 1) - (c - 1)`. For `q ≠ 0`, `v_p(u^q - 1) = s + v_p(q) ≥ s > v_p(c - 1)`, so `v_p(u^q - c) = v_p(c - 1)`. For `q = 0` it is equal to `v_p(1 - c)`. Hence `v_p(2^{n'} - k) = v_p(k - 2^m)`.

*Root:* `q* ∈ ℤ_p`, and `v_p(u^{q-q*} - 1) = s + v_p(q - q*)` (Lemma 4.1(1)). Since `p ∤ r`, `v_p(q - q*) = v_p(n' - n*_p)`. ∎

**Corollary 5.2 (finite form, no ℚ_p). [PROVED]** Fix `A > s`. For `n ≡ m (mod r)`:
```
v_p(2^n - k) ≥ A  ⟺  n ≡ n_A (mod r·p^{A-s}),
```
where `n_A` is the unique residue class mod `r·p^{A-s}` with `n_A ≡ m (mod r)` and `2^{n_A} ≡ k (mod p^A)`. In the non-root case the left side is never `≥ A`.

*Proof.* In the root case, `v_p(2^n - k) ≥ A ⟺ v_p(n - n*_p) ≥ A - s`, which is a single residue class mod `p^{A-s}` intersected with `n ≡ m mod r`; since `p ∤ r`, CRT gives one class mod `r p^{A-s}`. In the non-root case `v_p(2^n - k) = v_p(k - 2^m) < s < A`. ∎

---

## 6. Consequences for `n ∈ A(k)`

**Theorem 6.1 (Exponent cap and sharpened divisibility) [PROVED].** Let `p` be an odd prime and `p ∣ n ∈ A(k)`. Then

```
p^{v_p(n)} ∣ k^{r_p} - 1,        in particular   v_p(n) ≤ v_p(k^{ord_p(2)} - 1) ≤ v_p(k^{p-1} - 1).
```

Moreover `v_p(n) ≤ s_p + max(0, v_p(n*_p))`, and both bounds can be attained (see §9).

*Proof.* Since `n ∣ 2^n - k`, `v_p(n) ≤ v_p(2^n - k)`. By Theorem 5.1 and Lemma 4.1(4): if `v_p(n*_p) ≥ v_p(n)`, then `v_p(n) ≤ v_p(n*_p) ≤ s + v_p(n*_p) = v_p(k^r - 1)`; if `v_p(n*_p) < v_p(n)`, then `v_p(n) ≤ s + v_p(n - n*_p) = s + v_p(n*_p) = v_p(k^r - 1)`. The second bound follows since `v_p(n - n*_p) ≥ min(v_p(n), v_p(n*_p))`. Finally `r_p ∣ p - 1` gives `k^{r_p} - 1 ∣ k^{p-1} - 1`. ∎

*Remark 6.1a.* This sharpens the formalized Phase 6 theorem `padicVal_two_pow_sub_k_dvd_of_mem_A`, whose clause (3) states `v_p(n) ≤ v_p(k^{e} - 1)` with `e = ord_p(k)`: since `e ∣ r_p`, the new bound `p^{v_p(n)} ∣ k^{r_p} - 1` is at least as strong and is sometimes strictly stronger (e.g. `k = 3, p = 7`: `v_7(3^{ord_7(2)} - 1) = v_7(26) = 0` while `v_7(3^6 - 1) = 1`; in that case no `n ∈ A(3)` is divisible by `7` anyway).

**Theorem 6.2 (Root vanishing) [PROVED].** For every odd prime `p` with `p ∤ k` and `k ∈ ⟨2⟩ mod p`: `n*_p = 0 ⟹ k ∈ {1, -1}`. Consequently, for `k ∈ K_remaining`, `n*_p ≠ 0` and `h_p := v_p(n*_p) < ∞` for every such `p`.

*Proof.* If `n*_p = 0` then `k^{r_p} = u^{n*_p} = u^0 = 1` (Lemma 4.1(2)), so `k = ±1` (an integer whose finite power is 1). ∎

*Remark 6.2a.* The converse fails: for `k = -1` and every `p` with `-1 ∈ ⟨2⟩` (i.e. `r_p` even), `n*_p = 0`. For `k = 1`, `n*_p = 0` for all `p`. This is exactly why the hypothesis `k ∉ {-1, 1}` appears in the existing Phase 6 theorem: `k = ±1` are precisely the values where the lifting height can be infinite.

**Theorem 6.3 (Tower finiteness / precise obstruction) [PROVED].** Let `k ∉ {-1, 1}`, `p` odd, `n₀ ∈ ℕ` with `p ∣ n₀`. Then
```
{t ≥ 0 : n₀·p^t ∈ A(k)}
```
is finite; indeed every such `t` satisfies `t ≤ v_p(k^{r_p} - 1) - v_p(n₀)`.

*Proof.* If `n = n₀ p^t ∈ A(k)`, then `p ∣ n`, so Theorem 6.1 gives `v_p(n₀) + t = v_p(n) ≤ v_p(k^{r_p} - 1)`. ∎

**Corollary 6.4 [PROVED].** For `k ∉ {0, -1, 1}`:
```
A(k) is infinite  ⟺  infinitely many primes divide elements of A(k).
```
(The direction `⟹` is the bounded-support finiteness theorem; `⟸` is immediate since a finite set of integers has finitely many prime divisors.) Together with Theorem 6.3: any infinite `A(k)`, `k ∈ K_remaining`, consists of elements with **fresh odd primes** appearing unboundedly often, each to a bounded exponent.

---

## 7. Where infinitude must come from (and why p-adic methods cannot supply it)

The p-adic analysis above is *local at one prime* and is **complete**:

1. **[PROVED]** For `k ∈ K_remaining`, every odd prime `p` has finite lifting height `h_p = v_p(n*_p) < ∞` (Theorem 6.2), so every single-prime power tower inside `A(k)` is finite (Theorem 6.3). No choice of `k ∈ K_remaining` and `p` gives an infinite p-adic tower. The only `k` for which `h_p` can be infinite are `k = ±1` (Theorem 6.2); of these, `k = -1` really does have infinite towers (`3^t`, `2·5^t`, …), while `A(1) = {1}`, so `k = 1` has none. For `k = 0` the only tower is `n = 2^a` (p = 2).

2. **[PROVED]** An infinite `A(k)` must therefore have **unbounded prime support** (Corollary 6.4), with each prime to a bounded exponent (Theorem 6.3). At a fresh prime `p` occurring to the first power (`e = 1 ≤ s_p`), the local valuation condition `v_p(n) ≤ s_p + h_p` is vacuous: for every odd `p` with `k ∈ ⟨2⟩ mod p` and every residue class `n ≡ m_p (mod r_p)` there are integers `n` in the class with `v_p(n) = 1`, and for those `v_p(2^n - k) ≥ 1` automatically. Hence **the local p-adic conditions are satisfied at every fresh prime**, so a purely p-adic valuation criterion cannot decide infinitude. What remains is global: one must simultaneously satisfy the discrete-log congruences `n ≡ m_p (mod r_p)` for all primes `p ∣ n`, together with `n ≡ 0 (mod p^{e_p})` and a bound on total size. This is exactly the `H_pair` / `H_multi_pair` frontier, and it is a prime-existence statement, not a valuation statement. **[HEURISTIC]** No p-adic mechanism alone can close it.

3. **[OPEN]** Whether any `k ∈ K_remaining` has infinite `A(k)` remains open. Nothing in this report proves or refutes it for any such `k`.

Equivalently: p-adic methods prove the *necessity* half of all known lifting criteria (e.g. `p^e ∣ n ∈ A(k) ⟹ p^e ∣ k^{ord_p(k)} - 1`, the project's `odd_prime_pow_dvd_k_pow_orderOf_sub_one`, which Theorem 6.1 sharpens to `p^e ∣ k^{ord_p(2)} - 1`), but the *sufficiency* half requires producing primes, which is where all known constructions (`k = ±2^i` via Bang/Zsigmondy; `k = -1` via Novák's `3^t`) genuinely differ from `K_remaining`.

---

## 8. Worked examples

- **`k = -1` (Novák, sanity check).** `p = 3`: `r = 2`, `s = 1`, `m = 1`, `n*_3 = 0`. Theorem 5.1 gives `v_3(2^n + 1) = 1 + v_3(n)` for odd `n` (classical LTE), hence `3^t ∈ A(-1)`. For every `p` with `-1 ∈ ⟨2⟩` one also has `n*_p = 0`, e.g. `2·5^t ∈ A(-1)`.
- **`k = 10`, `p = 3`.** `r = 2`, `s = 1`, `m = 0`, `n*_3 ≡ 22137 (mod 3^12)`, so `h_3 = v_3(n*_3) = 1` and `v_3(10^2 - 1) = 2 = s + h_3`. The tower `2 → 6 → 18` (all in `A(10)`) has `v_3 = 0, 1, 2`; `54 ∉ A(10)` because `v_3(54) = 3 > s + h_3 = 2`. This is the cap of Theorem 6.3 made explicit.
- **`k = -19`, `p = 7`.** `343 = 7^3 ∈ A(-19)` (computed), `r = 3`, `s = 1`, `h_7 = 2`, so `v_7(n) = 3 = s + h_7 = v_7((-19)^3 - 1)`: the cap is attained.
- **`k = -28`, `p = 3`, `n = 9`.** `m = 1`, `s = 1`, `v_3(-28 - 2) = 1 = s` (root case), `h_3 = 2`, `v_3(9) = 2 ≤ 3`.

---

## 9. Counterexample check (computational)

A Python checker (`trackF_padic_check.py`, `trackF_examples.py`, `trackF_identity.py`, in the session temp directory) implemented the Hensel lifting of `n*_p` (trying all `p` lifts at each step) and verified:

| Check | Range | Result |
|-------|-------|--------|
| Exact law (Theorem 5.1), random `n ≡ m_p mod r_p` | 38 values of `k` in `[-25,39]\{0,1}`, `p ≤ 31`, root precision `B = 8` | **1967 checks, 0 mismatches** |
| Exponent cap (Theorem 6.1) on all `n ∈ A(k)`, `n ≤ 5000` | `k ∈ [-30,-1] ∪ [2,30]` | **0 violations** |
| Identity `h_p + s_p = v_p(k^{r_p} - 1)` | `k ∈ [-80,-1] ∪ [2,80]`, `p ≤ 43` | **1345 equal, 10 exceptions** — all with `k = -1`, where both sides are `∞` |
| Tightness `v_p(n) = s_p + h_p` with `h_p > 0` | `k ∈ [-30,-1] ∪ [2,30]`, `n ≤ 5000` | **52 cases** (e.g. `(-28,27,3,3)`, `(-19,343,7,3)`, `(-26,50,5,2)`) |

**Candidate claims that the check refuted (honest failures):**

1. `v_p(n) ≤ s_p` for all `p ∣ n ∈ A(k)` is **false**: `k = -1`, `n = 9`, `p = 3` has `v_3(n) = 2 > s_3 = 1`. (The correct bound is `≤ s_p + h_p`, or `≤ v_p(k^{r_p} - 1)`.)
2. The naive LTE `v_p(2^{nQ} - k) = v_p(2^n - k) + v_p(Q)` is **false** (already `C-029`); the correct statement needs `k` replaced by the p-adic root.
3. The Phase 6 min-formula `min(v_p(2^h - 1) + v_p(n), v_p(k^e - 1))` is a valid lower bound but is **not exact at the boundary** `v_p(2^h - 1) + v_p(n) = v_p(k^e - 1)`: `k = 10`, `n = 6`, `p = 3` gives `min = 2` while `v_3(2^6 - 10) = 3` (Theorem 5.1 gives `3` exactly). Off that boundary no mismatch was found for `k ∈ [-40,40]`, `n ≤ 4000` (computational check only, not a proof).
4. `n*_p = 0` does **not** characterise `k = ±1` in the converse direction (it holds for `k = -1` and all `p` with `-1 ∈ ⟨2⟩`); only the implication `n*_p = 0 ⟹ k = ±1` is asserted.

---

## 10. Lean 4 formalization proposal

**Existing baseline (already in the repository):** `padicVal_two_pow_sub_k_dvd_of_mem_A` in `ProofGen/Erdos479/Phase6MonomialAndAlignment.lean` formalizes the *divisibility* form of Track F, together with `orderOf_k_mod_prime_of_mem_A` (`Phase6LiftingDichotomy.lean`) and `modEq_pow_prime_pow_from_ge` (`TransferAndMultiplicity.lean`).

**Proposed new module:** `ProofGen/Erdos479/Phase6PadicRoot.lean` (imports `Phase6MonomialAndAlignment`). All names in `namespace ProofGen.Erdos479`.

```lean
/-- LTE core on one residue class mod `r = orderOf (2 : ZMod p)`:
for `n' ≤ n`, `n ≡ n' [MOD r]`, `n' < n`,
`v_p(2^n - 2^n') = v_p(2^r - 1) + v_p(n - n')`. -/
theorem padicVal_two_pow_sub_two_pow_eq {p n n' : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hn' : n' ≤ n) (hlt : n' < n) (hmod : n ≡ n' [MOD orderOf (2 : ZMod p)]) :
    padicValNat p (2 ^ n - 2 ^ n') =
      padicValNat p (2 ^ orderOf (2 : ZMod p) - 1) + padicValNat p (n - n')

/-- Hensel root, finite form: for `A > s` the solutions of `2^n ≡ k [MOD p^A]`
with `n ≡ m [MOD r]` form exactly one class modulo `r * p^(A - s)`. -/
theorem exists_unique_modEq_two_pow_of_padicVal {k : ℤ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpk : ¬ (p : ℤ) ∣ k) {m : ℕ} (hm : (2 : ZMod p) ^ m = (k : ZMod p)) {A : ℕ}
    (hA : padicValNat p (2 ^ orderOf (2 : ZMod p) - 1) < A) :
    ∃ nA : ℕ, nA < orderOf (2 : ZMod p) * p ^ (A - padicValNat p (2 ^ orderOf (2 : ZMod p) - 1)) ∧
      nA ≡ m [MOD orderOf (2 : ZMod p)] ∧
      ((2 : ℤ) ^ nA ≡ k [ZMOD ((p : ℤ) ^ A)]) ∧
      ∀ n : ℕ, ((2 : ℤ) ^ n ≡ k [ZMOD ((p : ℤ) ^ A)]) →
        n ≡ m [MOD orderOf (2 : ZMod p)] →
        n ≡ nA [MOD orderOf (2 : ZMod p) * p ^ (A - padicValNat p (2 ^ orderOf (2 : ZMod p) - 1))]

/-- Exact valuation law, finite form (Theorem 5.1 + Corollary 5.2). -/
theorem padicVal_two_pow_sub_eq_of_modEq_root {k : ℤ} {p n nA A : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hnA : nA ≤ n) (hn : n ≡ nA [MOD orderOf (2 : ZMod p)])
    (hroot : (2 : ℤ) ^ nA ≡ k [ZMOD ((p : ℤ) ^ A)])
    (hA : padicValNat p (2 ^ orderOf (2 : ZMod p) - 1) + padicValNat p (n - nA) < A) :
    padicValNat p (2 ^ n - k) =
      padicValNat p (2 ^ orderOf (2 : ZMod p) - 1) + padicValNat p (n - nA)

/-- Exponent cap (Theorem 6.1): `p ^ v_p(n) ∣ k ^ ord_p(2) - 1` for `p ∣ n ∈ A k`. -/
theorem pow_factorization_dvd_of_mem_A {k : ℤ} {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpn : p ∣ n) (hn : n ∈ A k) :
    p ^ n.factorization p ∣ (k ^ orderOf (2 : ZMod p) - 1).natAbs

/-- Tower finiteness (Theorem 6.3): for `k ∉ {-1, 1}` no infinite `p`-power tower in `A k`. -/
theorem finite_pow_mul_mem_A {k : ℤ} (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    {n₀ p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n₀) :
    {t : ℕ | n₀ * p ^ t ∈ A k}.Finite
```

**Proof plan / Mathlib API.**
- `padicVal_two_pow_sub_two_pow_eq`: use `Nat.multiplicity_pow_sub_pow` (as in `NegTwoPow.lean`) with `x = 2^r`, `y = 1`, or `padicValNat.pow_sub_pow`; then `padicValNat` of the quotient via `Nat.Prime.multiplicity_pow`.
- `exists_unique_modEq_two_pow_of_padicVal`: induction on `A`, using `modEq_pow_prime_pow_from_ge` for the lifting step and `ZMod.orderOf_dvd_card_sub_one` for `p ∤ r`.
- `padicVal_two_pow_sub_eq_of_modEq_root`: split `2^n - k = (2^n - 2^{nA}) + (2^{nA} - k)`; the first term has valuation `s + v_p(n - nA)` by the LTE core, the second is `≥ A` by `hroot`; apply the ultrametric equality criterion (`padicValNat_add_eq_of_lt`-style lemma, or `Int.emultiplicity_add`).
- `pow_factorization_dvd_of_mem_A`: derive from `padicVal_two_pow_sub_k_dvd_of_mem_A` clause 3 plus `e ∣ h` (`k ^ e - 1 ∣ k ^ h - 1`), or directly from the exact law with `Nat.Prime.pow_dvd_iff_le_factorization`.
- `finite_pow_mul_mem_A`: from the cap, `n₀.factorization p + t = (n₀ * p ^ t).factorization p ≤ ((k ^ r - 1).natAbs).factorization p`; conclude `{t | …} ⊆ Set.Iic _` and use `Set.finite_Iic`.

**Verification protocol (per `AGENTS.md`):** the module must be imported from `ProofGen.lean`, compiled with `lake build` (exit `0`, no `sorry`), and every new declaration added to `erdos-479-research/formal/AxiomAudit.lean` with `#print axioms` showing only `[propext, Classical.choice, Quot.sound]`. No new axiom, no `native_decide`, no `unsafe`. (The repository working tree currently contains unrelated uncommitted edits, so this proposal is not accompanied by a build claim in this report.)

**Optional `ℚ_[p]`-level statement** (only if Mathlib v4.36 exposes `PadicInt`/`padicLog`): `n*_p` can be defined as `log (k ^ r) / log (2 ^ r)` and Theorem 5.1 stated as an equality in `ℚ_[p]`. The finite form above is preferable because it needs no p-adic analytic API.

---

## 11. Status

- **[PROVED]** Lemmas 2.1, 3.1, 4.1; Theorems 5.1, 6.1, 6.2, 6.3; Corollary 6.4; Corollary 5.2.
- **[VERIFIED COMPUTATIONALLY]** The exact law (1967 random checks, 0 mismatches), the cap (0 violations for `n ≤ 5000`), the identity `h+s = v_p(k^r-1)`, and tightness (52 cases). Scripts are ephemeral, not part of the repository.
- **[OPEN]** Infinitude of `A(k)` for every `k ∈ K_remaining`; no new infinite family was constructed, and §7 proves that p-adic local methods alone cannot construct one.
- **[RELATION TO EXISTING ARTIFACTS]** This report refines `padicVal_two_pow_sub_k_dvd_of_mem_A` (Phase 6) from a `min`-divisibility bound to an exact valuation law, and explains its `k ∉ {-1,1}` guard as the root-vanishing boundary (Theorem 6.2).
