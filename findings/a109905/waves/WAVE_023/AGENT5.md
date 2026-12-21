# A109905 Wave 23 Agent 5 — Formalization & Adversarial Audit

**Baseline:** `ProofGen.A109905`, 178 audited theorems, zero `sorry`, zero `native_decide`, std axioms only. Baseline taken as given: no repository tooling was run in this session, so every lemma name below is a blueprint to be confirmed with `lean_local_search` at implementation time.

## 1. `survFactor_mul_of_dvd_rad`

**Statement.** `1 ≤ m → 1 ≤ n → (∀ p ∈ m.primeFactors, p ∣ n) → survFactor (m * n) = m * survFactor n`.

**Outline.**
1. `hm : m ≠ 0`, `hn : n ≠ 0` from `Nat.one_le_iff_ne_zero`.
2. **Prime support collapses.** `(m * n).primeFactors = n.primeFactors`. Use `Nat.mem_primeFactors` (`p ∈ n.primeFactors ↔ p.Prime ∧ p ∣ n ∧ n ≠ 0`), `Nat.primeFactors_mul`, and `Finset.union_eq_right`. Direction `⊆`: `Prime.dvd_mul` splits `p ∣ m * n`; the `p ∣ m` branch feeds the hypothesis. Direction `⊇`: `p ∣ n → p ∣ m * n`.
3. **Exponents add.** `Nat.factorization_mul_apply hm hn p : (m * n).factorization p = m.factorization p + n.factorization p`.
4. **The subtraction step.** For `p ∈ n.primeFactors`, `Nat.factorization_pos_of_dvd hn hp hpn : 1 ≤ n.factorization p`, so `Nat.add_sub_assoc` gives `(m.factorization p + n.factorization p) - 1 = m.factorization p + (n.factorization p - 1)`, then `pow_add`.
5. **Assembly.** Unfold `survFactor`, `Finset.prod_congr` over `n.primeFactors`, `Finset.prod_mul_distrib`, and `Nat.factorization_prod_pow_eq_self` rewritten through the support (`∏ p ∈ m.primeFactors, p ^ m.factorization p = m`) closes it.

**Audit note.** No `2 ∣ m * n` parity case is needed: step 2 already handles `p = 2` uniformly. Hypotheses are essential; `m = 0` is excluded.

## 2. `smallest_prime_factor_le_half`

**Outline.** `N` even, `N ≥ 4`, `2 ≤ P N k`, `¬ (P N k).Prime`:
1. `Nat.minFac_dvd`, `Nat.minFac_prime (h : n ≠ 1)` (from `2 ≤ P N k`).
2. With `P N k = minFac * (P N k / minFac)`, the cofactor cannot be `1` (else `P N k = minFac` would be prime). It is positive, hence `≥ 2`, so `Nat.minFac_le_of_dvd` applied to the cofactor yields `minFac ^ 2 ≤ P N k`.
3. `k * (N - k) + 1 ≤ (N/2)^2 + 1` by `nlinarith` from `1 ≤ k`, `k ≤ N/2` (rewrite `(k - N/2)^2 ≥ 0`).
4. `(N/2)^2 + 1 < (N/2 + 1)^2` since the gap is `N + 1 > 1`.
5. `Nat.pow_lt_pow_iff_left (by norm_num : 2 ≠ 0)` gives `minFac < N/2 + 1`, then `Nat.lt_succ_iff` gives `minFac ≤ N/2`.

**Edge checks.** `N = 4`: `(2)^2 + 1 = 5 < 9`, `minFac 4 = 2 ≤ 2`; `k = 2` gives `P = 5`, prime, hypothesis vacuous. `N = 2`: `k = 1`, `P 2 1 = 2`, prime.

## 3. `card_dvd_P_le_one_of_ge_n`

**Outline** (`q` prime, `q ≥ N`, `k₁, k₂ ∈ [1, N/2]`, `q ∣ P N k₁`, `q ∣ P N k₂ → k₁ = k₂`): assume `k₁ < k₂` (symmetry via `lt_or_gt_of_ne`), `N ≤ ...`:
1. `omega`: `k₁ + k₂ ≤ N - 1`.
2. `P N k₂ - P N k₁ = (k₂ - k₁) * (N - k₁ - k₂)` in `ℕ` (ring expansion, valid since `k₂ - k₁` is the difference and both squares subtract cleanly).
3. `Nat.dvd_sub` gives `q ∣ (k₂ - k₁) * (N - k₁ - k₂)`, `Nat.Prime.dvd_mul` splits it.
4. Both factors are strictly between `0` and `q` (`k₂ - k₁ ≤ N/2 - 1 < N ≤ q`; `1 ≤ N - k₁ - k₂ ≤ N - 2`), contradicting `Nat.le_of_dvd`.

**Adversarial checks.**
- The `k₁ = k₂ = N/2` corner is killed only by `k₁ ≠ k₂`; do not drop that.
- Sharpness: at `N = 6`, `q = 3` divides `P 6 1 = 6` and `P 6 2 = 9` with `k₁ ≠ k₂`. Both `q.Prime` and `q ≥ N` are load-bearing.
- Before writing this, run `rg "card_dvd_P_le_two_of_gt_half" ProofGen/A109905/Divisibility.lean`. If it exists, this is a **strengthening**, not a duplicate (unverified this session).

## Audit gate
Statement shapes preserved verbatim; no `native_decide` planned (`norm_num`/`decide`/`omega` only); `#print axioms` must show only `propext`, `Classical.choice`, `Quot.sound`; full `lake build` with zero `sorry` before any "proved" claim.

**Summary.**
1. Three blueprints are laid out with named Mathlib lemmas; none is verified yet.
2. Two edge-case warnings are recorded (`k₁ ≠ k₂` in #3;
3. `2 ≤ P N k` in #2) and one sharpness counterexample (`N = 6, q = 3`).