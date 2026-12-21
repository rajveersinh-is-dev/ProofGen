# Project A109905 — Wave 24, Agent 5: Three Lean 4 Blueprints

Baseline: `ProofGen.A109905` has **181** audited theorems — zero `sorry`, zero `native_decide`, zero long-line warnings, standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only. **Verdict:** all three statements below are sound as specified; two exact-name checks are flagged, but no weakening is needed.

## 1. `a_pos_of_prime`

Target: `∀ {N : ℕ}, N.Prime → 0 < a N`. Adversarial check: `N = 2` gives `2 / 2 = 1`, witness `k = 1`, and `P 2 1 = 2`, prime. For `N ≥ 3`, `1 ≤ N / 2`, and `P N 1 = N`, prime. No case split is needed in Lean: `omega` discharges `1 ≤ N / 2` from `2 ≤ N` uniformly, including the tight case `N = 2`. Using the existing `a_pos_iff` (existential over `k ≤ N / 2` with `(P N k).Prime`), the complete proof is:

```lean
theorem a_pos_of_prime {N : ℕ} (hN : N.Prime) : 0 < a N := by
  refine a_pos_iff.mpr ⟨1, ?_, ?_⟩
  · have h2 := hN.two_le; omega
  · simpa [P] using hN
```

Audit note: if `P N 1 = N` is available only as a named simp lemma `P_N_one` rather than by unfolding, replace `simpa [P]` with `simpa [P_N_one]`; do not unfold the definition blindly. Corollary, one line: `no_zero_of_prime : ∀ {N : ℕ}, N.Prime → a N ≠ 0 := fun hN => (a_pos_of_prime hN).ne'`.

## 2. `richert_omega_bound_real`

This is the pure real-algebra heart of the uniform-in-`N` $P_r$ bound. Given `L : List ℕ` (the prime factorization of `v = P_N(k)` with multiplicity), `y M λ : ℝ`, `1 < y`, `0 < v`, `(v : ℝ) ≤ M`, every `p ∈ L` nonzero (automatic for prime factors; **flagged hypothesis** — needed for `log_mul`), and

`((L.filter (fun p => (p : ℝ) < y)).map (fun p => 1 - Real.log (p : ℝ) / Real.log y)).sum < λ`,

prove `(L.length : ℝ) < λ + Real.log M / Real.log y`. Proof skeleton:

1. `hlogy : 0 < Real.log y := Real.log_pos hy`, so division and monotonicity are legitimate; `0 < M` follows from `0 < v ≤ M`.
2. **All-terms identity** (prove by induction on `L` to avoid hunting for a list `log_prod` lemma): `(L.map fun p => 1 - Real.log p / Real.log y).sum = (L.length : ℝ) - (∑ p ∈ L, Real.log p) / Real.log y`, and `∑ log p = Real.log (L.prod : ℝ) = Real.log v` via `Real.log_mul` with the nonzero side conditions.
3. **Discarding large terms:** for `p ≥ y`, `Real.log p ≥ Real.log y > 0`, hence `1 - Real.log p / Real.log y ≤ 0`. Splitting `L` by the filter (`List.sum_filter_add_sum_filter_not`-style, or the same induction), the total sum is `≤` the filtered sum, hence `< λ`.
4. **Monotonicity:** `Real.log_le_log hvpos hvM`, divided by `Real.log y > 0`, gives `L.length - Real.log M / Real.log y ≤ total < λ`; rearrange. The strictness survives because the filtered bound is strict and all other steps are non-strict.

Audit notes: the hypothesis `z ≤ (p : ℝ)` on factors is *unused* in this pure real lemma — keep it at the application site (it feeds the bound `λ`), or underscore it to avoid a linter warning. No hypothesis `1 ≤ M` is needed.

## 3. `card_non_survivor_dvd_ge_z_le`

For `N z : ℕ` with `1 ≤ N`, `2 ≤ z`, set `Q := N.primeFactors.filter (fun p => z ≤ p)`. Prove the conjunction:

- **`z ^ Q.card ≤ N`:** `∏ p ∈ Q, p ∣ N` (confirm the exact Mathlib name for the primeFactors-product-divides lemma by source search before coding; fallback: factorize via `Nat.factorization`). Then `z ^ Q.card = ∏ p ∈ Q, z ≤ ∏ p ∈ Q, p ≤ N`, the last step needing `0 < N` — this is exactly where `1 ≤ N` is essential (`N = 0` would falsify it). Edge case `N = 1`: `Q = ∅`, and `1 ≤ 1` holds.
- **Counting bound:** `((Finset.Icc 1 (N / 2)).filter (fun k => ∃ p ∈ Q, p ∣ P N k)).card ≤ Q.card * (N / z + 2)`. The filtered set is contained in the union over `p ∈ Q` of `{k ∈ Icc 1 (N/2) | p ∣ P N k}`; apply `Finset.card_biUnion_le`, then per-prime the already-verified `card_dvd_P_le_interval_bound` from `Covering.lean`, instantiated via `Nat.prime_of_mem_primeFactors`, and `N / p ≤ N / z` since `p ≥ z` (`Nat.div_le_div_left`). Empty `Q` correctly gives `0 ≤ 0`.

**Summary.** `a_pos_of_prime` is a uniform four-line witness argument at `k = 1`, tight at `N = 2`.
`richert_omega_bound_real` reduces to one identity, one sign observation for `p ≥ y`, and `log` monotonicity.
`card_non_survivor_dvd_ge_z_le` combines `∏_{p∈Q} p ∣ N` with a union bound over `Q`; all three are ready to formalize with no statement changes.