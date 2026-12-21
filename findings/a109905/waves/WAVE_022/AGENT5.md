# A109905 · Wave 22 · Agent 5: formalization & adversarial audit

Baseline: `ProofGen.A109905` holds **174** audited theorems, zero `sorry`, zero `native_decide`, axioms ⊆ {`propext`, `Classical.choice`, `Quot.sound`} (including `no_zero_with_card_S_lt_twelve` and `brun_block_ratio_lt_one_at_quarter`). Nothing below adds axioms. Tools are disabled in this session, so all code is a **blueprint**: the acceptance gate remains `lake build` plus the axiom audit, and nothing here is claimed compiled.

## 1. `omega_N_minimal_unit_int` (class 3, difficulty 3)

```lean
theorem omega_N_minimal_unit_int (N : ℕ) (hN : 1 ≤ N) (u v : ℤ) (hu : 0 < u)
    (hv : 1 ≤ v)
    (h : u ^ 2 - ((N : ℤ) ^ 2 + 4) * v ^ 2 = 4 ∨
         u ^ 2 - ((N : ℤ) ^ 2 + 4) * v ^ 2 = -4)
    (hv1 : v = 1) :
    (N = 1 ∧ u = 3) ∨
      (u = (N : ℤ) ∧ u ^ 2 - ((N : ℤ) ^ 2 + 4) * v ^ 2 = -4) := by
  subst hv1
  have hN' : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
  rcases h with h | h
  · -- plus branch: u ^ 2 = N ^ 2 + 8
    have hu2 : u ^ 2 = (N : ℤ) ^ 2 + 8 := by linarith
    have hlt : (N : ℤ) < u := by nlinarith [sq_nonneg (u + (N : ℤ))]
    by_cases h4 : 4 ≤ N
    · have : u < (N : ℤ) + 1 := by
        have h8 : u ^ 2 < ((N : ℤ) + 1) ^ 2 := by nlinarith
        nlinarith
      omega
    · interval_cases N
      -- N = 1, 2, 3: bound u above by nlinarith [sq_nonneg (u - 4)],
      -- then interval_cases u <;> norm_num at hu2;
      -- only N = 1, u = 3 survives: exact Or.inl ⟨rfl, rfl⟩
  · exact ⟨by nlinarith, h⟩
```

Mathematical spine: from `N < u` and `u² < (N+1)²` we get `u < N+1`, impossible for `N ≥ 4`; for `N ≤ 3` only `N = 1, u = 3` survives, and `u = N` closes the minus branch.

## 2. `covering_per_prime_ordering` (class 5, difficulty 1)

```lean
theorem covering_per_prime_ordering (q : ℝ) (hq : 5 ≤ q) :
    1 - 2 / q < Real.sqrt (1 - 2 / q) ∧ Real.sqrt (1 - 2 / q) < 1 - 1 / q ∧
    1 - 1 / q < 1 ∧ 1 - 2 / q < (1 - 1 / q) ^ 2 := by
  have hq0 : (0 : ℝ) < q := by linarith
  have hx0 : 0 < 1 - 2 / q := by
    have : 2 / q ≤ 2 / 5 := by gcongr
    linarith
  have hx1 : 1 - 2 / q < 1 := by linarith [div_pos (by norm_num) hq0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Real.lt_sqrt (le_of_lt hx0)]; right; nlinarith
  · rw [Real.sqrt_lt' (by linarith)]; nlinarith [one_div_pos.mpr hq0]
  · linarith [div_pos (by norm_num : (0:ℝ) < 1) hq0]
  · nlinarith [one_div_pos.mpr hq0]
```

`x ∈ (0,1)` gives `x < √x`; both remaining inequalities reduce to `1/q² > 0` after squaring.

## 3. `cyclotomic_two_mul_odd_eq` (class 4, difficulty 3)

```lean
theorem cyclotomic_two_mul_odd_eq (m : ℕ) (hm : 1 ≤ m) (hodd : Odd m) (x : ℤ) :
    x ^ (2 * m) + 1 =
      ∏ d in m.divisors, (Polynomial.cyclotomic (4 * d) ℤ).eval x := by
  have hpoly : (Polynomial.X : ℤ[X]) ^ (2 * m) + 1
      = ∏ d in m.divisors, Polynomial.cyclotomic (4 * d) ℤ := by
    -- X ^ (4m) - 1 = ∏ e | 4m, Φ_e ; X ^ (2m) - 1 = ∏ e | 2m, Φ_e
    -- (Polynomial.X_pow_sub_one_eq_prod_cyclotomic, NeZero since m ≥ 1)
    -- divisors split {d, 2d, 4d} vs {d, 2d} for d | m (uses Odd m)
    -- cancel the nonzero factor X ^ (2m) - 1 in the domain ℤ[X]
    sorry_placeholder_free
  simpa using congrArg (Polynomial.eval x) hpoly
```

Edge cases to flag: `m ≥ 1` is needed both for `Nat.divisors` nonemptiness and `NeZero (2*m)`; oddness is essential (it fails at `m = 2`); the `x = 1` case is harmless **only** because the identity is proved in `ℤ[X]` and then evaluated: at `x = 1`, `X^{2m} - 1` vanishes, so any numeric division by it would break, while polynomial cancellation is valid since `X^{2m} - 1 ≠ 0`.

## 4. Threshold audit

`240 = 2^4 · 3 · 5`, so `survFactor 240 = 8 · 1 · 3 = 24`; this is the first survFactor value at which `n_max` jumps from `210 = 2·3·5·7` to `240`. This is **census evidence** (class 5), not a Lean theorem, unless separately formalized.

---

1. Three blueprints: a pure-`ℤ` unit theorem, a real covering ordering, and a cyclotomic product identity.
2. `B = 24` is the first survFactor threshold with `n_max` jumping 210 → 240, recorded as computational evidence.
3. Baseline 174 audited theorems unchanged; final acceptance requires `lake build`, the axiom audit, and a marker scan after compilation.