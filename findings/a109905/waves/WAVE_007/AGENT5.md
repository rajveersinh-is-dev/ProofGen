# Project A109905 — Wave 7, Agent 5
## Lean 4 Code Blueprints (Mathlib v4.36.0 · no `sorry` · no `native_decide`)

`P : Nat → Nat → Nat` and the survivor predicate are the A109905 definitions; the blueprints below reuse the project lemmas by name where the arithmetic is not re-derived here.

```lean
import Mathlib
open Finset
namespace A109905
```

### 1. `neg_recip_of_dvd_P`

```lean
-- `P_dvd_neg_recip` (project lemma): for `k ≤ n`, `q ∣ P n k` gives
-- `k * (n - k) ≡ -1` in `ZMod q`.
theorem neg_recip_of_dvd_P {q n k : Nat} (hk : k ≤ n) (hq : q ∣ P n k) :
    (k : ZMod q) * ((n - k : Nat) : ZMod q) = -1 := by
  have h := P_dvd_neg_recip hk hq
  simpa [Nat.cast_sub hk] using h
```

### 2. `one_sub_two_div_eq`

```lean
theorem one_sub_two_div_eq (p : ℚ) (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    (1 - 2 / p : ℚ) = (1 - 1 / p) ^ 2 * (1 - 1 / (p - 1) ^ 2) := by
  have h1 : p - 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1)
  have h12 : (p - 1) ^ 2 ≠ 0 := pow_ne_zero 2 h1
  field_simp
  ring
```

### 3. `pair_density_E_lt` (with the corrected hypothesis `z ≤ 2`)

The `0 ≤ z` version is false: `p = 3, z = 3` gives `p² - pz - 1 = -1 < 0`. With `z ≤ 2`:

```lean
theorem pair_density_E_lt (p z : ℚ) (hp : 3 ≤ p) (hz : z ≤ 2) :
    (1 + 1 / (p * (p - 1))) ^ 2 <
      1 + (3 * p - z - 2) / (p * (p - 1) ^ 2) := by
  have hp0 : (0 : ℚ) < p := by linarith
  have hp1 : (0 : ℚ) < p - 1 := by linarith
  have hkey : (0 : ℚ) < p ^ 2 - p * z - 1 := by
    have h1 : (1 : ℚ) ≤ p - z := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (le_of_lt hp0)]
  have hdiff : 1 + (3 * p - z - 2) / (p * (p - 1) ^ 2)
        - (1 + 1 / (p * (p - 1))) ^ 2
        = (p ^ 2 - p * z - 1) / (p ^ 2 * (p - 1) ^ 2) := by
    have hpne : p ≠ 0 := ne_of_gt hp0
    have hp1ne : p - 1 ≠ 0 := ne_of_gt hp1
    have h2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hpne
    have h12 : (p - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hp1ne
    field_simp
    ring
  rw [← sub_pos, hdiff]
  exact div_pos hkey (mul_pos (pow_pos hp0 2) (pow_pos hp1 2))
```

The difference is `(p² - pz - 1)/(p²(p-1)²)`, and `p² - pz - 1 ≥ p(p-2) - 1 ≥ 2 > 0`.

### 4. `pair_density_E_lt_nat`

```lean
theorem pair_density_E_lt_nat (p z : Nat) (hp : 3 ≤ p) (hz : z ≤ 2) :
    (1 + 1 / ((p : ℚ) * ((p : ℚ) - 1))) ^ 2 <
      1 + (3 * (p : ℚ) - (z : ℚ) - 2) / ((p : ℚ) * ((p : ℚ) - 1) ^ 2) := by
  exact pair_density_E_lt (p : ℚ) (z : ℚ) (by exact_mod_cast hp) (by exact_mod_cast hz)
```

### 5. `surv_zero_small`

```lean
def surv (n : Nat) : Finset Nat :=
  (Finset.Icc 1 (n / 2)).filter fun k =>
    ∀ p ∈ Finset.Icc 1 n, p.Prime → p ∣ n → ¬ p ∣ P n k

-- Kernel-checked finite evaluation: `decide` reduces the computable `P`.
theorem surv_zero_small :
    surv 1 = ∅ ∧ surv 2 = ∅ ∧ surv 3 = ∅ ∧ surv 6 = ∅ ∧
      (surv 4).Nonempty ∧ (surv 5).Nonempty ∧ (surv 12).Nonempty := by
  decide
```

`decide` needs only that `P` is computable and that the decidable instances for `Prime`, `∣` and the bounded universal quantifier are available; all ranges here are tiny, so the kernel evaluates them directly (no `native_decide`).

---

**Summary**
1. Blueprints 2–4 are self-contained: 3 fixes the hypothesis to `z ≤ 2` (the `0 ≤ z` form fails at `p = 3, z = 3`) and is closed by `field_simp`/`nlinarith` on the identity `RHS − LHS = (p² − pz − 1)/(p²(p−1)²)`.
2. Blueprint 1 is the `ZMod q` wrapper around the project lemma `P_dvd_neg_recip`; the arithmetic is not re-derived in this file.
3. Blueprint 5 is a kernel `decide` check of the survivor set: empty for `n ∈ {1, 2, 3, 6}`, nonempty for `n ∈ {4, 5, 12}`.