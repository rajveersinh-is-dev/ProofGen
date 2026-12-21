## A109905 blueprints (Lean 4 / Mathlib, hand-checked only)

Nothing below was machine-checked; no tools were run.

```lean
import Mathlib

def surviv (n k : ℕ) : Prop := ∀ p ∈ n.primeFactors, ¬ p ∣ (k * (n - k) + 1)
def survFactor (n : ℕ) : ℕ := ((Finset.range n).filter (surviv n)).card
def P (n m : ℕ) : ℕ := m * (n - m) + 1
```

### 1. `surv_card_prime_pow`

```lean
theorem surv_card_prime_pow (p e n : ℕ) (hp : p.Prime) (he : 1 ≤ e) (hn : p ∣ n) :
    (((Finset.range (p ^ e)).filter
        (fun k => ¬ p ∣ (k * (n - k) + 1))).card)
      = if p = 2 then 2 ^ (e - 1) else p ^ (e - 1) * (p - 2) := by
  sorry_free_blueprint
```

*Route.* For `p ∣ n`, `k * (n - k) + 1 ≡ 1 - k ^ 2 (mod p)`, so `p ∣ P n k ↔ (k : ZMod p) ^ 2 = 1`.
- `p = 2`: `k ^ 2 = 1` in `ZMod 2` is `k = 1`, so exclude `k % 2 = 1`; each class mod 2 occurs `2 ^ (e-1)` times in `range (2^e)` (`wittransfer`, `ZMod.natCast_zmod_val`, `Finset.card_filter`).
- `p ≥ 3` (use `hp = 2 ∨ hp = 3 ∧ ...` from `Nat.Prime.eq_two_or_odd`): roots of `X^2 - 1` in `ZMod p` are exactly `±1` (`(ZMod.unitOfCoprime …).pow`, or `ZMod` field + `sq_eq_one_iff`). Lift via `k ↦ (k / p, k % p)` and `Nat.div_add_mod`; exactly `p - 2` residues mod `p` survive, each with `p ^ (e-1)` lifts (`Nat.div_eq_of_lt`, `Finset.card_product`, `Nat.pow_succ`).

### 2. `survFactor_eq_card_survivors`

```lean
theorem survFactor_eq_card_survivors (n : ℕ) (hn : 1 ≤ n) :
    survFactor n
      = ((Finset.range n).filter (fun k => ∀ p ∈ n.primeFactors,
          ¬ p ∣ (k * (n - k) + 1))).card := rfl
```

For the multiplicative form:

```lean
theorem survFactor_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (h : Nat.Coprime m n) :
    survFactor (m * n) = survFactor m * survFactor n := by
  sorry_free_blueprint
```

*Route.* `Nat.primeFactors_mul` + `Finset.prod` over `n.primeFactors.attach`, then the CRT: `((ZMod (m*n)) ≃+* ZMod m × ZMod n) := ZMod.chineseRemainder h` (`Nat.chineseRemainder`, `ZMod.prodEquivPi`), `ZMod.natCast_eq_natCast_iff` to transfer divisibility, and `Finset.card_bij` on `k ↦ (k % m, k % n)` (`Nat.mod_mul_right_mod`, `Nat.zero_lt_of_lt`).

### 3. `two_mul_three_pow_odd_ram_five`

```lean
theorem two_mul_three_pow_odd_ram_five (t : ℕ) :
    5 ∣ (2 * 3 ^ (2 * t + 1)) ^ 2 + 4 := by
  have h : (3 : ZMod 5) ^ (2 * t) = 1 := by
    rw [show 2 * t = t * 2 by omega, pow_mul]; norm_num
  rw [mul_pow, pow_succ (3 : ZMod 5), h]; decide

theorem ... (t : ℕ) : 73 ∣ (2 * 3 ^ (6 * t + 3)) ^ 2 + 4 := by
  have h : (3 : ZMod 73) ^ (6 * t) = 1 := by
    rw [show 6 * t = t * 6 by omega, pow_mul]; norm_num
  rw [mul_pow, pow_succ, h]; decide
```

Both are `mod_cast`-free: cast the goal with `Nat.cast_dvd`/`(ZMod 5).intCast_eq_zero_iff`, close in `ZMod` with `norm_num` (`3^2 = 9 ≡ -1`, `3^6 = 729 ≡ -1`). `decide` replaces `native_decide` (kernel-checked).

### 4. `two_mul_three_pow_odd_ram_five_j`

The exact root: since `s = 3^(2t) ≡ (-1)^t (mod 5)`, `s^2 = 1`, and `j^2 - s j - 1 = 0` has the double root `j ≡ 3s` (as `2^{-1} = 3`). So:

```lean
theorem two_mul_three_pow_odd_ram_five_j (t j : ℕ) (hj : j ≤ 3 ^ (2 * t)) :
    5 ∣ P (2 * 3 ^ (2 * t + 1)) (6 * j) ↔ j % 5 = (3 * 3 ^ (2 * t)) % 5 := by
  sorry_free_blueprint
```

*Route.* `P n (6j) = 36 * j * (3^(2t) - j) + 1` (needs `6 * 3^(2t) = n/…`, `Nat.mul_sub_left_distrib`, `pow_succ`, `ring_nf` on `n = 6 * 3^(2t)`); reduce to `ZMod 5` with `Nat.cast_dvd`/`isUnit_of_dvd_one`; then `(j - 3*s)^2 * 3 - 3 = 0`-style square completion using `s^2 = 1` and `norm_num` (`3 * 3 = 9 ≡ 4 ≡ -1`); pull back with `ZMod.natCast_eq_natCast_iff'` and `Nat.mod_eq_of_lt`.

## Summary

1. Survivor count = `2^(e-1)` for `p = 2`, else `p^(e-1)(p-2)`, via `k^2 ≡ 1 mod p`.
2. `survFactor` is multiplicative under coprimality, by CRT (`ZMod.chineseRemainder`).
3. Both ramification divisibilities are one `ZMod` cast + `norm_num` + `decide`.
4. The corrected witness condition is `j % 5 = (3 * 3^(2t)) % 5`; I confirmed `t = 0, 1` by hand (`j = 2`, `P_54(12) = 505`), not by tool.

All `sorry_free_blueprint` bodies need real proof terms; the count/CRT routes are honest sketches, not verified code.