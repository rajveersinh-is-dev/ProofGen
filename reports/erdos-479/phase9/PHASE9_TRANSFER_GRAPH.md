# Phase 9 Track D: Transfer-Graph Rigidity, Closure & Finite-Seed Bounds

Formalized in [`Phase9TransferExtensions.lean`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase9TransferExtensions.lean).

---

## 1. Rigidity: Resolved Targets `{0, -1, ±2^i}` Cannot Transfer Into `K_{remaining}`

Before trying to reach `K_{remaining}` by transferring known infinite sets `A(c)` (`c ∈ {0, -1, ±2^i}`), we proved strict isolation under **all** three known transfer mechanisms:

1. **Multiplicative power transfer `t ↦ m * t`:**
   - `multiplicative_target_rigidity`: for **any** `c, k : ℤ` and `m : ℕ` with `k ≠ c^m`, `{ t : ℕ | t ∈ A c ∧ m * t ∈ A k }.Finite` (bounded explicitly by `(c^m - k).natAbs`).
   - `no_multiplicative_transfer_from_known_to_remaining`: if `c ∈ {0, -1, 1} ∪ {±2^i : i ≥ 1}` and `k ∈ K_{remaining}`, then `{ t : ℕ | t ∈ A c ∧ m * t ∈ A k }.Finite` for every `m : ℕ` — multiplicative transfers can never leave the resolved set.
   - `finite_neg_target_multiplicative_domain`: for `c ≠ 0` and `m ≥ 1`, `{ t : ℕ | t ∈ A c ∧ m * t ∈ A (-c) }.Finite`.

2. **Alekseyev shift `t ↦ a * (2^t - 1)` and `t ↦ a * (2^t + 1)`:**
   - `alekseyev_sub_target_rigidity`: for every `a : ℕ` and `k` not of the form `2^i`, `{ t ∈ A(c) : a * (2^t - 1) ∈ A(k) }` is finite.
   - `alekseyev_add_target_rigidity`: for every `a : ℕ` and `k` not of the form `±2^i`, `{ t ∈ A(c) : a * (2^t + 1) ∈ A(k) }` is finite.
   - `alekseyev_add_sign_flip_mem_A`: proves the sharp boundary exactness of this shift: whenever `c % 2 = 1`, `-1 ≤ c`, `t ∈ A(c)` is odd, `2^t + 1 ∈ A(-(2^(c + 1)))` unconditionally! Thus Alekseyev `+1` maps generate infinite families inside `{-2^i}`, and **never** into `K_{remaining}`.

**Structural Takeaway:** Any unconditional seed proof in `K_{remaining}` via known transfer maps **must** find an infinite source `A(c)` ALREADY inside `K_{remaining}`, not in `{0, -1, ±2^i}`.

---

## 2. Sharp `mod 6 = 5` Power-Transfer Characterization, Closure & `k = 21` Negative Result

- `mod_six_eq_five_universal_power_transfer_iff`: establishes the exact equivalence (completing Phase 8's conditional direction by eliminating spurious even `m`) characterizing when `m * t ∈ A(c^m)` holds for **all** `t ∈ A(c)` when `c ≡ 5 (mod 6)`.
- `odd_order_power_transfer_mul_closed`: proves that universal odd power-transfer multipliers `{ m : Odd m ∧ ∀ q ∣ m, q ∤ c ∧ ord_q(4) ∣ m ∧ ord_q(2c⁻¹) ∣ m }` are closed under multiplication (`m₁ * m₂` works for `c` whenever `m₁` works for `c` and `m₂` works for `c^{m₁}`).
- `odd_order_power_transfer_prime_four_order_odd`: every prime divisor `q ∣ m` of such a multiplier satisfies `Odd (ord_q(4))` (equivalently `4 ∤ ord_q(2)`, ruling out all primes `q ≡ 5 (mod 8)`).
- `odd_dvd_two_sub_power_transfer_iff`: exact divisibility characterization for gap-prime multipliers `q ∣ 2 - k`.
- `twenty_one_no_nontrivial_universal_transfer`: **rules out `k = 21`** from having any nontrivial universal odd power-transfer multiplier `m > 1` (`¬ (∀ t ∈ A 21, m * t ∈ A (21^m))`), proved by chaining `odd_universal_transfer_obstruction` (`m.minFac = 19 ∣ 2 - 21`) with Phase 8's second witness `3175999 ∈ A 21`, giving `2^3175998 ≡ 7 ≠ 1 (mod 19)`.

---

## 3. Finite-Seed Transfer Limitation

- `finite_seed_transfer_per_target_le_one`: for any fixed base `c ∉ {-1, 0, 1}`, fixed target `k : ℤ`, and finite seed `S ⊆ A(c)`, the image `{ m * t : 1 ≤ m ∧ c^m = k ∧ t ∈ S }` is finite (`≤ S.card`). Thus a finite seed cannot generate `A(k)` infinite via multiplicative power transfers; it can only proliferate across *distinct* targets `c^m`, not yield `∞` solutions at one `k`.
