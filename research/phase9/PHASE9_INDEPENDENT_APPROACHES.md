# Phase 9 Track E: Independent Approaches & Algebraic / Structural Obstructions

Formalized in [`Phase9Obstructions.lean`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase9Obstructions.lean).

---

## 1. Anchored Reciprocal-Pair Obstructions on `k = ±2^i`

While Phase 8's anchored-at-2 construction holds for arbitrary even `k ≠ 0`, Track E reveals why it cannot solve `±2^i` blindly and reveals sharp congruence/order rigidity:

1. **Exact impossibility for `k = -(2^(2^a))`:**
   - `not_anchored_reciprocal_two_neg_four`: **zero** odd prime pairs `(p, q)` satisfy `p ∣ 4^q + 4` and `q ∣ 4^p + 4` (`¬ ReciprocalTwoHypothesis (-4)`, theorem `not_reciprocalTwoHypothesis_neg_four`).
   - `not_anchored_reciprocal_pow_two_neg_two_pow`: generalized to every `a ≥ 1`, `n₀ = 2^a`, and `k = -(2^(2^a))`: there are **no** distinct odd primes `p, q` with `p ∣ 2^{2^a q} - k` and `q ∣ 2^{2^a p} - k`, because their product `2^a p q` would belong to `A(-(2^(2^a)))`, contradicting Phase 7/8's cyclotomic two-adic descent barrier (`two_pow_mul_odd_gt_one_not_mem_neg_two_pow`).
   - Why this matters for Phase 9: any reciprocal-pair existence proof for even `k ∈ K_{remaining}` **must genuinely use** that `k` is not of the form `-(2^(2^a))` (and hence cannot be a pure congruence argument blind to non-power-of-two arithmetic).

2. **Odd-order collapse for `k = 2^{2a+1}`:**
   - `odd_two_pow_anchored_reciprocal_odd_orderOf`: any anchored-at-2 reciprocal pair `(p, q)` for `k = 2^{2a+1}` forces **both** `Odd (orderOf (2 : ZMod p))` and `Odd (orderOf (2 : ZMod q))` (verified in Python on all pairs for `k = 8, 32`).

---

## 2. Pure-Congruence Obstruction

- `pure_congruence_obstruction_units` / `pure_congruence_obstruction_zmod_units`:
  In any finite group `G` with `3 ≤ Fintype.card G` and any forbidden element `a : G`, every target residue `g : G` admits a two-element factorization `x * y = g` with `x ≠ a` and `y ≠ a`. Instantiated to `(ZMod d)ˣ` whenever `3 ≤ Nat.totient d` (i.e., `d ∉ {1, 2, 3, 4, 6}`), no congruence condition prescribing `M_p ≡ g (mod d)` on a candidate exponential value `4^p - k` can force a prime factor of `M_p` to fall in residue class `a (mod d)` (two factors outside `a` can always multiply to `g`). This rigorously explains why pure Dirichlet/CRT residue targeting on `M_p` fails once `φ(d) ≥ 3`.

---

## 3. Finiteness of Exponential & Self-Multiplier Maps

We formally eliminated two broad classes of candidate explicit infinite families `n(e) ∈ A(k)`:

- `mersenne_type_mem_A_finite`: for any fixed `m : ℕ` and any `k` not of the form `2^i`, `{ e : ℕ | m * (2^e - 1) ∈ A(k) }` is **finite**.
- `fermat_type_mem_A_finite`: for any fixed `m : ℕ` and any `k` not of the form `±2^i`, `{ e : ℕ | m * (2^e + 1) ∈ A(k) }` is **finite**.
- `self_mul_two_pow_sub_one_mem_A_finite`: for **every** `k ≠ 1`, `{ t : ℕ | t * (2^t - 1) ∈ A(k) }` is finite.
- `self_mul_two_pow_add_one_mem_A_finite`: for every `k ≠ -1`, `{ t : ℕ | t * (2^t + 1) ∈ A(k) }` is finite (note at `k = -1`, Novák's `t = 3^m` satisfies `t * (2^t + 1) ∈ A(-1)`).

Thus, **no** `m * (2^e ± 1)` or `t * (2^t ± 1)` construction can yield an infinite seed for any `k ∈ K_{remaining}`.

---

## 4. Reducible Quartics & Reciprocal Non-Closure (`k = 324` Counterexample)

To test algebraic factorization identities (`4 U^4 - k`) such as:
- `4 U^4 - c^2 = (2 U^2 - c)(2 U^2 + c)`,
- `4 U^4 - 4 t^4 = 4 (U - t)(U + t)(U^2 + t^2)`,
- Sophie Germain `4 U^4 + c^4 = (2 U^2 - 2 c U + c^2)(2 U^2 + 2 c U + c^2)`

(`poly_four_mul_pow_four_factorizations`): even in the completely split quartic family `k = 4 * 3^4 = 324` where `U = 2^{(q-1)/2}` gives the deterministic linear factor `p = 2^{(q-1)/2} - 3 ∣ 4^q - 324`, taking `q = 11` gives `p = 2^5 - 3 = 29 ∣ 4^{11} - 324`, **yet** the reverse divisibility fails (`¬ (11 : ℤ) ∣ 4^{29} - 324`, theorem `quartic_reducible_324_counterexample`). Polynomial reducibility of `4 * U^4 - k` splits one side deterministically while leaving `q ∣ 4^p - k` unclosed.
