# Phase 331 Final Report

**Module:** [`Phase331PairSelfLoop.lean`](../../ProofGen/Erdos479/Phase331PairSelfLoop.lean)

```lean
theorem self_loop_iff {k : ℤ} {a q : ℕ} (hq : q.Prime) :
    ((q : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * q) - k) ↔ ((q : ℤ) ∣ (2 : ℤ) ^ (2 ^ a) - k)
theorem self_loop_exponent_bdd {k : ℤ} (hk : k ≠ 0) {a : ℕ}
    (ha : ((2 ^ a : ℕ) : ℤ) ∣ k) : a ≤ k.natAbs
theorem not_H_pair_neg_one :
    ¬ (∀ B : ℕ, ∃ a p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧
      B < p ∧ B < q ∧ ((2 ^ a : ℕ) : ℤ) ∣ (-1 : ℤ) ∧
      (p : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * q) - (-1) ∧
      (q : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * p) - (-1))
```
plus `private prime_lt_of_dvd_two_pow_add_one`.

The self-loop closure `q ∣ 2^{2^a q} − k` is equivalent to the bounded condition
`q ∣ 2^{2^a} − k` (Fermat), so it can never produce unbounded witnesses: a NO-GO
for that route to `H_pair`.  `H_pair (−1)` is now refuted.

Verification: single-file exit 0; full gate 19404 jobs, zero `sorry`; audit 0
non-standard. Erdős 479 remains OPEN.
