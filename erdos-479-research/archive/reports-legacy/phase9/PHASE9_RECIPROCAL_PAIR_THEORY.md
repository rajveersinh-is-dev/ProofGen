# Phase 9 Track A: Reciprocal Prime-Pair Order Theory & Equivalence Analysis

## 1. Exact Discrete-Logarithm / Subgroup Formulation

Formalized in [`Phase9ReciprocalOrders.lean`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase9ReciprocalOrders.lean).

For an odd prime `r`, exponent `x : ℕ`, and fixed `k : ℤ`, the divisibility `(r : ℤ) ∣ (4 : ℤ) ^ x - k` holds **if and only if**:
1. `¬ (r : ℤ) ∣ k` (`not_dvd_k_of_dvd_four_pow_sub`),
2. `orderOf (k : ZMod r) ∣ orderOf (4 : ZMod r)` (since `(ZMod r)ˣ` is finite cyclic, subgroup membership `k ∈ ⟨4⟩` is equivalent to this order divisibility, proved constructively via `exists_discreteLog_four_of_orderOf_dvd`), and
3. `x ≡ a [MOD orderOf (4 : ZMod r)]`, where `a < orderOf (4 : ZMod r)` is the unique (`four_discreteLog_unique`) canonical discrete logarithm satisfying `(4 : ZMod r) ^ a = (k : ZMod r)` (`four_pow_sub_dvd_iff_discreteLog`).

Thus `x ≡ log_4(k) (mod ord_r(4))` is valid precisely inside the subgroup `⟨4⟩ ⊆ (ℤ/rℤ)ˣ` (when `r ∤ k` and `ord_r(k) ∣ ord_r(4)`), and fails identically outside it.

---

## 2. Anchored-at-2 Reciprocal-Pair Reduction & Generalizations

- `ReciprocalTwoPair k B`: `∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 2 < p ∧ 2 < q ∧ B < p ∧ ((p : ℤ) ∣ (4 : ℤ) ^ q - k) ∧ ((q : ℤ) ∣ (4 : ℤ) ^ p - k)`.
- `ReciprocalTwoHypothesis k`: `∀ B : ℕ, ReciprocalTwoPair k B`.
- `reciprocalTwo_mem_A`: for even `k`, distinct odd primes `p, q` with `p ∣ 4^q - k` and `q ∣ 4^p - k` satisfy `2 * p * q ∈ A k`.
- `reciprocalTwoHypothesis_implies_infinite`: for even `k ≠ 0`, `ReciprocalTwoHypothesis k → (A k).Infinite`.
- `anchored_reciprocal_pow_two_implies_infinite`: generalizes the anchor `2` to any `n₀ = 2^a` (`a ≥ 1`) whenever `k` is a `2^a`-multiple (`(2 : ℤ) ^ a ∣ k`, `k ≠ 0`).

---

## 3. Symmetrical Order, Legendre & Exponential Growth Identities

Assuming an anchored-at-2 reciprocal pair `p < q` for even `k ≠ 0`:

1. **Smaller-prime order lock** (`reciprocal_two_smaller_prime_orderOf_four_eq`):
   If `p < q` and `p ∣ 4^q - k`, `q ∣ 4^p - k`, wait: in the smaller prime `p`, `p < q` combined with `4^q ≡ k (mod p)` does not automatically make `gcd(q, d_p) = 1` unless `q ∤ d_p`, which holds unconditionally because `d_p ∣ p - 1 < p < q` and `q` is prime! Hence `gcd(q, d_p) = 1`, forcing `orderOf (k : ZMod p) = orderOf (4 : ZMod p)`.
2. **Legendre character laws** (`reciprocal_two_legendre_k_eq_one`, `reciprocal_two_legendre_two_mul_k_eq_legendre_two`):
   Since `k ∈ ⟨4⟩ = ⟨2^2⟩ ⊆ (𝔽_pˣ)^2`, `legendreSym p k = 1`, and therefore `legendreSym p (2 * k) = legendreSym p 2`.
3. **Larger-prime order bound & exact lock** (`reciprocal_two_larger_prime_orderOf_k_eq`, `reciprocal_two_larger_prime_orderOf_eq_p`):
   For the larger prime `q`, `p < q` can fail `q ∤ d_q` only if `p ∣ d_q`; otherwise when `¬ p ∣ orderOf (4 : ZMod q)`, we symmetrically obtain `orderOf (k : ZMod q) = orderOf (4 : ZMod q)`, and `orderOf (k : ZMod q) = orderOf (4 : ZMod q) / gcd (orderOf (4 : ZMod q)) p` in full generality.
4. **Sharp lower bound on order growth** (`prime_le_two_pow_orderOf_four_add_one`):
   Because `p ∣ 4^d - 1 = (2^d - 1)(2^d + 1)`, every odd prime satisfies `p ≤ 2 ^ orderOf (4 : ZMod p) + 1`. Consequently, `orderOf (4 : ZMod p) → ∞` as `p → ∞`, ruling out bounded-order constructions via finitely many moduli.

---

## 4. Why Both Directions Do Not Close Automatically

Given `p ∈ P_k` with `e_p = log_4(k) (mod d_p)` (`gcd(e_p, d_p) = 1`, e.g., when `ord_p(k) = d_p`), Dirichlet's theorem supplies infinitely many primes `q ≡ e_p (mod d_p)`, closing the left divisibility `p ∣ 4^q - k`. However, `q` lies in a single residue class modulo `d_p ≤ p - 1 < 2^{d_p}+1`, while closing `q ∣ 4^p - k` requires `p ≡ log_4(k) (mod d_q)` with `d_q ≥ log_2(q - 1)`. Because `p` is fixed before `q` (or `q ∣ 4^p - k` picks arbitrary prime factors of exponential integers `4^p - k`), neither prime-first nor factor-first selection forces both discrete logarithms simultaneously without an equidistribution/prime-factor distribution theorem in short/sparse progressions beyond current unconditional analytic bounds.
