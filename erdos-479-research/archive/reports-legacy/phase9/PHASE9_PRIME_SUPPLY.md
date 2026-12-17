# Phase 9 Track B: Prime-Supply Infinitude & Weakest Missing Bottleneck

Formalized in [`Phase9PrimePairConstruction.lean`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase9PrimePairConstruction.lean).

---

## 1. Exact Classification of Admissible Congruence-Synchronizing Primes `P_k`

Define the admissible prime supply set
\[
P_k = \{ p \in \mathbb{N} : p\text{ prime},\; p > 2,\; p \nmid k,\; \operatorname{ord}_p(k) = \operatorname{ord}_p(4) \}.
\]

**Theorem (`admissibleFourPrimes_infinite_iff`):**
\[
P_k\text{ is infinite} \iff k \notin \{-1, 0, 1\}.
\]

### Unconditional Proof Method (Zero Custom Axioms)
For `k ∉ {-1, 0, 1}` (`admissibleFourPrimes_infinite`), set `c := 1 - 4 * k` (`|c| ≥ 7`, `c` odd), `a := v_2(|k|)`, `B1 := max B (max |c| 2)`, and `M := ∏_{r ∈ S} r^{v_r(|c|) + 1} (r - 1)` where `S` is the finset of odd primes `3 ≤ r ≤ B1`. By Dirichlet's theorem in Mathlib (`Nat.forall_exists_prime_gt_and_zmodEq`), there exists a prime `q > Q0 ≥ B1` satisfying `q ≡ -1 [ZMOD M]` (`M ∣ q + 1`). Controlling small prime powers dividing `(4^q - k) / 2^a` via `M` leaves an odd prime `p > B1 ≥ B` dividing `4^q - k` that is strictly larger than all primes in `S`, satisfies `gcd(q, ord_p(4)) = 1`, and therefore yields `ord_p(k) = ord_p(4)` under `[propext, Classical.choice, Quot.sound]`.

Conversely, if `k ∈ {-1, 0, 1}` (`admissibleFourPrimes_infinite_iff`):
- `k = 0`: `p ∤ 0` is impossible.
- `k = 1`: `ord_p(1) = 1`, while `ord_p(4) ≥ 2` for every `p > 3` (only `p = 3` gives `ord_3(4) = 1`), so `P_1 = {3}` is finite.
- `k = -1`: `ord_p(-1) = 2`, while `ord_p(4) = 2` holds only when `p ∣ 4^2 - 1 = 15`, i.e., `p = 5` (`p = 3` has `ord_3(4) = 1`), so `P_{-1} = {5}` is finite.

**Important conclusion:** The single-side subgroup/order-equality condition `P_k` is **unconditionally infinite** for *every* `k ∈ K_{remaining}`. The bottleneck is not producing `p ∈ P_k` or forcing `p ∣ 4^q - k` for one prime `p`; it is closing the reciprocal divisibility `q ∣ 4^p - k` simultaneously.

---

## 2. Four-Prime Supply Equivalence (`ReciprocalFourPrimeSupply`)

To cleanly express when prime-first constructions close, define `ReciprocalFourPrimeSupply k` (`Phase9PrimePairConstruction.lean:468`):
for every bound `B`, there exist primes `p, q > 2` with `p ≠ q`, `B < p`, such that `p ∣ 4^q - k` and `q ∣ 4^p - k` via the subgroup discrete-log formulation (plus admissibility/order compatibility).

- `reciprocalFourPrimeSupply_implies_reciprocalTwoHypothesis`: unconditional implication.
- `reciprocalFourPrimeSupply_iff_reciprocalTwoHypothesis`: exact `iff` for `k` not of the form `4^i` (since for `k = 4^i`, pairs like `4^p - 4^i = 4^i(4^{p-i} - 1)` satisfy `ReciprocalTwoHypothesis 4` via `reciprocalTwoHypothesis_four`, proved directly from Zsigmondy/order structure of `4^p - 4` without requiring `p < q` symmetry breaks).
- `reciprocalFourPrimeSupply_implies_infinite`: for even `k ≠ 0`, `ReciprocalFourPrimeSupply k → (A k).Infinite`.

---

## 3. Weakest Unresolved Prime-Supply Lemma

All Phase 9 Track A and Track B routes isolate the **same irreducible analytic/number-theoretic bottleneck**:

> **Weakest Sufficient Prime-Supply Hypothesis (`ReciprocalFourPrimeSupply k_0`):**
> Fix even `k_0 ∈ K_{remaining}` (e.g., `k_0 = 6, -6, 10, 12`). Prove that for all `B`, there exist distinct primes `p, q > B` (`p ∤ k_0`, `q ∤ k_0`) such that:
> 1. `p ∈ P_{k_0}` with `e_p = log_4(k_0) (mod d_p)` (`gcd(e_p, d_p) = 1`),
> 2. `q ∣ 4^p - k_0`, AND `q ≡ e_p (mod d_p)`.

Notice that condition (2) requires finding a prime factor `q` of the **non-cyclotomic** exponential integer `4^p - k_0` lying in the **single residue class** `e_p (mod d_p)`, where `d_p = ord_p(4)` is fixed by `p` (and hence `2^{d_p} + 1 ≥ p`). No known unconditional theorem (including Dirichlet, Bombieri–Vinogradov, Chebotarev, or Zsigmondy) controls the residue class of prime factors of `4^p - k_0` modulo an independent auxiliary order `d_p` when `4^x - k_0` is irreducible / non-cyclotomic.
