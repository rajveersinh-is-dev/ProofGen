# Phase 4 Cycle 1 Report — Groups C & F: Universal Multi-Prime Construction, Valuation & Order Methods

**Date:** 2026-12-06  
**Scope:** Analysis of anchored and unanchored multi-prime constructions, multi-stage CRT repair `(Q₁, Q₂)`, state repeatability `(n, S_aux)`, computational findings in [cycle1_probes.json](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/research/computations/phase4_results/cycle1_probes.json), non-coprime Wieferich / 2-adic valuation obstructions, order-theoretic necessary conditions along infinite sequences in `A(k)`, and Lean-ready theorem statements building on [MultiPrimeExtensions.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/MultiPrimeExtensions.lean), [ClosingReductions.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/ClosingReductions.lean), [StructuralTheorems.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/StructuralTheorems.lean), [StructuralBarriers.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/StructuralBarriers.lean), and [BoundedSupport.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/BoundedSupport.lean).

---

## Executive Summary & Epistemic Status

1. **[PROVED] Exact Order-Divisibility & Unboundedness Laws:** For every `k : ℤ` and `n ∈ A k` with `m := oddPart n`, `k ≡ 2^n (mod m)` in `(ZMod m)ˣ`, forcing `orderOf (k : ZMod m) = orderOf (2 : ZMod m) / gcd(orderOf (2 : ZMod m), n)` and hence `orderOf (k : ZMod m) ∣ orderOf (2 : ZMod m)` (and locally `orderOf (k : ZMod p) ∣ orderOf (2 : ZMod p)` for every odd `p ∣ n`). Combined with `unbounded_orderOf_k_mod_oddPart_of_infinite`, for `k ∉ {-1, 0, 1}`, BOTH `orderOf (k : ZMod (oddPart n))` and `orderOf (2 : ZMod (oddPart n))` tend to `∞` along every infinite subset of `A(k)`.
2. **[PROVED] Two-Large-Order-Primes & Non-Alignment Necessary Conditions on `K_remaining`:** For `k ∉ {0, -1} ∪ {2^i : i ≥ 0}`, every sufficiently large `n ∈ A k` has at least two distinct odd prime factors `p₁ ≠ p₂` with `orderOf (k : ZMod p_i) > L` and `orderOf (2 : ZMod p_i) > L` (for any fixed `L`), and cannot have all outside prime factors aligned (`∃ p ∣ outsideOddCofactor S n, orderOf (2 : ZMod p) ∤ outsideOddCofactor S n - 1`).
3. **[PROVED] Non-Coprime Valuation Obstruction:** Both 2-adic extensions (`n ↦ 2^b * n`) and odd-prime Wieferich lifts (`n ↦ p^c * n` for odd `p ∣ n`) are characterized by exact iff criteria (`2^(v_2(n)+b) ∣ k ∧ ord_{oddPart n}(k) ∣ 2^b - 1`, respectively `p^(v_p(n)+c) ∣ k^(p-1) - 1 ∧ ord_{oddPart(n)/p^e}(k) ∣ p^c - 1`). For `k ∉ {-1, 0, 1}`, every pure non-coprime chain terminates finitely, and infinitely many odd-prime Wieferich lifts along an infinite chain can occur only if infinitely many distinct base-`k` Wieferich primes divide the chain (open).
4. **[PROVED] Two-Stage CRT Repair `(Q₁, Q₂)` Algebraic/Order Characterization & No-Free-Closure Obstruction:** For a partially valid `Q₁` (`p ∣ 2^{n(Q₁/p^{e_p})} - k`), a Stage-2 multiplier `Q₂` satisfying `Q₁ Q₂ ≡ 1 (mod d₀)` and `Q₂ ≡ 1 (mod ord_p(k))` exists modulo `lcm(d₀, D₁)` iff `gcd(Q₁, d₀) = 1` and `Q₁ ≡ 1 (mod gcd(d₀, D₁))`. However, choosing primes `P` first or building `(Q₁, Q₂)` via CRT cannot bypass the coupled exponential divisibility `q ∣ 2^{n Q₁ (Q₂ / q^{e_q})} - k`: if `Q₂ = q` is a single prime, `q` is trapped in the finite factor set of `2^{n Q₁} - k`; if `Q₂` is composite and order-aligned, `finite_mem_A_of_order_aligned_outside_support` collapses the family to a finite set.
5. **[OPEN/OBSTRUCTED] Repeatable State `(n, S_aux)` on `K_remaining`:** Every natural bounded-parameter or order-aligned candidate for `(n, S_aux)` is refuted by existing Phase 3 barriers (`finite_mem_A_of_primeFactors_subset`, `finite_mem_A_of_bounded_order_exponent`, `finite_mem_A_of_order_aligned_outside_support`, `finite_mem_A_of_linear_order_dvd`), and single-prime anchored steps fail at explicit seeds (`k=5: n=3`, `k=-3: n=5`, `k=6: n=2`, `k=7: n=5`, `k=9: n=7`, `k=12: n=2, 4, 5`).
6. **[PROVED] Probe Audit Finding in `cycle1_probes.json`:** The `ord_odd_k` and `ord_odd_2` fields recorded in `cycle1_probes.json` over-estimate the true multiplicative orders (e.g., reporting `(ord_odd_k, ord_odd_2) = (108, 108)` instead of `(18, 18)` for `k = -5, n = 133`, and `(80, 400)` instead of `(10, 100)` for `k = 14, n = 1010`). This explains why the `adjoin_seed_tests` filter at `k = -5, n = 133` missed the valid extension `133 * 11161 = 1484413 ∈ A(-5)` (`11161 ≡ 1 (mod 18)`, whereas `11161 ≡ 37 (mod 108)`).

---

## 1. Anchored vs. Unanchored Multi-Prime Constructions & Multi-Stage CRT

### 1.1 Exact Decomposition of Unanchored (`n = 2^a ∏ p_j^{e_j}`) Solutions

**[PROVED]** Let `k ∈ ℤ` and `n = 2^a ∏_{j=1}^r p_j^{e_j}` (`p_1 < ... < p_r` distinct odd primes, `e_j ≥ 1`, `a ≥ 0`). Let `M_j := n / p_j^{e_j} = 2^a ∏_{i ≠ j} p_i^{e_i}`. By `two_pow_dvd_k_of_mem_A`, `odd_prime_pow_dvd_two_pow_mul_sub_iff`, and Chinese Remainder Theorem:
$$n \in A(k) \iff \big((2^a : \mathbb{Z}) \mid k\big) \;\land\; \forall j \in \{1,\dots,r\},\; \Big((p_j^{e_j} : \mathbb{Z}) \mid k^{p_j - 1} - 1 \;\land\; (p_j : \mathbb{Z}) \mid 2^{M_j} - k\Big).$$
Furthermore, when `n ∈ A(k)`, `p_j ∤ k` (`not_dvd_of_mem_A_of_odd_prime_dvd_k`), so `(p_j : ℤ) ∣ 2^{M_j} - k` is equivalent to:
1. `k` lies in the cyclic subgroup `⟨2⟩ ≤ (ZMod p_j)ˣ`, i.e., `2^{t_j} ≡ k (mod p_j)` for a unique `t_j ∈ {0, ..., d_j - 1}` where `d_j := orderOf (2 : ZMod p_j)`, AND
2. `M_j = 2^a ∏_{i ≠ j} p_i^{e_i} ≡ t_j (mod d_j)`.

In particular, for `e_j ≥ 2`, the prime `p_j` MUST satisfy the base-`k` Wieferich condition `p_j^{e_j} ∣ k^{p_j - 1} - 1`. For `k ∉ {-1, 0, 1}`, `k^{p_j - 1} - 1 ≠ 0`, bounding `e_j ≤ v_{p_j}(k^{p_j - 1} - 1)`.

### 1.2 Exact Decomposition of Anchored (`n ↦ n * Q`) Extensions

**[PROVED]** Suppose `n ∈ A(k)` and `Q = ∏_{p ∈ P} p^{e_p}` (`P` finite nonempty set of odd primes not dividing `n`, `e_p ≥ 1`). Let `d₀ := orderOf (k : ZMod (oddPart n))`. Combining `adjoin_composite_odd_iff` and `pow_modEq_self_mem_A_iff_orderOf`:
$$n \cdot Q \in A(k) \iff d_0 \mid Q - 1 \;\land\; \forall p \in P,\; \Big((p : \mathbb{Z}) \mid 2^{n (Q / p^{e_p})} - k \;\land\; (p^{e_p} : \mathbb{Z}) \mid k^{p - 1} - 1\Big).$$
Specializing to two distinct odd primes `Q = p₁ p₂` (`adjoin_two_primes_iff`):
$$n p_1 p_2 \in A(k) \iff d_0 \mid p_1 p_2 - 1 \;\land\; (p_1 : \mathbb{Z}) \mid 2^{n p_2} - k \;\land\; (p_2 : \mathbb{Z}) \mid 2^{n p_1} - k.$$

**Structural comparison:**
- **Anchored (`n ↦ n * Q`):** Fixes `d₀ = orderOf (k : ZMod (oddPart n))`, which by `unbounded_orderOf_k_mod_oddPart_of_infinite` grows unboundedly along any infinite sequence in `A(k)` (`k ∉ {-1, 0, 1}`). Thus any infinite anchored chain forces `Q_t ≡ 1 (mod d₀(n_t))` with `d₀(n_t) → ∞`.
- **Unanchored (`n = 2^a ∏ p_j^{e_j}`):** Removes the inherited modulus `d₀` from an earlier solution, as seen in `H_pair(k)` (`n = 2^a p q` in `ClosingReductions.lean`), at the cost of coupling `p` and `q` directly via `p ∣ 2^{2^a q} - k` and `q ∣ 2^{2^a p} - k`. Empirically in `cycle1_probes.json`, unanchored 2-prime solutions `2^a p q` account for the vast majority of small solutions on `K_remaining` (`k = -3, 5, 6, 7, -9, 11, 12, 13, 15, -15`).

### 1.3 Multi-Stage CRT Constructions: Fixing `P` First vs. Two-Stage `(Q₁, Q₂)` Repair

#### Strategy A: Fixing Primes `p₁, ..., p_{r-1}` First and Closing with `p_r`
**[PROVED — Overdetermination Obstruction]** Suppose from `n ∈ A(k)` we fix distinct odd primes `p₁, ..., p_{r-1}` (with exponents `e_1 = ... = e_{r-1} = 1`, `p_j ∤ n`) and attempt to choose one final prime `p_r` (`e_r = 1`, `p_r ∤ n p₁ ... p_{r-1}`) so that `Q = p₁ ... p_r` gives `n Q ∈ A(k)`. Then `p_r` must satisfy simultaneously:
1. `p_r ≡ (p₁ ... p_{r-1})^{-1} (mod d₀)` (forcing `Nat.Coprime (p₁ ... p_{r-1}) d₀`);
2. For each `j < r`: `2^{n (∏_{i < r, i ≠ j} p_i) p_r} ≡ k (mod p_j)`, which imposes a congruence on `p_r` modulo `orderOf (2 : ZMod p_j) / gcd(orderOf (2 : ZMod p_j), n ∏_{i < r, i ≠ j} p_i)`;
3. `p_r ∣ 2^{n p₁ ... p_{r-1}} - k`.

Because `M := n p₁ ... p_{r-1}` is completely fixed before `p_r` is chosen, and `2^M - k ≠ 0` whenever `k ≠ 2^M`, Condition (3) restricts `p_r` to the **finite** set `(2^M - k).natAbs.primeFactors`. Consequently, Dirichlet's theorem on primes in arithmetic progressions CANNOT be applied to satisfy (1) and (2): closing with a single prime `p_r` succeeds only when `2^M - k` happens to possess a prime factor lying in the joint CRT residue class.

#### Strategy B: Two-Stage Construction `(Q₁, Q₂)` where `Q₂` Repairs `Q₁ Q₂ ≡ 1 (mod d₀)`
**[PROVED — Exact Two-Stage Characterization]** Let `n ∈ A(k)` with `d₀ := orderOf (k : ZMod (oddPart n))`. Let `Q₁ = ∏_{p ∈ P₁} p^{e_1(p)}` and `Q₂ = ∏_{q ∈ P₂} q^{e_2(q)}` be odd, pairwise coprime, and coprime to `n`. Write `M_p := n * (Q₁ / p^{e_1(p)})`, `N_q := n * Q₁ * (Q₂ / q^{e_2(q)})`, and `d_p := orderOf (2 : ZMod p)`. Then `n * (Q₁ * Q₂) ∈ A k` if and only if:
1. `Nat.Coprime Q₁ d₀`, `Nat.Coprime Q₂ d₀`, and `Q₁ * Q₂ ≡ 1 (mod d₀)`;
2. For every `p ∈ P₁`: `(p^{e_1(p)} : ℤ) ∣ k^{p-1} - 1`, `k ∈ ⟨2^{M_p}⟩ ≤ (ZMod p)ˣ` (so `orderOf (k : ZMod p) ∣ d_p / gcd(d_p, M_p)`), and `Q₂ ≡ c_p (mod d_p / gcd(d_p, M_p))` where `2^{M_p c_p} ≡ k (mod p)`;
3. For every `q ∈ P₂`: `(q^{e_2(q)} : ℤ) ∣ k^{q-1} - 1` and `(q : ℤ) ∣ 2^{N_q} - k`.

**[PROVED — Repair Compatibility Criterion]** Consider the clean repair regime where Stage 1 constructs `Q₁` already satisfying the Stage-1 prime congruences `(p : ℤ) ∣ 2^{M_p} - k` and `(p^{e_1(p)} : ℤ) ∣ k^{p-1} - 1` for all `p ∈ P₁`, failing `n Q₁ ∈ A k` only because `Q₁ ≢ 1 (mod d₀)` (e.g., `Q₁ = p` with `p ∣ 2^n - k` and `p ∤ n`). Then for each `p ∈ P₁`, `c_p = 1` works and `d_p / gcd(d_p, M_p) = orderOf (k : ZMod p)`. Setting `D₁ := P₁.lcm (fun p => orderOf (k : ZMod p))`, the Stage-2 congruence requirements on `Q₂` from `n` and `Q₁` reduce to:
$$Q_1 Q_2 \equiv 1 \pmod{d_0} \qquad\text{and}\qquad Q_2 \equiv 1 \pmod{D_1}.$$
A simultaneous residue class `Q₂ (mod lcm(d₀, D₁))` exists if and only if:
$$\mathrm{Nat.Coprime}\; Q_1\; d_0 \qquad\text{and}\qquad Q_1 \equiv 1 \pmod{\gcd(d_0, D_1)}.$$

**Empirical witness of two-stage repair in `cycle1_probes.json`:**
- **[PROVED]** For `k = -5`, `n = 7 ∈ A(-5)` (`d₀ = orderOf (-5 : ZMod 7) = 3`): in `adjoin_seed_tests`, `Q = 96619 = 53 * 1823` yields `7 * 53 * 1823 = 676333 ∈ A(-5)`. Here `Q₁ = 53 ≡ 2 (mod 3)` and `Q₂ = 1823 ≡ 2 (mod 3)`, so NEITHER `53` nor `1823` is `≡ 1 (mod 3)`, yet `Q₁ Q₂ ≡ 1 (mod 3)` repairs the congruence modulo `d₀ = 3`. Moreover, neither `53` nor `1823` divides `2^7 + 5 = 133`, so `Q₁ = 53` is NOT in the `c_p = 1` regime; instead `orderOf (2 : ZMod 53) = 52`, `2^{7 · 3} ≡ -5 (mod 53)`, and `1823 ≡ 3 (mod 52)` while `1823 ∣ 2^{7 · 53} + 5`.

**Why Two-Stage `(Q₁, Q₂)` Still Encounters Closure Obstructions:**
1. **[PROVED]** If `Q₂ = q` is a single prime (`P₂ = {q}`), Condition (3) forces `q ∣ 2^{n Q₁} - k` (finite set for fixed `n, Q₁` whenever `k ≠ 2^{n Q₁}`), blocking free Dirichlet selection of `Q₂ ≡ R (mod lcm(d₀, D₁))`.
2. **[PROVED]** If `Q₂` is composite and constructed from an order-aligned Carmichael/AGP prime pool (`∀ r ∈ P₁ ∪ P₂, orderOf (2 : ZMod r) ∣ Q₁ Q₂ - 1`), then taking `S = n.primeFactors`, `finite_mem_A_of_order_aligned_outside_support` proves that for `k ∉ {0, -1} ∪ {2^i : i ≥ 0}` only finitely many `n Q₁ Q₂ ∈ A(k)` can ever be produced this way.
3. **[OPEN/OBSTRUCTED]** What remains open is whether `Q₁` can be engineered so that `2^{n Q₁} - k` algebraically admits a cyclotomic-like prime factor `q` (as `2^{n - i} + 1` does for `k = -2^i`) automatically satisfying `q ≡ Q₁^{-1} (mod d₀)` and `q ≡ c_p (mod d_p / gcd(d_p, M_p))`. Because `k ∉ {0} ∪ {±2^i}`, `2^{n Q₁} - k` does not factor into `2^i Φ_m(2)` with `m` growing linearly in `n Q₁`.

### 1.4 Testing Existence of a Repeatable State `(n, S_aux)`

**[PROVED / REFUTED for known classes; OPEN/OBSTRUCTED in general]** A *repeatable state* `(n, S_aux)` for an iterative proof would consist of an invariant `Good k n S_aux` (`n ∈ A k`) and a step `(n, S_aux) ↦ (n', S'_aux)` with `n < n'` and `Good k n' S'_aux` (modeled on `NegTwoPow.lean`'s `good n := n ∣ 2^n + 2^i ∧ 2*i ≤ n ∧ 0 < n ∧ n ≠ i + 3`, or `SpecialCases.lean`'s `3^m` for `k = -1`).

We test all natural state designs on `K_remaining` (`k ∉ {0, -1} ∪ {±2^i : i ≥ 1}`):
- **Single-prime anchored state `(n, P_seed)` (`n ↦ n * p`):** **[REFUTED]** Dead-end seeds already appear in `cycle1_probes.json` for `k = 5 (n=3)`, `k = -3 (n=5)`, `k = 6 (n=2)`, `k = 7 (n=5)`, `k = 9 (n=7)`, `k = 12 (n=2, 4, 5)` (and `bypass_twelve_witness` proves `∀ p ∤ 4, 4*p ∉ A 12` in Lean).
- **Fixed finite prime-support state `(n, S)` (`primeFactors n ⊆ S`):** **[REFUTED]** by `finite_mem_A_of_primeFactors_subset`.
- **Bounded prime-order pool `(n, L)` (`∀ p ∣ oddPart n, orderOf (2 : ZMod p) ∣ L`):** **[REFUTED]** by `finite_mem_A_of_bounded_order_exponent`.
- **Outside order-aligned state `(n, S)` (`∀ p ∣ outsideOddCofactor S n, orderOf (2 : ZMod p) ∣ outsideOddCofactor S n - 1`):** **[REFUTED]** by `finite_mem_A_of_order_aligned_outside_support`.
- **Linear-period cyclotomic state `(n, A, B)` (`orderOf (2 : ZMod (oddPart n)) ∣ A * n + B`):** **[REFUTED]** by `finite_mem_A_of_linear_order_dvd`.
- **Pure non-coprime / Wieferich / 2-adic state:** **[REFUTED]** (Section 2.2 below).
- **General `H_adjoin` state `(n, d₀)` (`n ↦ n * Q`, `gcd(n, Q) = 1`, `d₀ ∣ Q - 1`, `∃ p ∣ Q, orderOf (2 : ZMod p) ∤ Q - 1`):** **[OPEN/OBSTRUCTED]** No unconditional construction of such `Q` from arbitrary `n ∈ A(k)` is known on `K_remaining`.

---

## 2. Computational Analysis (`cycle1_probes.json`), Valuation Obstructions, and Order Necessary Conditions

### 2.1 Audit of `cycle1_probes.json` & Corrected Order Data

**[PROVED — Computational Audit]** Direct verification against Python modular arithmetic (`pow`, multiplicative order) reveals that the `ord_odd_k` and `ord_odd_2` fields in `cycle1_probes.json` are frequently **multiples of the true multiplicative orders** (apparently using a Carmichael/totient-like bound rather than minimal order). This matters directly for `adjoin_seed_tests`:

| `k` | `n` | Factorization | `oddPart(n)` | JSON `(ord_odd_k, ord_odd_2)` | True `(ord_{odd}(k), ord_{odd}(2))` | `gcd(ord_{odd}(2), n)` | Notes |
|---:|---:|:---|---:|:---|:---|:---:|:---|
| `-5` | `7` | `7` | `7` | `(6, 6)` | `(3, 3)` | `1` | `7 → 133 = 7*19` (`19 ≡ 1 mod 3`) |
| `-5` | `133` | `7 * 19` | `133` | `(108, 108)` | `(18, 18)` | `1` | `133 → 1484413 = 133*11161` (`11161 ≡ 1 mod 18`, missed by JSON filter `mod 108 = 37`) |
| `7` | `5` | `5` | `5` | `(4, 4)` | `(4, 4)` | `1` | Wieferich jump `5 → 25` (`v_5(7^4 - 1) = 2`) |
| `7` | `25` | `5^2` | `25` | `(4, 20)` | `(4, 20)` | `5` | `25 * 5 ∉ A(7)` since `v_5(7^4 - 1) = 2` |
| `-7` | `15` | `3 * 5` | `15` | `(8, 8)` | `(4, 4)` | `1` | Wieferich jump `15 → 75` (`v_5((-7)^4 - 1) = 2`, `ord_3(-7)=2 ∣ 4`) |
| `-7` | `75` | `3 * 5^2` | `75` | `(8, 40)` | `(4, 20)` | `5` | `75 * 5 ∉ A(-7)` since `v_5((-7)^4 - 1) = 2` |
| `-9` | `11` | `11` | `11` | `(10, 10)` | `(10, 10)` | `1` | Wieferich jump `11 → 121` (`v_{11}((-9)^{10} - 1) = 2`) |
| `-9` | `121` | `11^2` | `121` | `(10, 110)` | `(10, 110)` | `11` | `121 * 11 ∉ A(-9)` since `v_{11}((-9)^{10} - 1) = 2` |
| `10` | `6` | `2 * 3` | `3` | `(2, 2)` | `(1, 2)` | `2` | Wieferich jump `6 → 18` (`v_3(10^2 - 1) = 2`) |
| `10` | `18` | `2 * 3^2` | `9` | `(2, 6)` | `(1, 6)` | `6` | `18 * 3 ∉ A(10)` since `v_3(10^2 - 1) = 2`; extends to `18 * 14563 = 262134` |
| `10` | `262134` | `2 * 3^2 * 14563` | `131067` | `(3236, 9708)` | `(809, 4854)` | `6` | `14563`: `(ord_p(10), ord_p(2)) = (809, 1618)` |
| `12` | `2` | `2` | `1` | `(1, 1)` | `(1, 1)` | `1` | 2-adic jump `2 → 4` (`v_2(12) = 2`); `4 → 8` fails |
| `14` | `10` | `2 * 5` | `5` | `(4, 4)` | `(2, 4)` | `2` | `10 → 1010 = 10 * 101` (`101 ≡ 1 mod 2`) |
| `14` | `1010` | `2 * 5 * 101` | `505` | `(80, 400)` | `(10, 100)` | `10` | `1010 → 61610 = 1010 * 61` (`61 ≡ 1 mod 10`) |
| `14` | `61610` | `2 * 5 * 61 * 101` | `30805` | `(960, 4800)` | `(30, 300)` | `10` | `ord_{101}(2) = 100 ∤ 30804`, `ord_{61}(2) = 60 ∤ 30804` |
| `-2` | `946` | `2 * 11 * 43` | `473` | `(420, 420)` | `(35, 70)` | `2` | Extends by `15121` (`15121 ≡ 1 mod 35` and `mod 420`) |

**Key empirical observations (`cycle1_probes.json`):**
1. **[PROVED]** In ALL 25 multi-odd-prime (`ω_o(n) ≥ 2`) entries in `cycle1_probes.json`, NEVER are all odd prime factors order-aligned (`orderOf (2 : ZMod p) ∣ oddPart(n) - 1` holds for `0` primes in 19/25 cases and `1` prime in 6/25 cases: `(-5, 133)`, `(10, 262134)`, `(-12, 78295)`, `(14, 1010)`, `(14, 61610)`, `(15, 481)`).
2. **[PROVED]** Verified `k = -5` 3-step chain `7 → 133 → 1484413` (`Q = 19`, `Q' = 11161`, since `(2^{1484413} + 5) % 1484413 == 0`) and `k = 14` 4-step chain `2 → 10 → 1010 → 61610` (`Q = 5, 101, 61`). Also verified `k = 14` 3-prime jump `2 → 2 * (5 * 107 * 439) = 469730 ∈ A(14)`.

### 2.2 Exact Non-Coprime Step Laws & Valuation Obstruction

**[PROVED — Exact 2-Adic Step Law]** Let `k : ℤ`, `n ∈ A k`, and `1 ≤ b`. Then:
$$2^b \cdot n \in A(k) \iff \big((2^{n.\mathrm{factorization}\; 2 + b} : \mathbb{N}) : \mathbb{Z}\big) \mid k \;\land\; \mathrm{orderOf}\;(k : \mathrm{ZMod}\; (\mathrm{oddPart}\; n)) \mid 2^b - 1.$$
*Proof sketch:* Write `2^b * n = 2^{a+b} * m` (`a = v_2(n)`, `m = oddPart n`). Modulo `2^{a+b}`, `a + b ≤ 2^{a+b} ≤ 2^b * n`, so `2^{a+b} ∣ 2^{2^b n} - k ↔ 2^{a+b} ∣ k`. Modulo `m`, `2^n ≡ k (mod m)` gives `2^{2^b n} ≡ k^{2^b} (mod m)`, and `IsUnit (k : ZMod m)` (`coprime_k_oddPart_of_mem_A`) reduces `k^{2^b} ≡ k (mod m)` to `orderOf (k : ZMod m) ∣ 2^b - 1`.  
*Special case `b = 1`:* `2 * n ∈ A(k) ↔ 2^{v_2(n) + 1} ∣ k ∧ orderOf (k : ZMod (oddPart n)) = 1` (explaining `2 → 4` for `k = ±12`, and why `7 → 14` fails while `7 → 28` succeeds for `k = -12` since `ord_7(-12) = 3 ∣ 2^2 - 1`).

**[PROVED — Exact Odd-Prime Wieferich Lift Law]** Let `k : ℤ`, `n ∈ A k`, `p` an odd prime with `p ∣ n`, `e := n.factorization p ≥ 1`, `m' := oddPart n / p^e`, and `1 ≤ c`. Then:
$$p^c \cdot n \in A(k) \iff \big((p^{e + c} : \mathbb{N}) : \mathbb{Z}\big) \mid k^{p - 1} - 1 \;\land\; \mathrm{orderOf}\;(k : \mathrm{ZMod}\; m') \mid p^c - 1.$$
*Proof sketch:* Write `p^c * n = M * p^{e+c}` (`M = n / p^e`, `p ∤ M`). Modulo `2^{v_2(n)}`, `2^{v_2(n)} ∣ k` and `v_2(n) ≤ n ≤ p^c n`, automatic. Modulo `p^{e+c}`, `odd_prime_pow_dvd_two_pow_mul_sub_iff` reduces `p^{e+c} ∣ 2^{M p^{e+c}} - k` to `p ∣ 2^M - k ∧ p^{e+c} ∣ k^{p-1} - 1`; since `n = M p^e ∈ A k` already implies `p ∣ 2^M - k` by the forward direction of `odd_prime_pow_dvd_two_pow_mul_sub_iff`, only `p^{e+c} ∣ k^{p-1} - 1` remains. Modulo `m'`, `2^{p^c n} ≡ k^{p^c} (mod m')` reduces to `orderOf (k : ZMod m') ∣ p^c - 1`.  
This exactly explains all non-coprime jumps in `cycle1_probes.json` (`k=7: 5→25`, `k=-7: 15→75`, `k=-9: 11→121`, `k=10: 6→18`, `k=-10: 3→9`) and why every single one stops at `p^2` (`v_p(k^{p-1} - 1) = 2`).

**[PROVED — Impossibility of Infinite Non-Coprime Iteration]** Suppose `k ∉ {-1, 0, 1}` (`k ≠ 0`, `k ≠ 1`, `k ≠ -1`).
1. **Per-prime valuation ceiling:** For every `n ∈ A k`, `v_2(n) ≤ v_2(k)` and for every odd prime `p`, `v_p(n) ≤ v_p(k^{p-1} - 1)` (`k^{p-1} - 1 ≠ 0`).
2. **No infinite pure non-coprime chain:** Any chain `n₀ < n₁ < ...` in `A k` with `n_t.primeFactors ⊆ S₀` for a fixed finite `S₀` (in particular, any chain built solely from 2-adic steps and non-coprime prime-power lifts `n ↦ p^c * n` with `p ∣ n`) is **finite** by `finite_mem_A_of_primeFactors_subset`.
3. **Obstruction for alternating chains:** Along ANY infinite divisibility chain `n₀ ∣ n₁ ∣ n₂ ∣ ...` in `A k` (`k ∉ {-1, 0, 1}`), for every fixed prime `p`, `v_p(n_t)` stabilizes after finitely many steps; thus infinitely many steps must strictly enlarge `n_t.primeFactors`. Infinitely many odd-prime Wieferich lifts `n_t ↦ p_t * n_t` (`p_t ∣ n_t`) can occur along an infinite chain ONLY if infinitely many distinct base-`k` Wieferich primes (`p^2 ∣ k^{p-1} - 1`) divide elements of the chain (**[OPEN/OBSTRUCTED]**).
   *(Contrast: `k = 0` allows infinite `2`-adic iteration `2^m` because `v_2(0) = ∞`, and `k = -1` allows infinite `3`-adic iteration `3^m` because `(-1)^{3-1} - 1 = 0` has `v_3(0) = ∞`.)*

### 2.3 Exact Necessary Conditions on Any Infinite Sequence `n₁ < n₂ < ...` in `A(k)`

**[PROVED]** Let `k ∉ {-1, 0, 1}` and let `n_1 < n_2 < ...` be any infinite sequence in `A(k)`, with `m_i := oddPart(n_i)`. Then:

1. **Exact Global & Local Order-Divisibility Law (holds for EVERY `n ∈ A(k)`):**
   $$\mathrm{orderOf}\;(k : \mathrm{ZMod}\; m) = \frac{\mathrm{orderOf}\;(2 : \mathrm{ZMod}\; m)}{\gcd(\mathrm{orderOf}\;(2 : \mathrm{ZMod}\; m), n)} \;\Big|\; \mathrm{orderOf}\;(2 : \mathrm{ZMod}\; m),$$
   and for every odd prime `p ∣ n` with `M_p := n / p^{v_p(n)}`:
   $$\mathrm{orderOf}\;(k : \mathrm{ZMod}\; p) = \frac{\mathrm{orderOf}\;(2 : \mathrm{ZMod}\; p)}{\gcd(\mathrm{orderOf}\;(2 : \mathrm{ZMod}\; p), M_p)} \;\Big|\; \mathrm{orderOf}\;(2 : \mathrm{ZMod}\; p).$$
   *(Proof: `(k : ZMod m) = (2 : ZMod m) ^ n`, and for cyclic powers `orderOf (x ^ n) = orderOf x / gcd(orderOf x, n)`. Locally, `gcd(ord_p(2), n) = gcd(ord_p(2), M_p)` because `ord_p(2) ∣ p - 1` is coprime to `p`.)*

2. **Divergence of Both `ord_{oddPart(n)}(k)` and `ord_{oddPart(n)}(2)`:**
   For every `L : ℕ`, `{ n ∈ A k | orderOf (k : ZMod (oddPart n)) ≤ L }` and `{ n ∈ A k | orderOf (2 : ZMod (oddPart n)) ≤ L }` are finite. Hence:
   $$\lim_{i \to \infty} \mathrm{orderOf}\;(k : \mathrm{ZMod}\; m_i) = +\infty \qquad\text{and}\qquad \lim_{i \to \infty} \mathrm{orderOf}\;(2 : \mathrm{ZMod}\; m_i) = +\infty.$$

3. **Two-Large-Order-Primes Law (for `k ∉ {0, -1} ∪ {2^i : i ≥ 0}`):**
   For every bound `L : ℕ`, all sufficiently large `n_i` must possess **at least two distinct odd prime factors** `p_{i,1} ≠ p_{i,2}` such that BOTH:
   $$L < \mathrm{orderOf}\;(k : \mathrm{ZMod}\; p_{i,1}) \le \mathrm{orderOf}\;(2 : \mathrm{ZMod}\; p_{i,1}) \quad\text{and}\quad L < \mathrm{orderOf}\;(k : \mathrm{ZMod}\; p_{i,2}) \le \mathrm{orderOf}\;(2 : \mathrm{ZMod}\; p_{i,2}).$$
   *(Proof: `S_L := { p prime | p ≠ 2 ∧ ¬ (p : ℤ) ∣ k ∧ orderOf (k : ZMod p) ≤ L }` is finite since each `p ∈ S_L` divides `∏_{d=1}^L (k^d - 1) ≠ 0`. Apply `finite_mem_A_of_primeFactors_sdiff_card_le_one` to `insert 2 S_L`.)*

4. **Non-Alignment & Non-Linear-Period Laws (for `k ∉ {0, -1} ∪ {2^i : i ≥ 0}`, resp. `k ∉ {0} ∪ {±2^i}`):**
   - For every finite `S : Finset ℕ`, all sufficiently large `n_i` have some `p ∈ n_i.primeFactors \ insert 2 S` with `¬ orderOf (2 : ZMod p) ∣ outsideOddCofactor S n_i - 1` (`finite_mem_A_of_order_aligned_outside_support`). In particular, for `S = ∅`, `∃ p ∣ m_i, orderOf (2 : ZMod p) ∤ m_i - 1`.
   - For `k ∉ {0} ∪ {±2^i : i ≥ 0}` and any `A_coeff ≥ 1`, `B : ℤ`, `orderOf (2 : ZMod m_i) ∤ A_coeff * n_i + B` for all sufficiently large `i` (`finite_mem_A_of_linear_order_dvd`).

---

## 3. Exact Lean-Ready Theorem Statements

All statements below use the exact definitions in `ProofGen.Erdos479` (`A`, `oddPart`, `outsideOddCofactor`, `orderOf`, `ZMod`).

### Theorem 3.1 (`orderOf_k_eq_orderOf_two_div_gcd_of_mem_A` & `orderOf_k_dvd_orderOf_two_of_mem_A`)
```lean
theorem orderOf_k_eq_orderOf_two_div_gcd_of_mem_A {k : ℤ} {n : ℕ} (hn : n ∈ A k) :
    orderOf (k : ZMod (oddPart n)) =
      orderOf (2 : ZMod (oddPart n)) / Nat.gcd (orderOf (2 : ZMod (oddPart n))) n

theorem orderOf_k_dvd_orderOf_two_of_mem_A {k : ℤ} {n : ℕ} (hn : n ∈ A k) :
    orderOf (k : ZMod (oddPart n)) ∣ orderOf (2 : ZMod (oddPart n))
```

### Theorem 3.2 (`finite_mem_A_of_orderOf_k_le` & `finite_mem_A_of_orderOf_two_le`)
```lean
theorem finite_mem_A_of_orderOf_k_le {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (L : ℕ) :
    { n : ℕ | n ∈ A k ∧ orderOf (k : ZMod (oddPart n)) ≤ L }.Finite

theorem finite_mem_A_of_orderOf_two_le {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (L : ℕ) :
    { n : ℕ | n ∈ A k ∧ orderOf (2 : ZMod (oddPart n)) ≤ L }.Finite
```

### Theorem 3.3 (`finite_mem_A_lt_two_large_order_primes`)
```lean
theorem finite_mem_A_lt_two_large_order_primes {k : ℤ}
    (hk0 : k ≠ 0) (hkm1 : k ≠ -1) (hk2pow : ∀ i : ℕ, k ≠ (2 : ℤ) ^ i) (L : ℕ) :
    { n : ℕ | n ∈ A k ∧
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ L < orderOf (k : ZMod p))).card < 2 }.Finite

theorem finite_mem_A_lt_two_large_order_two_primes {k : ℤ}
    (hk0 : k ≠ 0) (hkm1 : k ≠ -1) (hk2pow : ∀ i : ℕ, k ≠ (2 : ℤ) ^ i) (L : ℕ) :
    { n : ℕ | n ∈ A k ∧
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ L < orderOf (2 : ZMod p))).card < 2 }.Finite
```

### Theorem 3.4 (`non_coprime_two_pow_mul_mem_A_iff` & `non_coprime_odd_prime_pow_mul_mem_A_iff`)
```lean
theorem non_coprime_two_pow_mul_mem_A_iff {k : ℤ} {n b : ℕ}
    (hn : n ∈ A k) (hb : 1 ≤ b) :
    2 ^ b * n ∈ A k ↔
      ((2 ^ (n.factorization 2 + b) : ℕ) : ℤ) ∣ k ∧
        orderOf (k : ZMod (oddPart n)) ∣ 2 ^ b - 1

theorem non_coprime_odd_prime_pow_mul_mem_A_iff {k : ℤ} {n p c : ℕ}
    (hn : n ∈ A k) (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n) (hc : 1 ≤ c) :
    p ^ c * n ∈ A k ↔
      ((p ^ (n.factorization p + c) : ℕ) : ℤ) ∣ k ^ (p - 1) - 1 ∧
        orderOf (k : ZMod (oddPart n / p ^ (n.factorization p))) ∣ p ^ c - 1
```

### Theorem 3.5 (`finite_non_coprime_chain_of_mem_A` — Valuation Obstruction)
```lean
theorem valuation_bounds_of_mem_A {k : ℤ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    {n : ℕ} (hn : n ∈ A k) :
    n.factorization 2 ≤ k.natAbs.factorization 2 ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 →
        n.factorization p ≤ (k ^ (p - 1) - 1).natAbs.factorization p

theorem finite_mem_A_of_primeFactors_eq_seed {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (n₀ : ℕ) :
    { n : ℕ | n ∈ A k ∧ n.primeFactors ⊆ n₀.primeFactors }.Finite
```

### Theorem 3.6 (`adjoin_two_stage_composite_odd_iff` & `two_stage_crt_repair_compat_iff`)
```lean
theorem adjoin_two_stage_composite_odd_iff {k : ℤ} {n : ℕ}
    {P₁ P₂ : Finset ℕ} {e₁ e₂ : ℕ → ℕ}
    (hn : n ∈ A k)
    (hdisj : Disjoint P₁ P₂)
    (hP₁ : ∀ p ∈ P₁, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ n)
    (hP₂ : ∀ q ∈ P₂, q.Prime ∧ q ≠ 2 ∧ ¬ q ∣ n)
    (he₁ : ∀ p ∈ P₁, 1 ≤ e₁ p) (he₂ : ∀ q ∈ P₂, 1 ≤ e₂ q) :
    let Q₁ := ∏ p ∈ P₁, p ^ e₁ p
    let Q₂ := ∏ q ∈ P₂, q ^ e₂ q
    n * (Q₁ * Q₂) ∈ A k ↔
      orderOf (k : ZMod (oddPart n)) ∣ Q₁ * Q₂ - 1 ∧
      (∀ p ∈ P₁, (p : ℤ) ∣ (2 : ℤ) ^ (n * (Q₁ / p ^ e₁ p) * Q₂) - k ∧
        ((p ^ e₁ p : ℕ) : ℤ) ∣ k ^ (p - 1) - 1) ∧
      (∀ q ∈ P₂, (q : ℤ) ∣ (2 : ℤ) ^ (n * Q₁ * (Q₂ / q ^ e₂ q)) - k ∧
        ((q ^ e₂ q : ℕ) : ℤ) ∣ k ^ (q - 1) - 1)

theorem two_stage_crt_repair_compat_iff {Q₁ d₀ D₁ : ℕ}
    (hd₀ : 0 < d₀) (hD₁ : 0 < D₁) (hcop : Nat.Coprime Q₁ d₀) :
    (∃ Q₂ : ℕ, 0 < Q₂ ∧ Q₁ * Q₂ ≡ 1 [MOD d₀] ∧ Q₂ ≡ 1 [MOD D₁]) ↔
      Q₁ ≡ 1 [MOD Nat.gcd d₀ D₁]

theorem finite_single_prime_stage2_of_fixed_stage1 {k : ℤ} {n Q₁ : ℕ}
    (hk_ne : k ≠ (2 : ℤ) ^ (n * Q₁)) :
    { q : ℕ | q.Prime ∧ ¬ q ∣ n * Q₁ ∧ n * (Q₁ * q) ∈ A k }.Finite
```
*(Note: `finite_single_prime_stage2_of_fixed_stage1` follows immediately from `finite_fixed_cofactor_prime_ne_two_pow_exp` with `M = n * Q₁`.)*
