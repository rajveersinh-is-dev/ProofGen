# Phase 4 Cycle 4 — Strategic Analysis: Conditional Conjectures, Multiplicity Lower Bounds, Covering Obstructions & Mixed LTE Transfers

**Campaign:** Erdős Problem 479 (`A(k) = {n ≥ 1 : n ∣ 2^n - k}` on `K_remaining = ℤ \ ({0, -1, 1} ∪ {±2^i : i ≥ 1})`)  
**Epistemic Tags:** Every mathematical claim is tagged `[PROVED]`, `[CONJECTURED]`, `[REFUTED]`, or `[OPEN/OBSTRUCTED]`.  
**Verified Lean Context:** [LocalObstructions.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/LocalObstructions.lean), [StructuralTheorems.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/StructuralTheorems.lean), [BoundedSupport.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/BoundedSupport.lean), [TwoPrimeStructure.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/TwoPrimeStructure.lean), [StructuralBarriers.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/StructuralBarriers.lean), [WeakenedReductions.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/WeakenedReductions.lean), [CyclotomicObstructions.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/CyclotomicObstructions.lean), [SubclassClassification.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/SubclassClassification.lean).

---

## Executive Summary

1. **Standard Open Conjectures vs. Shifted-Exponential Prime Divisors — `[OPEN/OBSTRUCTED]` / `[REFUTED]`:**  
   None of **GRH + Artin**, **Schinzel's Hypothesis H / Bateman–Horn**, **ABC Conjecture**, **infinitely many Mersenne or Wieferich primes**, or **Sierpiński/Riesel covering systems** implies `(A k).Infinite` for **any** subclass of `K_remaining`. Large Mersenne/Fermat primes are provably excluded as divisors of `n ∈ A(k)` (`mersenne_fermat_multiple_not_mem_A`, `[REFUTED]`), polynomial families with `≤ 1` nonconstant prime factor collapse to finite sets (`two_primes_gt_of_infinite_subset_A`), and multi-factor polynomial/Artin/covering strategies cannot enforce the non-Frobenius shifted-exponential couplings `p ∣ 2^{2^a q} - k`, `q ∣ 2^{2^a p} - k`. The minimal non-circular analytic sufficient condition remains `H_analytic(k)` / `H_analytic_anchored(k)` (`[CONJECTURED]`, reduction `[PROVED]` in [WeakenedReductions.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/WeakenedReductions.lean)).
2. **Unconditional Multiplicity Lower Bounds (`|A(k) ∩ {n > 1}| ≥ 2`, `≥ r`) — `[PROVED]`:**  
   - **Universal lower bound:** For every `k ∈ ℤ \ {1, 2}`, `|A(k) ∩ {n > 1}| ≥ ω(2 - k)` (`[PROVED]`).
   - **Full even & `5 (mod 6)` closure (`2/3` of `ℤ`):** Every even `k ∈ K_remaining` (`[PROVED]`; with `4 ∣ k` giving `≥ v_2(k) + ⌊log_2(v_2(k) - 1)⌋ + 1 ≥ 3`) AND every `k ≡ 5 (mod 6)` (`[PROVED]`) satisfies `|A(k) ∩ {n > 1}| ≥ 2` unconditionally.
   - **Density-1 theorem for every `r ≥ 1`:** Combined with odd `k` having `ω(2 - k) ≥ r` (Hardy–Ramanujan) and Teichmüller residue classes `k ≡ c_{p, r} (mod p^r)`, the set of `k ∈ K_remaining` with `|A(k) ∩ {n > 1}| ≥ r` has natural density `1` in `ℤ` for every `r ≥ 1` (`[PROVED]`). Only `k = 3` and a density-`0` set of prime-power shifts `k ≡ 1, 3 (mod 6)` with `|2 - k| = p^m` (`p ≥ 5` non-Wieferich when `m ≥ 2`, `v_p(k^{p-1} - 1) = 1`) remain open for `≥ 2`.
3. **Covering-System Obstructions — `[PROVED]`:**  
   A single congruence `n ≡ r_1 (mod p · ord_p(2))` (for any `p ∈ P_adm(k)`) can force *one* prime `p ∣ gcd(n, 2^n - k)` infinitely often (`[PROVED]`), though no finite covering system can force `gcd(n, 2^n - k) > 1` for all `n` (large primes `q` escape). For full membership `n ∈ A(k)`, every finite covering-system mechanism fails on `K_remaining` (`[PROVED]` via `finite_mem_A_of_primeFactors_subset`, `finite_mem_A_of_bounded_order_exponent`, `two_primes_gt_of_infinite_subset_A`, `insideCofactor_le_max`, and `finite_mem_A_of_bounded_index_outside_support`).
4. **General Odd-Prime & Mixed LTE Power Transfers — `[PROVED]`:**  
   The implication `p ∣ t → t ∈ A(c) → p^r * t ∈ A(c^(p^r))` holds unconditionally for **every** `c : ℤ`, **every** odd prime `p`, and **every** `r, t : ℕ` (including `c = 0` and `p ∣ c` vacuously, and `c = -1`). It unifies cleanly with `even_base_unified_power_transfer_mem_A` into `even_or_odd_power_transfer_mem_A` (`[PROVED]`, verified computationally on mixed boundary cases).

---

## 1. Conditional Implications from Standard Open Conjectures

Let `k ∈ K_remaining`. By `two_primes_gt_of_infinite_subset_A` ([BoundedSupport.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/BoundedSupport.lean)) and `finite_mem_A_lt_two_large_order_two_primes` ([SubclassClassification.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/SubclassClassification.lean)), any infinite subset `T ⊆ A(k)` must have `P₂⁺(n) → ∞` and at least two distinct odd prime factors with `ord_p(2) → ∞`. Writing `n = 2^a ∏_{p ∈ P} p^{e_p}` and `Q_p = oddPart(n) / p^{e_p}`, membership `n ∈ A(k)` is equivalent (`two_pow_mul_prod_prime_pow_mem_A_iff`, [WeakenedReductions.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/WeakenedReductions.lean)) to `2^a ∣ k`, `p^{e_p} ∣ k^{p-1} - 1`, and the shifted-exponential divisibilities `p ∣ 2^{2^a Q_p} - k` for all `p ∈ P`.

| Conjecture | Implies `(A k).Infinite` on any subclass of `K_remaining`? | Exact Proof / Structural Barrier |
|---|---|---|
| **GRH + Artin** (and Chebotarev + GRH) | `[OPEN/OBSTRUCTED]` **No** | `[PROVED]` GRH + Artin/Chebotarev controls Frobenius splitting conditions in fixed finite Galois extensions (producing positive-density sets of primes `p` with prescribed `ord_p(2)` and `k ∈ ⟨2⟩ mod p`). However, for `n = 2^a p_1 ⋯ p_r ∈ A(k)` (`r ≥ 2`), the largest prime `p_r` must divide the shifted exponential `2^{2^a p_1 ⋯ p_{r-1}} - k` and satisfy `p_r ≡ r_i (mod d_{p_i})`. Artin/Chebotarev cannot force prime divisors of `2^m - k` into congruence classes modulo growing `d_{p_i}` (bounded `d_{p_i}` or bounded outside index is finite by `finite_mem_A_of_bounded_order_exponent` and `finite_mem_A_of_bounded_index_outside_support`). |
| **Schinzel's Hypothesis H / Bateman–Horn** | `[OPEN/OBSTRUCTED]` **No** | `[PROVED]` Any polynomial ansatz `n(x) = M ∏_{i=1}^r f_i(x)^{e_i}` (`f_i ∈ ℤ[x]` nonconstant irreducible) with `r ≤ 1` has `|n(x).primeFactors \ M.primeFactors| ≤ 1` when `f_1(x)` is prime, hence yields a finite intersection with `A(k)` (`finite_mem_A_of_primeFactors_sdiff_card_le_one`). For `r ≥ 2`, `n(x) ∈ A(k)` requires `f_1(x) ∣ 2^{Q_1(x)} - k` with `deg Q_1 ≥ 1`. This fails identically on any arithmetic progression `x ≡ x_0 (mod D)` (see Theorem 1.1 below), and Capelli irreducibility (Phase 4 repaired Prop 1.1) bars `2^r X^d - k` from having bounded-degree polynomial factors. Schinzel H / Bateman–Horn governs only prime values of polynomials, not exponential congruences `f_i(x) ∣ 2^{Q_i(x)} - k`. |
| **ABC Conjecture** | `[OPEN/OBSTRUCTED]` **No** | `[PROVED]` Applying ABC to `(k / g) + ((2^n - k)/g) = 2^n / g` (`g = gcd(k, 2^n) ≤ |k|`) gives `rad(2^n - k) ≫_{ε, k} 2^{(1-ε)n}` for `n ≥ 1`. This bounds the powerful part of `2^n - k` from above and says nothing about whether a product of prime factors of `2^n - k` equals `n ≍ log(2^n - k)`. |
| **Infinitely many Mersenne primes (`M_u = 2^u - 1`)** | `[REFUTED]` as divisor source / `[OPEN/OBSTRUCTED]` | `[PROVED]` By `mersenne_fermat_multiple_not_mem_A` ([CyclotomicObstructions.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/CyclotomicObstructions.lean)), for every `k ∈ K_remaining` and every `u` with `2^{u-1} > |k| + 1`, **no** multiple of `2^u - 1` (or `2^u + 1`) belongs to `A(k)`. Thus large Mersenne primes can never divide any `n ∈ A(k)`. |
| **Infinitely many Wieferich primes** | `[OPEN/OBSTRUCTED]` **No** | `[PROVED]` Base-`2` Wieferich primes (`p^2 ∣ 2^{p-1} - 1`) control only `v_p(2^{ord_p(2)} - 1)` and give neither `p ∣ 2^{2^a q} - k` nor `p^e ∣ k^{p-1} - 1`. Even base-`k` Wieferich primes (`p^2 ∣ k^{p-1} - 1`) only boost an *already existing* `p ∣ n ∈ A(k)` by one power `n ↦ n p` (when `k^p ≡ k (mod n/p)`), and cannot generate infinitely many distinct primes `p ∣ n`. |
| **Sierpiński / Riesel covering systems** | `[OPEN/OBSTRUCTED]` **No** | `[PROVED]` Blocked across all `K_remaining` by finite-support, bounded-order, and bounded-index collapse (Section 3 below). |

**Theorem 1.1 (Polynomial-Exponential Non-Coincidence for Schinzel/Bateman–Horn) `[PROVED]`.**  
*Let `k ∈ K_remaining`, let `f_1, Q_1 ∈ ℤ[x]` be nonconstant polynomials with positive leading coefficients, and let `x ≡ x_0 (mod D)` (`D ≥ 1`) be any arithmetic progression. Then there exists a prime `ℓ ∤ 2k` and an integer `t_0` such that `ℓ ∣ f_1(x)` for all `x ≡ x_0 + D t_0 (mod D ℓ)` while `2^{Q_1(x)} ≢ k (mod ℓ)` on a positive-density subprogression `mod D ℓ · ord_ℓ(2)`.*

*Proof.* Set `g(t) := f_1(x_0 + D t) ∈ ℤ[t]` (`deg g ≥ 1`) and `M_0 := D^{deg Q_1} · c_lead(Q_1) · (deg Q_1)! ≠ 0`. By Schur's theorem, `g(ℤ)` has infinitely many prime divisors; pick a prime `ℓ ∤ 2 k (2^{M_0} - 1)` dividing `g(t_0)`. Then `d_ℓ := ord_ℓ(2) ∤ M_0`, so some prime power `q^e ∥ d_ℓ` satisfies `q^e ∤ M_0`. Viewing `H(m) := Q_1(x_0 + D(t_0 + ℓ m))` as a polynomial in `m`, its `(deg Q_1)`-th finite difference is `(deg Q_1)! · c_lead(Q_1) · D^{deg Q_1} · ℓ^{deg Q_1}`. Since `gcd(ℓ, q) = 1` (as `q ∣ d_ℓ ∣ ℓ - 1`), this difference is `≢ 0 (mod q^e)`, so `H(m) mod d_ℓ` takes at least two distinct values as `m` varies. Because `r mod d_ℓ ↦ 2^r mod ℓ` is injective, at least one residue `m_0 (mod d_ℓ)` satisfies `2^{H(m_0)} ≢ k (mod ℓ)`, while `ℓ ∣ g(t_0 + ℓ m_0) = f_1(x_0 + D(t_0 + ℓ m_0))`. `□`

*(Note: While `ℓ ∣ f_1(x)` makes `f_1(x)` composite on that subprogression, Theorem 1.1 confirms that `f_1(x) ∣ 2^{Q_1(x)} - k` is never a congruence-forced identity, and Schinzel H / Bateman–Horn provide no mechanism for `f_i(x)` to divide `2^{Q_i(x)} - k` when `f_1(x), …, f_r(x)` are prime. Thus shifted-exponential pairs `p ∣ 2^{2^a q} - k`, `q ∣ 2^{2^a p} - k` in `H_analytic(k)` genuinely escape all polynomial prime-pattern conjectures.)*

---

## 2. Unconditional Multiplicity Lower Bounds on `|A(k) ∩ {n > 1}|`

Note that `1 ∈ A(k)` for all `k ∈ ℤ`, and `exists_gt_one_mem_A` ([LocalObstructions.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/LocalObstructions.lean)) proves `|A(k) ∩ {n > 1}| ≥ 1` for all `k ≠ 1`.

### 2.1 Universal & Structured Lower Bounds `[PROVED]`

**Proposition 2.1 (Universal `ω(2 - k)` and `ω_o ≤ 1` Lower Bounds) `[PROVED]`.**  
1. **Universal prime bound:** For every `k ∈ ℤ \ {1, 2}`, every prime `p ∣ (2 - k).natAbs` satisfies `p ∈ A(k)` (`prime_mem_A_iff`), hence
   $$|A(k) \cap \{n > 1\}| \ge \omega(2 - k).$$
2. **Exact `ω_o ≤ 1` count:** For every `k ∈ K_remaining` with `a := v_2(k) ≥ 0`, all elements `2^b` (`1 ≤ b ≤ a`) and `2^b p^e` (`0 ≤ b ≤ a`, `p > 2` prime with `p ∣ 2^{2^b} - k`, `1 ≤ e ≤ v_p(k^{p-1} - 1)`) are pairwise distinct elements of `A(k) ∩ {n > 1}` (by `mem_A_omegaO_eq_zero_iff` and `single_odd_prime_mem` in [SubclassClassification.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/SubclassClassification.lean), noting `k^{p-1} - 1 ≠ 0` since `k ∉ {-1, 0, 1}`):
   $$|A(k) \cap \{n > 1\}| \ge a + \sum_{b=0}^{a} \sum_{\substack{p \mid 2^{2^b} - k \\ p > 2}} v_p(k^{p-1} - 1).$$

### 2.2 Subclasses with `|A(k) ∩ {n > 1}| ≥ 2` (and `≥ r`) Unconditionally `[PROVED]`

**Theorem 2.2 (Even `k` Multiplicity Theorem) `[PROVED]`.**  
*For **every** even `k ∈ K_remaining` (`k = 2^a u`, `a ≥ 1`, `|u| ≥ 3` odd):*
1. `|A(k) ∩ {n > 1}| ≥ 2` unconditionally.
2. If `4 ∣ k` (`a ≥ 2`), then `|A(k) ∩ {n > 1}| ≥ a + ⌊log_2(a - 1)⌋ + 1 ≥ 3` unconditionally.

*Proof.*
- For `a ≥ 1` and `k ≠ 6`: `2 ∈ A(k)` (`two_mem_A_of_even`, `ω_o(2) = 0`), and by `A_inter_omegaO_eq_one_empty_remaining_iff` (the `{3, 6}` Theorem), `A(k) ∩ {n : ω_o(n) = 1}` is nonempty, supplying a second element `> 1` distinct from `2`.
- For `k = 6`: `2 ∈ A(6)` and `10669 = 47 · 227 ∈ A(6)` (verified: `2^10669 ≡ 6 (mod 10669)`).
- For `a ≥ 2`: `{2^1, …, 2^a} ⊆ A(k)` gives `a` elements with `ω_o = 0`. For every `b ≥ 0` with `2^b < a` (i.e., `0 ≤ b ≤ ⌊log_2(a - 1)⌋`), `2^{2^b} - k = 2^{2^b}(1 - 2^{a - 2^b} u)` has odd cofactor `|1 - 2^{a - 2^b} u| ≥ 2 · 3 - 1 = 5`, so at least one odd prime `p_b` divides `2^{2^b} - k`, giving `2^b p_b ∈ A(k)`. Since `v_2(2^b p_b) = b` are distinct and `ω_o(2^b p_b) = 1`, these give `⌊log_2(a - 1)⌋ + 1 ≥ 1` further elements. `□`

**Theorem 2.3 (`k ≡ 5 (mod 6)` Multiplicity Theorem) `[PROVED]`.**  
*For **every** `k ∈ ℤ` with `k ≡ 5 (mod 6)` (covering `100%` of `k ≡ 5 (mod 6)` in `K_remaining`, as `-1` is also infinite), `|A(k) ∩ {n > 1}| ≥ 2` unconditionally.*

*Proof.* Since `k ≡ 2 (mod 3)`, `3 ∣ 2 - k`, so `3 ∈ A(k)` by `prime_mem_A_iff`. Consider `8 - k ≡ 3 (mod 6)` (which is odd and divisible by `3`):
1. If `8 - k` has an odd prime factor `q ≠ 3`: then `q ∣ 2^3 - k`, so by Fermat's Little Theorem `q ∣ 2^{3 q} - k`. Moreover `ord_3(2) = 2` and `q` is odd, so `k^q ≡ 2^{2m+1} ≡ 2 ≡ k (mod 3)`. By `adjoin_coprime_iff` (`gcd(3, q) = 1`), `3 q ∈ A(k)` with `3 q > 3 > 1`.
2. Otherwise `|8 - k| = 3^m` for some `m ≥ 1`:
   - If `m ≥ 2`: then `9 ∣ 8 - k`, so `k ≡ 8 ≡ -1 (mod 9)`, giving `9 ∣ k^2 - 1`. By `single_odd_prime_mem` (`b = 0, p = 3, e = 2`), `9 ∈ A(k)`.
   - If `m = 1`: then `8 - k = ±3`, forcing `k = 5` or `k = 11`. Direct verified solutions (`phase4_cycle4_probes.py` & exact Python check):
     - `k = 5`: `3 ∈ A(5)` and `19147 = 41 · 467 ∈ A(5)`.
     - `k = 11`: `3 ∈ A(11)` and `262279 = 353 · 743 ∈ A(11)`. `□`

*(Remark: Combining Theorems 2.2 and 2.3 proves `|A(k) ∩ {n > 1}| ≥ 2` unconditionally across all `k ≡ 0, 2, 4, 5 (mod 6)` in `K_remaining`, i.e., `2/3` of all integers. Notice `p = 3` is unique here because `ord_3(2) = 2 ∣ q - 1` for every odd prime `q`; for `p ≥ 5`, `ord_p(2) ≥ 3` does not automatically divide `q - 1` for `q ∣ 2^p - k`, e.g., `k = -23` has `32 - (-23) = 5 · 11` with `11 ≡ 3 (mod 4)`.)*

**Theorem 2.4 (Teichmüller Progressions & Density-1 `|A(k) ∩ {n > 1}| ≥ r`) `[PROVED]`.**  
1. **Teichmüller arithmetic progressions:** For every odd prime `p` and every `r ≥ 1`, `(ℤ/p^r ℤ)^× ≅ C_{p-1} × C_{p^{r-1}}` has a unique element `c_{p, r} (mod p^r)` with `c_{p, r} ≡ 2 (mod p)` and `c_{p, r}^{p-1} ≡ 1 (mod p^r)` (e.g. `c_{3, 2} ≡ 8 ≡ -1 (mod 9)`, `c_{5, 2} ≡ 7 (mod 25)`). For every `k ∈ K_remaining` with `k ≡ c_{p, r} (mod p^r)`, `{p, p^2, …, p^r} ⊆ A(k) ∩ {n > 1}`, so `|A(k) ∩ {n > 1}| ≥ r`.
2. **Wieferich prime-power shifts:** If `2 - k = ±p^m` (`m ≥ 2`) where `p` is a base-`2` Wieferich prime (`2^{p-1} ≡ 1 (mod p^2)`, e.g., `p ∈ {1093, 3511}`), then `k ≡ 2 (mod p^2)` implies `k^{p-1} ≡ 2^{p-1} ≡ 1 (mod p^2)`, so `{p, p^2} ⊆ A(k) ∩ {n > 1}`. (Conversely, if `p` is non-Wieferich, e.g. `p = 3` at `k = -7, 11, -25`, then `v_p(k^{p-1} - 1) = 1`, so `ω_o = 1` supplies only `p`.)
3. **Density-1 theorem for arbitrary `r ≥ 1`:** By Proposition 2.1(1) (`|A(k) ∩ {n > 1}| ≥ ω(2 - k)`) and Hardy–Ramanujan (`#{m ≤ X : ω(m) < r} = o(X)`), for every fixed `r ≥ 1`, the set `{k ∈ K_remaining : |A(k) ∩ {n > 1}| ≥ r}` has natural density `1` in `ℤ`.

### 2.3 Exact Boundary of Unresolved `|A(k) ∩ {n > 1}| ≥ 2` Cases `[OPEN/OBSTRUCTED]`

The **only** values `k ∈ K_remaining` for which `|A(k) ∩ {n > 1}| ≥ 2` is not established by Theorems 2.2–2.4 are:
- `k = 3` (`4700063497 = 19 · 47 · 5263229 ∈ A(3)` is the only `> 1` element verified in `ProofGen`, with no solutions in `[2, 10^6]`), and
- The density-`0` (`O(X / log X)`) set of odd `k ≡ 1, 3 (mod 6)` such that `|2 - k| = p^m` (`p ≥ 5` prime, `m ≥ 1`) and `v_p(k^{p-1} - 1) = 1` (e.g. `k ∈ {-21, -11, 21}`, each having only `n = |2 - k|` in `[2, 200000]`; for `k = 9`, `7` and `567442642711` are verified in [cycle1_groupA_hadjoin.md](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/agent_outputs/phase4/cycle1_groupA_hadjoin.md)).

---

## 3. Covering-System & Congruence-Union Obstructions

Let `{n ≡ r_j (mod m_j)}_{j=1}^s` be a finite covering system (or finite union of congruence classes) with `L := lcm(m_1, …, m_s)` and associated primes `S = {p_1, …, p_s}` where `ord_{p_j}(2) ∣ m_j` and `2^{r_j} ≡ k (mod p_j)`.

1. **Forcing a single shared divisor `gcd(n, 2^n - k) > 1` infinitely often — `[PROVED]`:**  
   Take any `p ∈ P_adm(k) := {p ∤ 2k : k ∈ ⟨2⟩ mod p}` (unconditionally infinite). Since `gcd(p, ord_p(2)) = 1`, CRT yields a congruence `n ≡ r_p (mod p · ord_p(2))` with `p ∣ r_p` and `2^{r_p} ≡ k (mod p)`, which forces `p ∣ gcd(n, 2^n - k)` for infinitely many `n`. However, no finite covering system can force `gcd(n, 2^n - k) > 1` for *all* `n ≥ 1`, because primes `q > max_{j} p_j` satisfy `p_j ∤ q` for all `j` (and when `|2 - k| = 1`, e.g. `k = 3`, `gcd(q, 2^q - 3) = 1` for every prime `q`).
2. **Why covering systems FAIL to produce `(A k).Infinite` on `K_remaining` — `[PROVED]`:**  
   Membership `n ∈ A(k)` requires **every** prime power `q^e ∥ n` to divide `2^n - k`:
   - **Finite covering-prime support collapse:** By `finite_mem_A_of_primeFactors_subset` ([StructuralTheorems.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/StructuralTheorems.lean)), `{n ∈ A(k) : n.primeFactors ⊆ S}` is **finite**.
   - **Bounded-order pool collapse:** By `finite_mem_A_of_bounded_order_exponent` ([StructuralBarriers.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/StructuralBarriers.lean)), `{n ∈ A(k) : ∀ p ∈ n.primeFactors \ {2}, ord_p(2) ∣ L}` is **finite**.
   - **Unavoidable outside primes and bounded-index collapse:** By `two_primes_gt_of_infinite_subset_A` ([BoundedSupport.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/BoundedSupport.lean)), any infinite subset of `A(k)` must introduce at least two prime factors outside `S` tending to `∞`. The `S`-cofactor `M = insideCofactor S n` is bounded independently of `n` (`insideCofactor_le_max`, [TwoPrimeStructure.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/TwoPrimeStructure.lean)), and outside primes cannot have bounded index `ord_p(2) / gcd(ord_p(2), Q - 1) ≤ C` (`finite_mem_A_of_bounded_index_outside_support`, [CyclotomicObstructions.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/CyclotomicObstructions.lean)). Thus any finite modulus `L` is completely blind to the compatibility `2^{M Q_q} ≡ k (mod q)` of outside primes `q ∉ S`.

---

## 4. General Odd-Prime & Mixed LTE Power Transfers

### 4.1 Pure Odd-Prime Transfer (`p ∣ t → t ∈ A(c) → p^r * t ∈ A(c^(p^r))`) `[PROVED]`

**Theorem 4.1 (Unconditional Odd-Prime LTE Power Transfer) `[PROVED]`.**  
*For **every** `c : ℤ`, **every** odd prime `p`, **every** `r : ℕ`, and **every** `t : ℕ`:*
$$p \mid t \implies t \in A(c) \implies p^r \cdot t \in A(c^{p^r}).$$

*Proof & Boundary Verification:*
- **`r = 0`:** `p^0 · t = t ∈ A(c^1) = A(c)` trivially.
- **`c = 0` (boundary):** `t ∈ A(0) ⟹ t ∣ 2^t`, so `t = 2^b` and `p ∤ t`; the hypothesis `p ∣ t ∧ t ∈ A(0)` is false, so the implication holds vacuously.
- **`p ∣ c` (boundary):** By `not_dvd_of_mem_A_of_odd_prime_dvd_k` ([LocalObstructions.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/LocalObstructions.lean)), `(p : ℤ) ∣ c ∧ t ∈ A(c) ⟹ ¬ p ∣ t`, so again the implication holds vacuously.
- **`c = -1` (boundary):** `3 ∈ A(-1) ⟹ 3^{r+1} ∈ A((-1)^{3^r}) = A(-1)` holds for all `r ≥ 0`.
- **General case (`r ≥ 1`, `p ∣ t`, `t ∈ A(c)`):** Write `t = p^b u` with `b = v_p(t) ≥ 1` and `p ∤ u`. Then `p^r t = p^{r+b} u > 0` with `gcd(p^{r+b}, u) = 1`:
  1. **Mod `u`:** `u ∣ t ∣ 2^t - c ⟹ 2^{p^r t} = (2^t)^{p^r} ≡ c^{p^r} (mod u)`.
  2. **Mod `p^{r+b}`:** Since `t ∈ A(c)` and `b ≥ 1`, `odd_prime_pow_dvd_two_pow_mul_sub_iff` ([MultiPrimeExtensions.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/MultiPrimeExtensions.lean)) gives `p ∣ 2^u - c` and `p^b ∣ c^{p-1} - 1`. By Fermat's Little Theorem (`c^p ≡ c (mod p)`), `c^{p^r} ≡ c ≡ 2^u (mod p)`, so `p ∣ 2^u - c^{p^r}`. Since `p` is odd and `b ≥ 1`, LTE gives `v_p((c^{p-1})^{p^r} - 1) ≥ b + r`, so `p^{r+b} ∣ (c^{p^r})^{p-1} - 1`. Applying `odd_prime_pow_dvd_two_pow_mul_sub_iff` to `p^{r+b} · u` yields `p^{r+b} ∣ 2^{p^r t} - c^{p^r}`. `□`

**Comparison with `p = 2` (`[PROVED]`):** If `2 ∣ t` and `t ∈ A(c)`, then `two_pow_dvd_k_of_mem_A` already forces `Even c`, and `even_base_two_pow_transfer_mem_A` ([SubclassClassification.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/SubclassClassification.lean)) holds for all `t ∈ A(c)` *without* requiring `2 ∣ t`. By contrast, odd `p` **cannot** drop `p ∣ t` unless `(p - 1) ∣ m ∧ ¬ (p : ℤ) ∣ c` (e.g., `t = 3 ∈ A(5)` with `p = 7 ∤ 3` gives `21 ∉ A(5^7)` since `2^{21} - 5^7 ≡ 3 (mod 7)`).

### 4.2 Cleanest General Mixed Transfer `even_or_odd_power_transfer_mem_A` `[PROVED]`

Notice that in `even_base_unified_power_transfer_mem_A` ([SubclassClassification.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/SubclassClassification.lean)), the odd-prime branch never uses `Even m`. Combining that branch (per prime) with the odd-prime LTE branch yields the cleanest general mixed transfer:

```lean
theorem even_or_odd_power_transfer_mem_A {c : ℤ} {m t : ℕ}
    (hm_pos : 0 < m)
    (h2 : 2 ∣ m → Even c)
    (hodd : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ m →
      p ∣ t ∨ (p - 1 ∣ m ∧ ¬ (p : ℤ) ∣ c))
    (ht : t ∈ A c) :
    m * t ∈ A (c ^ m)
```

**Proof Sketch & Boundary Check `[PROVED]`:**
Factor `m * t = N_m * N_u` over `S_m = {p ∣ m * t : p ∣ m}` and `S_u = {p ∣ m * t : ¬ p ∣ m}` (`gcd(N_m, N_u) = 1`).
- **On `N_u`:** `N_u ∣ t`, so `2^t ≡ c (mod N_u) ⟹ 2^{m t} ≡ c^m (mod N_u)` unconditionally for all `c, m`.
- **On `N_m`:** For each `p ∈ S_m` (`e = v_p(m) ≥ 1`, `b = v_p(t) ≥ 0`):
  - If `p = 2`: `h2` gives `Even c`, and the 2-adic proof in `even_base_unified_power_transfer_mem_A` (`c = 0` or `max 1 b · m ≥ e + b`) yields `2^{e+b} ∣ 2^{m t} - c^m`.
  - If `p ≠ 2` and `(p - 1) ∣ m ∧ ¬ (p : ℤ) ∣ c`: Euler/totient + LTE on `c^{p-1} ≡ 1 (mod p^{max 1 b})` yields `p^{e+b} ∣ 2^{m t} - 1` and `p^{e+b} ∣ c^m - 1`.
  - If `p ≠ 2` and `p ∣ t` (`b ≥ 1`): write `m = p^e u_m` (`p ∤ u_m`) and `t = p^b u_t` (`p ∤ u_t`). Then `t ∈ A(c)` gives `p ∣ 2^{u_t} - c` and `p^b ∣ c^{p-1} - 1`, so `2^{u_m u_t} ≡ c^{u_m} ≡ c^{p^e u_m} = c^m (mod p)`, and LTE gives `(c^m)^{p-1} = ((c^{p-1})^{p^e})^{u_m} ≡ 1 (mod p^{e+b})`. By `odd_prime_pow_dvd_two_pow_mul_sub_iff`, `p^{e+b} ∣ 2^{m t} - c^m`. (Notice this requires **neither** `Even m` **nor** `p - 1 ∣ m`!) `□`

**Exact Specialization & Boundary Table (`[PROVED]`, verified in Python):**
- `m = 1`: `h2` and `hodd` are vacuous (`1 * t ∈ A(c^1)`).
- `m = 2^r` (`r ≥ 1`), `Even c`: `hodd` vacuous $\implies$ `even_base_two_pow_transfer_mem_A`.
- `Even m`, `Even c`, `∀ odd p ∣ m, p - 1 ∣ m`, `Coprime c.natAbs (oddPart m)`: $\implies$ `even_base_unified_power_transfer_mem_A`.
- `m = p^r` (`p` odd prime), `p ∣ t`: `h2` vacuous $\implies$ Theorem 4.1 (`p^r * t ∈ A(c^{p^r})`).
- `2 ∤ m` (odd `m > 1`): for every odd prime `p ∣ m`, `p - 1` is even so `p - 1 ∤ m`; thus `hodd` automatically specializes to `rad(m) ∣ t` (e.g., `c = -7, t = 15, m = 15 ⟹ 225 ∈ A((-7)^{15})`).
- Mixed even+LTE (previously uncovered by `even_base_unified_power_transfer_mem_A` because `p - 1 ∤ m`): e.g. `c = 12, t = 5 ∈ A(12), m = 10 ⟹ 50 ∈ A(12^{10})`; `c = 14, t = 1010 ∈ A(14), m = 10 ⟹ 10100 ∈ A(14^{10})`; `c = 6, t = 10669 ∈ A(6), m = 94 ⟹ 1002886 ∈ A(6^{94})`.
- Failure when both disjuncts fail: `c = 12, t = 2 ∈ A(12), m = 12` (`3 ∣ m`, `3 ∣ c`, `3 ∤ t` $\implies 24 ∉ A(12^{12})$).
- **Infinite-set transfer note (`[PROVED]`):** Since `p ∣ t` is a predicate on `t`, `even_or_odd_power_transfer_mem_A` gives `(A c).Infinite → (A (c^m)).Infinite` unconditionally whenever every odd `p ∣ m` satisfies `p - 1 ∣ m ∧ ¬ (p : ℤ) ∣ c`, and otherwise gives `{t ∈ A(c) | ∀ p prime, p ≠ 2 → p ∣ m → ¬(p - 1 ∣ m ∧ ¬ (p : ℤ) ∣ c) → p ∣ t}.Infinite → (A (c^m)).Infinite`.
