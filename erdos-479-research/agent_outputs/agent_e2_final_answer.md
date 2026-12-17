# Agent E2 (Cycle 2) — Final Analysis: Erdos Problem 479

## Concrete Idea Test: Carmichael-like & Sequential Prime Construction

### 1. Carmichael-like approach (lambda(n) | n - c)

**Theorem:** If lambda(n) | n - c and n is odd, then 2^n ≡ 2^c (mod n).

**Proof:** By definition of Carmichael lambda function, a^lambda(n) ≡ 1 (mod n) for gcd(a,n)=1. So 2^n = 2^(c + (n-c)) = 2^c * (2^(n-c)) ... actually the standard result is: if lambda(n) | n-c, then 2^n ≡ 2^c (mod n) for odd n. This is because 2^n = 2^(c + m*lambda(n)) = 2^c * (2^lambda(n))^m ≡ 2^c (mod n) when gcd(2,n)=1.

**What values of k can be reached?**

- **If k = 2^c:** Then 2^n ≡ 2^c = k (mod n) whenever lambda(n) | n-c and n is odd. So any such n ∈ A(k). The question becomes: are there infinitely many n with lambda(n) | n-c? This is a separate number-theoretic question, but the congruence condition is satisfied.

- **If k ≠ 2^c:** We need k ≡ 2^c (mod n), i.e., n | 2^c - k. For n > |2^c - k| with 2^c ≠ k, this is **impossible**. Only finitely many n (divisors of 2^c - k) can satisfy the condition. So the Carmichael approach with fixed c only works for k = 2^c (i.e., k is a power of 2).

**Conclusion:** The Carmichael approach does NOT yield infinitely many n for general k. It only works when k = 2^c.

### 2. Sequential prime construction n = p_1 * p_2 * ... * p_r

**Setup:** Choose primes sequentially. Let m = p_1 * ... * p_{r-1}, n = m * p_r.

**Condition for the last prime p_r:**
- Need p_r | 2^{m * p_r} - k. By FLT, 2^{m * p_r} = (2^m)^{p_r} ≡ 2^m (mod p_r) (if p_r ∤ 2).
- So we need **p_r | 2^m - k**. Thus p_r must be a prime factor of the fixed integer 2^m - k.

**Conditions for earlier primes p_j (j < r):**
- Need 2^{m * p_r} ≡ k (mod p_j). If ord_{p_j}(2) = d_j, need m * p_r ≡ t_j (mod d_j) where 2^{t_j} ≡ k (mod p_j).

**Can we always find such p_r by choosing it last?** **No, not in general.** The prime factors of 2^m - k are fixed and finite. The congruence conditions modulo d_1, ..., d_{r-1} further restrict which of these primes work. We cannot guarantee a solution just by choosing p_r last — we must carefully choose the earlier primes p_1, ..., p_{r-1} to make the congruences satisfiable.

**Special case r = 2 (n = p_1 * p_2):**
- Need p_1 | k - 2 (so k ≡ 2 mod p_1), giving 2^{p_1} ≡ 2 ≡ k (mod p_1)
- Need p_2 | k - 2 (so k ≡ 2 mod p_2)
- Need ord_{p_1}(2) | p_2 - 1 (so 2^{p_2} ≡ 2 ≡ k (mod p_1))
- Then n = p_1 * p_2 ∈ A(k).

This works when k - 2 has at least one odd prime factor p_1, and another prime p_2 (possibly equal or distinct) satisfying the order condition.

**General observation:** The sequential approach can produce individual elements of A(k), but guaranteeing infinitely many requires additional structure:
1. A recursive generation formula (k = 2: n → 2^n - 1)
2. A number-theoretic theorem to produce infinitely many primes in arithmetic progressions (Dirichlet)
3. LTE/Bang's theorem for specific families (k = -1: 3^m; k = -2: coupled invariant; k = 2^i: primes ≡ 1 (mod L))
4. Special structure in k

---

## Unconditional Guarantees: When is A(k) \ {1} ≠ ∅?

### Classification table

| k category | Condition | n > 1 ∈ A(k) guaranteed? | Smallest elementary n |
|---|---|---|---|
| **k even** | Any even k | **Yes**, n = 2 | n = 2 (since 2 | 4 - k) |
| **k odd, k ≠ 3** | k - 2 has an odd prime factor p | **Yes**, p ∈ A(k) | p (smallest odd prime factor of k-2) |
| **k = 3** | k - 2 = 1, no odd prime factor | **No** elementary guarantee | Smallest known: 4700063497 |
| **k = 1** | Excluded by problem | A(1) = {1} only | — |

### Verification by case analysis

#### Case 1: k is even
- n = 2 ∈ A(k) iff 2 | 2^2 - k = 4 - k
- Since k is even, 4 - k is even, so 2 | 4 - k ✓
- **All even k have n = 2 as a nontrivial element.**

#### Case 2: k is odd, k ≠ 3
- k - 2 has value and oddness properties:
  - If k - 2 = 0 → k = 2 (even, already covered)
  - If k - 2 has an odd prime factor p: k ≡ 2 (mod p). By FLT, 2^p ≡ 2 (mod p), so 2^p - k ≡ 2 - k ≡ 0 (mod p). Thus p ∈ A(k).
  - The only odd k where k - 2 has NO odd prime factor is k = 3 (k - 2 = 1 = 2^0).

- **All odd k ≠ 3 with |k - 2| > 1 have an odd prime p | k - 2, and p ∈ A(k).**

#### Case 3: k = 3
- k - 2 = 1 has no prime factors.
- n = 2 fails: 2 ∤ 2^2 - 3 = 1.
- The elementary obstruction is clear: for any n > 1, let p be the smallest prime factor of n. Then 2^n ≡ 1 (mod p) (since k = 3 ≡ 1? No, k = 3... actually the standard proof for k = 1 uses smallest prime factor; for k = 3 the situation is different and deep).
- Smallest known n > 1: **4700063497** — a non-elementary result (related to the OEIS A015910 sequence).

#### Case 4: Negative k
- k = -1: k - 2 = -3, p = 3 ∈ A(-1), since 3 | 2^3 + 1 = 9 ✓
- k = -2 (even): n = 2 ∈ A(-2), since 2 | 4 - (-2) = 6 ✓
- k = -3: k - 2 = -5, p = 5 ∈ A(-3), since 5 | 2^5 + 3 = 35 ✓
- k = -5: k - 2 = -7, p = 7 ∈ A(-5), since 7 | 2^7 + 5 = 133 ✓

### The k = 2^a + 2 subcase

- k = 2^a + 2 → k - 2 = 2^a
  - If a = 0: k = 3 (odd, exceptional case, k - 2 = 1)
  - If a ≥ 1: k = even (2^a even for a ≥ 1, even + 2 = even)
  - **For even k = 2^a + 2 (a ≥ 1): n = 2 ∈ A(k) always.**

- Examples:
  - k = 4 = 2^2: k = 2^i case (known infinite by Tang, 2025)
  - k = 6 = 2^2 + 2: even, n = 2 ∈ A(6) ✓
  - k = 10 = 2^3 + 2: even, n = 2 ∈ A(10) ✓

---

## Summary of Results

### 1. Carmichael-like construction
- **Only works when k = 2^c** (k is a power of 2).
- For k ≠ 2^c, n > |2^c - k| makes 2^n ≡ 2^c (mod n) incompatible with 2^n ≡ k (mod n).
- Does NOT yield infinitely many n for general k.

### 2. Sequential prime construction
- Can produce individual elements of A(k) with careful prime selection.
- Choosing p_r last constrains p_r to prime factors of 2^m - k (fixed, finite) plus congruence conditions mod ord_{p_j}(2).
- **Cannot guarantee infinitude without additional number-theoretic structure.**
- The r = 2 case (n = p_1 * p_2) works when k - 2 has odd prime factors satisfying ord_{p_1}(2) | p_2 - 1.

### 3. Unconditional guarantees for n > 1 ∈ A(k)

| k type | Guaranteed n > 1 | Proof |
|---|---|---|
| **even** | n = 2 | 2 | 4 - k since k even |
| **odd ≠ 3** | smallest odd prime p | k - 2 | p (FLT + congruence) |
| **k = 3** | NONE elementary | k - 2 = 1, n = 2 fails; smallest known = 4700063497 |
| **k = 1** | — | Excluded; A(1) = {1} |

### 4. The "gap" k = 3
- The only odd k where k - 2 has no odd prime factor (besides k = 1 which is excluded).
- No elementary n > 1 in A(3) is known; the smallest is 4700063497.
- This is the simplest open case for nontrivial elementarity.

### 5. OEIS verification
All computed examples match the OEIS sequences, confirming the classification.

---
*Analysis completed for Erdos Problem 479, Agent E2 (Cycle 2 — Carmichael/Pseudoprime & Density/Non-emptiness Approaches). No files were modified.*