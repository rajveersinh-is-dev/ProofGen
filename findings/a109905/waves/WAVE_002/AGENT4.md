# AGENT4.md — Wave 2, Agent 4 (Project A109905)

Structured families and divisor rigidity. **Status: OPEN.** Nothing
below proves Erdős 479; the known-zero list {1,6,30,54} is treated as
data, not re-proved.

Conventions: n ≥ 1, k ≥ 1, and

    P_n(k) := k·n − k² + 1      (P_n(1)=n, P_n(2)=2n−3, P_n(3)=3n−8).

Symmetry: P_n(k) = P_n(n−k). Only 1 ≤ k ≤ n/2 is considered. Two
elementary identities are used throughout:

    P_n(k) = k(n−k) + 1,
    P_n(k2) − P_n(k1) = (k2−k1)(n−k1−k2).                       (★)

Identities marked "ring" are polynomial identities provable by `ring`;
numerical tables were checked by exact-integer computation.

---

## 1. The structured family n = 2·3^b

### 1.1 Reduction to k ≡ 0 (mod 6)

Let n = 2·3^b. If k is odd then n−k is odd, k(n−k) is odd, so P_n(k)
is even and > 2: composite. If k is even but 3 ∤ k, then k² ≡ 1
(mod 3) and P_n(k) ≡ 1 − k² ≡ 0 (mod 3), and P_n(k) > 3: composite.
Hence only 6 | k can survive the primes 2 and 3.

### 1.2 Reduced polynomial

Write n = 6m with m = 3^{b−1} (odd) and k = 6j. Since
P_n(6j) = 6j(6m−6j) + 1:

    P_{2·3^b}(6j) = 36·j·(3^{b−1} − j) + 1,                       (1)

and completing the square (36j(m−j) = 9m² − 9(m−2j)²):

    P_{2·3^b}(6j) = 3^{2b} + 1 − 9·(3^{b−1} − 2j)².                (2)

Both hold for all b ≥ 1 and all j ∈ ℤ (ring). Parity: 3^{b−1}−2j is
odd, its square ≡ 1 (mod 8), so P ≡ 3^{2b} ≡ 1 (mod 8); also
P ≡ 1 (mod 36) by (1).

### 1.3 Range and survivor count

k = 6j ≤ n/2 = 3^b ⟺ j ≤ 3^{b−1}/2, and 3^{b−1} is odd, so

    j = 1, …, (3^{b−1} − 1)/2,    count (3^{b−1} − 1)/2.

(b=1 → 0; b=2 → 1, n=18; b=3 → 4, n=54.) For j = 1:

    P_{2·3^b}(6) = 4·3^{b+1} − 35     (b=3: 289 = 17²).

### 1.4 Periodic Legendre rules

Let q be an odd prime, q ≠ 3, A := 3^{2b} + 1 = 9^b + 1. As j runs over
F_q, t := 3^{b−1} − 2j runs over all of F_q (2 is invertible), so by
(2) the values P_n(6j) mod q are exactly {A − 9t² : t ∈ F_q}. Hence

    q | P_n(6j) for some j  ⟺  χ_q(A) ≠ −1,   h_q(b) = 1 + χ_q(A)

classes of j mod q (χ_q(0)=0), i.e. 2 if A ≠ 0 is a square, 1 if q | A,
0 if A is a non-residue. Since A depends on b mod ord_q(9) =: d_q, h_q
is periodic in b with period dividing d_q. For q = 3: P ≡ 1; q = 2:
P odd; so h = 0.

Exact table (h for b ≡ r mod d_q), machine-verified:

| q  | d | r=0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|----|---|-----|---|---|---|---|---|---|---|
| 5  | 2 | 0   | 1 |   |   |   |   |   |   |   |
| 7  | 3 | 2   | 0 | 0 |   |   |   |   |   |   |
| 11 | 5 | 0   | 0 | 2 | 2 | 0 |   |   |   |   |
| 13 | 3 | 0   | 2 | 2 |   |   |   |   |   |   |
| 17 | 8 | 2   | 0 | 0 | 2 | 1 | 2 | 0 | 0 |   |
| 19 | 9 | 0   | 0 | 2 | 0 | 2 | 2 | 0 | 2 | 0 |

The two required cases: b odd → 9^b ≡ −1 mod 5 → A ≡ 0, so 5 hits
exactly 1 class (t ≡ 0). b even → 9^b ≡ 1 → A ≡ 2 mod 5, and 2 is a
non-residue (squares 1, 4), so 5 hits 0 classes. Further hand checks:
q=7 (9≡2, order 3): b≡0 → A≡2=3², 2 classes; b≡1 → 3, 0; b≡2 → 5, 0.
q=13 (9³≡1): b≡1 → A≡10=6², 2; b≡2 → 4, 2; b≡0 → 2, 0. q=17
(9⁴≡−1): b≡4 → A≡0, 1 class.

---

## 2. Simultaneous small-k constraints

Let C_c(n) denote: P_n(k) = k·n − (k²−1) is composite for k = 1,…,c
(k=1: n; k=2: 2n−3; k=3: 3n−8; …).

### 2.1 Exact CRT feasibility for fixed c

Pick distinct primes p_1,…,p_c with p_k > max(k, 3). Then p_k ∤ k, so

    p_k | k·n − (k²−1)  ⟺  n ≡ k − k^{−1}  (mod p_k).

Adding n ≡ 0 (mod 6) (the 6|n variant), the moduli 6, p_1,…,p_c are
pairwise coprime, so CRT gives a unique class

    n ≡ r_c  (mod M(c)),      M(c) := 6·∏_{k=1}^c p_k.

So C_c holds for every n ≡ r_c (mod M(c)): every fixed c is feasible,
with no compatibility obstruction. For 6|n write n = 6m, k = 6j:

    P_n(6j) = 36jm − (36j²−1) ≡ 0 (mod p_j)
    ⟺ m ≡ j − (36j)^{−1}   ⟺ n ≡ 6j − (6j)^{−1} (mod p_j),

the same shape with k replaced by 6j, plus n ≡ 0 (mod 6).

### 2.2 Modulus growth

With the smallest admissible primes, log M(c) = log 6 + Σ_{k≤c} log p_k
= Θ(c log c) (PNT), so M(c) = exp(Θ(c log c)). By CRT the density of n
satisfying C_c is exactly 1/M(c), and the count up to N is
N/M(c) + O(1) → ∞: every fixed c leaves infinitely many n.

### 2.3 Why no fixed c resolves all n

Lemma 2.1. Let S be a finite set of odd primes, M a multiple of
6·∏_{p∈S} p, n ≡ r (mod M), and for p ∈ S let h_p ∈ {0,1,2} be the
number of roots of x² − nx − 1 mod p. Then for every X ≥ 1 the number
of k ≤ X with p | P_n(k) for some p ∈ S equals

    X·(1 − ∏_{p∈S}(1 − h_p/p)) + O(M).

Proof. p | P_n(k) ⟺ k² − nk − 1 ≡ 0 (mod p): at most two classes mod
p. Over p ∈ S these classes form a union of residue classes modulo
M' = ∏ p, whose exact density is 1 − ∏(1 − h_p/p) by CRT; counting
k ≤ X gives the asymptotic. ∎

Every p ∈ S is ≥ 5, so h_p ≤ 2 < p and the complement density
∏(1 − h_p/p) is strictly positive. With X = n/2, for n ≫ M there is an
uncovered k with c < k ≤ n/2: the CRT system never forces all k ≤ n/2,
because the number of conditions grows with n while c is fixed and each
prime covers only h_p/p of the k's.

Concrete independent witness (without the CRT class): for k = c+1 and
any prime p ≡ 1 (mod k), p ≥ k²+1 (Dirichlet), n := k + (p−1)/k
satisfies k ≤ n/2 and P_n(k) = p. Whether the remaining P_n(k) are
composite is not implied by the system; that some uncovered value is
prime infinitely often is Schinzel/Dickson-type and open. Heuristically
the uncovered set has positive density, so the route is expected to
fail for fixed c. (Proved: §2.1–2.2, Lemma 2.1, the witness. Not
proved: failure of the route.)

---

## 3. Corrected S-unit/gcd formulation and coprimality

### 3.1 The correction

For a finite prime set Q with squarefree product Q̃ = ∏_{q∈Q} q:

    n covered by Q  :=  ∀ k ≤ n/2, ∃ q ∈ Q: q | P_n(k)
                    ⟺  ∀ k ≤ n/2, gcd(P_n(k), Q̃) > 1.

This is NOT "P_n(k) is Q-smooth" (all prime factors in Q). Smoothness is
strictly stronger: e.g. P_30(12) = 12·18+1 = 217 = 7·31 has a small
factor but a large cofactor. The S-unit argument (3.4) applies only to
smoothness, so applying it to coverings is exactly the error corrected
here.

### 3.2 Pairwise coprimality theorem

Theorem A. Let p be prime, 1 ≤ k1 < k2 ≤ n/2, p | P_n(k1) and
p | P_n(k2). Then p | (k2−k1)(n−k1−k2). Proof: p divides
P_n(k2) − P_n(k1) = (k2−k1)(n−k1−k2) by (★). ∎

Corollary B (p ≥ n). No two values share p: 0 < k2−k1 < n ≤ p and
0 < n−k1−k2 ≤ n−3 < n ≤ p (as k1+k2 ≤ n−1), so p divides neither
factor. Hence all P_n(k), k ≤ n/2, are pairwise coprime at p: at most
one is divisible by p.

Corollary C (p > n/2). If p divides two values then p | n−k1−k2 and
0 < n−k1−k2 < 2p, so n−k1−k2 = p, i.e. k1+k2 = n−p. Hence at most one
pair shares p, the pair summing to n−p (three values would force all
pair sums equal to n−p: contradiction).

### 3.3 Exact divisor-multiplicity bound

p | P_n(k) ⟺ k is a root of x² − nx − 1 mod p; there are at most two
roots, paired as {k, n−k mod p}. Hence for every prime p

    #{k ≤ n/2 : p | P_n(k)} ≤ 2(⌊n/(2p)⌋ + 1) = n/p + O(1),

with ≤ 1 for p ≥ n (Cor. B) and ≤ 2 for p > n/2, the two values then
summing to n−p (Cor. C).

Consequence (necessary condition). If Q covers all k ≤ n/2 and
e_q := #{k ≤ n/2 : q | P_n(k)} ≤ n/q + 2, then each k contributes at
least one divisor from Q, so n/2 ≤ Σ_{q∈Q} e_q ≤ n·Σ_{q∈Q} 1/q + 2|Q|:

    Σ_{q∈Q} 1/q ≥ 1/2 − 4|Q|/n.

Any covering family must have reciprocal sum at least 1/2 asymptotically.

### 3.4 S-unit bound (smoothness only)

If all P_n(k), k ≤ n/2, are Q-smooth, then with
v_q(P_n(k)) ≤ log_q(n²/4) ≤ 2 log n:

    log ∏_k P_n(k) ≤ Σ_q (n/q + 2)·2 log n = 2n log n·Σ_{q∈Q} 1/q + O(log n),

while ∏_k P_n(k) ≥ ∏_k k(n−k) ≥ ((n/2)!)² gives log ≥ n log n − O(n).
Contradiction for large n whenever 2·Σ_{q∈Q} 1/q < 1, i.e.
Σ_{q∈Q} 1/q < 1/2. So for such Q only finitely many n have all
P_n(k) Q-smooth. The threshold matches 3.3, but smoothness is strictly
stronger than covering, so coverings are not excluded (honest gap).

---

## 4. Lean-ready statements and honest status

Shapes only (no `lake build` was run in this wave):

```lean
def P (n k : ℤ) : ℤ := k * n - k ^ 2 + 1

theorem P_symm (n k : ℤ) : P n k = P n (n - k) := by ring

theorem family_eq (b j : ℕ) (hb : 1 ≤ b) :
    P (2 * 3 ^ b) (6 * j) = 36 * j * (3 ^ (b - 1) - j) + 1 := by
  sorry -- ring over ℤ after casting; ℕ-subtraction needs j ≤ 3^(b-1)

theorem family_square (b j : ℕ) (hb : 1 ≤ b) (hj : 2 * j ≤ 3 ^ (b - 1)) :
    P (2 * 3 ^ b) (6 * j) = 3 ^ (2 * b) + 1 - 9 * (3 ^ (b - 1) - 2 * j) ^ 2 := by
  sorry

theorem shared_prime (n k₁ k₂ : ℤ) (p : ℕ) [Fact p.Prime]
    (h1 : 1 ≤ k₁) (h12 : k₁ < k₂) (h2 : k₂ ≤ n / 2)
    (hd₁ : (p : ℤ) ∣ P n k₁) (hd₂ : (p : ℤ) ∣ P n k₂) :
    (p : ℤ) ∣ (k₂ - k₁) * (n - k₁ - k₂) := by
  have h : P n k₂ - P n k₁ = (k₂ - k₁) * (n - k₁ - k₂) := by ring
  exact h ▸ dvd_sub hd₂ hd₁

theorem no_shared_prime_ge (n k₁ k₂ : ℤ) (p : ℕ) [Fact p.Prime]
    (h1 : 1 ≤ k₁) (h12 : k₁ < k₂) (h2 : k₂ ≤ n / 2) (hn : n ≤ p)
    (hd₁ : (p : ℤ) ∣ P n k₁) (hd₂ : (p : ℤ) ∣ P n k₂) : False := by
  sorry -- from shared_prime, p | one positive factor < p
```

Honest status.
- Paper-level proofs: §1.1–1.4 (identities, survivor count, Legendre
  rule and table), §2.1–2.2 (CRT feasibility, M(c) = exp Θ(c log c)),
  Lemma 2.1, §3.2 (Theorem A, Corollaries B and C), §3.3 (multiplicity
  bound, Σ 1/q ≥ 1/2), §3.4 (S-unit bound for smoothness).
- Machine-checked: only the numeric tables (exact integers); nothing
  is Lean-compiled yet, and the file above contains `sorry`s by
  design and is not part of any build.
- Open / unproved: existence of a covering for unbounded n, prime
  values of P_n(k) on uncovered k (Schinzel/Dickson), Erdős 479.

**Three-line summary.**
1. For n = 2·3^b only k = 6j survives 2 and 3, with
   P = 36j(3^{b−1}−j)+1 = 3^{2b}+1−9(3^{b−1}−2j)², (3^{b−1}−1)/2 values
   of j, and q hits 1+χ_q(9^b+1) classes mod q (5: one class for b odd,
   none for b even; 7, 11, 13, 17, 19 tabulated).
2. The system n, 2n−3, …, cn−(c²−1) composite is CRT-feasible with
   modulus M(c) = exp Θ(c log c), but no fixed c covers all k ≤ n/2
   (Lemma 2.1: the uncovered k's have positive density).
3. The right divisor condition is gcd(P_n(k), M) > 1, not smoothness;
   shared primes of two values divide (k2−k1)(n−k1−k2), hence lie
   below n, and a covering needs Σ_{q∈Q} 1/q ≥ 1/2. Erdős 479 remains
   open.
