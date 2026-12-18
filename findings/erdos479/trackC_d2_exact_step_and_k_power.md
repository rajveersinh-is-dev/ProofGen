# Track C addendum: the exact `d = 2` step, the correct power of `k`, and the prime-chain obstruction

Scope: `A(k) = {n > 0 : n ∣ 2^n − k}` with `k ∉ {−1, 0, 1}`, `n ∈ A(k)`, `m = oddPart n`,
`h_p = ord_p(2) = orderOf (2 : ZMod p)` for an odd prime `p ∣ m`, `e_p = v_p(n)`, and
`C ≥ 1` fixed.  This note answers the three focused questions:

1. where exactly `d = 2` lets a square-chain link through, whereas `d = 1` does not;
2. which power of `k` really is `1` modulo `p_{i+1}` (the exponent is **not** `C`);
3. what can be proved for fixed `k` and what is the explicit obstruction.

It complements [trackC_higher_order_monomial_chains.md](trackC_higher_order_monomial_chains.md)
without repeating its contents.  Formal references are to
`ProofGen/Erdos479/HigherOrderMonomialChains.lean`,
`ProofGen/Erdos479/Phase6MonomialAndAlignment.lean`,
`ProofGen/Erdos479/Phase7MonomialAndAlignment.lean`,
`ProofGen/Erdos479/OrderLiftingAndShift.lean` and
`ProofGen/Erdos479/CyclotomicObstructions.lean`.

---

## 0. Standing facts

For `p` an odd prime divisor of `n ∈ A(k)`, put `h_p = ord_p(2)` and `r_p = ord_p(k)`.  Then

```
2^n ≡ k (mod p)                              (membership, p ∣ n)
h_p ∣ p − 1                                  (Fermat)
r_p = h_p / gcd(h_p, n)                       (`orderOf_k_prime_eq_index`)
```

Since `p ∤ h_p`, the `p`-part of `n` is invisible to `gcd(h_p, n)`: for `n = p^e s`, `p ∤ s`,

```
r_p = h_p / gcd(h_p, s).                       (0.1)
```

This small observation is used repeatedly below.  Also note what *can* and cannot be
removed from an exponent: since `x^p ≡ x (mod p)` for every `x`, a factor `p` can be
deleted from an exponent (Prop. 2.2).  But a prime `q ≠ p` with `q ∣ p − 1` cannot be
deleted: `x^q ≡ 1 (mod p)` has the nontrivial solutions of order `q`.  Chain primes
satisfy exactly `q ∣ p − 1`.

---

## 1. The exact step where `d = 2` differs from `d = 1`

### 1.1 Valuation triangularity

**Proposition 1.1** (formalized: `factorization_orderOf_two_prime_le_of_dvd_mul_pow`).
If `p ∈ (oddPart n).primeFactors` and `h_p ∣ C n^d`, then for every prime `q`

```
v_q(h_p) ≤ v_q(C) + d · v_q(n).                (1.1)
```

**Proof.** `h_p ∣ ord_{oddPart n}(2)` and `ord_{oddPart n}(2) ∣ C n^d`, so `h_p ∣ C n^d`.
Take valuations.  ∎

A chain link `p_i → p_{i+1}` is a square link `p_i^2 ∣ h_{p_{i+1}}` with `v_{p_i}(n) = 1`.
Thus `v_{p_i}(h_{p_{i+1}}) ≥ 2`, and (1.1) at `q = p_i` reads

```
2 ≤ v_{p_i}(C) + d.                            (1.2)
```

* `d = 1`: (1.2) forces `v_{p_i}(C) ≥ 1`, i.e. `p_i ∣ C`, for a square link to exist at all.
  Moreover no *excess* edge can exist for `d = 1`: the edge inequality
  `v_{p_i}(h_{p_{i+1}}) > v_{p_i}(C) + v_{p_i}(n)` is incompatible with (1.1), so
  `ExcessChainBound C n 1` holds vacuously.
* `d = 2`: (1.2) is `2 ≤ v_{p_i}(C) + 2`, which holds **even when `p_i ∤ C`**.
  `n^2` supplies the second copy of `p_i` (once from `n`, once from the square).

### 1.2 The `d = 2` link is exactly saturated

**Proposition 1.2.** Let `n ∈ A(k)`, `p_i → p_{i+1}` be a square link (`v_{p_i}(n) = 1`,
`p_i^2 ∣ h_{p_{i+1}}`) and `h_{p_{i+1}} ∣ C n^2`.  Then

```
v_{p_i}(h_{p_{i+1}}) = v_{p_i}(C) + 2,   and   v_{p_i}(r_{p_{i+1}}) = v_{p_i}(C) + 1.
```

In particular, if `p_i ∤ C`, then `v_{p_i}(h_{p_{i+1}}) = 2` and `v_{p_i}(r_{p_{i+1}}) = 1`.

**Proof.** Prop. 1.1 gives `≤ v_{p_i}(C) + 2`; the link gives `≥ 2 > v_{p_i}(C) + 1` when
`v_{p_i}(n) = 1` and `v_{p_i}(C) = 0`, and `≥ v_{p_i}(C)+2` in general (the edge condition is
`v_{p_i}(C) + v_{p_i}(n) < v_{p_i}(h_{p_{i+1}})`).  Then
`v_{p_i}(r_{p_{i+1}}) = v_{p_i}(h) − min(v_{p_i}(h), 1) = v_{p_i}(h) − 1`.  ∎

### 1.3 The index defect: the exact failure of the `d = 1` proof

**Proposition 1.3** (formalized: `div_gcd_dvd_of_dvd_mul_pow`, `index_dvd_mul_n_of_dvd_mul_pow_two`).
If `a ∣ C n^d` and `d ≥ 1`, then `a / gcd(a, n) ∣ C n^{d−1}`.  Hence

```
d = 1 : r_p ∣ C            (fixed bound, independent of n)
d = 2 : r_p ∣ C n          (grows with n).                  (1.3)
```

The `d = 1` proof ([OrderLiftingAndShift.lean, `finite_mem_A_of_forall_prime_orderOf_two_dvd_mul_n`])
then finishes by the mechanism

**`prime_dvd_k_pow_sub_one_of_index_dvd`**: if `r_p ∣ B` for a fixed `B`, then `p ∣ k^B − 1`,

so every odd prime of `n` lies in the fixed finite support of `k^B − 1`; after that the
prime-power exponent cap bounds `n`.  For `d = 2`, (1.3) gives only `r_p ∣ C n`, so the
support is **not** fixed: `B = C n` depends on `n`.  This single line is the exact step:
the `d = 1` proof needs the index to be bounded by a constant, and `d = 2` gives it
bounded only by `C` times `n` itself.

Equivalently, in the `ExcessChain` language: an excess edge `q → p` is defined by
`v_q(C) + v_q(n) < v_q(h_p)`.  At `v_q(n) = 1` this is `v_q(h_p) ≥ v_q(C) + 2`.  For `d = 1`
this is impossible outright, since (1.1) gives `v_q(h_p) ≤ v_q(C) + 1`; for `d = 2` it is
exactly the saturation allowed by Prop. 1.2.  This is why `ExcessChainBound` (bounded
excess height) is precisely the extra hypothesis needed by
`finite_mem_A_of_orderOf_two_dvd_mul_pow_of_excessChainBound_le`.

---

## 2. Which power of `k` is `1` modulo `p_{i+1}`?

### 2.1 The correct derivation

**Proposition 2.1.** Let `p` be an odd prime with `p ∣ n ∈ A(k)` and `h_p ∣ C n^2`.  Then

```
k^{C n} ≡ 1 (mod p).                           (2.1)
```

**Proof.** `p ∣ n` gives `2^n ≡ k (mod p)`.  Also `h_p ∣ C n^2` gives `2^{C n^2} ≡ 1 (mod p)`.
Now `(2^n)^{C n} = 2^{C n^2}`, hence `k^{C n} ≡ 1 (mod p)`.  ∎

Note that the hypothesis is used at `p = p_{i+1}` itself: the proof needs
`2^n ≡ k (mod p_{i+1})`, which holds because `p_{i+1} ∣ n ∈ A(k)`.  The congruence
`2^n ≡ k (mod p_i)` alone says nothing modulo `p_{i+1}`.

**Proposition 2.2** (sharpening).  With `n = p^e s`, `p ∤ s`,

```
k^{C s} ≡ 1 (mod p),   i.e.   r_p = ord_p(k) ∣ C s = C n / p^e,
and r_p ∣ p − 1,  hence   r_p ∣ gcd(C n / p^e, p − 1).       (2.2)
```

**Proof.** In (2.1), `(k^{C s})^{p^e} ≡ k^{C s} (mod p)` because `x^{p^e} ≡ x (mod p)`
(iterated Frobenius), and `k^{C n} = (k^{C s})^{p^e} ≡ 1`.  The rest is (0.1) and
`r_p ∣ p − 1`.  ∎

So the exact set of exponents is `{E : r_p ∣ E}`: the powers of `k` that are `1` modulo `p`
are exactly the multiples of `r_p`.  The smallest exponent the data determines is `C n/p^e`
(and the smallest *uniform-in-n* one is not determined at all).

### 2.2 The exponent cannot be reduced to `C`

The tempting step `k^C ≡ 1 (mod p)` is **false**.  The correct exponent for `d = 2` is
`C n` (or `C n/p^e`), and the extra factor `n` is exactly the product of the chain primes,
so it cannot be cancelled.

**Counterexample** (fully verified, and partly formalized in `HigherOrderMonomialChains.lean`):

```
k = 65, n = 57 = 3 · 19 ∈ A(65), p = 19, C = 2.
h_19 = ord_19(2) = 18 = 2 · 3^2      (so 3^2 ∣ h_19)
r_19 = ord_19(65) = 6 = 18 / gcd(18, 57) = 2 · 3
h_19 ∣ C n^2 = 2 · 57^2 = 6498      (18 ∣ 6498)
65^2  ≡ 7  (mod 19)   ≠ 1
65^{2·57} ≡ 65^6 ≡ 1 (mod 19)
65^{2·57/19} = 65^6 ≡ 1 (mod 19).
```

Thus `k^C ≢ 1` even though `k^{C n} ≡ 1` and `k^{C n/p} ≡ 1`.  The index `r_19 = 6`
contains the chain predecessor `3` and the unavoidable `2`, and `C n/p = 6` has exactly
the same value.

In the length-3 chain instance of §4 the same phenomenon is stronger: at
`p_3 = 69171211`, `r_{p_3} = 114 = 2 · 3 · 19`, and `k^2 ≢ 1 (mod p_3)`.

### 2.3 No fixed exponent from the chain data

In the explicit construction of §4, `p_1 = 3` and `h_{p_j} = 2 ∏_{i<j} p_i^2`; since
`n = ∏ p_i` is squarefree,

```
r_{p_j} = ord_{p_j}(k) = 2 ∏_{i<j} p_i.        (2.3)
```

Hence `k^E ≡ 1 (mod p_j)` iff `2 ∏_{i<j} p_i ∣ E`.  The minimal exponent at the `j`-th
chain element is the product of all previous chain primes (times 2); it is not bounded
by any function of `C` alone.  This is the precise sense in which the chain cannot be
"closed" by a fixed power of `k`.

---

## 3. A strong restriction that *is* provable: double-exponential chain growth

**Proposition 3.1.** If `q → p` is an excess edge (in particular `q, p` odd,
`q ∈ (oddPart n).primeFactors`, `v_q(n) ≥ 1`, `v_q(h_p) > v_q(C) + v_q(n)`), then

```
q^{v_q(C) + v_q(n) + 1} ∣ h_p ∣ p − 1,   hence   p ≥ 1 + q^{v_q(C) + v_q(n) + 1} ≥ 1 + q^2.   (3.1)
```

**Proof.** The edge gives `v_q(h_p) ≥ v_q(C) + v_q(n) + 1 ≥ 2`.  Since `h_p ∣ p − 1`,
`q^{v_q(h_p)} ∣ p − 1`.  ∎

For a chain `p_1 → p_2 → … → p_r` this yields `p_{i+1} ≥ p_i^2 + 1` and, by induction,

```
p_i ≥ 3^{2^{i−1}},   hence   3^{2^{r−1}} ≤ p_r ∣ n   and   r ≤ 1 + log_2 log_3 n.   (3.2)
```

So every excess chain in `A(k)` has length `O(log log n)`.  This is stronger than the
Phase 7 bound `l.length ≤ ω(X(n)) + 1` in terms of size (Phase 7 gives only `O(log n)`),
and it uses only `p_i^2 ∣ h_{p_{i+1}} ∣ p_{i+1} − 1`, not `d = 2`.

Under the `d = 2` saturation of Prop. 1.2 the growth is even more rigid in valuation form:
each link satisfies `v_{p_i}(h_{p_{i+1}}) = v_{p_i}(C) + 2` and
`v_{p_i}(r_{p_{i+1}}) = v_{p_i}(C) + 1`.

The restriction does **not** give finiteness: it only says that a long chain forces `n` to
be doubly exponentially large, which is consistent with `n ∈ A(k)`.

---

## 4. The explicit prime-chain obstruction

### 4.1 Zsigmondy recursion

Fix `r ≥ 2`.

1. `p_1 := 3`, `n_1 := 3`.
2. Given distinct primes `p_1 < … < p_i`, set
   ```
   M_i := 2 ∏_{j≤i} p_j^2   ( ≥ 18,  ≠ 6).
   ```
   By Zsigmondy/Bang there is a primitive prime divisor `p_{i+1}` of `2^{M_i} − 1`:
   `ord_{p_{i+1}}(2) = M_i`.  Then `p_{i+1} ≡ 1 (mod M_i)`, so `p_{i+1}` is new and larger
   than every `p_j`.
3. Set `n_i := ∏_{j≤i} p_j`.

**Invariant.** `h_{p_j} = 2 ∏_{i<j} p_i^2` for `j ≥ 2` (and `h_{p_1} = 2`), so
`h_{p_j} ∣ 2 n_r^2` for every `j`, i.e.

```
ord_{oddPart n_r}(2) = lcm_j h_{p_j} = 2 ∏_{j<r} p_j^2 ∣ 2 n_r^2       (d = 2, C = 2);
v_{p_j}(h_{p_{i+1}}) = 2 > v_{p_j}(n_r) = 1                          (full square chain).
```

**CRT for `k`.**  Choose `k` with `k ≡ 2^{n_r} (mod p_j)` for all `j` (the `p_j` are
pairwise coprime; add a multiple of `∏ p_j` to avoid `k ∈ {−1, 0, 1}`).  Then
`p_j ∣ 2^{n_r} − k` for every `j`, and since `n_r` is squarefree, `n_r ∣ 2^{n_r} − k`,
i.e. `n_r ∈ A(k)`.

Therefore, for every `r` there are `n_r` and `k_r` with

```
n_r ∈ A(k_r),   ω_o(n_r) = r,   ord_{oddPart n_r}(2) ∣ 2 n_r^2,
and a full chain p_1 < … < p_r with v_{p_i}(n_r) = 1 and p_i^2 ∣ ord_{p_{i+1}}(2).
```

This is an obstruction to any argument that uses only the order/valuation conditions
plus `A(k)` membership: all of them hold simultaneously for arbitrary length.  What
varies is `k`.

### 4.2 Explicit length-3 instance (re-verified numerically)

```
p = (3, 19, 69171211),  all prime
h = (2, 18, 6498),     6498 = 2·3^2·19^2,  18 = 2·3^2
n = 3·19·69171211 = 3942759027
lcm(h) = 6498 ∣ 2 n^2
r_p = (2, 6, 114),     114 = 2·3·19
k = 278938571  satisfies 2^n ≡ k (mod p) for all three primes, hence n ∈ A(k).
```

At `p_3`: `k^2 ≡ 43366799 ≢ 1`, while `k^{2n} ≡ 1 (mod p_3)`.

### 4.3 What the obstruction shows and does not show

* It shows: squarefreeness, `v_{p_i}(n) = 1`, `p_i^2 ∣ h_{p_{i+1}}`, valuation
  triangularity at `d = 2`, `r_p ∣ C n`, and `n ∈ A(k)` are jointly satisfiable for
  arbitrary chain length (with `k` depending on the chain).
* It does not give a counterexample for a fixed `k`: it does not show that one fixed
  `k` admits infinitely many such `n`.
* It shows that any finiteness proof for fixed `k` must use **fixed-`k` coherence across
  unboundedly many steps**, beyond the per-step order data.  In the construction the
  required exponent `2 p_1 … p_{j−1}` at the `j`-th prime grows with the chain, so there
  is no fixed power of `k` to appeal to.

---

## 5. Fixed `k`: honest status and what a proof would need

**Status: OPEN.**  For fixed `k ∉ {−1, 0, 1}` and fixed `C`, whether

```
{n ∈ A(k) : ord_{oddPart n}(2) ∣ C n^2}
```

is finite is not known.  Facts:

1. If this set is infinite for some `k`, then `A(k)` is infinite (it is a subset), so
   this would **prove** Erdős 479 for that `k`.  No such fixed-`k` monomial family is
   known; the constructions of §4 all use `k` depending on `r`.
2. By `finite_mem_A_of_orderOf_two_dvd_mul_pow_of_excessChainBound_le`, an infinite
   `d = 2` locus must have **unbounded excess-chain height**.  So the fixed-`k`
   question is exactly: can excess height be unbounded inside the `d = 2` locus?
3. Conversely, `A(k)` infinite does **not** force the `d = 2` locus to be infinite:
   Phase 6 gives only `X(n) → ∞` along an infinite `A(k)`, and unbounded `X(n)` does not
   force `ω(gcd(X(n), n))` or the excess height to be unbounded.
4. No elementary order-theoretic argument can decide it: §4 realizes every per-step
   condition for every length, and §3 shows the only unconditional size restriction is
   the double-exponential growth of the chain.

**What a fixed-`k` proof would need.**  A mechanism that couples the same `k` across
unboundedly many links: simultaneously

```
k ≡ 2^n (mod p_i),     n ≡ 0 (mod p_i),     n ∣ 2^n − k,
```

with `p_i^2 ∣ ord_{p_i}(2)` for all `i`.  The first two are CRT conditions whose
compatibility is exactly `p_i ∣ ord_{p_{i+1}}(k)`; the third is the original
"no extra prime / full divisor" condition of Erdős 479.  In other words, ruling out
`d = 2` for fixed `k` would require a new theorem about the arithmetic of
`2^n − k`, not a refinement of the valuation bookkeeping; and constructing an infinite
`d = 2` family would solve the conjecture for that `k`.

---

## 6. Relation to the formalized statements

| Mathematical fact | Lean declaration | File |
|---|---|---|
| `v_q(h_p) ≤ v_q(C) + d v_q(n)` | `factorization_orderOf_two_prime_le_of_dvd_mul_pow` | `HigherOrderMonomialChains.lean` |
| `a ∣ C n^d ⇒ a/gcd(a,n) ∣ C n^{d−1}` | `div_gcd_dvd_of_dvd_mul_pow` | `HigherOrderMonomialChains.lean` |
| `d = 2` index bound `r_p ∣ C n` | `index_dvd_mul_n_of_dvd_mul_pow_two` | `HigherOrderMonomialChains.lean` |
| `r_p = ord_p(k)` | `orderOf_k_prime_eq_index` | `HigherOrderMonomialChains.lean` |
| bounded index ⇒ `p ∣ k^B − 1` | `prime_dvd_k_pow_sub_one_of_index_dvd` | `HigherOrderMonomialChains.lean` |
| `q^2 ∣ h_p ∧ v_q(n)=1 ⇒ q ∣ r_p` | `prime_dvd_orderOf_k_prime_of_sq_dvd` | `HigherOrderMonomialChains.lean` |
| finiteness under bounded index / excess | `finite_mem_A_of_forall_prime_index_dvd`, `finite_mem_A_of_sq_mul_pow_two_and_bounded_index`, `finite_mem_A_of_sq_mul_pow_two_of_bounded_excess` | `HigherOrderMonomialChains.lean` |
| finiteness for all `d` under `ExcessChainBound` | `finite_mem_A_of_orderOf_two_dvd_mul_pow_of_excessChainBound_le` | `Phase6MonomialAndAlignment.lean` |
| `d = 1` finiteness (`p ∣ k^C − 1`) | `finite_mem_A_of_forall_prime_orderOf_two_dvd_mul_n` | `OrderLiftingAndShift.lean` |
| chain primes divide `X(n)`; `3^{len−1} ≤ X` | `excessEdge_lt_and_dvd_outsideOrderIndex`, `excessChain_length_bound_of_mem_A` | `Phase7MonomialAndAlignment.lean` |

The growth bound `q^2 ∣ p − 1` of Prop. 3.1 and the chain-length bound (3.2) are proved
here but not yet formalized; they are immediate from
`ExcessEdge` plus `ZMod.orderOf_dvd_card_sub_one`.

---

## 7. Verification log

* `57 ∈ A(65)`, `ord_19(2) = 18 = 2·3^2`, `ord_19(65) = 6 = 2·3`,
  `65^2 ≡ 7 (mod 19)`, `65^6 ≡ 1 (mod 19)`: exact Python integer arithmetic.
* Length-3 instance: primality by trial division, `ord_{69171211}(2) = 6498`,
  `2^n ≡ k` modulo each of `3, 19, 69171211`, `lcm(h) = 6498 ∣ 2n^2`,
  `r_p = (2, 6, 114)`, `k^2 ≢ 1 (mod 69171211)`, `k^{2n} ≡ 1`: exact Python integer
  arithmetic.
* The Zsigmondy step is an external theorem (not in Mathlib); the CRT and all arithmetic
  checks are elementary and were verified directly.
