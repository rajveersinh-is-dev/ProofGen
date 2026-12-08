# Phase 42 — Large-Tail Theory for `largeBadSetFour`

**Role:** S1 (Φ_d Tail Theorist) · **Date:** 2026-12-09 · **Scope:** theory only, no Lean edits.
**Ground truth:** `ProofGen/Erdos479/Phase41UB.lean:347-351` (`largeBadSetFour`) and
`:602-605` (`LargeTailHypFour`). Auxiliary computation:
`research/phase42/computational/verify_large_tail.py` (sanity check only, not part of any proof).

> **Verdict:** [LargeTailHypFour provable unconditionally for k∉{±1} by elementary divisor counting]

The Φ_d refinement is unnecessary: the crude bound ω(a^d−1) ≤ log₂|a^d−1| already gives
O_k(X/log²X) = o(π(X)) with a whole logarithmic factor to spare. The reverse direction
(k=±1 ⇒ LargeTail false) is a density statement about the largest prime factor of
(p−1)/2; it is given below as a sketch modulo the standard shifted-prime Dickman input,
which is genuinely deeper than the elementary direction. See §4.3 for the honest status split.

---

## 0. Notation and exact definitions

Throughout, `ln` is the natural logarithm (`Real.log` in Lean), `log₂` is base 2, and

- `Z(X) := √X · ln X` (the large-level threshold, a real number),
- `B(X) := √X / (2 ln X)`, `Y(X) := ⌊B(X)⌋₊` (floor, for X ≥ 3 so B(X) > 0),
- `t_p := (p−1)/2` (natural division; for odd prime p, 2·t_p = p−1 and t_p ≥ 1 for p ≥ 3),
- `ω(N)` := number of distinct prime divisors of a nonzero integer N (ω(±1) = 0),
- `ord_p(a)` := the least d ≥ 1 with a^d ≡ 1 (mod p), **undefined** if no such d exists
  (in particular if p | a). This is the mathematical order; Lean's `orderOf (a : ZMod p)`
  agrees with it when a ≢ 0 (mod p), and is 0 when p | a — the counting set below
  `1 ≤ ord_p(a)` excludes that case in either convention.

`largeBadSetFour k X` (Phase41UB:347-351) is the set of primes 3 ≤ p ≤ X for which there
exists a prime ℓ with

1. `(Real.sqrt X * Real.log X) < (ℓ : ℝ)`, i.e. ℓ > Z(X),
2. ℓ ∣ t_p,
3. `(4 : ZMod p)^(t_p/ℓ) = 1` **or** `(k : ZMod p)^(t_p/ℓ) = 1`,

where `t_p/ℓ` is natural division (exact, since ℓ ∣ t_p).

`LargeTailHypFour k` (Phase41UB:602-605) is:
∀ ε > 0, ∃ X₀, ∀ X ≥ X₀, |largeBadSetFour k X| ≤ ε · π(X),
with π(X) = `Nat.primeCounting X` (counting all primes ≤ X, including 2).

Define the small-order counting sets, for a ∈ ℤ,

```
S_a(X, Y) := { p prime, p ≤ X : 1 ≤ ord_p(a) ≤ Y }.
```

The whole proof is: **largeBadSetFour k X ⊆ S₄(X,Y) ∪ S_k(X,Y)** for Y = Y(X), and
|S_a(X,Y)| ≤ Σ_{d≤Y} ω(a^d − 1) ≪_a Y² = O_a(X/log²X) = o(π(X)).

---

## 1. Reduction to small order, with the threshold checked exactly

### Lemma 1 (inclusion)
Let X ≥ 3 and k ∈ ℤ. Then `largeBadSetFour k X ⊆ S₄(X, Y(X)) ∪ S_k(X, Y(X))`.

**Proof.** Let p ∈ largeBadSetFour k X with witness prime ℓ > Z(X), ℓ ∣ t_p, and exponent
e := t_p/ℓ (natural division, exact since ℓ ∣ t_p).

*Step 1: e ≥ 1 and e < B(X).* Since p ≥ 3, t_p ≥ 1; since ℓ ∣ t_p and t_p > 0, ℓ ≤ t_p,
so e = t_p/ℓ ≥ 1. As reals, (e : ℝ) = (t_p : ℝ)/(ℓ : ℝ) (exact division). Now
t_p ≤ (p−1)/2 ≤ (X−1)/2 < X/2, and ℓ > √X · ln X with ln X > 0 (X ≥ 3), so

```
e  <  (X/2) / (√X · ln X)  =  √X / (2 ln X)  =  B(X).
```

This is the threshold computation in the lead plan, and it is exact: **no loss**,
provided ln X > 0. For integer X ≥ 3 we have ln X > ln 3 > 1 > 0, so in fact the
"ln X < 1" regime (X < e) contains no integer X ≥ 3 at all; X = 1, 2 are absorbed by
taking X₀ larger in the final ε-argument (§3). The bound e < B(X) even holds for
0 < ln X < 1 as a real inequality; what fails for small X is only the eventual
comparison Y² = o(π(X)), which needs ln X → ∞.

*Step 2: the Bad4 case gives ord_p(4) ≤ e.* If 4^e ≡ 1 (mod p) with e ≥ 1, then
p ∤ 4 (otherwise 0 ≡ 1 mod p, impossible for p ≥ 3; concretely p ≥ 3 in the filter
`Icc 3 X`), so ord_p(4) is defined, ord_p(4) ∣ e, hence 1 ≤ ord_p(4) ≤ e < B(X),
and ord_p(4) ≤ ⌊B(X)⌋ = Y(X) since ord_p(4) is an integer < B(X). Thus p ∈ S₄(X, Y).

*Step 3: the Badk case gives ord_p(k) ≤ e.* If k^e ≡ 1 (mod p) with e ≥ 1, then
k ≢ 0 (mod p) (0^e = 0 ≠ 1 in ZMod p, p > 1), i.e. p ∤ k. Hence ord_p(k) is defined,
ord_p(k) ∣ e, and 1 ≤ ord_p(k) ≤ e < B(X) as before. Thus p ∈ S_k(X, Y).

The two cases exhaust the disjunction in the definition, proving the inclusion. ∎

*Lean note.* Step 2/3 is exactly `orderOf_dvd_iff_pow_eq_one` (already used at
Phase41UB:436-437), plus `Nat.pos_of_dvd_of_pos : m ∣ n → 0 < n → 0 < m` to get
0 < orderOf from orderOf ∣ e, e ≥ 1 — this avoids any separate finite-order argument,
and it correctly yields orderOf = 0 (excluded) iff no positive exponent works.
The floor step is `Nat.le_floor` after casting ord < B to ℝ.

---

## 2. The elementary divisor-counting bound

### Lemma 2 (ω bound, no hidden case)
For every nonzero integer N, 2^{ω(N)} ≤ |N|, hence ω(N) ≤ log₂|N|.

**Proof.** Let q₁,…,q_r be the distinct prime divisors of N. Their product divides |N|
(distinct primes), and the product is ≥ 2^r since each q_i ≥ 2; also ∏q_i ≤ |N|.
For N = ±1, r = 0 and 2⁰ = 1 ≤ 1. The only excluded case is **N = 0**, where ω is not
finite — this exclusion is the entire content of §4. ∎

### Lemma 3 (small-order primes are few)
For any a ∈ ℤ with a^d ≠ 1 for all d ≥ 1 (i.e. a ∉ {1, −1}; see §4.1), and any Y ≥ 0,

```
|S_a(X, Y)| ≤ Σ_{d=1}^{Y} ω(a^d − 1).
```

**Proof.** Partition S_a(X,Y) by the exact value d = ord_p(a) ∈ [1, Y]. Fix d.
If ord_p(a) = d then a^d ≡ 1 (mod p) in ZMod p, which is equivalent to
(p : ℤ) ∣ a^d − 1 in ℤ (push the cast: ((a^d − 1 : ℤ) : ZMod p) = 0 iff (p:ℤ) ∣ a^d−1;
cf. `ZMod.intCast_zmod_eq_zero_iff_dvd` as used at Phase41UB:447). Also p ∤ a is
automatic (a^d ≡ 1 precludes a ≡ 0). Hence the fiber over d injects — via the identity —
into the set of prime divisors of a^d − 1 that are ≤ X, whose cardinality is
≤ ω(a^d − 1) (ω counts all prime divisors, including those > X; if a^d − 1 = ±1 both
sides are 0). Summing over d gives the claim. Note the RHS may "double count" a prime
dividing several a^d − 1, but that only makes the bound larger; the LHS partition is
disjoint. The hypothesis a^d ≠ 1 in ℤ is used exactly to ensure a^d − 1 ≠ 0 so that
Lemma 2 applies. ∎

**No hidden issue at p = 2, 3.** The equivalence a^d ≡ 1 (mod p) ⟺ (p:ℤ) ∣ a^d − 1 is
valid for every prime p, including 2 and 3. For a = 4, p = 2 has ord undefined
(4 ≡ 0 mod 2, never ≡ 1) and 2 ∤ 4^d − 1, consistently. For odd k, p = 2 may well lie
in S_k(X,Y) (e.g. ord₂(k) = 1) and is then correctly counted by 2 ∣ k^d − 1. The
large set itself only contains p ≥ 3, but bounding the larger set S_a (p ≤ X) is fine.

### Corollary 4 (the a = 4 bound, and general k ∉ {±1})
(a) **a = 4:** ω(4^d − 1) ≤ log₂(4^d − 1) < 2d for d ≥ 1, so
`|S₄(X,Y)| ≤ Σ_{d=1}^Y 2d = Y(Y+1) ≤ 2Y²` (for Y ≥ 1; trivially also at Y = 0).

(b) **General k ∉ {1, −1}** (including k = 0): for d ≥ 1, k^d − 1 ≠ 0, and
`|k^d − 1| ≤ |k|^d + 1 ≤ (|k|+1)^d` (binomial expansion, d ≥ 1), so by Lemma 2
`ω(k^d − 1) ≤ d · log₂(|k|+1)`, and
`|S_k(X,Y)| ≤ log₂(|k|+1) · Y(Y+1)/2`.
For k = 0 this is sharp in form: 0^d − 1 = −1, ω = 0, S₀ is empty (0^e = 0 ≠ 1 for
e ≥ 1, so Badk never occurs), and log₂(0+1) = 0 recovers it.

Combining with Lemma 1, for k ∉ {±1} and Y = Y(X):

```
|largeBadSetFour k X| ≤ (2 + log₂(|k|+1)) · Y²  =:  C_k · Y²,
Y² ≤ B(X)² = X / (4 ln²X).
```

(The constant is deliberately crude; any C_k works. In the combination, the
Bad4 term uses the sharper bound (a) for a = 4, while the Badk term uses (b);
both are needed since the witness disjunction in Lemma 1 can be either case.)

---

## 3. Comparison with π(X): o(π(X)) with a log to spare

By Lemma 1 + Corollary 4 it suffices that C_k·X/(4 ln²X) = o(π(X)).
Chebyshev's lower bound π(X) ≥ (ln 2)·X/ln X for X ≥ 4 already suffices — no PNT
needed. (This is in Mathlib as `Chebyshev.pi_ge_of_four_le`:
`(n * log 2 / log n) ≤ π n` for 4 ≤ n, with π = `Nat.primeCounting`.) Hence

```
C_k Y² / π(X)  ≤  C_k X/(4 ln²X) · lnX/((ln2) X)  =  C_k / (4 ln2 · lnX)  →  0.
```

Explicitly, given ε > 0 choose X₀ ≥ 4 with ln X₀ > C_k/(4ε·ln2) (possible since
ln → ∞). For all X ≥ X₀, by monotonicity of ln,

```
|largeBadSetFour k X| ≤ C_k X/(4 ln²X)
  = C_k/(4 lnX) · X/lnX ≤ C_k/(4 lnX) · π(X)/ln2 ≤ ε·π(X).
```

This is exactly `LargeTailHypFour k`. **Proved unconditionally (as mathematics) for
every k ∉ {1, −1}, including k = 0**, by elementary divisor counting alone.
The margin is a full factor of ln X: Y² ≍ π(X)/ln X, i.e. Y²/(π(X)) ~ 1/(4 ln X) → 0
using π(X) ~ X/ln X. (PNT, `Nat.isEquivalent_primeCounting` in Mathlib, would only
replace the Chebyshev constant ln 2 by 1; the elementary route above is preferable
for formalization because it produces X₀ constructively.)

*Remark on threshold sharpness for this method.* The log factor in Z(X) = √X·lnX is
essential to the *elementary* argument: with a general threshold Z′, Y ≈ X/(2Z′) and
Y² = o(π(X)) requires X²/Z′² ≪ X/lnX, i.e. Z′ ≫ √X·lnX. At Z′ = √X the bound Y² ≍ X/4
is useless (the true count may still be o(π(X)), but divisor counting cannot show it).
At Z′ = √X·lnX we get Y²/π(X) ~ 1/(4 lnX) → 0. So the Phase 41 threshold sits exactly
at the boundary where the elementary method starts to work. 

---

## 4. The exceptions k = ±1: where the proof breaks, and falsity

### 4.1 The break is exact and only there
Lemma 3 used k^d ≠ 1 in ℤ for all d ≥ 1. But k^d = 1 in ℤ with d ≥ 1 iff |k|^d = 1
iff |k| = 1 iff k ∈ {1, −1}. For these k, k^d − 1 = 0 for infinitely many d
(all d if k = 1; even d if k = −1), every prime "divides" 0, ω(0) is infinite, and
Lemma 2 fails. This is not a technicality: the corresponding small-order sets are
genuinely large:

- **k = 1:** ord_p(1) = 1 for every prime p. S₁(X,Y) = all primes ≤ X for Y ≥ 1.
- **k = −1:** for odd p, (−1)² ≡ 1 and (−1)¹ ≢ 1 (mod p), so ord_p(−1) = 2.
  S₋₁(X,Y) = all odd primes ≤ X for Y ≥ 2.

So no bound of the form |S_k| ≤ Σω can hold for k = ±1, and indeed LargeTail is false
for them, as shown next. Conversely, the proof of §2-3 covers **all** other k,
including k = 0 (where the Badk disjunct is simply empty).

### 4.2 k = 1: reduction to a large prime factor of t_p
For k = 1, 1^e = 1 for every e, so Badk holds at **every** prime level ℓ ∣ t_p.
Hence, with Z = Z(X),

```
largeBadSetFour 1 X  ⊇  { p ≤ X prime : ∃ prime ℓ > Z, ℓ ∣ t_p }.
```

The RHS is the set of primes p ≤ X for which (p−1)/2 is **not** Z-smooth (has a prime
factor > Z). For random integers m ≤ X/2, Dickman's theorem (ρ(2) = 1 − ln 2) predicts
the non-smooth proportion tends to 1 − ρ(u) → 1 − ρ(2) = **ln 2 ≈ 0.693**, where
u = ln(X/2)/ln Z → 2. (Note: this is the correct Dickman constant; a "1 − e^{−···}"
shape would be the wrong model here.) The same limit is predicted for shifted primes
p (largest prime factor of p−1), and positive-proportion lower bounds of this type are
a known, nontrivial input (incidence counting below + Bombieri–Vinogradov-type /
Fouvry-type sieve equidistribution).

*Incidence skeleton.* Count pairs (p, ℓ), ℓ prime, Z < ℓ ≤ X^{3/4}, ℓ ∣ t_p, i.e.
p ≡ 1 (mod 2ℓ). A given t_p ≤ X/2 has **at most 2** distinct prime factors > Z for
large X, since Z³ = X^{3/2}ln³X > X/2 ≥ t_p. So |RHS| ≥ (1/2)·Σ_{Z<ℓ≤X^{3/4}} π(X; 2ℓ, 1).
The expected main term is li(X)·Σ_{Z<ℓ≤X^{3/4}} 1/(ℓ−1) ~ li(X)·ln(3/2), a positive
multiple of π(X). Making this a proof needs averaged equidistribution of primes in
progressions 1 mod 2ℓ for ℓ up to X^{3/4} — beyond classical Bombieri–Vinogradov
(level 1/2, since 2ℓ > √X lnX), i.e. Elliott–Halberstam-level or Fouvry-type input.

### 4.3 k = −1: reduction to p ≡ 1 (mod 4) with a large prime factor of (p−1)/4
For odd p, (−1)^e ≡ 1 (mod p) iff e is even. Let ℓ > Z be odd (for large X, Z > 2).
Then for t = t_p:

```
ℓ ∣ t  and  t/ℓ even   ⟺   2ℓ ∣ t   ⟺   t even and ℓ ∣ t/2.
```

So Badk for k = −1 holds iff p ≡ 1 (mod 4) **and** (p−1)/4 = t_p/2 has a prime factor
> Z. (If p ≡ 3 (mod 4), t_p is odd, t_p/ℓ is odd for odd ℓ, and (−1)^{t_p/ℓ} = −1 ≠ 1:
Badk never occurs.) By the same shifted-prime Dickman input applied to m = (p−1)/4 ≤ X/4
(u = ln(X/4)/ln Z → 2 again) within the subclass p ≡ 1 (mod 4) — which has density 1/2
among primes by Dirichlet/PNT mod 4 — the predicted density of Badk primes is
(1/2)·ln 2 ≈ 0.347 > 0. Again only some liminf > 0 is needed to falsify LargeTail.

### 4.4 Honest scope statement

```
LargeTailHypFour k   ⟺   k ∉ {1, −1}     (+ k = 0 included in the true side)
```

with asymmetric status: the **⟸ direction (k ∉ {±1}) is proved above by elementary
divisor counting**, unconditionally. The **⟹ direction (k = ±1 ⇒ false)** is reduced
exactly to a positive-density statement (§4.2/4.3) whose proof requires the standard
deep equidistribution input for largest prime factors of shifted primes; it is a
reliable sketch, not an elementary proof, and should not be quoted as elementary.
For Phase 42 purposes this is enough: the large tail can be *removed from the
hypothesis list* in `SectorUBHypFour` for all k ∉ {±1} (in particular for the
intended applications with |k| ≥ 2), and k = ±1 must be excluded from any statement
that relies on LargeTailHypFour.

---

## 5. Is the sharper Φ_d argument needed? No.

The lead plan's alternative counts S_a(X,Y) via cyclotomic values: if p ∣ Φ_d(a) and
p ∤ d then ord_p(a) = d (this is the standard lemma; it needs p ∤ a, which is
automatic since p ∣ a would force Φ_d(a) ≡ Φ_d(0) ≡ ±1 (mod p)), and then
d ∣ p−1 by Fermat. Using
|Φ_d(a)| = ∏_{(j,d)=1} |a − ζ_d^j| ≤ (|a|+1)^{φ(d)} gives
ω(Φ_d(a)) ≤ φ(d)·log₂(|a|+1), and Σ_{d≤Y} φ(d) ~ 3Y²/π². Compare constants:

- elementary (§2): Σ_{d≤Y} d·log₂(|a|+1) = (1/2)·log₂(|a|+1)·Y² + O(Y),
- cyclotomic: Σ_{d≤Y} φ(d)·log₂(|a|+1) ≈ (3/π²)·log₂(|a|+1)·Y² ≈ 0.304·log₂(|a|+1)·Y².

Same order Θ(Y²), constant improved from 0.5 to 0.304 (in these units) — asymptotically
irrelevant, since we only need o(π(X)) and already have a ln X margin (§3).
The cyclotomic route additionally incurs real complications for no gain:

1. **Exceptional primes p ∣ d.** If ord_p(a) = d and p ∣ d, one cannot conclude
   p ∣ Φ_d(a) in the needed form; e.g. a = 3, d = 2, p = 2: Φ₂(3) = 4 is divisible by
   2 but ord₂(3) = 1 ≠ 2. Handling p ∣ d costs an extra error term
   Σ_{d≤Y} ω(d) = O(Y log Y) (negligible, but bookkeeping).
   The elementary route has no such exception: ord = d ⇒ p ∣ a^d − 1 always.
2. **k = ±1.** Φ₂(−1) = 0 and Φ₁(1) = 0: the factorization passes through a zero
   cyclotomic value;
   the Φ_d route breaks at exactly the same place, no better.
3. **Lean cost.** Integer values of cyclotomic polynomials, the complex absolute-value
   product bound, and Σφ(d) asymptotics are all heavier than
   `Nat.prod_primeFactors_dvd` + a geometric sum.

Conclusion: Φ_d counting is a valid refinement of the constant, but it is **not needed**
for LargeTailHypFour, and the elementary Σω(a^d−1) bound should be formalized instead.

---

## 6. Computational sanity check (supporting, not proof)

`research/phase42/computational/verify_large_tail.py` (plain Python, sieve-based)
checks: (A) the inequality of Lemma 3 for a ∈ {4, 0, 2, 3, −2} at X = 10³, 10⁴, 10⁵
(asserted in code); (B) |largeBadSetFour k X|/π(X) for X up to 10⁶; (C) a cross-check
of (B) for k = 2 at X = 10⁶ via the ord criterion (direct Badk count = via-ord count = 0;
the 41 candidate primes with ord_p(2) ≤ 36 all have t_p/ord_p(2) < Z, explaining the 0).

```
A) #{p<=X: 1<=ord_p(a)<=Y} <= sum_{d<=Y} omega(|a^d-1|),  Y=floor(sqrtX/(2logX))
 X=   1000 Y= 2 pi(X)=   168 | a=4: 2 <= 3 | a=0: 0 <= 0 | a=2: 1 <= 1 | a=3: 1 <= 2 | a=-2: 1 <= 2
 X=  10000 Y= 5 pi(X)=  1229 | a=4: 6 <= 11 | a=0: 0 <= 0 | a=2: 4 <= 5 | a=3: 4 <= 8 | a=-2: 3 <= 7
 X= 100000 Y=13 pi(X)=  9592 | a=4: 19 <= 44 | a=0: 0 <= 0 | a=2: 12 <= 23 | a=3: 12 <= 32 | a=-2: 11 <= 27

B) |largeBadSetFour k X| / pi(X)
 X=   1000 pi(X)=   168 Z=    218.4 | k=1: 10 (0.060) | k=-1: 0 (0.000) | k=0: 0 | k=2: 0 | k=3: 0 | k=4: 0
 X=  10000 pi(X)=  1229 Z=    921.0 | k=1: 149 (0.121) | k=-1: 36 (0.029) | k=0: 0 | k=2: 0 | k=3: 0 | k=4: 0
 X= 100000 pi(X)=  9592 Z=   3640.7 | k=1: 1730 (0.180) | k=-1: 586 (0.061) | k=0: 0 | k=2: 0 | k=3: 0 | k=4: 0
 X=1000000 pi(X)= 78498 Z=  13815.5 | k=1: 18557 (0.236) | k=-1: 7183 (0.092) | k=0: 0 | k=2: 0 | k=3: 0 | k=4: 0
```

Reading: for k = 1, −1 the proportions **grow** (slowly, because
u_X = ln(X/2)/ln Z(X) at X = 10⁶ is only ≈ 1.38, far from its limit 2; the Dickman
predictions ln 2 ≈ 0.693 and (ln2)/2 ≈ 0.347 are approached at rate O(lnlnX/lnX)) —
consistent with falsity, though §4.2-4.3's input is not proved by this.
For k ∉ {±1} the counts are 0 at X ≤ 10⁶, far below the §2 upper bound
(≍ X/log²X): the candidates with ord ≤ Y(X) are prime divisors of fixed values
a^d − 1 (d ≤ 36 at X = 10⁶) and are mostly too small to also satisfy the large-ℓ
condition (part C). No contradiction; the theory bound is an upper bound with a
large margin at these ranges.

---

## 7. Formalization blueprint (for a later Lean phase; not done here)

1. **Inclusion (Lemma 1):** unfold `largeBadSetFour`; obtain ℓ; exactness of the
   natural division from ℓ ∣ t_p (`Nat.div_mul_cancel`); real inequality via
   `Real.sqrt_mul_self`, `Real.log_pos` (X ≥ 3), `div_lt_iff₀`; order via
   `orderOf_dvd_iff_pow_eq_one`, `Nat.pos_of_dvd_of_pos`, `Nat.le_floor`.
2. **ω bound (Lemma 2):** 2^(card primeFactors) ≤ ∏_{q ∈ primeFactors} q
   (`Finset.prod_le_prod` with each ≥ 2, or induction) ≤ N
   (`Nat.prod_primeFactors_dvd`), for N = `Int.natAbs (a^d − 1)` ≠ 0.
3. **Counting (Lemma 3):** filter primes ≤ X by `orderOf (a : ZMod p) ∈ Icc 1 Y`;
   partition fibers by value (`Finset.card_le_sum_card_image` / `Finset.sum_fiberwise`);
   each fiber injects into `(a^d−1).natAbs.primeFactors` via
   `Nat.mem_primeFactors` + ZMod divisibility equivalence.
4. **Sums:** `Finset.sum_Icc_id`/`Gauss` sum Σ2d = Y(Y+1); real log₂ bound;
   (Σ d ≤ Y² crude suffices).
5. **π(X) lower bound:** `Chebyshev.pi_ge_of_four_le` (4 ≤ n), avoiding PNT limits;
   then the explicit ε–X₀ algebra of §3 with `Real.log` monotonicity/archimedean.
6. **Packaging:** prove `LargeTailHypFour k` for k ∉ {1,−1} (hypotheses `k ≠ 1`,
   `k ≠ −1` used exactly once: k^d − 1 ≠ 0 for d ≥ 1), and drop it as a hypothesis
   from `SectorUBHypFour` in that range. k = ±1 falsity (§4) is **not** proposed for
   formalization in this phase (deep input); at most, record the exact reductions
   of §4.2/4.3 as definitions/lemmas *about* the sets, with density left open.

---

## 8. Answers to the four tasks, condensed

1. **Elementary bound verified.** ord_p(a) = d ≥ 1 ⇒ (p:ℤ) ∣ a^d − 1 (valid also at
   p = 2, 3; p ∣ a excluded automatically). ω(4^d−1) ≤ 2d, Σ_{d≤Y} = Y(Y+1),
   Y = ⌊√X/(2lnX)⌋ gives the bound O(X/ln²X) = o(π(X)). No hidden issue beyond
   a^d − 1 ≠ 0.
2. **Badk case and exceptions.** Badk with exponent e = t_p/ℓ ≥ 1 forces p ∤ k and
   1 ≤ ord_p(k) ≤ e. For k ∉ {±1} (incl. 0): k^d − 1 ≠ 0, |k^d−1| ≤ (|k|+1)^d,
   ω ≤ d·log₂(|k|+1). For k = ±1 the integer k^d−1 = 0 infinitely often, ord_p(k) is
   1 (resp. 2) at *every* odd prime, and Badk reduces to a large-prime-factor condition
   on t_p (resp. on (p−1)/4 with p ≡ 1 mod 4) of positive Dickman density.
   Scope: LargeTailHypFour k ⟺ k ∉ {±1}, with ⟸ proved elementarily here and ⟹ a
   density sketch modulo standard shifted-prime equidistribution (§4.4).
3. **Threshold.** ℓ > √X·lnX (real) and t_p < X/2 give e = t_p/ℓ < √X/(2lnX)
   whenever lnX > 0; for integer X ≥ 3, lnX > 1 already, so the lnX < 1 case is
   vacuous/temporary and absorbed by X₀. The √X·lnX threshold is exactly where the
   elementary method starts working (§3 remark).
4. **Φ_d.** Gives the same Θ(Y²) with a slightly better constant (3/π² vs 1/2 in
   units of log₂(|a|+1)) at the cost of p∣d exceptions and heavier machinery.
   Unnecessary: elementary already yields o(π(X)) with factor 1/lnX to spare.

**Final verdict:** [LargeTailHypFour provable unconditionally for k∉{±1} by elementary divisor counting]
— with the complementary falsity for k ∈ {±1} established at density-sketch level (§4),
and no gap in the provable direction.
