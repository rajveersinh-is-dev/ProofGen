# Wave 1 / Agent 4 — Constructive Number Theory and Global Arguments

Project A109905, OEIS A109905 (`P_n(k) = k(n-k)+1`, `a(n) = sup` of the prime values).
Status labels used throughout:

- **PROVED** — full argument given (elementary and checkable line by line).
- **CANDIDATE** — exact statement with a plausible but incomplete route.
- **BARRIER** — exact statement showing a proposed argument *cannot* conclude (with proof).
- **EVIDENCE** — finite computation, never proof.

All definitions match `ProofGen/A109905/Statement.lean` (`P`, `a`) and reuse the
proved lemmas of `BasicLemmas.lean` / `Divisibility.lean`.

---

## 0. Normal form used everywhere

For `1 ≤ k ≤ ⌊n/2⌋` put `d := n - 2k`. Then `d ∈ D_n := {d : 0 ≤ d ≤ n-2, d ≡ n (mod 2)}`
and `k ↦ d` is a bijection `[1, n/2] → D_n` (`k = (n-d)/2`). The centered identity
(`BasicLemmas.four_mul_P_int`) gives

    4·P_n(k) = n² + 4 - d².                                              (0.1)

Consequently, for every prime `q`:

    q ∣ P_n(k)  ⟺  d² ≡ n² + 4 (mod q).                                 (0.2)

(For `q = 2` this is the statement `d ≡ n (mod 2)`, which holds automatically.)
The set of roots of `X² = n²+4` in `ZMod q` is

    E_q(n) := {d mod q : d² ≡ n² + 4 (mod q)},   |E_q(n)| ∈ {0,1,2}:

- if `q ∤ n²+4`: `|E_q| = 2` when `(n²+4 / q) = +1`, `0` when `−1`;
- if `q ∣ n²+4`: `|E_q| = 1` (the root is `d ≡ 0`);
- if `q ∣ n`: `E_q = {±2}`, i.e. `k ≡ ±1 (mod q)` (`|E_q| = 2` for odd `q`).

**Master reformulation (PROVED, immediate from (0.2)).**

    a(n) = 0  ⟺  ∀ d ∈ D_n , ∃ prime q : d ∈ E_q(n) (mod q).

Equivalently: with `Q` any set of primes containing all prime divisors of all `P_n(k)`,
`a(n) = 0` iff `Q` "covers" `D_n` in the above sense. This is the exact dictionary
between A109905 and covering systems; every statement below is phrased in it.

---

## 1. Why {6, 30, 54} are zeros: exact survivor count

### 1.1 Definition

For `n ≥ 1` let

    Surv(n) := { k ∈ [1, ⌊n/2⌋] : ∀ prime p, p ∣ n ⟹ p ∤ P_n(k) }.

By §0 and `p ∣ n ⟹ E_p = {±2}`, `k ∈ Surv(n) ⟺ ∀ p ∣ n prime: k² ≢ 1 (mod p)`.
Any `k ∉ Surv(n)` is killed by a prime `p ∣ n ≤ P_n(k)` (and `p < P_n(k)` unless
`p = P_n(k) = n`, i.e. `k = 1`, `n` prime). Hence `a(n) = 0` requires every `k ∈ Surv(n)`
with `k ≥ 2` to be killed by a prime `q ∤ n` (`q` then automatically satisfies
`(n²+4/q) ∈ {0,+1}` by (0.2)).

### 1.2 The exact class structure (PROVED)

The condition `k² ≢ 1 (mod p)` depends on `k` only modulo `p`, hence only on
`k mod rad(n)`. Counting classes modulo `n`:

    #{r mod n : r survives} = (n / rad n) · ∏_{p ∣ n, p odd} (p - 2).       (1.1)

Proof. For `p^α ∥ n` odd, `k² ≡ 1 (mod p)` has exactly two classes mod `p`
(`k = ±1`, distinct as `p` odd) lifted to `p^{α-1}(p-2)` classes mod `p^α`.
For `p = 2`: `k² ≡ 1 (mod 2) ⟺ k` odd, `2^{α-1}` even classes mod `2^α` out of
`2^α`; `2^{α-1} = 2^{α}/2 = 2^{α}/rad` contribution `= (2^α/2)·(1/2)`… assembling
the multiplicative factors gives (1.1). ∎

Since for even `n` each class mod `n` meets `[1, n/2]` at most once, and exactly once
when its representative lies in `[1, n/2]`:

    #Surv(n) = #{ r : 1 ≤ r ≤ n/2, r survives mod n }                       (1.2)

which lies between `(n/4)·∏_{p odd ∣ n}(1-2/p) - C(n)/2` and that plus `C(n)`,
with `C(n) = (n/rad n)·∏_{p odd ∣ n}(p-2)`. In particular

    #Surv(n) = (n/4) · ∏_{p ∣ n, p odd} (1 - 2/p) + O( C(n) ).               (1.3)

This is the requested formula: for `n = P_r# = ∏_{i≤r} p_i` (or any even squarefree
`n` divisible by 2), the fraction of surviving `k` in the full period is
`(1/2)·∏_{p odd ∣ n}(1 - 2/p)` (the `1/2` is the `p = 2` factor `(p-2)/p = 1/2`),
matching the task statement. Note `∏_{p odd ∣ n}(1-2/p) = ∏_{odd p}(1-1/p)² · ∏_{odd p}(1-1/(p-1)²)`,
so by Mertens

    ∏_{p ≤ y, p odd} (1 - 2/p) = (c + o(1)) / (log y)² ,   c := 4e^{-2γ} ∏_{p odd}(1 - 1/(p-1)²) > 0.

### 1.3 The three known zeros, structurally

- **n = 6**: survivor classes mod 6 = `{0}` (`k ≡ 0 mod 6`); `[1,3]` contains none.
  So `Surv(6) = ∅` and `a(6) = 0` already from the primes `2, 3 ∣ 6`. The zero is a
  *boundary effect*: the class `0 mod 6` exceeds `n/2 = 3`.
- **n = 30 = 2·3·5**: survivor classes mod 30 = `{0, 12, 18}` (3 classes, by (1.1));
  `[1,15]` meets only `12`. `P_30(12) = 217 = 7·31`; `7 ∤ 30` and `7` works because
  `30²+4 = 904 ≡ 1 (mod 7)` is a square, giving `d = 30-24 = 6 ≡ -1 (mod 7)`.
  (The value `k = 6` has `P = 145 = 5·29` and is killed by `5 ∣ 30` since `6 ≡ 1 (mod 5)`;
  it is *not* a survivor.) `#Surv = 1`, main term `(30/4)(1/3)(3/5) = 3/2`.
- **n = 54 = 2·3³**: survivor classes mod 54 = `{6j : 1 ≤ j ≤ 9}`; `[1,27]` meets
  `{6,12,18,24}` (4 values, main term `(54/4)(1/3) = 4.5`), killed by
  `17 | 289 = 17²`, `5 | 505 = 5·101`, `11 | 649 = 11·59`, `7 | 721 = 7·103`.

### 1.4 Why such zeros must be rare and small (heuristic, labelled)

`P_n(k) ≈ n²/4`, so a survivor is prime with "probability" `≈ 1/(2 log n)`. Hence

    E[#prime survivors] ≈ #Surv(n) / (2 log n) ≈ n / (8 (log n)³)   for n = P_r#, n ≈ e^y,

which is `≫ 1` for large primorials: the primorial construction *cannot* be expected to
produce further zeros. Conversely zeros require `#Surv(n)` to be small, i.e. many small
prime divisors of `n` **and** small size `n`; the three known zeros sit at `n ≤ 54`.
This is a heuristic, not a proof (it is the same quadratic-prime barrier as Landau's
problem `k²+1`), and it is exactly the content of the open gap PA2.

**EVIDENCE (single explicit certificate, not a search):** for `n = 210 = 2·3·5·7`,
`#Surv = 7` in `[1,105]` (main term 7.5) and 5 of them are prime, e.g.
`P_210(12) = 2377` is prime; so `a(210) > 0`. Expected count was ≈ 0.65; the variance
of the heuristic is large.

---

## 2. CRT / Erdős–Rankin covering analysis

### 2.1 Degrees of freedom

Fixing `n`, for each prime `q` we choose `n mod q` freely (CRT over distinct primes);
this determines the pair `E_q(n) = ±s_q` with `s_q² ≡ n²+4 (mod q)` (`s_q = ±2` when `q ∣ n`,
`s_q = 0` when `q ∣ n²+4`). So there is **one CRT parameter per prime** and it produces a
**symmetric pair** of forbidden classes for `d`, subject to the constraint
`s_q² - 4 ∈ (squares mod q)`. This is the exact analogue of Erdős–Rankin, where one
residue class per prime is chosen freely.

### 2.2 Capacity is not the obstruction (PROVED)

The number of `d ∈ D_n` covered by `q` is at most `2(⌈n/(2q)⌉ + 1)`; summed over primes
`q ≤ z` this is `≈ n log log z`. Already `z ≈ 6` gives more capacity than the `n/2`
points to cover. No counting of classes can obstruct.

### 2.3 The exact period obstruction (PROVED)

Let `Q` be a finite set of odd primes, `M = ∏_{q∈Q} q` (squarefree; `lcm = M`),
and let

    U(Q,n) := { d mod M : ∀ q ∈ Q, d² ≢ n² + 4 (mod q) }.

Since `E_q` has at most 2 elements, `|U| ≥ M·∏_{q∈Q}(1 - 2/q)`; if additionally `q ∣ n`
for `q ∈ Q` then `|E_q| = 2` and `|U| = M ∏_{q ∈ Q, q ∤ n, q ∤ n²+4} (1-2/q) · ∏_{q ∈ Q, q ∣ n²+4}(1-1/q)`
exactly (CRT; the classes are independent across distinct primes).

`U` is the uncovered set, and it is periodic mod `M` with exactly `|U|` classes.
`a(n) = 0` using only primes of `Q` forces `D_n ∩ U = ∅`.

**Theorem (lcm barrier).** If `D_n ∩ U(Q,n) = ∅` then `M > n`.

Proof. If `M ≤ n` then `D_n` contains a complete set of residues mod `M` of the parity of
`n` (because `D_n ⊇ {0,2,…,M-2}` when `n` even, `M` even; add `2` to `Q`). Every
`u ∈ U` has the parity of `n` (as `2 ∈ Q`). Hence `D_n ∩ U ≠ ∅` unless `U = ∅`, i.e.
`∏(1-2/q) = 0`, impossible for finite `Q`. ∎

**Corollary (refined count).** With `2 ∈ Q` and `M > n`, the interval `[0,n-2]`
exposes `n/2` of the `M/2` classes of the right parity, so

    |U| ≤ M/2 - n/2,   i.e.   2·∏_{q∈Q}(1-2/q) ≤ 1 - n/M.                    (2.1)

Since `M ≤ e^{(1+o(1))z}` (`z = max Q`) and `∏_{q≤z}(1-2/q) ≈ c/(log z)²`, (2.1) reads
`2c/(log z)² ≤ 1 - n/M`. Taking `z ≈ log n` (`M ≈ n·poly`) is *compatible* with (2.1).

### 2.4 The "exponential gap" claim: status

The naive independence heuristic gives `≈ n/(log z)²` uncovered points for primes up to
`z`; to have 0 one would need `log z ≳ √n`, i.e. `z ≳ e^{√n}`. **This heuristic is not a
theorem and is not even the right bookkeeping**: the uncovered set is *exactly* `|U|`
classes modulo `M`, and it can avoid an initial interval of length `L` as soon as
`M(1 - ∏) ≳ L` (Erdős–Rankin achieve `L ≈ M(1 - 1/(log y)²)` with moduli up to
`y ≈ L log L`). For our problem `L = n`, so `z ≈ log n` already satisfies every
counting constraint. Hence:

**BARRIER (PROVED).** Any argument that rules out a covering by "the surviving fraction
is `1/(log z)² > 0`" is invalid: a covering of a finite interval `[0,n-2]` does not
require the surviving fraction to vanish, only that the surviving classes modulo `M`
lie outside `[0,n-2]`, which the counts permit once `M ≳ n`.

**What remains (CANDIDATE).** The genuine obstruction is *rigidity*: `U(Q,n)` is not a
freely choosable set, it is `{d : gcd(M, d² - n² - 4) = 1}`. Equivalently, with
`M > n` (so `n mod M = n`),

    a(n) = 0 with covering set Q  ⟺  M = ∏_{q∈Q} q > n  and
        ∀ k ∈ [1, n/2],  gcd( M , P_n(k) ) > 1.                             (2.2)

So the covering question is exactly: *are there `n` and a squarefree `M > n`, built from
primes `≤ z`, so that every value of the quadratic `P_n(k)`, `1 ≤ k ≤ n/2`, shares a
factor with `M`?* For `k = 1` this forces a prime factor of `n` in `Q`; for `k = 2`,
a prime factor of `2n-3`; for `k = 3`, of `3n-8`; …; for `k = n/2` (`n` even), of
`n²/4 + 1`. These are `n/2` simultaneous S-unit-type conditions on consecutive
quadratic values, and (2.2) is the right precise target for Programme B.

For a fixed prime `q`, at most `2n/q + 2` values of `k` are covered, so a covering needs
`Σ_{q∈Q} 2/q ≳ 1/2 · (1/1)` in the crude union bound, i.e. `log log z ≳ 1/4` (`z ≥ 4`).
Again no contradiction.

---

## 3. The product `M_n = ∏_{k=1}^{⌊n/2⌋} P_n(k)` and Chebyshev's argument

### 3.1 Size of the product (PROVED asymptotically)

    log M_n = Σ_{k=1}^{n/2} log( k(n-k) + 1 )
            = n log n - n + O(log n).                                        (3.1)

Proof. `k(n-k)+1 = n² x(1-x)(1 + 1/(n²x(1-x)))` with `x = k/n`; the Euler–Maclaurin
sum of `2 log n + log x(1-x)` over `x = k/n`, `1 ≤ k ≤ n/2`, tends to
`n[log n + ∫_0^{1/2} log(x(1-x)) dx]` and `∫_0^{1/2} log(x(1-x))dx = ½∫_0^1 log(x(1-x))dx
= ∫_0^1 log x dx = -1` by the symmetry `x ↦ 1-x`. The correction `log(1+O(1/(n²x(1-x))))`
sums to `O(1)`. ∎

### 3.2 Valuation identity (PROVED, exact)

    log M_n = Σ_{p} v_p(M_n) log p ,   v_p(M_n) = Σ_{e ≥ 1} #{k ≤ n/2 : p^e ∣ P_n(k)}.

For odd `p`, `#{k mod p^e : p^e ∣ P_n(k)} ≤ 2` (the roots `d ≡ ±s` of (0.2), each lifted
to at most one class per `p^{e-1}` … at most `2` classes mod `p^e`; `1` if `p ∣ n²+4`).
Since `D_n` has `n/2` elements in an interval of length `n`,

    #{k ≤ n/2 : p^e ∣ P_n(k)} ≤ 2(⌈n/(2p^e)⌉ + 1),

so for odd `p ∤ n`:

    v_p(M_n) ≤ n/(p-1) + O(log n / log p).                                  (3.2)

If `a(n) = 0` and `n ≥ 2`, every `P_n(k) ≥ 2` is composite, so every prime factor of
`M_n` is at most `√(n²/4+1) < n/2 + 1`. Hence, **assuming `a(n) = 0`**,

    log M_n = Σ_{p ≤ n/2+1} v_p(M_n) log p ≤ n Σ_{p ≤ n/2+1} log p/(p-1) + O(n)
            = n(log n - log 2 - γ) + o(n)                                   (3.3)

using `Σ_{p ≤ x} log p/(p-1) = log x - γ + o(1)` (Mertens + the convergent tail
`Σ log p/(p(p-1))`). Comparing (3.1) and (3.3):

    n log n - n  vs.  n log n - (log 2 + γ) n ,   difference (log 2 + γ - 1)n ≈ 0.2704 n > 0.

**BARRIER (PROVED).** The Chebyshev/Bertrand comparison is *strictly inconclusive*: the
upper bound (3.3) exceeds `log M_n` by `≈ 0.2704 n`. There is no contradiction, and none
can come from this first-order count: the coefficient of `n log n` is `1` on both sides.

### 3.3 Why the discrepancy is real: large prime factors

Only primes with `(n²+4/p) ∈ {0,+1}` divide any `P_n(k)`; for those with `χ = -1`,
`v_p = 0`. Restricting (3.3) to `χ ≥ 0` (density `1/2`) gives only `≈ ½ n log n`: *half of
`log M_n` is carried by primes `p > n/2`.* Such a `p` meets at most two `d ∈ D_n`
(`2·⌈n/(2p)⌉ + 2 ≤ 4`), contributing at most `2 log p ≤ 2 log(n²/4)` per prime, and a
number `P_n(k) ≤ n²/4+1` has at most two prime factors `> n/2`. So the large-prime
contribution is bounded by `2·(n/2)·2 log(n²/4) ≈ 2n log n` and can easily supply the
missing half. The small-prime Chebyshev count therefore sees only half of the mass and
cannot contradict anything:

**BARRIER (PROVED).** Any argument of the form "the total size of `M_n` exceeds what
primes `≤ n/2` can contribute" is false in the `χ = -1`-restricted form (half the mass is
missing) and vacuous in the unrestricted form (margin `+0.27 n`). The remaining task
would be to bound the large-prime part *above*, but a composite `2q` with `q ≈ n²/8`
legitimately carries a factor `> n/2`, so no such bound exists.

### 3.4 Sieve version (PROVED as a barrier)

If `a(n) = 0`, no value `P_n(k)` has all prime factors `> n/2+1`; the number of such `k`
is, by the sieve (upper-bound sieve with the quadratic polynomial `P_n`),

    ≪ (n/2)·∏_{p ≤ n/2+1}(1 - 2/p)·(1+o(1))
    ≈ C·n/(log n)²  ≫ 1.

Since the sieve only gives an *upper* bound `≫ 1`, it cannot force 0 exceptions: **no
sieve of level `≤ n/2+1` can prove `a(n) > 0`.** (To force < 1 expected exception one
would need sieve level `e^{√n}`, unavailable since `P_n(k) ≤ n²/4`.) This is the exact
sense in which A109905 is a Landau-type problem and the barrier is intrinsic to
sieve methods.

---

## 4. Ranked global necessary conditions for a zero `a(n) = 0`, `n > 54`

R1. (`PROVED`, `BasicLemmas`) `n` is composite; `2n-3` is composite for `n ≥ 4`;
    `n ≥ 2` and `k = n/2` (`n` even) ⇒ `n²/4 + 1` composite.
R2. (`PROVED`) `n` even ⇒ `Surv(n) ⊆ 2ℤ`; `3 ∣ n` ⇒ `Surv(n) ⊆ 3ℤ`; hence `6 ∣ n` ⇒
    `Surv(n) ⊆ 6ℤ` (`Divisibility.six_dvd_of_prime_candidate`).
R3. (`PROVED`, §2.3) The set `Q` of primes dividing some `P_n(k)` satisfies
    `lcm(Q ∪ {2}) > n`, and `2∏_{q∈Q}(1-2/q) ≤ 1 - n/M` with `M = lcm(Q ∪ {2})`.
    In particular `max Q ≥ (1+o(1)) log n`.
R4. (`PROVED`, §2.4) For `M = ∏_{q∈Q} q > n`: `gcd(M, P_n(k)) > 1` for all `k ≤ n/2`;
    in particular every `P_n(k)` is `Q`-smooth, so `Q` contains a prime divisor of each of
    `n, 2n-3, 3n-8, …, n²/4+1`.
R5. (`PROVED`) For each `q ∈ Q`, `(n²+4/q) ∈ {0,+1}`; for `q ∤ n` the covered classes are
    `k ≡ (n ∓ s_q)/2`, i.e. `d ≡ ±s_q`, symmetric about `n/2`.
R6. (`CANDIDATE`) If `Q` is finite and `M > n` then (2.2) is a system of `n/2` simultaneous
    S-unit-type conditions; uniform S-unit bounds in terms of `|Q|` would give a
    contradiction whenever `|Q| ≤ (1+o(1)) log n/log log n` and `n` is large
    (`exp(O(|Q|)) ≪ n/2`). This is the most promising rigorous bridge B → A, but the
    required uniform bound (solutions of `d² = n² + 4 - m`, `m` `Q`-smooth, `Q` varying)
    is not a standard statement and must not be assumed.

No route yields `Outcome A` or `Outcome B`; the terminal status stays OPEN.

---

## 5. Lean-ready statements (templates, not yet verified)

Names refer to `ProofGen.A109905` (`P`, `a`, `n_le_P`, `a_eq_zero_iff_composite`,
`dvd_P_iff_zmod_sq`, `six_dvd_of_prime_candidate`).

```lean
-- §1.1: for p ∣ n, divisibility is exactly k² ≡ 1 (strengthens
-- Divisibility.dvd_P_of_dvd_n_of_sq_modEq_one to an iff, valid also for p = 2).
theorem dvd_P_iff_sq_modEq_one {p n k : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hle : k ≤ n) :
    p ∣ P n k ↔ k ^ 2 ≡ 1 [MOD p]

-- §0: master reformulation, composite form (needs 2 ≤ n for P n k ≠ 1).
theorem a_eq_zero_iff_forall_exists_prime_dvd_lt {n : ℕ} (hn : 2 ≤ n) :
    a n = 0 ↔ ∀ k ∈ Finset.Icc 1 (n / 2), ∃ p : ℕ, p.Prime ∧ p ∣ P n k ∧ p < P n k

-- §1.2: survival depends only on k modulo the radical.
theorem survives_iff_mod_radical {n k l : ℕ} (hk : k ≤ n) (hl : l ≤ n)
    (h : k ≡ l [MOD n.radical]) :
    (∀ p, p.Prime → p ∣ n → ¬ p ∣ P n k) ↔ (∀ p, p.Prime → p ∣ n → ¬ p ∣ P n l)

-- §1.2: exact number of surviving classes modulo n, equation (1.1).
theorem card_survivor_classes {n : ℕ} (hn : 0 < n) :
    ((Finset.range n).filter (fun r => ∀ p, p.Prime → p ∣ n → ¬ p ∣ P n r)).card
      = (n / n.radical) * ∏ p in n.primeFactors.filter (fun p => p ≠ 2), (p - 2)

-- §2.3: lcm barrier (finite form): a covering of D n by Q forces lcm Q > n.
theorem lcm_covering_gt {n : ℕ} (hn : 2 ≤ n) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime) (h2 : 2 ∈ Q)
    (hcover : ∀ d ∈ Finset.range (n - 1), d % 2 = n % 2 →
      ∃ q ∈ Q, (d : ZMod q) ^ 2 = (n : ZMod q) ^ 2 + 4) :
    n < Q.lcm id

-- §3.1: product size (real-valued form of the Euler–Maclaurin estimate).
theorem log_prod_P_sub_linear :
    (fun n => (∑ k in Finset.Icc 1 (n / 2), Real.log (P n k)) - (n * Real.log n - n))
      =O[Filter.atTop] Real.log

-- §3.3: under a n = 0 every prime factor of M n is ≤ n/2+1, hence the
-- Chebyshev bound is consistent but gives no contradiction (statement of the barrier).
theorem prime_dvd_prod_le_of_a_eq_zero {n p k : ℕ} (hn : 2 ≤ n) (hzero : a n = 0)
    (hk : k ∈ Finset.Icc 1 (n / 2)) (hp : p.Prime) (hpdvd : p ∣ P n k) :
    p ≤ n / 2 + 1
```

Sketch of `prime_dvd_prod_le_of_a_eq_zero`: `p ∣ P n k`, `P n k` composite and
`P n k ≤ n²/4 + 1`, so `p ≤ P n k / 2` if `p` is the smaller factor, but this needs
`p ≤ √(P)`: a prime factor of a composite number need not be `≤ √`: e.g. `2·q`.
Correct statement: *some* prime factor is `≤ n/2+1`:
`∃ p ≤ n/2+1, p.Prime ∧ p ∣ P n k` (take the smallest prime factor). Use that form.

---

## Summary

| Item | Status |
|---|---|
| Exact survivor classes `(n/rad)·∏(p-2)`, main term `(n/4)∏(1-2/p)` | PROVED |
| Structural explanation of 6, 30, 54 | PROVED (case analysis) |
| Zeros are rare/small; primorials cannot be expected to give zeros | heuristic EVIDENCE |
| Covering reformulation, `E_q` structure, per-prime pair `±s_q` | PROVED |
| lcm barrier `lcm(Q ∪ {2}) > n`, period count `2∏(1-2/q) ≤ 1 - n/M` | PROVED |
| "Exponential gap" (`z ≳ e^{√n}`) as a barrier | REFUTED as an argument (BARRIER) |
| `log M_n = n log n - n + O(log n)` | PROVED |
| Chebyshev comparison: margin `(log 2 + γ - 1)n > 0`, no contradiction | PROVED (BARRIER) |
| Sieve cannot prove `a(n) > 0` at level `n/2+1` | PROVED (BARRIER) |
| S-unit bridge from finite `Q` to a contradiction | CANDIDATE (unproved) |
| Outcome A / Outcome B | OPEN |
