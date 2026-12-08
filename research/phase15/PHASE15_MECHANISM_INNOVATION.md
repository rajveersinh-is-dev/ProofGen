# Phase 15 — Mechanism Innovation: Nested-Order Towers and the Refuted Alternatives

**Agent S4 (Mechanism Innovator). Status: research note, not a proof. No Lean file was edited.**
`A(k) = {n ≥ 1 : n ∣ 2^n − k}`, `K_remaining = ℤ \ ({0,−1,1} ∪ {±2^i : i ≥ 1})`.
Read first: `research/phase13/PHASE13_MECHANISM_AUDIT.md`,
`research/phase12/PHASE12_ANALYTIC_CONDITIONAL.md`.
Labels: **[PROVED] [CONDITIONAL] [COMPUTED] [HEURISTIC] [REFUTED] [OPEN]**
(`[PROVED-LEAN]` = already kernel-checked in the tree).

**Scope / novelty boundary.** The following are *not* re-proposed here, per instructions:
reciprocal pairs, self-log pairs, divisor spectrum/semigroup, pre-seed chains as a general
search, coherent pools, square/norm-factor targets, Carmichael sharpness, network supply,
and the analytic HD′ route of Phase 12. What is new below is a *selection principle on
orders* (§1) that deletes hypotheses those mechanisms had to carry, plus proved
refutations of the other suggested families (§4–§7). Where a construction is a
specialisation of an existing criterion, that is stated explicitly.

## 0. Notation and two facts used throughout

Base 2 is primary (odd track). For an odd prime `p ∤ k` with `k ∈ ⟨2⟩` in `𝔽_p^×`,
`d_p = ord_p(2)` and `a_p ∈ [0,d_p)` is defined by `2^{a_p} ≡ k (mod p)`.
`P_k^{(2)} = {p odd prime, p ∤ k : ord_p(k) = ord_p(2)}`; on `P_k^{(2)}`,
`gcd(a_p,d_p) = 1` **[PROVED]** (same order argument as the base-4 Lean form).
For general `k` and `n`, write `L_n = ord_{oddPart n}(2)` (order in `ZMod (oddPart n)`).

- **Fact 0.1 (dictionary). [PROVED]** `p ∣ 2^n − k` (with `k ∈ ⟨2⟩ (mod p)`) iff
  `n ≡ a_p (mod d_p)`. Hence every prime divisor of every member of `A(k)` carries its
  own anchor `a_p`; no single integer anchor can serve two primes with incompatible logs.
- **Fact 0.2 (bounded order is finite). [PROVED-LEAN]** For `k ∉ {0,1,−1}` and any `L`,
  `{n ∈ A(k) : L_n ≤ L}` is finite (`finite_mem_A_of_orderOf_two_le`, Phase13 Fact 0.2).
  Consequently every infinite mechanism needs `d_p → ∞` along its primes, and
  `d_p ≥ log₂(p+1)` since `p ∣ 2^{d_p} − 1` **[PROVED]**.
- **Endpoint finiteness (base 2). [PROVED]** Fix `A ≥ 0`. There are only finitely many
  primes `p` with `k ∈ ⟨2⟩ (mod p)` and `min(a_p, d_p − a_p) ≤ A`, for
  `k ∈ K_remaining`. *Proof:* if `a_p = a ≤ A` then `p ∣ 2^a − k ≠ 0` (nonzero since
  `k` is not a power of 2; `a=0` gives `p ∣ k−1`, `k≠1`); if `d_p − a_p = b ≤ A`,
  `b ≥ 1`, then `2^b ≡ k^{−1} (mod p)`, so `p ∣ 2^b·k − 1 ≠ 0`. A finite union of
  nonzero integers has finitely many prime divisors. `[]` (Base-4 form is
  `admissibleFourPrimes_discreteLog_endpoint_finite` **[PROVED-LEAN]**.)

---

## 1. Flagship: the nested-order tower (divisibility-chain orders)

### 1.1 The idea in one line

Adjoin primes whose orders form a *divisibility chain* `d_1 ∣ d_2 ∣ ⋯`, chosen from
primitive divisors of `Φ_{d_j}(2)`. Nesting makes the old-prime congruence automatic
(`p_{j} ≡ 1 (mod d_{j})` for its own order, hence mod every earlier `d_i`), and the
single remaining condition `p_j ∣ 2^{n_{j−1}} − k` is exactly the new-prime congruence.
No subset product (coherent pool), no mutual-log pair (reciprocal), and no prime-by-prime
`r ≡ 1 (mod L)` check (general pre-seed) is needed: nesting *is* that check, discharged
by the order theorem instead of by search.

**Minimal chain (recommended instance): 2-power orders.** `d_j = 2^{t_j}`,
`t_1 < t_2 < ⋯`. By Bang–Zsigmondy for `2` (here elementary, see below), primitive
prime divisors exist at every level: they are precisely the prime divisors of the
Fermat numbers `F_{s} = 2^{2^s} + 1` with `s = t_j − 1`.

### 1.2 Exact congruences and the step theorem

Fix the tower data: distinct primes `p_1,…,p_J`, `N_0 = 1`, `N_j = p_1⋯p_j`, orders
`d_j = ord_{p_j}(2)` with `d_1 ∣ d_2 ∣ ⋯ ∣ d_J`. The required congruences are

- **(T1) prescribed order:** `ord_{p_j}(2) = d_j`, i.e. `p_j ∣ Φ_{d_j}(2)` primitivively
  (`d_j ∤` smaller order; for `d_j = 2^{t_j}`: `p_j ∣ 2^{2^{t_j−1}} + 1`);
- **(T2) step divisibility:** `p_j ∣ 2^{N_{j−1}} − k` for every `j`;
- **(T3) distinctness:** `p_j ∤ 2N_{j−1}` (automatic for odd `p_j` distinct from earlier ones).

**Step Theorem. [PROVED]** Let `n ∈ A(k)`, `1 ≤ n`, `r` prime, `r ∤ 2n`,
`r ∣ 2^n − k`, and `L_n ∣ ord_r(2)`. Then `n·r ∈ A(k)`.

*Proof.* By the exact criterion `preseed_adjoin_prime_iff` **[PROVED-LEAN]**
(`Phase10StructuralAndObstructions.lean:65`) it suffices to check its three conditions.
(i) `2^{v₂(n)} ∣ k`: from `n ∈ A(k)` and `2^{v₂(n)} ∣ n`, via
`two_pow_dvd_k_of_mem_A` **[PROVED-LEAN]**. (ii) `r ∣ 2^n − k`: hypothesis.
(iii) `(2^n)^r ≡ k (mod oddPart n)`: since `oddPart n ∣ n ∣ 2^n − k`, we have
`2^n ≡ k (mod oddPart n)`; moreover `(2^n)^r = 2^n · 2^{n(r−1)}` and
`L_n ∣ ord_r(2) ∣ r−1` (order divides `r−1` for a unit mod prime `r`), so
`L_n ∣ n(r−1)` and `2^{n(r−1)} ≡ 1 (mod oddPart n)` by definition of `L_n`. Hence
`(2^n)^r ≡ 2^n ≡ k`. `[]`

So (T1)+(T3) give `L_{N_{j−1}} = lcm(d_1,…,d_{j−1}) = d_{j−1} ∣ d_j = ord_{p_j}(2)`
for squarefree `N_{j−1}`, and (T2) is the only arithmetic input at each step.
Induction gives `N_J ∈ A(k)` **[PROVED, from Step Theorem]**.

**Automatic admissibility on the 2-power chain. [PROVED]** If `N_{j−1}` is odd
(as here: product of odd primes) and `p_j ∣ 2^{N_{j−1}} − k` with
`ord_{p_j}(2) = 2^{t_j}`, then `ord_{p_j}(k) = 2^{t_j} / gcd(2^{t_j}, N_{j−1}) = 2^{t_j}`,
i.e. `p_j ∈ P_k^{(2)}` and `a_{p_j} ≡ N_{j−1} (mod 2^{t_j})`, for free. Also every prime
divisor of a Fermat number `F_s` has *exactly* order `2^{s+1}`:
`2^{2^s} ≡ −1 (mod p)`, `−1 ≢ 1 (mod p)` for odd `p`, so the order divides `2^{s+1}`
but not `2^s` **[PROVED]**. Unconditional supply of *candidate* primes per level is
therefore trivial (any prime factor of `F_s`); the whole content is the gcd condition
(T2): `gcd(F_{s}, 2^{N} − k) > 1` for some level `s` above all previous levels.

### 1.3 Necessary conditions (all [PROVED])

1. **Strict growth.** If `d_j ∣ d_{j+1}` and `d_{j+1} > d_j` then `d_{j+1} ≥ 2d_j`.
   A tower with bounded orders is impossible by Fact 0.2, and a chain repeating one
   order finitely often exhausts the finitely many primes dividing `Φ_d(2)`.
2. **Size bound.** `2^{t_j} = d_j ≤ p_j − 1 < p_j ≤ |2^{N_{j−1}} − k|`
   (for `k ∈ K_remaining` the middle term is nonzero), so `2^{t_j} < 2^{N_{j−1}} + |k|`.
   Levels cannot jump arbitrarily far ahead of `log₂ N_{j−1}` in *exponent* terms:
   `t_j ≲ N_{j−1}`. This is weak (since `N` grows multiplicatively), but it rules out
   prescribing `t_{j}` enormous relative to the current `N_{j−1}`.
3. **No fixed rational anchor ratio.** If `a_{p_j}/d_{p_j} = ρ/s` in lowest terms is
   the *same* rational for infinitely many tower primes, then raising
   `2^{a_{p_j}} ≡ k (mod p_j)` to the `s`-th power gives `k^s ≡ 1 (mod p_j)` for
   infinitely many `p_j`, forcing `k^s = 1`, i.e. `k = ±1` — excluded. **[PROVED]**
   (This is the tower-shaped form of Phase13 Fact 0.5: a fixed *fraction* is as fatal
   as a fixed integer anchor. Novák's `k=−1` is exactly the surviving torsion case
   `ρ/s = 1/2`.)
4. **Nesting is sufficient, not necessary.** The preseed criterion needs only
   `r ≡ 1 (mod L_n)` (in the `P_k` case), which is strictly weaker than
   `L_n ∣ ord_r(2)`: e.g. `L=6`, `r=7` has `r ≡ 1 (mod 6)` but `ord_7(2)=3`, `6 ∤ 3`
   **[PROVED by computation]**. The tower trades this generality for automaticity:
   the condition becomes a property of `r` alone (its order), checkable before
   adjoining, instead of a joint condition on `(r, n)`.

### 1.4 Finite towers exist in profusion — for `k` in a prescribed class

**Finite CRT construction. [PROVED]** Fix any chain of distinct Fermat primes
`p_1,…,p_J` with increasing levels. The system
`k ≡ 2^{N_{j−1}} (mod p_j)` (`j=1..J`) — which is exactly (T2) — is solvable for `k`
by CRT (distinct prime moduli). Every integer `k` in that residue class modulo `N_J`
has `N_J ∈ A(k)` via the tower. **[PROVED]**

Examples. `[COMPUTED]` (verified by `pow(2,N,N) == k % N`):

- `J=2`, chain `(3,5)`: conditions `k ≡ 2 (mod 3)`, `k ≡ 3 (mod 5)`, i.e. `k ≡ 8 (mod 15)`;
  e.g. `15 ∈ A(−7)`, `15 ∈ A(23)`.
- `J=3`, chain `(3,5,17)`: add `k ≡ 2^{15} ≡ 9 (mod 17)`; class `k ≡ 128 (mod 255)`;
  e.g. `255 ∈ A(−127)`, `255 ∈ A(383)`, `255 ∈ A(−382)` (all verified).
- `J=4`, chain `(3,5,17,257)`: add `k ≡ 2^{255} ≡ 129 (mod 257)`; a class modulo
  `65535` exists **[PROVED by CRT]**; the least positive representative `32768 = 2^{15}`
  is the excluded homogeneous case, but the class contains infinitely many
  `K_remaining` integers, for which the length-4 tower works **[PROVED]**.

A search over the known Fermat prime divisors
`{3,5,17,257,65537,641,6700417,274177}` (levels 1–7) and `−500 ≤ k ≤ 500` found,
for `k ∈ K_remaining`, maximum tower length 3, attained only at `k ≡ 128 (mod 255)`
above **[COMPUTED]** (finite search; says nothing about levels ≥ 8 or other prime
divisors of large Fermat numbers). Termination is typical in the data: e.g. for
`k = −7`, `15 ∈ A(−7)` but `2^{15}+7 = 32775 = 3·5²·19·23`, and the new prime divisors
have `ord_{19}(2)=18`, `ord_{23}(2)=11` — neither a multiple of `L_{15}=4`, indeed
neither `≡1 (mod 4)` — so *every* prime-adjoining route stops at 15, tower included
**[COMPUTED]**.

### 1.5 Honest assessment

- Step criterion: **[PROVED]** (§1.2). Finite towers: **[PROVED]** non-vacuous (§1.4).
- Infinite tower for a *fixed* `k ∈ K_remaining`: **[OPEN]**. It is equivalent to the
  supply statement: for each `j` there is a level `s` above the previous one with
  `gcd(F_s, 2^{N_{j−1}} − k)` having a prime factor, i.e. a prime divisor of the fixed
  integer `2^{N_{j−1}} − k` whose 2-power order exceeds all previous orders.
- Persistence heuristic: **[HEURISTIC, pessimistic]** Model a prime divisor `p` of
  `F_s` as dividing the random integer `2^N − k` with probability `~1/p`
  (and `0` if `p > 2^N`). With `ω(F_s)` typically `~ log log F_s ~ s` prime factors,
  each `≥ 2^{s+2}+1`, the expected number of hits at level `s` is `~ s·2^{−s}`,
  summable in `s`. The model predicts a fixed `k` admits only finitely many tower
  steps — consistent with the §1.4 search. This is a heuristic about *this* supply
  route, not a theorem; small prime factors of Fermat numbers are exactly where the
  model can fail, and no bound on the smallest prime factor of `F_s` strong enough
  to make the heuristic rigorous is known. **[OPEN]**

**Novelty statement.** Phase 12 pre-seed chains searched the general prime-adjoining
criterion and found no repeatable step; coherent pools enforced a subset product
modulo `lcm(p−1)`. The nested-order principle is different: it deletes the
old-prime condition entirely (nesting ⇒ `r ≡ 1 (mod L_n)`), replaces the pool search
by a one-integer gcd condition per step, and its candidate supply (Fermat prime
divisors, with exact prescribed orders) is unconditional. What remains open is
precisely that gcd supply — now isolated as a single explicit statement instead of a
system of congruences. **[CONDITIONAL on tower supply; OPEN]**

---

## 2. Prime-order coprime towers: compatibility for free, product condition remains

### 2.1 Exact congruences

Restrict to odd `k` (base 2) and primes `p ∈ P_k^{(2)}` whose order is an odd prime:
`d_p = ℓ_p` prime, `a_p ∈ [1,ℓ_p)`, `gcd(a_p,ℓ_p)=1`. For a set `S` of such primes
with *distinct* `ℓ_p` and `n = ∏_{p∈S} p`, membership is equivalent to

- **(P1)** `∀p∈S: ∏_{q∈S} q ≡ a_p (mod ℓ_p)`, equivalently (since `p ≡ 1 (mod ℓ_p)`)
  `∏_{q≠p} q ≡ a_p (mod ℓ_p)`.

**Compatibility is vacuous. [PROVED]** The CRT system `A ≡ a_p (mod ℓ_p)` is always
solvable (pairwise coprime moduli), giving a well-defined anchor `A_S mod ∏ℓ_p`.
This removes the joint-Chebotarev compatibility obstruction of Phase13 §1.3/§6(i)
(`a_p ≡ a_q (mod gcd(d_p,d_q))`), which is the main algebraic obstruction for general
orders. What remains is the fixed-point product condition (P1) itself — the same
shape as the network/coherent-pool obstruction, now with no compatibility pre-check.

Step form: adjoining one prime `r` (order `λ`) to `n ∈ A(k)` all of whose prime
factors have distinct prime orders works iff `r ∣ 2^n − k` and `r ≡ 1 (mod L_n)`,
`L_n = ∏ℓ_p` **[PROVED, specialisation of `preseed_adjoin_prime_iff`]**.

### 2.2 Necessary conditions [PROVED]

- If `r ∣ 2^n − k` and `λ = ord_r(2)` is prime with `λ ∣ n`, then `2^n ≡ 1 (mod r)`,
  so `k ≡ 1 (mod r)`, i.e. `r ∣ k−1`. For `r > |k−1|` this is impossible; hence in any
  tower step with large `r`, the new order `λ ∤ n`. (In particular the new prime order
  cannot be an old prime *factor* of `n` unless `r` is small.)
- Distinct prime orders are automatically unbounded along an infinite tower
  (consistent with Fact 0.2), but each individual order `ℓ` admits only the finitely
  many primes dividing `Φ_ℓ(2)`: supply must move to larger and larger `ℓ`.

### 2.3 Supply of prime-order admissible primes is a gcd condition — and it is sparse

`p` has `ord_p(2) = ord_p(k) = ℓ` (prime, `p ∤ ℓ`) iff `p` is a primitive prime divisor
of `gcd(Φ_ℓ(2), Φ_ℓ(k))`, `Φ_ℓ(x) = x^{ℓ−1}+⋯+1` **[PROVED, standard cyclotomic
prime-divisor lemma]**. `[COMPUTED]` For prime `ℓ < 200` and
`k ∈ {3,5,6,10,18}`, `gcd(Φ_ℓ(2),Φ_ℓ(k)) > 1` only at:

| k | (ℓ, gcd) hits |
|---|---|
| 3, 6 | (11,23), (23,47), (43,431), (83,167), (131,263), (179,359), (191,383) |
| 5, 10 | (179,359) |
| 18 | (3,7), (11,23), (23,47), (43,431), (73,439), (83,167), (131,263), (179,359), (191,383) |

In every hit the common prime is `ℓ`-minimal: `(p−1)/ℓ ∈ {2,6,10}` (mostly `2`, i.e.
`p = 2ℓ+1` with `ℓ` prime — a Sophie–Germain-shaped prime, where the condition
collapses to quadratic-residue conditions on `2` and `k`). Infinite supply through
`p = 2ℓ+1` would require infinitely many Sophie Germain primes **[OPEN, Dickson-type]**;
supply through larger cofactors has no fixed-field density theorem (the field
`ℚ(ζ_ℓ, 2^{1/ℓ}, k^{1/ℓ})` grows with `ℓ`). Combined with (P1), this route is
**[CONDITIONAL/OPEN]**, and strictly harder than §1: §1's candidates exist
unconditionally at every level and its old-prime condition is automatic, whereas
here both the supply *and* the product condition (P1) are open. Ranked below §1.

---

## 3. Composite 1-blocks: adjoining a block of divisors of `2^n − k` at once

### 3.1 Exact criterion

Let `n ∈ A(k)` be odd squarefree, `B` odd squarefree, `gcd(B,n)=1`, every prime
`r ∣ B` in `P_k^{(2)}`. Then `nB ∈ A(k)` iff

- **(B1)** `B ≡ 1 (mod ℓ_p)` for every `p ∣ n` (i.e. `B ≡ 1 (mod L_n)`, `L_n = lcm_{p∣n} d_p`);
- **(B2)** `nB ≡ a_r (mod d_r)` for every `r ∣ B`.

**[PROVED]** (Fact 0.1 per prime + CRT over the squarefree product.)
A concrete sufficient form: if every `r ∣ B` divides `2^n − k` (so `a_r ≡ n (mod d_r)`)
and `B ≡ 1 (mod lcm(L_n, d_r : r ∣ B))`, then (B1)(B2) hold and `nB ∈ A(k)` **[PROVED]**.
This relaxes the prime pre-seed step in exactly one place: a single prime need not be
`≡1 (mod L_n)`; the *block product* must be. It differs from coherent pools in that the
anchor is the existing member `n` (target residue for `B` is `1`, not an external `E`),
and from §1 in that no nesting of orders is assumed.

### 3.2 Necessary conditions [PROVED]

- If `gcd(n, L_n) = 1` (true when all `p ∣ n` are in `P_k^{(2)}`, since then
  `n ≡ a_p`, `gcd(a_p,d_p)=1`), then `nB ∈ A(k)` forces `B ≡ 1 (mod L_n)`.
- If all `r ∣ B` divide `2^n − k`, then `B ∣ 2^n − k`, so `B ≤ |2^n − k|`; combined with
  `B ≡ 1 (mod L')`, `L' = lcm(L_n, d_r)`, either `B = 1` or `L' < B ≤ |2^n − k|`.
- **New-order injection is forced:** if every `d_r ∣ L_n`, then every `r ∣ B` divides
  `2^{L_n} − 1`, a finite set; a squarefree block can use each such prime once, so an
  infinite chain of blocks must introduce prime divisors whose orders have new factors
  outside `L_n` infinitely often. (Same content as Fact 0.2, in block form.)

### 3.3 Assessment

Criterion **[PROVED]**; existence of a nontrivial block at each step **[OPEN]**.
This is the least novel of the three positive templates (it is the composite-step
closure of the pre-seed/coherent-pool ideas, with target 1), included because it is
the exact relaxation the prime-step search of Phase 12 did not test: Phase 12 tested
single primes `r` with `r ≡ 1` conditions and found no repeatable step in its range;
whether a *product* of prime divisors of `2^n − k` can be `≡1 (mod L')` at a step where
no single prime is, is a finite check per `n` that has not been carried out.
**[CONDITIONAL]** Ranked third: strictly more general than §1 (no nesting needed),
but pays for it with a subset-product condition modulo a modulus that grows with the
block itself.

---

## 4. Covering-system twists and fixed-modulus Chebotarev anchors: refuted

**Idea.** Replace the single anchor `A` by a covering system: assign each prime `p ∣ n`
a modulus `M_j` from a fixed finite family and a residue, hoping compatibility is
avoided because different primes use different cover classes.

**Refutation 1 (fixed moduli ⇒ finite). [PROVED]** If the family is finite, let
`M = lcm` of its moduli. The congruence needed at `p` is mod `d_p`, so a cover class
can only help if `d_p ∣ M_j ∣ M`. Hence `d_p ∣ M` for all `p` in the mechanism,
`p ∣ 2^M − 1`: finitely many such primes, and `L_n ∣ M` for every produced `n`,
contradicting infinitude by Fact 0.2. A covering twist with unbounded moduli is not a
new mechanism: `n` must simultaneously satisfy one class modulo each `d_p`, which is
again the CRT system of Fact 0.1 with its compatibility conditions. **[REFUTED as an
independent mechanism]**

**Refutation 2 (fixed-field Chebotarev cannot prescribe `a_p mod M`). [PROVED]**
The congruence `a_p ≡ c (mod M)` (with `M ∣ d_p`) is not detectable by `M`-th power
residue conditions on `2` and `k·2^{−c}` mod `p`, which are the only fixed-field
(Frobenius in `ℚ(ζ_M, 2^{1/M}, (k2^{−c})^{1/M})`) conditions available for fixed `M`.
Counterexample: `M=2`, `c=1`, `p=23`, `k₀=27`. Then `ord_{23}(2)=11`,
`2² = 4 ≡ 27 (mod 23)`, so `a_{23} = 2 ≢ 1 (mod 2)`; but `2` is a square mod 23
(`5²≡2`) and `k₀·2^{−1} ≡ 4·12 ≡ 2` is also a square. Both square conditions hold
while the prescribed log class fails. **[PROVED by computation]**
Hence any “prescribed partial anchor mod fixed `M` via Chebotarev” supply is either
false as stated or assumes the conclusion. (Cf. Phase12 §2(iv).) **[REFUTED]**

---

## 5. Elliptic / exponential polynomial curves: graph and genus ≥ 1 refuted, conic open

**Idea.** Force the prime pair (or tower primes) to lie on a fixed algebraic curve
`F(p,q) = 0` (elliptic/exponential-curve flavour), e.g. `q = f(p)` a polynomial, and
hope the curve supplies infinitely many prime pairs satisfying the log congruences.

**Necessary condition. [PROVED]** Suppose `(p,q)` is a reciprocal-type pair:
`p ∣ 2^q − k`, `q ∣ 2^p − k`, with `p ∤ k`, `q ∤ k`, and `F(p,q)=0` for a fixed
`F ∈ ℤ[X,Y]`. Modulo `d_p` we have `p ≡ 1` (as `d_p ∣ p−1`) and `q ≡ a_p`
(by the assumed divisibility at `p`). Hence
`0 = F(p,q) ≡ F(1, a_p) (mod d_p)`, i.e. **`d_p ∣ F(1, a_p)`**, and symmetrically
`d_q ∣ F(a_q, 1)`. **[PROVED]**

**Graph case `q = f(p)` (f polynomial): refuted. [REFUTED]** Here `F(1,x) = x − f(1)`,
so `a_p ≡ f(1) (mod d_p)`. As `p → ∞` along any infinite such family, `d_p → ∞`
(Fact 0.2 remark), and the representative of the fixed integer `f(1)` modulo `d_p` is
eventually either the fixed value `f(1)` (if `≥0`) or `d_p − |f(1)|`. Both are
endpoint cases (`min(a_p, d_p−a_p)` bounded), hence occur for only finitely many `p`
by endpoint finiteness (§0) unless `k` is a power of 2 — excluded. So no infinite
polynomial-graph pair family exists in `A(k)` for `k ∈ K_remaining`. **[PROVED]**
(In particular Sophie–Germain-type *linear* relations `q = 2p+1` cannot rescue a pair
mechanism either: `f(1)=3` gives `a_p ≡ 3 (mod d_p)`, an endpoint case. This is
independent of the open infinitude of Sophie Germain primes.)

**Genus ≥ 1: refuted modulo Siegel. [REFUTED*]** Prime pairs are integral points on
the affine curve `F=0`. By Siegel's theorem on integral points, an (irreducible)
affine curve of genus `≥1` has only finitely many integral points. Hence no fixed
elliptic (genus-1) curve can supply infinitely many prime pairs at all, before any
logarithmic condition is imposed. (*Uses Siegel's theorem, standard literature, not
formalised here.)

**Conic (genus 0, non-graph) case: necessary condition only. [OPEN]** If `F` is a
conic, `G(x) := F(1,x)` has degree `≤2`. If `G(a_p) = 0` then `a_p` is among finitely
many roots of the fixed nonzero polynomial `G` (nonzero unless `X−1 ∣ F`), again an
endpoint case, finite. Otherwise `d_p ≤ |G(a_p)|` with `a_p < d_p` — possible for
degree 2, so no contradiction yet. Whether infinitely many prime pairs lie on a conic
*and* satisfy `d_p ∣ G(a_p)` (with the symmetric condition) is **[OPEN]**; prime values
of binary quadratic forms are already open in this generality. The “exponential
curve” variant, where the relation involves `2^p` itself rather than `p,q`
polynomially, is just the original divisibility rewritten; no supply theorem for it
is known, and it inherits the same log condition. **[HEURISTIC: no new supply]**

---

## 6. LTE / Hensel lifting and fixed prime-power backbones: refuted (already in Lean)

**Idea.** Build infinitely many `n` with a fixed prime power `q^e ∣ n`, `e → ∞`
(pure prime-power family `n = q^e·s` with fixed `q`, possibly varying cofactor `s`),
using LTE to lift `q`-divisibility of `2^n − k` to higher powers.

**Necessary condition. [PROVED-LEAN]** For every odd prime `q` and every
`n ∈ A(k)` with `q^e ∣ n`: `q^e ∣ k^{q−1} − 1`
(`odd_prime_pow_dvd_k_pow_pred_sub_one`, `StructuralTheorems.lean:35`).
*Proof idea (in tree):* raise `2^n ≡ k (mod q^e)` to `q−1`; the left side is `1`
because `φ(q^e)=q^{e−1}(q−1) ∣ n(q−1)`.

Consequences **[PROVED]**:

- If `k^{q−1} ≠ 1` in `ℤ`, then `e ≤ v_q(k^{q−1}−1)`: the `q`-exponent of *any* member
  of `A(k)` is bounded by a constant depending only on `(k,q)`. A fixed prime-power
  backbone with `e→∞` is therefore impossible — for pure powers `n=q^e` and equally
  for `n = q^e·s` with arbitrary cofactor `s`.
- `k^{q−1} = 1` in `ℤ` forces `k = ±1` (for odd `q`, `q−1` is even). Both are outside
  `K_remaining`. The unique surviving instance is the known torsion exception:
  `k=−1`, `q=3`, where LTE gives `v₃(2^{3^e}+1)=e+1` and `3^e ∈ A(−1)` (Novák).
  This exception *proves the rule*: unbounded backbone exponent needs `k` torsion
  modulo the backbone prime in the strong sense `k^{q−1}=1` over `ℤ`.
- Pure powers `n=q^e` additionally need `q ∣ k−2` (mod `q`: `2^{q^e}≡2`, so
  `q ∣ 2^{q^e}−k` gives `q ∣ k−2`) **[PROVED]** — only finitely many candidate `q` for
  fixed `k`, each then bounded as above.
- LTE/Hensel *does* lift prime powers dividing `2^n−k` for `n` in a suitable
  progression modulo `ord_{q^e}(2)` (when the `q`-adic log of `k` base 2 exists to
  that precision). But membership requires `q^e ∣ n`, not merely `q^e ∣ 2^n−k`;
  the bound above shows the two requirements collide after boundedly many lifts.
  Wieferich-type primes (`q² ∣ k^{q−1}−1`) permit `e=2` in principle — still bounded
  per fixed `q`.

**Verdict: [REFUTED]** for every `k ∈ K_remaining`, for both the pure-power and the
fixed-backbone-with-cofactor families. Any infinite family must use unboundedly many
distinct primes (or unboundedly large primes), never an unbounded power of a fixed one.

---

## 7. Variable-anchor families: refuted as stated; only the CRT anchor survives

**Idea.** Let the anchor `A_j` (the common residue `n ≡ A_j`) vary with the stage `j`,
hoping a moving target evades the homogeneity rigidity (Phase13 Fact 0.5).

**Refutation of the naive form. [PROVED]** For a *fixed* prime `p ∤ k`, every
`n ∈ A(k)` with `p ∣ n` satisfies `n ≡ a_p (mod d_p)` with the *same* `a_p` (Fact 0.1).
The anchor modulo `d_p` cannot vary from one member to the next if `p` recurs.
Variation is possible only (i) across different primes, or (ii) modulo larger and
larger moduli (new prime factors of `L_n`). Both are exactly the CRT anchor
`A_S mod L_S` already present in §1–§3: in §1, `A` at stage `j` is `N_j` itself and
its residue mod `2^{t_i}` stabilises once `i ≤ j` (since later primes are `≡1`); in
§2 it is the CRT class of the `a_p`; in §3 it is `n mod L_n`, preserved by `B≡1`.
A “variable anchor” that changes the residue at a recurring prime is impossible;
one that only grows the modulus is a reformulation, not a mechanism. **[REFUTED as an
independent mechanism; PROVED as the CRT restatement above]**

---

## 8. Ranking and the single recommended formalisable theorem

| Rank | Mechanism | Status | Exact remaining obstruction |
|---|---|---|---|
| 1 | Nested-order tower, 2-power (Fermat) chain (§1) | Step **[PROVED]**; finite towers **[PROVED]**; infinite **[OPEN]** | `gcd(F_s, 2^N−k)>1` at a new level `s`, for each step |
| 2 | Prime-order coprime tower/block (§2) | Compatibility **[PROVED]** vacuous; supply **[OPEN]** | `(P1)` product fixed point + prime-order supply `gcd(Φ_ℓ(2),Φ_ℓ(k))` |
| 3 | Composite 1-blocks from divisors of `2^n−k` (§3) | Criterion **[PROVED]**; existence **[OPEN]** | Block `B≡1 (mod L')`, `B ∣ 2^n−k`, `B>1` |
| 4 | Covering-system / fixed-modulus Chebotarev anchor (§4) | **[REFUTED]** | Finite moduli ⇒ bounded orders ⇒ finite; `𝔽_p` counterexample mod 2 |
| 5 | Elliptic / polynomial-curve pairs (§5) | Graph **[REFUTED]**; genus ≥1 **[REFUTED*]**; conic **[OPEN]** | `d_p ∣ F(1,a_p)`; integral points finite (Siegel) |
| 6 | LTE lifting / fixed prime-power backbone (§6) | **[REFUTED]**, bound **[PROVED-LEAN]** | `q^e ∣ n` forces `q^e ∣ k^{q−1}−1` |
| 7 | Naive variable anchor (§7) | **[REFUTED]** as independent mechanism | Recurring prime's anchor is constant mod `d_p` |

Rationale for rank 1: it is the only candidate that (a) has a complete proved step
criterion with hypotheses on the new prime alone, (b) has unconditional candidate
supply at every level (Fermat prime divisors with exact orders), (c) is non-vacuous
for `K_remaining` at length 3 (computed, §1.4), and (d) reduces the entire open
content to one explicit gcd at each step. Its heuristic outlook (§1.5) is pessimistic
for *fixed* `k`, but unlike ranks 4–7 it is not refuted, and unlike ranks 2–3 it has
no auxiliary subset-product/fixed-point condition.

### Recommended next theorem (the one recommendation)

Formalise the 2-power nested step for the *odd part order*, which is exactly the
Step Theorem of §1.2 specialised to powers of 2 — the form in which the tower search
of §1.4 is phrased and in which condition (C) of `preseed_adjoin_prime_iff` disappears:

```lean
theorem nested_two_pow_order_adjoin_mem_A {k : ℤ} {n r t T : ℕ}
    (hn : n ∈ A k) (hn1 : 1 ≤ n)
    (hr : r.Prime) (hrn : ¬ r ∣ 2 * n)
    (hordn : orderOf (2 : ZMod (oddPart n)) ∣ 2 ^ t)
    (hrord : orderOf (2 : ZMod r) = 2 ^ T)
    (htT : t ≤ T)
    (hrdvd : (r : ℤ) ∣ (2 : ℤ) ^ n - k) :
    n * r ∈ A k
```

Proof route (all ingredients already in the tree): apply
`preseed_adjoin_prime_iff hn1 hr hrn`; discharge the `2`-part by
`two_pow_dvd_k_of_mem_A hn (Nat.ordProj_dvd n 2)`; discharge `r ∣ 2^n − k` by
assumption; for the odd-part congruence, extract `2^n ≡ k (mod oddPart n)` from
`hn` and `oddPart n ∣ n`, then show
`orderOf (2 : ZMod (oddPart n)) ∣ n * (r − 1)` via
`hordn ∣ 2^t ∣ 2^T = hrord ∣ r − 1` (last step `ZMod.orderOf_dvd_card_sub_one`),
hence `(2^n)^r = 2^n · 2^{n(r−1)} ≡ 2^n ≡ k` by `orderOf_dvd_iff_pow_eq_one`.
No new axioms enter; `#print axioms nested_two_pow_order_adjoin_mem_A` should list
only `propext`, `Classical.choice`, `Quot.sound`. This theorem is the formalisable
core of rank 1: combined with “prime divisors of Fermat numbers have 2-power order”
(it is immediate that `orderOf (2 : ZMod r) = 2^(s+1)` for `r ∣ 2^(2^s)+1`), it turns
every future tower search into the single gcd check `r ∣ 2^n − k`, and it is the
precise point at which the open supply question of §1.5 attaches.
