# Track D — Unconditional Exponent Alignment (`ExpFamAP`, `H_alt`)

Scope: `ProofGen/Erdos479/ReductionAudit.lean` (`ExpFamAP_implies_infinite`,
`H_alt_implies_infinite`, `erdos_479_reduced_to_H_alt_or_ExpFamAP`), with
`A(k) = {n > 0 : n ∣ 2^n − k}` and
`K_remaining = ℤ \ ({0,−1,1} ∪ {±2^i : i ≥ 1})`.

## Verdict

- `ExpFamAP k ⇒ (solutionSet k).Infinite` is sound and genuinely non-circular
  syntactically, but instantiating `ExpFamAP k` unconditionally is a
  simultaneous discrete-log/CRT problem of Artin–Chebotarev type. `[PROVED]`
  (implication formalized; hardness analysis below).
- `ExpFamAP` admits a strictly more general, still sufficient sequence form
  (`ExpFamSeq` / `ExpFamSeqOn` / `ExpFamPoly`), now formalized. Semantic
  strictness on `K_remaining` (a `k` with the weaker property but not
  `ExpFamAP`) is `[OPEN]`; the AP restriction is shown artificial by a proved
  geometric example at the solved case `k = −1`. `[PROVED]` (formalized below).
- No nontrivial infinite subclass of `K_remaining` with `ExpFamAP` is proved
  here, and none is known. Computation over representative `K_remaining`
  values finds no fixed-`D` AP surviving even 7 consecutive indices. `[OPEN]`
  for every fixed `k ∈ K_remaining` whether `ExpFamAP k` holds at all.

## 1. Why `ExpFamAP` is hard to instantiate

Recall the definition (`ReductionAudit.lean`, `ExpFamAP`):

```
∃ D > 0, s₀, ∀ t, ∃ Q odd, Q > 2^t, Q ∣ 2^(s₀+Dt) − k, and
∀ p^e ∣ Q (p odd prime), Q ≡ s₀+Dt [MOD ord_{p^e}(2)].
```

### 1.1 Reformulation: alignment is exact self-congruence

For odd `Q`, `ord_Q(2) = lcm_{p^e ∥ Q} ord_{p^e}(2)`, so the alignment clause
is equivalent to the single congruence

```
Q ≡ s [MOD ord_Q(2)]     (s := s₀ + Dt).
```

Hence a witness pair `(Q,s)` satisfies: `Q ∣ 2^s − k` and `s ≡ Q (mod ord_Q(2))`,
which is equivalent to `Q ∈ A(k)` and `s ≡ Q (mod ord_Q(2))`. `[PROVED]`
(the forward direction is the proof of `ExpFamAP_implies_infinite`, extracted
here as `mem_A_of_dvd_and_orderAlign`; conversely any `Q ∈ A(k)` with
`s ≡ Q (mod ord_Q(2))` gives `2^s ≡ 2^Q ≡ k (mod Q)`).

Consequences:

- **Divisibility and size alone are easy.** For fixed `k`, the odd part of
  `|2^s − k|` (which is `|2^s − k|` when `k` is odd, and `∼2^{s−v₂(k)}` when
  `s > v₂(k)`) exceeds `2^t` easily along `s = s₀+Dt`, and supplies a divisor.
  The entire difficulty is the second, self-referential congruence:
  `Q mod ord_{p^e}(2)` must equal the prescribed, comparatively tiny `s`
  simultaneously at every prime power `p^e ∥ Q`, where the moduli are
  *determined by `Q` itself*. `[PROVED]` (size remark elementary;
  equivalence above).
- **Discrete-log form.** For `p ∣ Q`, `p ∤ k` (else `p ∣ 2^s`), and
  `p ∣ 2^s − k` says `ind_p(k) ≡ s [MOD ord_p(2)]` whenever `k ∈ ⟨2⟩ mod p`.
  Alignment strengthens this to `Q ≡ ind_p(k) [MOD ord_p(2)]` for every
  `p ∣ Q` at once, and likewise modulo each `ord_{p^e}(2)`. `[PROVED]`
- **Cheap necessary conditions already bite.** Any infinite witness family in
  `A(k)` (`k ∉ {−1,0,1}`) must have unbounded prime support
  (`finite_mem_A_of_primeFactors_subset`,
  `odd_prime_pow_dvd_k_pow_pred_sub_one`: `p^{v_p(n)} ∣ k^{p−1} − 1`), and at
  least two odd prime factors of arbitrarily large `ord_p(k)`
  (`finite_mem_A_lt_two_large_order_primes` /
  `finite_mem_A_lt_two_large_order_two_primes`). The Bang bound
  (`bang_adjoin_index_bound`): `p ∣ oddPart n`, `d = ord_p(2)`,
  `r = d/gcd(d,n) = ord_p(k)`, gives `d < p ≤ |k^r − 1|`. Alignment forces
  `gcd(Q,d) = gcd(s,d)`, so `r = ord_p(2)/gcd(ord_p(2),s)`. `[PROVED]`
  (formalized in the cited Phase 4–5 theorems).

### 1.2 Contrast with Bang/Zsigmondy (`k = −2^i`)

For `k = −2^i`, `2^n − k = 2^i(2^{n−i} + 1)` is homogeneous. Bang's theorem
(base 2, formalized as `exists_prime_orderOf_two_eq` /
`exists_prime_dvd_two_pow_add_one`) gives, for `X = n − i ≠ 3`, a prime
`p ∣ 2^X + 1` with `ord_p(2) = 2X`. Then `2X ∣ p − 1` gives `p > n`, and the
lift `n ↦ np` preserves `n ∣ 2^n + 2^i` because the discrete log of `k`
modulo `p` is *forced*: `2^n = 2^i·2^X ≡ −2^i = k (mod p)`. The order is
prescribed first, the prime second — alignment is automatic. `[PROVED]`
(formalized in `NegTwoPow.lean`).

For `k ∈ K_remaining`, write `k = 2^a·u` with `|u| ≥ 3` (this is exactly what
`K_remaining` leaves). For odd `p` and `s ≥ a`,
`p ∣ 2^s − k ⟺ 2^{s−a} ≡ u [MOD p]`: `s` must be a discrete logarithm of the
*fixed* integer `u`, not of a power of 2. There is no cyclotomic factorization
of `2^s − k`, and Zsigmondy says nothing about prime divisors of this
inhomogeneous value with prescribed `ind_p(u)` and prescribed
`p [MOD ord_p(2)]`. Producing, for each `t`, even one prime `p > 2^t` with
`ind_p(k) ≡ s₀+Dt [MOD ord_p(2)]` and then assembling *all* prime factors of
a single divisor `Q` to satisfy the simultaneous system is a
Chebotarev/Kummer-type existence problem in the extensions
`ℚ(ζ_d, 2^{1/d}, k^{1/d})` as `d = ord_p(2)` varies — no unconditional theorem
of this input strength is available. `[OPEN]` (no such unconditional
mechanism is known; the statement that Bang alone cannot supply it is
`[PROVED]` by inspection of what Bang provides: orders modulo `2^N − 1`, not
discrete logs of `u`).

### 1.3 Why a fixed AP is especially rigid

Fix `D, s₀` and put `s_t = s₀ + Dt`. For a fixed odd prime `p ∤ k` with
`k ∈ ⟨2⟩ mod p`, `p` can divide `2^{s_t} − k` only when
`s_t ≡ ind_p(k) [MOD ord_p(2)]`: either never (if
`ind_p(k) ≢ s₀ [MOD gcd(ord_p(2), D)]`), or for `t` in a single residue class
modulo `ord_p(2)/gcd(ord_p(2),D)`. `[PROVED]` (elementary congruence
manipulation). But every prime factor of every witness `Q_t` must satisfy
this, *and* `Q_t ≡ s_t [MOD ord_p(2)]`. As `t → ∞` the witnesses need
ever-larger new primes (§1.1), each usable only on its own sparse residue
class of `t`, with `s_t` only linear in `t`. This is the precise sense in
which fixed-`D` progressions fail unless infinitely many primes dividing the
values `2^{s₀+Dt} − k` simultaneously satisfy the CRT alignment system —
which is the definition restated, not an unconditional construction. `[OPEN]`

## 2. Weaker sufficient conditions (formalized)

The proof of `ExpFamAP_implies_infinite` uses the AP only through the values
`s_t = s₀ + Dt`. Extracting that core (`mem_A_of_dvd_and_orderAlign`: odd
`Q ∣ 2^s − k` plus alignment at exponent `s` implies `Q ∈ A(k)`, for arbitrary
`s`) gives the following hierarchy, all proved in `ReductionAudit.lean`
(§2b, Track D additions):

- `ExpFamSeq k s`: `∀ t, ∃ Q` aligned at exponent `s t` with `Q > 2^t`.
  `ExpFamSeq_implies_infinite`. `[PROVED]`
- `ExpFamSeqOn k s T`: same, for `t ∈ T`, with `T` infinite.
  `ExpFamSeqOn_implies_infinite`. `[PROVED]` — this covers prescribed
  subsequences and prescribed density-1 index sets (take `T` of density 1;
  only infinitude of `T` is used). `[PROVED]`
- `ExpFamPoly k`: `ExpFamSeq` at `s t = s₀ + D·t^r` (`D > 0`, `r ≥ 1`).
  `ExpFamPoly_implies_infinite`; `ExpFamAP_implies_ExpFamPoly` (take `r = 1`);
  `ExpFamAP_implies_ExpFamSeq` (take `s t = s₀ + Dt`). `[PROVED]`
- Recurrence/geometric sequences are instances of `ExpFamSeq` for any
  prescribed `s : ℕ → ℕ` (e.g. `s_{t+1} = u·s_t + v`); no AP structure is
  needed anywhere. `[PROVED]` (by the same theorem).

### 2.1 Non-circularity discipline (essential caveat)

`ExpFamSeq` with `s` *existentially chosen from `A(k)`* collapses to
infinitude: if `A(k)` is infinite with an infinite odd subset (e.g. always
when `k` is odd, since then every element of `A(k)` is odd), taking
`s_t = Q_t ∈ A(k)` makes alignment `Q_t ≡ s_t` trivial. In particular the
unrestricted subsequence version `ExpFamSeqOn` with `s t = t` and
`T = A(k)`-shift is *equivalent* to infinitude — the same tautology that
killed `H_multi_pair` (`weakened_disjunction_iff_infinite`). `[PROVED]`
(quantifier inspection; cf. Phase 5 Group B). The non-circular content of
all of the above is therefore exactly the *prescribedness* of `s` (and `T`):
given by a finite-parameter formula (AP, polynomial, geometric/recurrence)
independently of the divisors `Q_t` being sought. Under that discipline the
weakenings are genuine: the exponent sequence may follow any explicit law,
and a density-1 *prescribed* `T` cannot encode a sparse `A(k)`. `[PROVED]`
(as a statement about the formalized implications and this quantifier
usage; semantic strictness on `K_remaining` remains `[OPEN]`, §2.2.)

### 2.2 Strictness status, and a proved geometric example

- `ExpFamAP ⇒ ExpFamPoly ⇒` (as classes of conditions) is formal;
  `ExpFamPoly k ∧ ¬ExpFamAP k` for some `k` is `[OPEN]` — no such `k` is
  known, in or out of `K_remaining`.
- The AP restriction is nevertheless proved artificial at the solved case
  `k = −1`: `expFamSeq_neg_one_three_pow : ExpFamSeq (-1) (fun r => 3^r)`.
  Witnesses: `Q_r = 2^(3^r) + 1` at exponent `s_r = 3^r`. Proof: for
  `p^e ∣ Q_r`, `d := ord_{p^e}(2)` divides `2·3^r` (since `2^(3^r) ≡ −1`) and
  is even (else `d ∣ 3^r`, forcing `1 ≡ −1 mod p^e`); write `d = 2·3^j`,
  `j ≤ r`. Both `Q_r` and `3^r` are `0 mod 3^j` (`3^(j+1) ∣ 2^(3^r)+1` via
  `three_pow_succ_dvd_two_pow_three_pow_add_one` and odd-power divisibility)
  and odd, hence congruent mod `2·3^j = d`. `[PROVED]` (formalized).
  So a geometric/recurrence exponent law succeeds at `k = −1` in cases
  (indeed all `r`) where AP alignment is only sporadic (§3).
- A further weakening is available on paper: alignment modulo `ord_p(2)`
  plus the Wieferich-type condition `p^{v_p(Q)} ∣ k^{p−1} − 1` already gives
  `Q ∈ A(k)` for odd `Q`, by `two_pow_mul_prod_prime_pow_mem_A_iff` with
  `a = 0`; and `ExpFamAP` implies it (reduce mod `ord_p(2)`, which divides
  `ord_{p^e}(2)` — `orderOf_two_zmod_dvd_of_dvd` — and apply
  `odd_prime_pow_dvd_k_pow_pred_sub_one`). This `ord_p`-only variant is not
  given a new Lean definition here. `[PROVED]` (implication, via cited
  theorems; formalization as a named definition `[OPEN]`/future work).

### 2.3 Recurrence (adaptive) alignment

The adaptive form `s_{t+1} = s_t + L_{Q_t}` with `L_Q = ord_Q(2)`, adjoining
one new prime `q ∣ 2^{s_{t+1}} − k` with `q ≡ 1 [MOD L_{Q_t}]` and
`Q_t ≡ s_{t+1} [MOD ord_q(2)]`, preserves the invariant
`Inv(Q_t, s_t)` (peer Track D derivation). `[PROVED]` as a conditional
step. But the needed prime `q` is exactly the unproved analytic input of
§1.2 (`q` must divide a prescribed inhomogeneous value in a prescribed
residue class), so this recurrence does not by itself instantiate anything
unconditionally. `[OPEN]`

## 3. Obstructions and computation

### 3.1 Prime and prime-power witnesses are finite (formalized)

- `prime_dvd_k_sub_two_of_prime_aligned`: if `p` is prime, `p ≠ 2`,
  `p ∣ 2^s − k`, and `p ≡ s [MOD ord_p(2)]`, then `p ∣ k − 2`.
  Proof: `ord_p(2) ∣ p − 1` gives `p ≡ 1`, hence `s ≡ 1 [MOD ord_p(2)]`,
  hence `2^s ≡ 2 [MOD p]`, hence `k ≡ 2 [MOD p]`. `[PROVED]`
- `prime_dvd_k_sub_two_of_prime_pow_aligned`: identical conclusion for a
  prime-power witness `Q = p^e` (`e ≥ 1`), by reduction modulo `ord_p(2)`
  (`p^e ≡ 1` there). `[PROVED]`
- `finite_prime_aligned_dvd_k_sub_two` (`k ≠ 2`): the set of such primes
  (over all `s`) is finite. `[PROVED]`

Corollaries: for `k ≠ 2`, `ExpFamAP` witnesses `Q_t > 2^t` cannot be prime
for large `t`, and prime-power witnesses can only use the finitely many
primes dividing `k − 2`. Genuinely composite witnesses with a nontrivial
cofactor modulo each `ord_p(2)` are unavoidable. `[PROVED]` (direct from
the above). For `k = −1` this leaves only `p = 3`: `3^m` is aligned at
exponent `s` iff `v₃(s) = m − 1` (using `ord_{3^m}(2) = 2·3^{m−1}` and
`ind_{3^m}(−1) ≡ 3^{m−1}`), so `3^{m−1} ≤ s` — exponential in `m`, incompatible
with a linear AP `s_t` and `3^m > 2^t` for large `t`. `[PROVED]` (elementary
order computation; compare the proved geometric family in §2.2, which uses
the full `2^(3^r)+1`, not `3^m`.)

For `k = −1` there is also a parity obstruction: at even `s` no aligned
odd `Q` exists at all, since `ord_{p^e}(2)` is even (`2^s ≡ −1 mod p^e`
precludes odd order) while `Q ≡ s [MOD 2]` would force odd = even.
`[PROVED]` (elementary; not separately formalized).

### 3.2 Computational search

Method (`erdos-479-research/research/computations/phase6_scripts/trackD_expFamAP_search.py`,
plus `trackD_dump.py`): Pollard-rho factor `oddpart(|2^s − k|)`, enumerate
*all* odd divisors `Q`, test alignment at exact exponents `v_p(Q)`
(sufficient: alignment at `e` implies alignment at all `e' ≤ e`, since
`ord_{p^{e'}}(2) ∣ ord_{p^e}(2)`), record the maximum aligned `Q` per `s`,
then scan AP parameters `(D, s₀)` for consecutive runs with `Q > 2^t`. `[COMPUTED]`

Results:

| case | range searched | best AP run (`D ≤ 16`, `s₀ ≤ 40`) |
|---|---|---|
| `k = 2` (solved, ∉ `K_remaining`) | `s ≤ 80`, `D ≤ 12`, `s₀ ≤ 20` | **42** at `(D,s₀)=(1,13)`; fails at `s=55` (`t=42`) |
| `k = 8` (solved, ∉ `K_remaining`) | `s ≤ 90` | **43** at `(2,5)`, reaching the search boundary with no failure seen |
| `k = −1` (solved, ∉ `K_remaining`) | `s ≤ 80` | **5** at `(6,3)`, `(12,15)`; aligned `Q` at odd `s` is usually just `3` or `9`, with sporadic large values at `s = 9, 27, 45` (`513`, `2^27+1`, `513`) |
| `k ∈ K_remaining` sample: `−12,−10,−9,−8,−7,−6,−5,−4,−3,3,5,6,7,9,10,12,14,15,18,20,21` | `s ≤ 90` | **≤ 6** in all cases (`k=18`: 6 at `(12,11)`; `k=−7, 15`: 5; most ≤ 4 or none) |
| `k = −2, −4, −16` (solved, ∉ `K_remaining`) | `s ≤ 90` | no run `≥ 4` |

Reading: (i) for `k = 2^i` the prime divisors of `2^{s−i} − 1` are
automatically aligned as *primes* (`ord_p(2) ∣ s−1` gives `s ≡ 1 ≡ p`), which
explains the long runs; the obstruction of §3.1 is vacuous exactly at
`k = 2` (and its analogues are the `2^i` mechanism). (ii) For every tested
`k ∈ K_remaining`, no AP survives 7 consecutive indices, and aligned
divisors are typically bounded small numbers (e.g. `Q = 3` for `k = 5`,
odd `s`) failing the `Q > 2^t` size requirement, with only sporadic larger
aligned divisors. `[COMPUTED]` — these are finite checks; `ExpFamAP k` for
any specific `k ∈ K_remaining` remains `[OPEN]` (a proof of failure for all
`(D,s₀)` would require ruling out `s₀ > 40` and arbitrarily large `t`), and
`ExpFamAP 2`, `ExpFamAP 8` are likewise `[OPEN]` despite long finite runs.

### 3.3 Answer to the subclass question

No nontrivial infinite subclass of `K_remaining` satisfying `ExpFamAP` (or
`ExpFamSeq`/`ExpFamPoly`) is established. The proved obstructions show any
such family must: use genuinely composite witnesses (§3.1); introduce
infinitely many new prime factors with at least two large-order primes
eventually (§1.1); and satisfy, for every `t`, the simultaneous system
`∀ p^e ∥ Q_t: Q_t ≡ s_t ≡ ind(k) [MOD ord_{p^e}(2)]` along the prescribed
sequence — the exact CRT alignment that no unconditional theorem currently
supplies (§1.2–1.3). `[PROVED]` (necessity of these features) / `[OPEN]`
(existence itself). A plausible route to existence for some `k` would
need a Chebotarev-type theorem producing prime divisors of `2^{s_t} − k` in
prescribed discrete-log classes with controlled cofactors, simultaneously
for all `t` — strictly beyond Bang/Zsigmondy/Dirichlet as used for
`k = ±2^i`. `[OPEN]`

## 4. Lean additions and verification

Added to `ProofGen/Erdos479/ReductionAudit.lean` (§2b; the file now also
contains the pre-existing Phase 6/7 material — only the §2b Track D block is
this track's contribution):

- `mem_A_of_dvd_and_orderAlign` — core alignment criterion, arbitrary `s`.
- `ExpFamSeq`, `ExpFamSeqOn`, `ExpFamSeq_implies_infinite`,
  `ExpFamSeqOn_implies_infinite`, `ExpFamAP_implies_ExpFamSeq`.
- `ExpFamPoly`, `ExpFamPoly_implies_infinite`, `ExpFamAP_implies_ExpFamPoly`.
- `orderOf_two_zmod_dvd_of_dvd`.
- `prime_dvd_k_sub_two_of_prime_aligned`,
  `prime_dvd_k_sub_two_of_prime_pow_aligned`,
  `finite_prime_aligned_dvd_k_sub_two`.
- `expFamSeq_neg_one_three_pow` (geometric example at `k = −1`), with helper
  `three_pow_succ_dvd_two_pow_pow_add_one_nat`.

No theorem statement in the file was weakened; `ExpFamAP`,
`H_alt_implies_infinite`, and `erdos_479_reduced_to_H_alt_or_ExpFamAP` are
unchanged. `Erdos479Statement` remains `[OPEN]`; nothing here proves it.

Verification (exact commands):

- `lake build ProofGen.Erdos479.ReductionAudit` — exit `0`
  ("Build completed successfully (5893 jobs)"), with only pre-existing
  linter warnings (long lines, header) in `ReductionAudit.lean` and its
  imports.
- Full `lake build` — exit `1`, failing only in
  `ProofGen/Erdos479/TransferAndMultiplicity.lean:973` inside pre-existing
  uncommitted modifications by other work (not touched by this track);
  all other targets, including this module, build.
- Axiom audit (`lake env lean` on a scratch file importing
  `ProofGen.Erdos479.ReductionAudit`, `#print axioms` for each new theorem
  above): every new theorem depends only on
  `[propext, Classical.choice, Quot.sound]`. No `sorry`, no custom axioms.

Computation scripts: `trackD_expFamAP_search.py`, `trackD_dump.py` in
`erdos-479-research/research/computations/phase6_scripts/`.
