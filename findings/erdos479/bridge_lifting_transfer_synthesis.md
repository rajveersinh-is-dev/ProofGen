# Bridge Synthesis — Track A (Lifting Dichotomy) × Track B (Prime-Power Gap / Exact Power Transfer)

Formalized in `ProofGen/Erdos479/BridgeLiftingTransfer.lean` (imported by
`Main.lean` and the root `ProofGen.lean`). Notation: `A k = {n > 0 : n ∣ 2^n − k}`,
`W_k^* = wieferichOrderPrimes k`, `X(n) = outsideOrderIndex n`.
The distinguished prime in `k = ±ℓ^a`, `k = 2 ± ℓ^a` is `ℓ`; test primes are `q, p`.

> **Phase 6 caveat (read first).** Phase 6 (`Phase6LiftingDichotomy.lean`) proved
> `orderOf_k_mod_oddPart_eq_outsideOrderIndex`: for every `n ∈ A k`,
> `ord_{oddPart n}(k) = X(n)`, and hence `infinite_A_iff_unbounded_outsideOrderIndex`:
> for `k ∉ {-1,0,1}`, `(A k).Infinite ↔ X(n) unbounded on A k`. The `W_k^*`
> alternative in the Phase 5 dichotomy
> (`infinite_imp_unbounded_outsideOrderIndex_or_infinite_wieferichOrderPrimes`)
> is therefore **eliminated**. The bridge theorems below are still stated and
> proved in Track-A-native form (they identify exactly which primes may occur
> squared, and how `W^*` behaves under `c ↦ c^m`), but any consequence of the
> shape "infinite ⇒ X unbounded or infinite W\*" now collapses to "infinite ⇒
> X unbounded" whenever the base is outside `{-1,0,1}`
> (see `unbounded_outsideOrderIndex_pow_of_infinite`).

## Q1. Prime-power structure of `k` vs. `W_k^*` and `X(n)`

### `k = ±ℓ^a` (`ℓ` odd prime, `a ≥ 1`): the distinguished prime is invisible

Since `ℓ ∣ k`, `not_dvd_of_mem_A_of_odd_prime_dvd_k` gives `ℓ ∤ n` for all
`n ∈ A k`. Formalized (`hk : k = (ℓ:ℤ)^a ∨ k = -((ℓ:ℤ)^a)`):

- `not_prime_dvd_mem_A_of_prime_pow_abs`: `ℓ ∤ n` for `n ∈ A k`.
- `prime_pow_abs_not_mem_oddPrimeSupport`: `ℓ ∉ oddPrimeSupport n`, so `ℓ`
  never contributes to `Λ(n) = lcm_{q∈oddPrimeSupport} ord_q(2)`, hence not to
  `X(n)` or `U(n)` either.
- `prime_pow_abs_not_mem_wieferichOrderPrimes`: `ℓ ∉ W_k^*` (definition requires `ℓ ∤ k`).
- `mul_prime_pow_abs_not_mem_A`: every same-prime boost `M * ℓ^a ∈ A k`
  (`a ≥ 1`) is vacuous.

Complement (Phase 6, positive sign): `prime_pow_outsideOrderIndex_eq` gives, for
`k = ℓ^a` and `n ∈ A k`,
`X(n) = L_ℓ / gcd(L_ℓ, a)` with `L_ℓ = lcm_{q ∈ oddPrimeSupport n} ord_q(ℓ)`.
Together with invisibility of `ℓ` itself, the whole `X(n)`-unboundedness that
witnesses infinitude of `A(±ℓ^a)` must come from other primes `q ≠ ℓ`:
either `ord_q(ℓ^a)`-lcm escaping `gcd(·, n)` (the `X` branch), or — in Phase 5
language — infinitely many `q ∈ W_{±ℓ^a}^*` with `q^2 ∣ n`. Post-collapse, only
the first can occur.

For a general test prime `q` (odd, `q ∣ n ∈ A k`, hence `q ∤ k`):
`q^e ∣ n` forces `e ≤ v_q(k^{ord_q(k)} − 1)` (`factorization_le_of_pow_dvd_mem_A`;
the same cap is Phase 6's `single_prime_exponent_le_factorization`), and
`q^2 ∣ n ⇒ q ∈ W_k^*` (`mem_wieferichOrderPrimes_of_pow_two_dvd_of_mem_A`).
So `W_k^*` is exactly the set of odd primes that *may* occur squared in `A k`;
for `k = ±ℓ^a` this is a condition on `(±ℓ^a)^{ord_q(k)} − 1`, with `q = ℓ` excluded.

### `k = 2 ± ℓ^a`: the distinguished prime is the seed, and `W^*` is a lifting condition at `ℓ`

Here `ℓ ∣ 2 − k`, `ℓ ∤ k` (`not_int_prime_dvd_of_dvd_two_sub`), and
`ord_ℓ(k) = ord_ℓ(2)` (`orderOf_eq_orderOf_two_of_dvd_two_sub`). Also
`ℓ ∈ A k` (`prime_mem_A_two_add_prime_pow`, `prime_mem_A_two_sub_prime_pow`).
General gap criteria (hypothesis `(ℓ:ℤ) ∣ 2 − k`):

- `mem_wieferichOrderPrimes_iff_of_dvd_two_sub`:
  `ℓ ∈ W_k^* ↔ ℓ^2 ∣ k^{ord_ℓ(2)} − 1`.
- `prime_sq_mem_A_iff_mem_wieferich_of_sq_dvd_two_sub`: if `ℓ^2 ∣ 2 − k`
  (i.e. `a ≥ 2` in `2 ± ℓ^a`), then **`ℓ^2 ∈ A k ↔ ℓ ∈ W_k^*`** — forward by the
  valuation cap, backward by `prime_sq_mem_A_iff` + `ord_ℓ(2) ∣ ℓ − 1`.
  Specialized: `prime_sq_mem_A_iff_wieferich_two_add_prime_pow`,
  `prime_sq_mem_A_iff_wieferich_two_sub_prime_pow`.
- Exponent cap at `ℓ`: every `n ∈ A k` (`k ∉ {-1,1}`) has
  `v_ℓ(n) ≤ v_ℓ(k^{ord_ℓ(2)} − 1)`, a finite bound; if `v_ℓ(n) ≥ 2` then `ℓ ∈ W_k^*`.

**Boundary exception.** `k = 2 − 3^1 = −1` is the unique `2 ± ℓ^a` with
`k^{ord_ℓ(k)} − 1 = 0` (`ord_3(−1) = 2`, `(−1)^2 − 1 = 0`): there `3 ∈ W_{−1}^*`
and `3^e ∈ A(−1)` for all `e` (Novák numbers), so no finite `ℓ`-adic cap exists.
This is why the cap lemmas require `k ≠ −1, 1` (for `2 ± ℓ^a` with `ℓ` odd,
`k = 1` never occurs, and `k = −1` occurs only for `(ℓ,a) = (3,1)` in the minus sign).

Contribution to `X(n)`: by the Phase 6 collapse identity
`X(n) = ord_{oddPart n}(k) = lcm_{q ∈ oddPrimeSupport n} ord_q(k)`, the prime
`ℓ ∣ n` contributes exactly `ord_ℓ(2)` to that lcm when `ℓ ∣ n` (possible here,
unlike `±ℓ^a`). Unboundedness of `X(n)` on `A(2 ± ℓ^a)` therefore cannot be
witnessed by `ℓ`-powers alone (capped above); it needs other primes
`q` with `ord_q(k)` escaping divisibility by `n` — equivalently, via
`orderOf_k_eq_orderOf_two_div_gcd_of_mem_A` per prime, `ord_q(2)` escaping
`gcd(ord_q(2), n)`.

## Q2. Does the cap + exact transfer move infinitude or constrain `W^*`?

`exact_power_transfer_mem_A_iff`: for `c ≠ 0`, `t ∈ A c`, `m ≥ 1`,
`m*t ∈ A(c^m)` iff (`2 ∣ m → Even c`) and for every odd prime `p ∣ m`,
`p ∤ c` and `ord_p(2^t * c⁻¹) ∣ m`. Findings:

1. **Infinitude is *not* transferred automatically.** The element
   `2^t * c⁻¹ ∈ ZMod p` depends only on `t mod ord_p(2)` (hence on `t mod (p−1)`),
   so alignment is a union of residue classes for `t`. Transfer of infinitude
   (`power_transfer_infinite_of_infinite_A`) needs *infinitely many aligned*
   `t ∈ A c` — an equidistribution-type input that infinitude of `A c` alone
   does not supply. The cap (`orderOf_k_prime_pow_eq_of_mem_A`) does not change
   this: it constrains exponents inside `A(c^m)` after transfer, not the
   alignment before it.
2. **Gap-prime exponent, exactly.** For odd prime `ℓ ∣ 2 − k`, `t ∈ A k`:
   `mem_A_pow_prime_iff_orderOf_two_dvd`:
   `ℓ*t ∈ A(k^ℓ) ↔ ord_ℓ(2) ∣ t − 1`
   (since `k ≡ 2 [MOD ℓ]`, the ratio is `2^{t−1}` in `ZMod ℓ`, whose order
   divides both `ℓ` and `ℓ−1`, hence is 1). In particular if `ℓ ∣ t` then
   alignment is automatic (`ℓ ∣ 2^t − k` gives `2^t ≡ 2 [MOD ℓ]`).
3. **Even exponents / odd bases.** `not_mul_mem_pow_of_odd_of_two_dvd`:
   `¬Even c`, `2 ∣ m`, `t ∈ A c` ⇒ `m*t ∉ A(c^m)`. For `c = ±ℓ^a` (`ℓ` odd)
   no even `m` transfers anything; for `m` divisible by `ℓ` itself, transfer
   from `c = ±ℓ^a` is also impossible (`ℓ ∣ c` violates the exact condition).
4. **`W^*` is nailed down under `c ↦ c^m`.** Let `d = ord_q(c)`,
   `g = gcd(d, m)`, `s = m/g`. Then `(c^m)^{ord_q(c^m)} = (c^d)^s`, and:
   - `wieferichOrderPrimes_subset_pow`: `W_c^* ⊆ W_{c^m}^*` for all `m ≥ 1`.
   - `mem_wieferichOrderPrimes_pow_imp_mem_wieferichOrderPrimes_of_not_dvd`:
     if `q ∈ W_{c^m}^*` and `q ∤ s`, then `q ∈ W_c^*`. Proof: the geometric sum
     `∑_{i<s} (c^d)^i ≡ s ≢ 0 [MOD q]` is prime to `q`, so `q^2 ∣ (c^d)^s − 1`
     forces `q^2 ∣ c^d − 1` (no LTE needed).
   - `mem_wieferichOrderPrimes_pow_iff_of_not_dvd`: per-prime iff under `q ∤ s`.
     Since `1 ≤ s ≤ m`, this holds for **all `q > m`**.
   - `wieferichOrderPrimes_pow_infinite_iff`: `W_{c^m}^*` infinite ⟺ `W_c^*` infinite.
   - `unbounded_outsideOrderIndex_pow_of_finite_wieferich` /
     `unbounded_outsideOrderIndex_pow_of_aligned_infinite`: the Track-A-native
     dichotomy corollary (finite `W_c^*` + infinite (resp. aligned-infinite
     transferred) `A(c^m)` ⇒ `X` unbounded on `A(c^m)`). Post-Phase-6 this is
     subsumed by `unbounded_outsideOrderIndex_pow_of_infinite` (no `W^*`
     hypothesis needed), recorded for provenance.

So the cap + transfer *constrain* `W^*` sharply (invariance of infinitude,
per-prime iff for `q > m`), but they do not manufacture infinitude: the missing
input remains infinitely many aligned `t ∈ A c` (residue-class equidistribution),
or a direct `X`-unboundedness construction on `A(c^m)`.

## Q3. Boosting at `n = M * p^a`: both conditions, finiteness, and `H_seeded_noncoprime_adjoin`

Cleaned form (`mul_prime_pow_mul_prime_pow_mem_A_iff`, from
`non_coprime_odd_prime_pow_mul_mem_A_iff` + `oddPart`/`factorization` removal):
for odd prime `p ∤ M`, `M * p^a ∈ A k` (`a ≥ 1`), `e ≥ 1`,

`(M * p^a) * p^e ∈ A k ⟺ p^{a+e} ∣ k^{p−1} − 1 ∧ ord_{oddPart M}(k) ∣ p^e − 1.`

(The `2`-part of `M` drops out because `2^{v_2(n)} ∣ k`; `ord_M(k)` in the
`adjoin_odd_prime_pow_boost_iff` formulation is `k^{p^e} ≡ k [MOD M]`.)

- **Condition (i) is a hard valuation ceiling.** It bounds `a + e ≤ v_p(k^{p−1} − 1)`,
  and membership of the boosted element gives the sharper cap
  `a + e ≤ v_p(k^{ord_p(k)} − 1)` via `factorization_le_of_pow_dvd_mem_A`.
  Hence `mul_prime_pow_not_mem_A_of_gt_bound`: `M * p^e ∉ A k` for
  `e > v_p(k^{ord_p(k)} − 1)` — for *every* fixed `M`.
- **Condition (ii) is a step-size congruence.** It depends only on `M, e`
  (not on `a`): `orderOf_prime_dvd_of_prime_pow_boost` formalizes
  `ord_{(ord_{oddPart M}(k))}(p) ∣ e`. In particular a necessary condition for
  any successful boost at `M` is `gcd(p, ord_{oddPart M}(k)) = 1`
  (else `p^e ≡ 1` is impossible modulo that order). The minimal feasible
  step is the multiplicative order of `p` modulo `ord_{oddPart M}(k)`
  (when it exists); taking that minimal step repeatedly still terminates by (i).
- **Finite vs. infinite chains.** Iterating boosts at the *same* `(M, p)`
  strictly increases `a` with `M` fixed, contradicting the ceiling:
  `not_pure_prime_pow_chain` — no strictly increasing sequence in `A k`
  (`k ∉ {-1,1}`) consists entirely of `M * p^{a_i}` with fixed `M`, odd prime `p`.
- **Connection to `H_seeded_noncoprime_adjoin`.**
  `exists_chain_not_pure_prime_pow_of_H_seeded`: the infinite strict chain from
  `H_seeded_noncoprime_adjoin_iff_chain` is never a pure prime-power boost
  chain. Any seeded witness must therefore infinitely often multiply by a
  `Q` that either introduces a new odd prime factor or raises the `2`-part
  (itself capped by `v_2(k)` via `two_pow_dvd_k_of_mem_A` for `k ≠ 0`).
  Boosting (`adjoin_odd_prime_pow_boost_iff`) can serve as a *local repair /
  exponent-adjustment step* inside a seeded strategy, but it cannot be the
  engine of infinitude at a single prime. This matches the fixed-support
  barrier `finite_mem_A_of_primeFactors_subset`: infinite `A k` needs
  infinitely many distinct prime factors.

## Candidate bridge theorem index (all in `BridgeLiftingTransfer.lean`)

| Theorem | Content |
|---|---|
| `pow_orderOf_sub_one_ne_zero` | `k^{ord_q(k)} − 1 ≠ 0` for `k ∉ {-1,1}`, `q ∤ k` |
| `factorization_le_of_pow_dvd_mem_A` | `q^e ∣ n ∈ A k ⇒ e ≤ v_q(k^{ord_q(k)}−1)` |
| `mem_wieferichOrderPrimes_of_pow_two_dvd_of_mem_A` | `q^2 ∣ n ∈ A k ⇒ q ∈ W_k^*` |
| `not_prime_dvd_mem_A_of_prime_pow_abs` | `k=±ℓ^a ⇒ ℓ ∤ n` on `A k` |
| `prime_pow_abs_not_mem_oddPrimeSupport` | `k=±ℓ^a ⇒ ℓ ∉ oddPrimeSupport n` (no `Λ/X/U` contribution) |
| `prime_pow_abs_not_mem_wieferichOrderPrimes` | `k=±ℓ^a ⇒ ℓ ∉ W_k^*` |
| `mul_prime_pow_abs_not_mem_A` | `k=±ℓ^a ⇒ M*ℓ^a ∉ A k` (`a≥1`) |
| `not_int_prime_dvd_of_dvd_two_sub` | `ℓ∣2−k ⇒ ℓ∤k` |
| `orderOf_eq_orderOf_two_of_dvd_two_sub` | `ℓ∣2−k ⇒ ord_ℓ(k)=ord_ℓ(2)` |
| `mem_wieferichOrderPrimes_iff_of_dvd_two_sub` | `ℓ∣2−k ⇒ (ℓ∈W_k^* ↔ ℓ^2∣k^{ord_ℓ(2)}−1)` |
| `prime_sq_mem_A_iff_mem_wieferich_of_sq_dvd_two_sub` | `ℓ^2∣2−k ⇒ (ℓ^2∈A k ↔ ℓ∈W_k^*)` |
| `prime_sq_mem_A_iff_wieferich_two_add/sub_prime_pow` | specialized to `2±ℓ^a`, `a≥2` |
| `wieferichOrderPrimes_subset_pow` | `W_c^* ⊆ W_{c^m}^*` |
| `mem_wieferichOrderPrimes_pow_imp_..._of_not_dvd` | converse if `q∤m/gcd(ord_q c,m)` |
| `mem_wieferichOrderPrimes_pow_iff_of_not_dvd` | per-prime iff |
| `wieferichOrderPrimes_pow_infinite_iff` | infinitude of `W^*` invariant under `c↦c^m` |
| `unbounded_outsideOrderIndex_pow_of_finite_wieferich` | dichotomy form (pre-collapse) |
| `unbounded_outsideOrderIndex_pow_of_aligned_infinite` | aligned-transfer form |
| `unbounded_outsideOrderIndex_pow_of_infinite` | Phase 6 collapse corollary |
| `not_mul_mem_pow_of_odd_of_two_dvd` | even `m`, odd `c`: no transfer |
| `mem_A_pow_prime_iff_orderOf_two_dvd` | `ℓ∣2−k`: `ℓt∈A(k^ℓ) ↔ ord_ℓ(2)∣t−1` |
| `mul_prime_pow_mul_prime_pow_mem_A_iff` | cleaned boost iff (both conditions) |
| `mul_prime_pow_not_mem_A_of_gt_bound` | pure-boost valuation ceiling |
| `not_pure_prime_pow_chain` | no infinite fixed-`(M,p)` boost chain |
| `exists_chain_not_pure_prime_pow_of_H_seeded` | `H_seeded` chain is never pure-boost |
| `orderOf_prime_dvd_of_prime_pow_boost` | minimal step: `ord_{ord}(p) ∣ e` |

## What remains open (not claimed here)

1. Infinitely many *aligned* `t ∈ A c` for a given transfer exponent `m`
   (residue-class equidistribution of `A c` modulo `lcm_{p∣m}(p−1)`-type moduli).
2. A direct construction of `n ∈ A k` with `X(n)` arbitrarily large for
   `k ∈ K_remaining` (equivalently, by Phase 6 collapse, infinitude itself),
   in particular for `k = ±ℓ^a` and the `2 ± ℓ^a` gap family beyond the
   known CRT pairs (`crt_prime_pair_gap_family_mem_A` and signed analogues).
3. Whether `W_k^*` is infinite for any given remaining `k` — now known to be
   *equivalent* across `k = c^m` (this file), but equivalent to a
   Wieferich-type infinitude that is itself open; post-collapse it is also
   decoupled from infinitude of `A k`.
