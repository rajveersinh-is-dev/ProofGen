# Research Track C — Higher-Order Monomial Chains (`d ≥ 2`)

Scope: `ProofGen/Erdos479/CyclotomicObstructions.lean`,
`ProofGen/Erdos479/OrderLiftingAndShift.lean`, plus the Phase 6 excess-height
theorem in `Phase6MonomialAndAlignment.lean` (present in the workspace).
New formalization: `ProofGen/Erdos479/HigherOrderMonomialChains.lean`
(imported in `Main.lean`).

Throughout, `A(k) = {n > 0 : n ∣ 2^n − k}`, `C ≥ 1` is fixed, `k ∉ {−1, 0, 1}`
unless stated otherwise, `d_p = ord_p(2)` for an odd prime `p ∣ n`, and the
local index is

```
r_p := d_p / gcd(d_p, n) = ord_p(k)        (for n ∈ A(k), p prime ∣ n)
```

(the per-prime formula is `orderOf_k_prime_eq_index`; the oddPart version is
Phase 4's `orderOf_k_eq_orderOf_two_div_gcd_of_mem_A`).

## 1. Answer to Q1: finiteness for `d = 2` without `omegaO ≤ R`?

**Not established, and not provable from the Phase 5 order/triangularity
ingredients alone.** The statement for fixed `k ∉ {−1,0,1}` and fixed `C`
may still be true, but every condition used in the `d = 1` proof is
satisfiable by arbitrarily long squarefree chains (with `k` allowed to vary;
see §3). A proof must exploit fixed-`k` coherence across the whole chain in
an essential way — e.g. a bound on excess-chain height, which is exactly the
extra hypothesis in the Phase 6 theorem
`finite_mem_A_of_orderOf_two_dvd_mul_pow_of_excessChainBound_le`.

Boundary cases show the exclusion `k ∉ {−1, 0, 1}` is necessary in general:
for `k = 0`, every `n` lies in `A(0)` and `n = 3^m` satisfies
`ord_{3^m}(2) = 2·3^{m−1} ∣ 2n²`; for `k = −1`, `n = 3^m ∈ A(−1)` for all `m`
and again `ord_{3^m}(2) ∣ 2n²` (here `d = 1` even holds, with `C = 2`).

### What happens along a chain

Sort the odd prime divisors `p₁ < p₂ < … < p_r` of `n`, assume
`v_{p_i}(n) = 1` for all `i`, and `p_i² ∣ d_{p_{i+1}}`.

* Triangularity (Phase 5, prime-divisor form) is satisfied: the prime
  divisors of `d_{p_{i+1}}` are `2`, primes dividing `C`, or earlier `p_j`.
* Valuation triangularity (new:
  `factorization_orderOf_two_prime_le_of_dvd_mul_pow`) gives only
  `v_q(d_p) ≤ v_q(C) + 2·v_q(n)`. For `q = p_i` this is `≤ 2` (if `p_i ∤ C`),
  so `v_{p_i}(d_{p_{i+1}}) = 2` is *allowed* — equality in the bound.
* The index satisfies `r_p ∣ C·n` (new:
  `index_dvd_mul_n_of_dvd_mul_pow_two`), not `r_p ∣ C`. Prime divisors of
  `r_{p_{i+1}}` lie among primes dividing `C`, the prime `2`, and
  `p₁, …, p_i`, with `v_{p_j}(r_{p_{i+1}}) ≤ v_{p_j}(C) + 1`. Hence
  `r_{p_{i+1}} ≤ B₀ · ∏_{j≤i} p_j^{1+v_{p_j}(C)}` for a constant `B₀`
  depending only on `C, k` (the 2-part uses `v₂(n) ≤ v₂(|k|)` for
  `n ∈ A(k)`, `k ≠ 0`).
* Bang (`bang_adjoin_index_bound`) gives `p_{i+1} ≤ |k^{r_{p_{i+1}}} − 1|`.
  This recurrence permits tower-type growth and bounds `p_{i+1}` only in
  terms of the previous primes — after `r` steps the bound is a tower of
  height `r`. With no bound on `r = omegaO(n)` there is no uniform bound.

## 2. Answer to Q2: the index for `d = 2`, and `p₁ ∣ ord_{p₂}(k)`

For every prime `q`,

```
v_q(r_p) = max(0, v_q(d_p) − v_q(n)) ≤ v_q(C) + v_q(n),
```

so **`r_p ∣ C·n`, not `C`** (formalized as `div_gcd_dvd_of_dvd_mul_pow` for
general `d`: `a ∣ C·n^d ⇒ a/gcd(a,n) ∣ C·n^{d−1}`; `d = 1` recovers Phase 5's
fixed bound `r_p ∣ C`).

If `v_{p₁}(n) = 1` and `p₁² ∣ d_{p₂}`, then
`v_{p₁}(gcd(d_{p₂}, n)) = 1`, hence `v_{p₁}(r_{p₂}) ≥ 1`, i.e.

```
p₁ ∣ r_{p₂} = ord_{p₂}(k).
```

**This is forced, and it is not a contradiction.** It occurs already at
length 2, in `A(k)` with `k` fixed for that example (all formalized):

* `ord_19(2) = 18 = 2·3²`, so `3² ∣ ord_19(2)`
  (`orderOf_two_zmod_nineteen`, `sq_three_dvd_orderOf_two_zmod_19`);
* `57 ∈ A(65)` (`fifty_seven_mem_A_sixty_five`): `2⁵⁷ ≡ 2 (mod 3)` and
  `2⁵⁷ ≡ 2³ = 8 ≡ 65 (mod 19)`;
* `ord_19(65) = 18 / gcd(18, 57) = 6`, so **`3 ∣ ord_19(65)`**
  (`orderOf_sixty_five_zmod_nineteen`, `three_dvd_orderOf_sixty_five_zmod_nineteen`),
  exactly as `prime_dvd_orderOf_k_prime_of_sq_dvd` predicts;
* yet `ord_19(2) = 18 ∣ 2·57²`, `57` is squarefree, and the Bang bound
  `19 ≤ |65⁶ − 1|` is vacuous.

So `p₂ ∣ 2^n − k` with `ord_{p₂}(k) = p₁·(…) ` happens genuinely; no
elementary contradiction arises at any single step.

## 3. Obstruction: arbitrarily long chains for varying `k` (Zsigmondy)

The length-2 example extends to arbitrary finite length if `k` is allowed
to depend on the chain. Construction (external input: Zsigmondy's theorem
on primitive prime divisors of `2^M − 1`, which Mathlib does not currently
have; this step is **not** formalized here):

* Start with `p₁ = 3` (`ord = 2`). Given distinct primes `p₁,…,p_r`, let
  `M_r = 2·∏_{i≤r} p_i² ≥ 18`. By Zsigmondy (`M_r ≠ 1, 6`) there is a prime
  `p_{r+1} ∣ 2^{M_r} − 1` with `ord_{p_{r+1}}(2) = M_r`; then
  `p_{r+1} ≡ 1 (mod M_r)`, so it is new and largest.
* Invariant: `ord_{p_i}(2) = 2·∏_{j<i} p_j²` for `i ≥ 2`. For
  `n_r = ∏ p_i` (squarefree), every `ord_{p_i}(2) ∣ 2·n_r²`, hence
  `ord_{oddPart n_r}(2) = lcm_i ord_{p_i}(2) ∣ 2·n_r²` (monomial condition
  with `C = 2`, `d = 2`), and `v_{p_j}(ord_{p_i}(2)) = 2 > v_{p_j}(n_r) = 1`
  for all `j < i`.
* Choose `k_r` by CRT with `k_r ≡ 2^{n_r} (mod p_i)` for all `i`
  (possible: the `p_i` are distinct primes; lift to an integer outside
  `{−1,0,1}`). For squarefree `n_r`, `n_r ∈ A(k_r)`.

Thus squarefreeness + triangularity + the `d = 2` valuation bound +
`r_p ∣ C·n` + Bang divisibility `p ∣ k^{r_p} − 1` + `A(k)` membership are
simultaneously satisfiable for arbitrarily long chains. **Any finiteness
proof for fixed `k` must therefore use fixed-`k` coherence across steps,
not just these per-step conditions.** This is an obstruction to the
elementary method, not a counterexample to fixed-`k` finiteness: a fixed
`k` admitting infinitely many such `n` would be an infinite monomial
subfamily of `A(k)`, an Erdős-479-strength construction.

A fully explicit length-3 instance (verified computationally with Python
`pow` modular arithmetic, trial-division primality, and CRT — not
formalized in Lean):

* `p = (3, 19, 69171211)`, `ord_p(2) = (2, 18, 6498)`,
  where `6498 = 2·3²·19²`;
* `n = 3·19·69171211 = 3942759027`, `lcm(2,18,6498) = 6498 ∣ 2n²`;
* indices `r_p = (2, 6, 114)` — note `3, 19 ∣ r_{69171211}`;
* `k ≡ (2, 8, 2253727)` modulo `(3, 19, 69171211)` respectively, i.e.
  `k = 278938571` (least residue) satisfies `2^n ≡ k (mod p)` for all three
  primes, so `n ∈ A(k)` for this (chain-dependent) `k`.

In Phase 6 language, each step `p_i² ∣ ord_{p_{i+1}}(2)` with
`v_{p_i}(n) = 1`, `p_i ∤ C` is an *excess edge* `p_i → p_{i+1}`
(`ExcessEdge`), so these chains have excess-chain height `r → ∞`. Height
is precisely the quantity the tower argument cannot eliminate.

## 4. Answer to Q3(a): finiteness under a minimal extra hypothesis (formalized)

Two equivalent formulations of the minimal extra hypothesis — the local
defect must be bounded by a *fixed* constant, exactly as `d = 1` gives for
free:

1. **Bounded index:** `r_p ∣ B` for all `p ∈ (oddPart n).primeFactors`,
   for a fixed `B ≥ 1`. Then `d_p = gcd(d_p,n)·r_p ∣ B·n` per prime, so
   Phase 5's `finite_mem_A_of_forall_prime_orderOf_two_dvd_mul_n` applies
   verbatim (no `omegaO` bound needed).
   Formalized: `finite_mem_A_of_forall_prime_index_dvd`, and with the
   `d = 2` global condition added,
   `finite_mem_A_of_sq_mul_pow_two_and_bounded_index`.
2. **Bounded valuation excess:** for all such `p` and all `q`,
   `v_q(d_p) ≤ v_q(B) + v_q(n)`. This is the valuations form of (1)
   (`d_p ∣ B·n` for all `p`, hence `r_p ∣ B`).
   Formalized: `finite_mem_A_of_sq_mul_pow_two_of_bounded_excess`.

Both are for `k ∉ {−1,0,1}`, fixed `B`, arbitrary `d = 2` coefficient, and
**no hypothesis on `omegaO n`**. The mechanism is
`prime_dvd_k_pow_sub_one_of_index_dvd`: `r_p ∣ B` forces
`p ∣ k^B − 1`, a fixed finite support.

More generally, the workspace's Phase 6 theorem
`finite_mem_A_of_orderOf_two_dvd_mul_pow_of_excessChainBound_le` proves
finiteness for **all** `d` under `ExcessChainBound C n H` (excess-chain
height `≤ H`): bounded index/excess above is the no-excess-edge case,
`omegaO ≤ R` bounds height by `R`, and Phase 5 `d = 1` needs no height
hypothesis because excess edges cannot occur when the per-prime bound is
`v_q(d_p) ≤ v_q(C) + v_q(n)` with the *same* `C`. Height `H` is the natural
minimal extra parameter for the tower/minFac-peeling method: each excess
edge costs one exponential level, and §3 shows the height is unbounded for
order-theoretic chain data.

## 5. Conclusions

1. **Q1:** Unconditional finiteness of
   `{n ∈ A(k) : ord_{oddPart n}(2) ∣ C·n²}` (`k ∉ {−1,0,1}`, fixed `C`)
   without `omegaO ≤ R` is **not proved and cannot be proved by the Phase 5
   ingredients alone**: valuation triangularity permits `p_i² ∣ ord_{p_{i+1}}(2)`
   at every step, the index only satisfies `r_p ∣ C·n`, and Bang gives a
   tower bound whose height is the chain length. Arbitrarily long finite
   chains satisfying all these conditions exist (varying `k`; §3).
2. **Q2:** For `d = 2`, `ord_p(2)/gcd(ord_p(2),n) ∣ C·n` (not `C`), and
   `p₁² ∣ ord_{p₂}(2)` with `v_{p₁}(n) = 1` forces `p₁ ∣ ord_{p₂}(k)`.
   This happens in reality: `57 ∈ A(65)`, `3² ∣ ord_19(2)`,
   `3 ∣ ord_19(65) = 6`. No contradiction with `A(k)`.
3. **Q3(a):** Finiteness for `d = 2` is formalized under the minimal extra
   hypothesis that the defect is fixed-bounded: every local index divides
   a fixed `B` (equivalently `v_q(ord_p(2)) ≤ v_q(B) + v_q(n)` for all
   `p, q`), with no `omegaO` hypothesis. Phase 6 generalizes this to
   bounded excess-chain height for all `d`.
4. **Q3(b):** The Zsigmondy chain (§3) is a counterexample to *elementary*
   (order-condition-only) finiteness for `d ≥ 2`: for every `r` there are
   squarefree `n` with `omegaO(n) = r`, `ord_{oddPart n}(2) ∣ 2n²`, a full
   square chain `p_i² ∣ ord_{p_{i+1}}(2)`, and some `k` with `n ∈ A(k)`.
   It is not a fixed-`k` counterexample; whether the fixed-`k` `d = 2`

   locus is finite without a height/omega bound remains open in this
   investigation, and any proof must use fixed-`k` coherence beyond the
   per-prime order conditions.

## 6. Formalization and verification

New file `ProofGen/Erdos479/HigherOrderMonomialChains.lean`, imported by
`Main.lean`:

* `factorization_orderOf_two_prime_le_of_dvd_mul_pow` — valuation triangularity.
* `div_gcd_dvd_of_dvd_mul_pow` — general index defect `a/gcd(a,n) ∣ C·n^{d−1}`.
* `index_dvd_mul_n_of_dvd_mul_pow_two` — `d = 2` case: index divides `C·n`.
* `orderOf_k_prime_eq_index` — per-prime `ord_p(k) = index`.
* `prime_dvd_k_pow_sub_one_of_index_dvd` — bounded index ⇒ `p ∣ k^B − 1`.
* `prime_dvd_div_gcd_of_pow_two_dvd`,
  `prime_dvd_orderOf_k_prime_of_sq_dvd` — defect propagation.
* `finite_mem_A_of_forall_prime_index_dvd`,
  `finite_mem_A_of_sq_mul_pow_two_and_bounded_index`,
  `finite_mem_A_of_sq_mul_pow_two_of_bounded_excess` — finiteness under the
  minimal extra hypothesis, no `omegaO` bound.
* Concrete chain: `orderOf_two_zmod_nineteen`, `fifty_seven_mem_A_sixty_five`,
  `orderOf_sixty_five_zmod_nineteen`, `three_dvd_orderOf_sixty_five_zmod_nineteen`.

Verification (exact commands and outcomes are reported in the final
summary): targeted `lake build` of the new module, `#print axioms` audit
(only `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`), then a
full-project `lake build` after the final edit. The Zsigmondy recursion in
§3 and the length-3 example are mathematical/computational investigation,
not Lean theorems.
