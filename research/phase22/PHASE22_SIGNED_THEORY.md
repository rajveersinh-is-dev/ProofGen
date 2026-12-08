# Phase 22 (S1) — Signed Equidistribution Theory for Erdős 479, Base 4

**Scope.** Base-4 track, fixed even `k ≠ 0`. This note (i) formulates the
minimal precise signed equidistribution hypothesis and proves on paper
that it closes the supply chain, (ii) audits the three candidate
provability routes (Chebotarev in varying fields, Dirichlet GRH,
Hooley-type divisor equidistribution) via the `q`-side duality, and
(iii) analyses the variance (Parseval) form. **No Lean file was edited
for this deliverable.** One Python diagnostic was added under
`research/phase22/computational/` (§6.4, Appendix B).

**Labels.** `[PROVED-LEAN]` = kernel-checked in this project;
`[PROVED]` = elementary derivation written out here;
`[HEURISTIC]` = random-model estimate, not a theorem;
`[COMPUTED]` = output of a script named in the text;
`[STANDARD-SCHEMATIC]` = a standard theorem (effective Chebotarev,
GRH consequences, large sieve) stated in schematic form sufficient for
the scale comparison — no precise constant is claimed;
`[OPEN]` = not settled here or, to S1's knowledge, in the literature.

## 0. Executive summary and verdict

> **Verdict: [OPEN].** The signed hypothesis (§1) is heuristically
> **true** (unlike the absolute `err ≤ main/2` clause, which is
> heuristically false by the Parseval obstruction), and
> signed + `main → ∞` closes the Lean chain (§1.4). But it is **not
> provable now** by any standard input, and it is **not merely**
> `NEEDS-CHEBOREV-UNIFORM`: even a hypothetical effective Chebotarev
> theorem with polynomial dependence on conductor/discriminant,
> uniform over the fields `ℚ(ζ_{d_p}, 4^{1/d_p}, k^{1/d_p})` as
> `d_p ≤ X/2` varies, would not imply it, because Chebotarev counts
> *all* primes `q ≤ y` in a Frobenius class whereas `ν_p` counts the
> `ω_p ≍ log p` prime *divisors* of the single integer `4^p − k`
> (§3). Dirichlet GRH likewise does not imply it (§4; S3's Phase-21
> claim verified in the method sense made precise there). What is
> needed is a new averaged Hooley-type divisor-equidistribution
> theorem for the exponential sequence `4^p − k` modulo the varying
> modulus `d_p`, averaged over `p ≤ X` — stated exactly in §7. No
> theorem of that shape is known for polynomial values, Lucas-type
> sequences, or exponential values with a modulus tied to the index
> prime (§5).

The three obstructions that kill every standard route are already
visible in the duality (§2): for fixed `q`, the condition
`q | 4^p − k` is `p ≡ α_q (mod e_q)`, an arithmetic progression in
`p`, but the hit condition also requires `q ≡ a_p (mod d_p)` with
`(d_p, a_p)` depending on `p`, the index set is `P_k` (not an AP, no
known density), and `p < q` forces `q > X` — so `e_q` ranges up to
`4^X` while `p` ranges only to `X`. Freezing either modulus makes the
index set finite: `{p : d_p = d}` and `{q : e_q = e}` are finite for
fixed `d, e`.

---

## 1. The minimal signed hypothesis

### 1.1 Notation and the exact signed identity

Definitions are Lean's (`ProofGen/Erdos479/Phase15HDBridge.lean`):
`P_k = admissibleFourPrimes k` (odd primes `p ∤ k` with
`ord_p(k) = ord_p(4)`; `Phase9PrimePairConstruction.lean:40-41`),
`d_p = ordFour p = ord_p(4)` (`:48`, so `d_p | (p−1)/2`, hence
`d_p ≤ (p−1)/2 ≤ X/2` for `p ≤ X`), `a_p = discLogFour k p` with
`4^{a_p} ≡ k (mod p)`, `0 ≤ a_p < d_p`, `gcd(a_p, d_p) = 1`
(`Phase15HDBridge.lean:52-54, 118-147`),
`ℬ(p) = bigPrimeDivsFour k p` = prime divisors `q > p` of `4^p − k`
with `q ∤ d_p` (the last filter is redundant: `0 < d_p < q`, `:57-58`),
`ω_p = |ℬ(p)|` (`:61`),
`ν_p = #{q ∈ ℬ(p) : q ≡ a_p (mod d_p)}` (`:64-68`),
`T_p(χ) = Σ_{q∈ℬ(p)} χ(q mod d_p)` (`:71-73`),
`main_p = ω_p/φ(d_p)` (`:76-77`),
`err_p = φ(d_p)^{-1} Σ_{χ≠1} |T_p(χ)|` (`:80-83`), and the sums
`mainFour k X`, `nuSumFour k X` over `p ∈ P_k`, `p ≤ X` (`:86-95`).
Write `Main(X) = mainFour k X`, `Nu(X) = nuSumFour k X`,
`φ_p = φ(d_p)`.

Finite character orthogonality `[PROVED-LEAN]` gives the *exact*
identity, with no inequality and no absolute values,

```
ν_p  =  main_p  +  (1/φ_p) Σ_{χ≠1 (mod d_p)} χ̄(a_p) T_p(χ)
     =: main_p + ε_p^{sgn}.                                      (1)
```

This is the identity inside `mainTermFour_sub_errFour_le`
(`Phase15HDBridge.lean:194-195`), which records only
`main_p − err_p ≤ ν_p` after applying `|·|` termwise. The whole point
of the signed repair is to sum (1) *before* taking absolute values:
the per-prime triangle inequality loses exactly the cancellation
that makes equidistribution plausible (§6.5), because `err_p` is
typically `≍ √ω_p` while the signed deviation `ε_p^{sgn}` is
typically `≍ √main_p ≪ err_p` when `main_p ≪ 1`.

### 1.2 The hypothesis, in three strengths

Fix even `k ≠ 0` and `δ ∈ (0,1)`.

> **(Hsgn_δ) — eventual form (the Lean-shaped statement).**
> `∃ X₀, ∀ X ≥ X₀:  Nu(X) ≥ δ · Main(X).`
> With `δ = 1/2` this is `SignedEquidHypFour k` as defined in the
> working-tree file `ProofGen/Erdos479/Phase22SignedEquid.lean:36-37`
> (present, untracked, when S1 audited; coordinator to build/commit).

> **(Hsgn-limsup_δ) — weakest usable form.**
> `∀ B, ∃ X ≥ B:  Nu(X) ≥ δ · Main(X).`

> **(Hsgn-char_δ) — character form, equivalent to (Hsgn_δ) by (1).**
> `∃ X₀, ∀ X ≥ X₀: Σ_{p∈P_k, p≤X} (1/φ_p)
> Σ_{χ≠1} χ̄(a_p) T_p(χ) ≥ −(1−δ)·Main(X)`
> (the left side is real: it equals `Nu(X) − Main(X)`).

Remarks on quantifiers and the factor, which are the content of
"minimal":

1. **Any fixed `δ > 0` works; `δ = 0` is vacuous.** `δ = 1/2` is a
   convention matching the retired `HDPrimeHalf` factor
   (`Phase15HDBridge.lean:104-106`), not a threshold in the proof.
   `δ = 1` (`Nu ≥ Main` eventually) is *not* needed and is the wrong
   target: under the random model `Nu(X) − Main(X)` fluctuates on
   scale `√Main(X)` with both signs (§6.5), so `Nu ≥ Main` eventually
   is stronger than equidistribution predicts.
2. **`X₀` may depend on `k` (and `δ`).** No uniformity in `k` is
   required for any fixed `k`, and none is plausible.
3. **Averaging is cumulative over `p ≤ X`.** The hypothesis says
   nothing about any single `p`, any window `(X₁, X₂]`, or any single
   class/translated subsequence. Cumulative form is what the Lean
   sums `mainFour`/`nuSumFour` are.
4. **(Hsgn) alone does not imply `Nu → ∞`.** It must be paired with
   `Main → ∞` (§1.3). Abstract countermodel: cumulative main tend to
   `1` with `Nu` eventually `= 1 ≥ δ·Main`, yet `Nu` is bounded.
   (Logical sharpness only; realizability by actual `4^p − k` data is
   not claimed.)
5. **Per-prime signed is false.** `ν_p ≥ δ·main_p` fails at actual
   admissible primes, e.g. Phase 21's certified table
   (`PHASE21_ERROR_AUDIT.md` §1): `k=20, p=11` has `d_p=5, φ=4,
   ω=1, q=1048571 ≡ 1 ≢ a_p=3 (mod 5)`, so `ν_p = 0 < (1/2)(1/4) =
   main_p/2`, while `err_p/main_p = 3`. Cumulative signed survives
   because such primes contribute tiny main mass.

### 1.3 Signed + main divergence ⟹ hit divergence `[PROVED on paper]`

**Proposition.** `(Hsgn_δ)` for some `δ ∈ (0,1)` together with
`Filter.Tendsto (mainFour k) atTop atTop` implies
`Filter.Tendsto (nuSumFour k) atTop atTop`. The limsup form
(Hsgn-limsup_δ) suffices as well.

*Proof.* Eventual form: given `M`, choose `X₁` with
`Main(X) ≥ M/δ` for all `X ≥ X₁` (from `Main → ∞`), and take
`X ≥ max(X₀, X₁)`; then `Nu(X) ≥ δ·Main(X) ≥ M` for all large `X`.
Limsup form: `Nu` is nondecreasing (a sum of nonnegative terms
`(ν_p : ℝ)` over the monotone family `admLeFour k X`), and for each
`M` there are arbitrarily large `X` with
`Nu(X) ≥ δ·Main(X) ≥ M` (choose `B` beyond the `Main ≥ M/δ`
threshold, then apply (Hsgn-limsup) at `B`); monotonicity promotes
this to `Nu(X) ≥ M` eventually. ∎

This is also `[PROVED-LEAN]` for `δ = 1/2` in the working-tree
`Phase22SignedEquid.lean:40-49`
(`tendsto_nuSumFour_of_tendsto_mainFour_of_signed`); S1 did not edit
or build that file.

### 1.4 The full chain (all Lean except the two named inputs)

```
abcConjecture  +  Tendsto (sumInvPrimeFour k) atTop atTop
        │   [PROVED-LEAN: tendsto_mainFour_of_abcConjecture_of_tendsto_sumInvPrimeFour,
        │    Phase20AbcBridge.lean:233-240]
        ▼
Main(X) → ∞ ──+── (Hsgn_{1/2}) ──► Nu(X) → ∞
        │            [§1.3; Lean: Phase22SignedEquid.lean:40-61]
        ▼
Nu(X) → ∞  ──►  ∀B ∃p>B admissible with ν_p > 0
        │   [PROVED-LEAN: nuSumFour_tendsto_unbounded,
        │    Phase21ErrorBridge.lean:119-134]
        ▼
        ∃ prime q>p, q | 4^p−k, q ≡ a_p (mod d_p)
        │   [PROVED-LEAN: exists_prime_of_zero_lt_nuFour (Phase 15),
        │    reciprocalFourPrimeSupply_of_tendsto_nuSumFour (Phase 21:138-146)]
        ▼
ReciprocalFourPrimeSupply k ──► (solutionSet k).Infinite   (even k≠0)
            [PROVED-LEAN: solutionSet_infinite_of_tendsto_nuSumFour,
             Phase21ErrorBridge.lean:152-156]
```

Two honest bookkeeping points. First, the *direct* Lean input is
`Nu → ∞` alone; (Hsgn) is an explanatory factorisation of it into
`Main → ∞` (supplied, conditionally, by abc + reciprocal divergence)
times a relative-error statement. Logically `Nu → ∞` is strictly
weaker than `(Hsgn) ∧ (Main → ∞)`: `Nu` could diverge while
`Nu/Main → 0`. Heuristically `Nu ∼ Main`, so the factorisation loses
nothing expected — but a proof of the bare `Nu → ∞` that never
compares to `Main` would also close the chain, and (Hsgn-limsup)
shows how little relative comparison is actually needed. Second,
`Main → ∞` remains open in the same strength as abc +
`Σ_{p∈P_k} 1/p = ∞` on this route (`PHASE21_UNRESOLVED_OBLIGATIONS.md`
§2). This note takes `Main → ∞` as a separate hypothesis throughout;
its proof is not S1's subject.

---

## 2. The duality: `νSum` as a double count, and why it does not linearise the problem

### 2.1 The `q`-side congruence `[PROVED]`

Fix an odd prime `q ∤ k` (any `q ∈ ℬ(p)` qualifies: `q > p ≥ 3`, and
`q | k` with `q | 4^p − k` would force `q | 4^p`). Let
`e_q = ord_q(4)` and `⟨4⟩ ⊆ 𝔽_q^×` the subgroup it generates.
Exactly one of the following holds:

- `k ∉ ⟨4⟩ (mod q)`, i.e. `ord_q(k) ∤ e_q`: then `q ∤ 4^t − k` for
  **every** integer `t ≥ 1`;
- `k ∈ ⟨4⟩ (mod q)`: there is a unique residue class
  `α_q (mod e_q)` with `4^{α_q} ≡ k (mod q)`, and for every `t ≥ 1`,

```
q | 4^t − k   ⟺   t ≡ α_q (mod e_q).                          (2)
```

*Proof.* `q | 4^t − k ⟺ 4^t = k` in `𝔽_q^×`. The exponent map
`t ↦ 4^t` has kernel `e_q ℤ`, so `4^t = 4^{α_q}` iff
`t ≡ α_q (mod e_q)`. ∎

(Phase 17/21 computations are built on exactly this: the DLP-marking
sieve computes `(e_q, α_q)` for `q ≤ Q` and marks `p ≡ α_q (mod e_q)`;
`phase21_equidistribution_proxy.py:11-16`, cross-checked against
direct `pow(4,p,q)` at `p ≤ 500` with 0 mismatches `[COMPUTED]`.)

### 2.2 The double count `[PROVED]`

`Nu(X)` is a finite sum over pairs, so it may be summed in either
order. With `α_q, e_q` as above (empty contribution if `α_q` is
undefined):

```
Nu(X) = #{(p,q) : p ∈ P_k, p ≤ X, q prime, p < q,
                q | 4^p − k,  q ≡ a_p (mod d_p)}
      = Σ_q  #{p ∈ P_k : p ≤ X, p < q, p ≡ α_q (mod e_q),
                             q ≡ a_p (mod d_p)}.              (3)
```

The effective `q`-range is `q ≤ max_{p≤X} |4^p − k| ≤ 4^X + |k|`:
exponentially large in `X`. Equation (3) is exact; the question is
whether the inner count is tractable for fixed `q` with `p` varying
in the progression `α_q mod e_q`. It is not, for five independent
reasons (D1–D5). Each alone blocks the naive "fixed `q`, Dirichlet
density in `p`" route; together they are the whole difficulty.

**(D1) `p < q` kills fixed `q`.** For fixed `q`, the inner count in
(3) ranges over `p < q`: finitely many `p`, contributing `0` for all
`X ≥ q` beyond a bounded initial segment. There is no
`X → ∞` density at fixed `q` to compute. Any dual argument must let
`q → ∞` with `X` (indeed `q > X` is forced), so "Dirichlet density
for each `q`, then sum" has the order of limits backwards: the
summand is supported on `q ∈ (X, 4^X]`, a range that grows
exponentially and moves with `X`.

**(D2) The progression modulus dwarfs the range.** For
`q ∈ (X, 4^X]`, `e_q | q−1` can be as large as `q−1 ≫ X`. The count
of integers `p ≤ X` in *any* residue class mod `e_q` is at most
`⌈X/e_q⌉ + 1`, i.e. `0` or `1` when `e_q > X`: the "main term"
`X/(φ(e_q) log X)` for primes in the progression is `≪ 1`, below the
`O(1)` granularity of the count itself. `e_q ≤ X^{1/2}` (the
Bombieri–Vinogradov range, §4.3) holds only for `q` dividing
`∏_{e≤√X} (4^e − 1)`, at most `Σ_{e≤√X} 2e = O(X)` distinct primes
`[PROVED: `#{q : e_q ≤ Y}` is at most the number of distinct prime
factors of `∏_{e≤Y}(4^e−1)`, each `≤ log₂(4^e) < 2e`]. Whether this
small-order subfamily carries a negligible or a substantial share
of `Main(X)` is **uncontrolled** (§4.3) — the range restriction
alone does not settle it either way.

**(D3) The hit condition is not a condition on `q` alone.** In (3)
the extra requirement `q ≡ a_p (mod d_p)` involves `p` through both
the modulus `d_p = ord_p(4)` and the residue `a_p = log₄ k (mod p)`.
For fixed `q` and varying `p ≤ X`, `(d_p, a_p)` ranges over
essentially all orders up to `X/2`. The inner count is therefore
*not* "#(primes in an AP)" but "#(admissible `p` in an AP mod `e_q`
satisfying a `p`-dependent congruence on the fixed prime `q`)".
No character expansion fixes this: expanding
`1[q ≡ a_p (d_p)]` needs characters `ψ` mod `d_p` with `d_p`
depending on the summation variable `p` (§3.5).

**(D4) `P_k` is not an AP and has no known density.** Admissibility
`ord_p(k) = ord_p(4)` is an exact-order condition in the infinite
Kummer tower: for fixed `d`, `{p : d_p = d}` is finite
(`d_p = d ⇒ p | 4^d − 1`), and even `Σ_{p∈P_k} 1/p = ∞` is open
(Chebotarev-strength, Phase 20). Dirichlet/Chebotarev density of
`{p : p ≡ α (mod e)}` — even if uniform in `e ≤ X/2` — counts all
primes in the progression, not the `P_k`-subset, and the
`P_k`-condition is not detectable by any fixed/conductor-bounded
character (`PHASE11_AVERAGE_SUPPLY.md` §3.1 (S3), §3.7).

**(D5) Structural split of the divisor set `[PROVED]`.** Let
`q ∈ ℬ(p)`, `e = e_q`, `f = ord_q(k)`. From `4^p ≡ k (mod q)`,
`f = e/gcd(e,p)`. Since `p` is prime, either

- `p ∤ e`: then `f = e`, i.e. `q ∈ P_k` itself (and
  `p ≡ a_q (mod e_q)`), or
- `p | e`: then `p | q−1`, i.e. `q ≡ 1 (mod p)`.

(`PHASE11_AVERAGE_SUPPLY.md` §3.7, (F7).) So hits
`(p,q)` with `p < q` in the first branch are pairs of admissible
primes linked by mutual discrete logarithms,
`4^{a_p} ≡ k (p)`, `4^p ≡ k (q)`, `q ≡ a_p (d_p)` — a self-referential
correlation with no fixed-modulus shadow. (Caution: the second
branch gives `q ≡ 1 (mod p)`, which does **not** force
`q ≡ 1 (mod d_p)`, since `d_p | p−1` does not imply `d_p | q−1`.)

### 2.3 Truncation remark

A *truncated* signed statement would suffice by itself: if for some
`Q = Q(X) ≥ X` the truncated hit sum `Nu_{≤Q}(X) ≥ δ·Main_{≤Q}(X)`
eventually (subscripts = restrict `ℬ(p)` to `q ≤ Q`), then
`Nu(X) ≥ Nu_{≤Q}(X) → ∞` given `Main_{≤Q} → ∞`. Heuristically
`#(q ∈ ℬ(p) : q ≤ X^A) ≍ log A` for `p ≍ X`
(`Σ_{p<q≤X^A} 1/q ≈ loglog(X^A) − loglog X = log A`, against total
`≍ log X`), so a polynomial truncation `Q = X^A` with `A` large
captures a positive — but `A`-dependent and `o(ω_p)` — share of the
main term `[HEURISTIC]`. Truncation therefore does not remove the
difficulty: the window `q ∈ (X, X^A]` still has `e_q` up to `X^A`,
(D1)–(D4) apply verbatim inside the window, and the tail `q > X^A`
must be either controlled or shown unnecessary via a divergent
truncated main term — itself requiring lower-bound divisor
information for `4^p − k` in the window, averaged over `p`. The
Phase-21 proxy (`Q = 10^6`, `X = 10^5`) is exactly this truncated
object; its signed counts `(ν_Q, main_Q) = (1, 1.23), (2, 4.35),
(1, 1.74)` for `k = 18, 36, 10` are Poisson-compatible with signed
equidistribution at tiny counts `[COMPUTED, Phase 21 §3.3]` — evidence
for plausibility, not a proof route.

---

## 3. Route (a): Chebotarev in `ℚ(ζ_{d_p}, k^{1/d_p})` — insufficient even if uniform

### 3.1 What standard Chebotarev says

For a *fixed* Galois extension `L/ℚ` with group `G` and conjugacy
class `C`, Chebotarev: `#{q ≤ y : Frob_q ∈ C} ∼ (|C|/|G|)·π(y)`.
Effective forms `[STANDARD-SCHEMATIC]`: under GRH for `ζ_L`, error
`O(√y · log(Δ_L · y^{[L:ℚ]}))` (Lagarias–Odlyzko shape); unconditional
errors are worse and depend on `Δ_L` and `[L:ℚ]`. Uniform versions in
the literature are typically over families with bounded degree, or
carry explicit polynomial conductor dependence — S1 grants S3 the
strongest useful form: *effective Chebotarev with error polynomial in
`log Δ_L` and degree, uniform as `L` varies over the fields below*.
The route still fails, for reasons of *what is counted*, not of
error terms.

### 3.2 Frobenius in the named fields does not encode `q | 4^p − k`

Take `d = d_p` (fixed once `p` is fixed) and
`L_d = ℚ(ζ_d, k^{1/d})`, or with `4^{1/d}` adjoined. For
`q ∤ dk`, `Frob_q` in `L_d` encodes: `q (mod d)` (cyclotomic part)
and the `d`-th power-residue symbol of `k` (resp. of `4`, `k`)
modulo `q` (Kummer part; meaningful when `d | q−1`). The hit
condition is `q ≡ a_p (mod d)` *plus* `q | 4^p − k`. The first is a
Frobenius condition in `ℚ(ζ_d)` alone. The second, by (2), is
`p ≡ α_q (mod e_q)` — a condition on the discrete logarithm of `k`
base `4` modulo `q`, of order `e_q | q−1`, **unbounded as `q`
varies**. No fixed `d` sees `e_q`:

> **Finite-level lemma `[PROVED]`.** For any fixed `M`,
> `{q prime : e_q | M} ⊆ {prime divisors of 4^M − 1}` is finite, and
> `{q prime : e_q ≤ M} ⊆ {prime divisors of 4^{lcm(1..M)} − 1}` is
> finite. Likewise `{p ∈ P_k : d_p | M}` is finite
> (`p | 4^M − 1`).

Hence the `q` for which the divisor condition (2) reduces to a
bounded-level condition — `e_q | M` with `M` fixed — are finitely
many (a fixed field's Frobenius conditions select infinitely many
`q`, but none of them bounds `e_q`); by (D1) the contribution of
`{q : e_q | M}` to `Nu(X)` is bounded independent of `X`. The divisor condition `q | 4^p − k` with
`p ≤ X`, `q > p` lives at levels `e_q` growing with `q` — i.e. in
the infinite tower `ℚ(ζ_∞, 4^{1/∞}, k^{1/∞})`, where the relevant
Chebotarev density is `0` (exact-order conditions have density
zero, as for `P_k` itself). To encode `α_q ≡ p (mod e_q)` as
Frobenius one must take the level `≥ e_q`, i.e. a field depending
on `q` up to `4^X`, of degree enormous in `X`. That is not a
Chebotarev application; it is a restatement.

### 3.3 The counting mismatch, quantified

Even granting the strongest uniform effective Chebotarev, the
conclusion is about `π_C(y) = #{q ≤ y : Frob_q ∈ C}`. Two choices of
`y` exhaust the possibilities, and both fail:

- **`y ≥ 4^p` (include all divisors).** Chebotarev main term
  `π(y)/φ(d_p) ∼ y/(φ(d_p) log y)` is astronomically larger than
  `ν_p ≤ ω_p ≤ log|4^p − k|/log p = O(p/log p)` `[PROVED size bound:
  distinct prime factors `> p` have product `≤ |4^p−k|`]`. The
  divisor set has density `ω_p/π(4^p) → 0` superexponentially among
  primes `≤ 4^p`; equidistribution of `Frob_q` over *all* primes
  implies nothing about its restriction to this density-zero subset
  defined by the arithmetic of `N_p` itself. (GRH-effective error
  `O(2^p · poly(p))` at `y = 4^p` is also `≫ ω_p` — see §4.2 — but
  the mismatch persists even with error `o(π(y)/φ)`: the main term
  counts the wrong set.)
- **`y = X^A` (truncated window).** Chebotarev counts
  `≍ X^A/(φ(d_p) log X)` primes `q ≤ y` in class `a_p (mod d_p)`, of
  which the divisors of `N_p` are heuristically `O(log A)` (§2.3).
  The intersection proportion `∼ (log A)·φ(d_p)·log X / X^A` tends
  to `0`; no Frobenius proportion determines it.

Finally, uniformity in `d_p` does not rescue the shape: `d_p ≤ p/2`
is typically `≍ p` (bounded-index primes `(p−1)/d_p ≤ 10` carry most
of the computed reciprocal mass, Phase 20 `[COMPUTED]` there), so
`[L_{d_p}:ℚ] ≍ d_p φ(d_p)` is typically `≍ p²` and
`log Δ_{L_{d_p}} ≫ φ(d_p) log φ(d_p)` (already the cyclotomic
subfield discriminant; cf. `PHASE12_ANALYTIC_CONDITIONAL.md` §4).
Any effective error must be `o(π(y)/φ(d_p))` *uniformly as
`d_p → ∞ with p`*, i.e. in the regime where field and range grow
together — and even then it equidistributes the wrong set.

### 3.4 The dual large-sieve variant fails the same way

Summing (3) over `q` with `e_q ≤ Q` and applying the large sieve
`[STANDARD-SCHEMATIC]`
`Σ_{e≤Q} Σ_χ^* |Σ_{p≤X} a_p χ(p)|² ≪ (X + Q²) Σ|a_p|²`
requires `Q² ≪ X` for a nontrivial bound. The relevant `e_q` are
generically `≫ X^{1/2}`; the exceptional small-order primes of
(D2) are `O(X)` in number with uncontrolled share of `Main` (§4.3).
Moreover the sieve
gives *upper* bounds (cancellation) for character sums over `p`
with `a_p` supported on `P_k` — but (Hsgn) needs a *lower* bound
(main term) for one specific class, with the extra
`q ≡ a_p (mod d_p)` condition (D3) whose characters have modulus
depending on `p`. Freezing `d_p = d` to fix the modulus leaves
`{p ∈ P_k : d_p = d}` finite by the finite-level lemma. **Route (a)
verdict: standard (even uniform/GRH-effective) Chebotarev in
`ℚ(ζ_{d_p}, k^{1/d_p})` is insufficient in principle; the needed
statement is not a Chebotarev theorem about primes `≤ y`.**

---

## 4. Route (b): GRH for Dirichlet `L`-functions — S3's claim verified (with one refinement)

### 4.1 What Dirichlet GRH gives

Assume GRH for all `L(χ, s)`, all conductors. Via the explicit
formula `[STANDARD-SCHEMATIC]` one gets, for `χ ≠ 1` mod `d`,
`Σ_{q≤y} χ(q) log q = O(√y log(dy))` and
`π(y; d, a) = li(y)/φ(d) + O(√y log(dy))` (up to harmless
`φ(d)` factors). This is equidistribution of **all primes `q ≤ y`**
in APs — the same wrong-set problem as §3.3, now in `q`-aspect.

### 4.2 `q`-aspect: error swamps the target by an exponential factor

Fix `p`. The signed/absolute character sums `T_p(χ)` sum over the
`ω_p` divisors of `N_p`, with trivial bound `|T_p(χ)| ≤ ω_p =
O(p/log p)` `[PROVED size bound, §3.3]`. To reach all divisors one
needs `y ≥ |N_p| ≍ 4^p`, where the GRH error is
`O(√y log(dy)) = O(2^p · p log p)` — larger than the trivial bound
by a factor `≍ 2^p log p`. Pólya–Vinogradov
(`O(√d_p log d_p)` for `Σ_{n≤y} χ(n)`) is likewise `≫ ω_p`
typically (`d_p` up to `p/2`, `ω_p ≍ log p` heuristically) *and*
bounds an interval sum, not a divisor subsum; neither can be
applied to `T_p(χ)` to extract cancellation. GRH gives **no**
nontrivial bound for `T_p(χ)` beyond trivial, at any `y`.

### 4.3 `p`-aspect: BV range, wrong index set, uncontrolled small-order share

In the dual sum (3), Dirichlet GRH/Bombieri–Vinogradov over moduli
`e ≤ X^{1/2}/(log X)^B` equidistributes *primes* `p ≤ X` in APs mod
`e`. Three gaps remain: (i) primes must be restricted to `P_k`
(D4), which GRH does not detect; (ii) the hit condition
`q ≡ a_p (mod d_p)` (D3) is invisible to characters mod `e_q`;
(iii) moduli `e_q > X^{1/2}` are outside the BV range. The
subfamily with `e_q ≤ X^{1/2}` has `O(X)` distinct primes `q`
`[PROVED, (D2)]`, but S1 does **not** claim its share of `Main(X)`
is negligible: heuristics for `#{q : e_q = e}` (prime divisors of
`Φ_e(4)`) and for `P_k` in APs mod `e` are too weak to decide the
share, and no bound is proved here. The correct statement is
weaker and sufficient: GRH/BV at best addresses the small-`e_q`
subfamily and only after gaps (i) and (ii) are closed by other
means, while the generic case `e_q ≫ X^{1/2}` (large-order prime
divisors, which `p`-view heuristics expect to dominate `ω_p`) is
outside its range. Closing (i)–(ii) is the original problem (§2),
so this is not a route.

### 4.4 Verification/refinement of S3's Phase-21 claim

S3 (`PHASE21_EQUIDISTRIBUTION_AUDIT.md` §4.2) claimed GRH does not
imply the (absolute) error clause, for four reasons: wrong summation
set, varying modulus coupled to `p`, the GRH-independent L²
obstruction, and effective-Chebotarev mismatch. **S1 verifies
reasons 1, 2, 4 above and §3 for the signed clause as well**, with
one refinement S3's phrasing needs:

- For the **absolute** clause `err ≤ main/2`, GRH is not merely
  unhelpful but the clause is heuristically false in a
  GRH-compatible random model (Parseval, §6.2; Phase 21). No
  implication from a true GRH to a false clause can exist.
- For the **signed** clause, there is no incompatibility: signed
  equidistribution is heuristically true (Poisson model, §6.5) and
  GRH is heuristically true. "GRH does not imply (Hsgn)" must
  therefore be read in the method sense — *no derivation of (Hsgn)
  from Dirichlet GRH is known, and the GRH error terms are larger
  than the target main terms in every aspect (exponentially in
  `q`-aspect, by range in `p`-aspect)* — not as a proved logical
  independence (which would require a model of arithmetic with GRH
  true and (Hsgn) false; S1 does not claim one). GRH for Dedekind
  zeta functions of varying fields is effective Chebotarev, treated
  in §3.
- Mathlib status (Phase-21 audit, re-verified there by grep):
  GRH for Dirichlet `L` is not even defined; no Chebotarev,
  zero-free region, Pólya–Vinogradov, large sieve, or BV exists.
  So route (b) is doubly unavailable: wrong shape in mathematics,
  absent in Lean.

**Route (b) verdict: verified insufficient as a proof route for
(Hsgn); the insufficiency is a scale/shape argument, not a proved
non-implication between the two statements.**

---

## 5. Route (c): Hooley-type divisor equidistribution — known shapes do not reach this problem

S1 found no known theorem of the required shape. The closest
standard shapes, and the exact mismatch of each:

1. **Prime divisors of polynomial values `f(n)`, `n ≤ x`, `f` fixed.**
   Sieve + Chebotarev in the (fixed) splitting field of `f` controls
   `Σ_{n≤x} #{q | f(n) : q ≤ y, q ≡ a (mod m)}` for **fixed**
   `f, m` and `y ≤ x^{1−ε}`-type ranges: swapping sums,
   `#{n ≤ x : f(n) ≡ 0 (mod q)} ≈ x·ρ(q)/q` with `ρ(q)` the root
   count, and `ρ(q)`/class conditions are Frobenius conditions in a
   fixed field. Largest-prime-factor results for `f(n)` (Nagell–
   Mahler–Hooley tradition; e.g. recent `P^+(f(n)) ≥ n^{1+c}` for a
   positive proportion of `n` in cyclic/dihedral quartic cases,
   Dartyge–Maynard 2022 `[STANDARD-SCHEMATIC]`) concern the *size*
   of the largest prime factor over **all** `n ≤ x`. Hooley's
   `Δ`-function/largest-prime-factor work invoked in project notes
   is of this type: distribution of *how large* prime divisors are,
   over all integers/polynomial values. Mismatches here: index set
   is all `n ≤ x` (ours: primes `p ∈ P_k`, `p ≤ X`, no density);
   values grow polynomially in the index (ours: `4^p`, exponential
   in `p ≤ X`); modulus and class are fixed (ours: `d_p → ∞` with
   `{d_p = d}` finite, class `a_p` a discrete log); `q` ranges to
   `x^{deg}` coherently with `n` (ours: `q ≤ 4^X` against index
   range `X` — the (D2) incoherence).
2. **Alladi–Dawsey duality.** The largest prime divisor of random
   integers `n ≤ x` equidistributes in APs modulo fixed `m`
   (Alladi 1977 `[STANDARD-SCHEMATIC]`), generalised by Dawsey to
   Chebotarev densities of smallest prime factors in fixed Galois
   extensions, via Möbius-weighted identities
   `−Σ_{p_min(n) ∈ S} μ(n)/n → δ(S)`. Again: all `n ≤ x`, fixed
   modulus/field, and the conclusion is a Möbius-weighted density,
   not an unweighted divisor count. Transferring the duality to
   `n = 4^p − k` (`p ∈ P_k ≤ X`) would require the values to be
   equidistributed as integers (they are exponentially sparse:
   `π_{P_k}(X)` values in `[1, 4^X]`) and the modulus fixed
   (ours grows). No transfer is known.
3. **Lucas/exponential sequences.** For `a^n − 1` and Lucas
   sequences, Bang–Zsigmondy gives *primitive* prime divisors
   (existence, with `q ≡ 1 (mod n)`-type consequences) — size/order
   information, not residue equidistribution modulo an
   index-dependent modulus. Our sequence `4^p − k` (`p` prime,
   `k` fixed non-power) is not even a Lucas sequence in `p`, and
   its primitive-divisor dichotomy (D5) is exactly the statement
   that the "generic" branch `q ≡ 1 (mod p)` vs the admissible
   branch `q ∈ P_k` must be separated before any equidistribution
   can be formulated. Results on prime divisors of Lucas terms
   `u_n` over `n ≤ x` share the (D2) obstruction: `q | u_n ⟺
   n ≡ α_q (mod e_q)` with `e_q` up to `q`.

**Route (c) verdict: the needed theorem — averaged equidistribution
of prime divisors of `4^p − k` modulo `d_p = ord_p(4)`, over
`p ∈ P_k`, `p ≤ X`, with error `o(Main(X))` — is not a corollary of
polynomial-value, largest-prime-factor, or Alladi-type results.
It would be a new theorem about exponential-sequence values with a
varying modulus tied to the index. `Phase12`'s "Hooley-type
hypothesis HD′" (§2(ii), §3 there) named precisely this gap; the
signed form (Hsgn) is HD′ with absolute values removed, which is
strictly weaker and heuristically true — but equally unproved.**

---

## 6. The variance form: exact identity, and why no variance bound at natural scale implies signed

### 6.1 Identity `[PROVED]`

Fix admissible `p`; write `N_a = #{q ∈ ℬ(p) : q ≡ a (mod d_p)}` for
`a ∈ (ℤ/d_p)^×` (`φ_p` classes), `Σ_a N_a = ω_p`, `m_p = main_p`,
`ν_p = N_{a_p}`. Parseval over all characters mod `d_p`
(`Σ_χ |T_p(χ)|² = φ_p Σ_a N_a²`; cf. the Lean proof of
`sqrt_mainTermFour_sub_sq_le_errFour`,
`Phase21ErrorBridge.lean:158-344`) gives

```
V_p := Σ_a (N_a − m_p)² = Σ_a N_a² − ω_p²/φ_p
     = (1/φ_p) Σ_{χ≠1} |T_p(χ)|².                              (4)
```

Write `e_p = ν_p − m_p` (signed deviation at the *specific* class
`a_p`) and `W(X) = Σ_{p≤X} e_p² ≤ V(X) := Σ_{p≤X} V_p`.

### 6.2 Lower bound: per-prime relative variance is impossible in the sparse regime `[PROVED]`

`N_a` are nonnegative integers, so `Σ_a N_a² ≥ Σ_a N_a = ω_p`, and
(4) gives `V_p ≥ ω_p − ω_p²/φ_p` (the L² obstruction behind
`err_p ≥ √(m_p − m_p²)`, `[PROVED-LEAN]` Phase 21). If
`ω_p ≤ φ_p/2` then `V_p ≥ ω_p/2`. Consequently a per-prime relative
bound `V_p ≤ η² m_p²` forces
`η² ω_p²/φ_p² ≥ ω_p/2`, i.e. `ω_p ≥ φ_p²/(2η²)`: the carrying primes
would need `ω_p ≫ φ_p²` (with the size bound `ω_p = O(p/log p)`,
only possible for `φ_p ≲ √(p/log p)` with unusually large `ω_p`).
Typically `ω_p ≍ log p` `[HEURISTIC]` and `φ_p` is a positive power
of `p`, so per-prime L² equidistribution relative to the mean
`m_p ≪ 1` is integrally impossible: most classes have `N_a = 0`
while `m_p > 0`, contributing `≈ φ_p m_p² = ω_p²/φ_p` from empty
classes alone, and `V_p ≈ ω_p` overall. **Variance relative to the
mean is the wrong equidistribution notion when the mean is `< 1`.**

### 6.3 What variance bound *would* imply signed — and its natural-scale failure `[PROVED implications]`

Signed needs `|Σ_p e_p| ≤ (1−δ) Main(X)` (one-sided suffices).
From second moments alone, Cauchy–Schwarz over `p` is the only
available tool, and it loses a factor `√(π_{P_k}(X))`:

- `|Σ_p e_p| ≤ √(π_{P_k}(X) · W(X)) ≤ √(π_{P_k}(X) · V(X))`.
  Sufficient: `W(X) ≤ (1−δ)² Main(X)²/π_{P_k}(X)`.
  The natural (Poisson) scale is `W(X) ≈ Main(X)` (see §6.5), while
  the sufficient bound is `≈ Main(X) · avg_p(m_p)` with
  `avg_p(m_p) = Main(X)/π_{P_k}(X) ≪ 1` heuristically — stronger
  than natural scale by the factor `avg_p(m_p)`.
- **Countermodel showing second moments cannot suffice:** abstract
  data with `ν_p = 0` for all `p` (signed fails completely) has
  `e_p = −m_p`, `W = Σ_p m_p² ≤ (max_p m_p)·Main(X)` — at natural
  Poisson scale `W ≍ Main(X)` when `m_p ≤ 1`. A bound `W ≲ Main`
  is therefore *compatible with total failure* of (Hsgn): second
  moments cannot distinguish mean-zero fluctuations from aligned
  bias `e_p ≡ −m_p`. Signed equidistribution is a statement about
  the *signed first moment* `Σ_p e_p`; variance discards exactly
  the phases/cross-`p` cancellations that make it true.
- Averaging over classes is tautological: `(1/φ_p)Σ_a N_a = m_p`
  exactly, so `V_p` measures spread over `a` — but `a_p` is a
  specific sequence correlated with `ℬ(p)` through (D5) and the
  defining congruences, not a uniform random class. Control of
  `Σ_a (N_a − m_p)²` controls a *typical* class; (Hsgn) needs the
  *named* class `a_p`, summed with signs over `p`.

### 6.4 Computed truncated diagnostic `[COMPUTED]`

From the Phase-21 proxy aggregates (`Q = 10^6`, `X = 10^5`;
`research/phase22/computational/phase22_signed_variance.py`, reading
`phase21_equidistribution_proxy.json`):

| `k` | `#{p≤X}` | `Main_Q` | `ν_Q` sum | `V_Q(X)` | `V_Q/Main_Q` | `Σω_Q` | Cauchy threshold `(Main_Q/2)²/#{p}` |
|---|---|---|---|---|---|---|---|
| 18 | 1883 | 1.2286 | 1 | 562.398 | 457.77 | 564 | 2.0×10⁻⁴ |
| 36 | 3819 | 4.3541 | 2 | 2127.220 | 488.55 | 2135 | 1.2×10⁻³ |
| 10 | 2086 | 1.7353 | 1 | 596.686 | 343.86 | 600 | 3.6×10⁻⁴ |

Here `V_Q(X) = Σ_p Σ_a (N_{Q,a} − main_Q(p))² =
ΣN² − Σ ω_Q²/φ` for the *truncated* divisor sets (truncation
caveat as in Phase 21 §3.2: these describe `ℬ_Q(p)`, not the full
`ℬ(p)`). Two readings: `V_Q ≈ Σω_Q` (collisions `ΣN² − Σω_Q` are
`0, 2, 0` — residues are essentially distinct, as predicted when
`ω_Q ≪ φ_p`), and `V_Q/Main_Q ≈ 10²·⁵` (the `φ_p`-weighted scale of
§6.2), while the Cauchy threshold that would imply signed via §6.3
is `∼10⁻³`. The gap is six orders of magnitude already at
`X = 10^5` in the truncated problem, and the mechanism
(`V_p ≈ ω_p` vs `Main²/π`) is truncation-independent.

### 6.5 Why signed is nevertheless plausible: the Poisson first moment `[HEURISTIC]`

Model `ν_p` as Poisson with mean `m_p` (each `q ∈ ℬ(p)` hits class
`a_p` with probability `1/φ_p`, approximately independently).
Then `e_p` is mean-zero with `Var(e_p) ≈ m_p`, `Σ_{p≤X} e_p` has
typical size `√Main(X) ≪ Main(X)` (if `Main → ∞`), and
`Nu(X)/Main(X) → 1` in probability — (Hsgn_δ) for every `δ < 1`,
indeed `Nu − Main = o(Main)`. The absolute error `err_p ≍ √ω_p`
sums *without* the mean-zero cancellation across `p` and is
typically `≫ m_p` per prime; the signed sum keeps `Σ_p e_p` at its
fluctuation scale. Making the Poisson model a theorem requires
exactly the missing input: first-moment cancellation
`Σ_p Σ_{χ≠1} χ̄(a_p) T_p(χ)/φ_p = o(Main(X))`, i.e. control of the
correlations (D3)–(D5) across `p`. Variance bounds control
`Σ_p |e_p|²`-type quantities and, per §6.3, cannot substitute.

---

## 7. The exact theorem that would suffice, and final verdict

> **Theorem-to-prove (HT-AD — averaged Hooley equidistribution for
> the exponential sequence, signed form).** Fix even `k ≠ 0`.
> Let `Main(X) = Σ_{p∈P_k, p≤X} ω_p/φ(d_p)`. Assume
> `Main(X) → ∞` (on the Lean route: abc + `Σ_{p∈P_k} 1/p = ∞`,
> Phase 20). Then
>
> ```
> Σ_{p∈P_k, p≤X} ( ν_p − ω_p/φ(d_p) )  =  o(Main(X))     as X → ∞,   (5)
> ```
>
> i.e. for every `ε > 0` there is `X₀(k,ε)` such that for all
> `X ≥ X₀`,
> `| Σ_{p≤X} (1/φ_p) Σ_{χ≠1} χ̄(a_p) T_p(χ) | ≤ ε · Main(X)`.
>
> **Uniformity clause.** The estimate is for the full sum over
> `p ≤ X` — simultaneously over all `d_p ≤ (p−1)/2 ≤ X/2` and all
> characters mod `d_p` weighted by `χ̄(a_p)`. No per-`p`, per-`χ`,
> or per-`d` supremum is asserted (per-`p` versions are false,
> §1.2(5), §6.2). Constants and `X₀` depend only on `k, ε`. Any
> proof splitting by size of `d_p`, `ω_p`, or a `q`-truncation
> `Q(X)` must reassemble to (5) with total tail `o(Main(X))`.

The one-sided weakening with `ε = 1 − δ` (e.g. `δ = 1/2`) is
(Hsgn-char_δ) of §1.2 and is the minimal statement closing the
chain (§1.3–1.4). Statement (5) is the natural equidistribution
strength: heuristics (§6.5) predict the left side is
`O(√Main(X))` modulo cross-`p` correlations, hence `o(Main)`.

**Verdict: [OPEN]** — not `PROVABLE-NOW` (no standard theorem +
Mathlib absent, §4.4), and not merely `NEEDS-CHEBOREV-UNIFORM`
(§3: uniform effective Chebotarev counts the wrong set). (Hsgn) is
heuristically true; HT-AD (5) is the precise missing theorem. Any
proof must supply, by whatever mechanism: (i) distribution/lower
bounds for `P_k` in progressions or an equivalent averaging over
`p` (D4) — note `Main → ∞` already packages part of this and
remains separately open; (ii) signed first-moment cancellation for
`T_p(χ)` averaged over `p` with `χ̄(a_p)` weights (D3); (iii) tail
control for `q > Q` or a divergent truncated main term (§2.3).
S1 knows no result in the literature supplying (ii) for exponential
values with index-dependent modulus, and §3–§5 show the standard
candidate sources do not.

---

## Appendix A. In-repo sources used

- Definitions/identity: `Phase15HDBridge.lean:39-106, 118-195`;
  admissibility `Phase9PrimePairConstruction.lean:40-41`.
- Signed supply chain: `Phase21ErrorBridge.lean:115-156` (Parseval
  lower bound `:167-170`); main divergence from abc:
  `Phase20AbcBridge.lean:233-240`; signed hypothesis named in
  `Phase22SignedEquid.lean:36-61` (working tree, untracked at audit).
- Phase-21 audits: `PHASE21_ERROR_AUDIT.md` §1 (certified per-prime
  counterexamples), §2.2–2.4 (Parseval, Chebotarev/GRH wrong shape),
  §5 (random-model scales); `PHASE21_EQUIDISTRIBUTION_AUDIT.md`
  §2 (Mathlib absence table), §3 (proxy experiment), §4.2–4.3
  (GRH claim, signed repair); `PHASE21_FINAL_REPORT.md` §2–3.
- Earlier obstruction analyses: `PHASE12_ANALYTIC_CONDITIONAL.md`
  §2(ii)–(iv), §3–5 (HD′, Estimate E); `PHASE11_AVERAGE_SUPPLY.md`
  §3.1–3.7 (S1–S3, dichotomy (F7), discrete-log correlation).
- Obligations ledger: `PHASE21_UNRESOLVED_OBLIGATIONS.md` §2.

External theorems are cited `[STANDARD-SCHEMATIC]` only at the
strength/accuracy needed for scale comparisons (effective
Chebotarev error shape; GRH explicit-formula consequence; BV range;
Alladi–Dawsey fixed-modulus duality; largest-prime-factor results
for polynomial values). No external statement is load-bearing at
constant-level precision.

## Appendix B. Computation

`research/phase22/computational/phase22_signed_variance.py`
(standard library only) recomputes `V_Q(X)` from the Phase-21
proxy aggregates and asserts nonnegativity checksums; output quoted
in §6.4 (exit 0, `PASS`). Phase-21 proxy details and caveats:
`PHASE21_EQUIDISTRIBUTION_AUDIT.md` §3 (truncated problem
`Q = 10^6`, `X = 10^5`; `DevRatio_Q = 1.61, 1.07, 0.42` and
`L2Ratio_Q = 8.31, 7.76, 5.84` for `k = 18, 36, 10`, there labelled
`[COMPUTED lower-bound proxy]`). No Lean was edited and no
`lake build` was run by S1 (nothing to verify in Lean for this
deliverable); the coordinator should build before relying on the
working-tree `Phase22SignedEquid.lean` declarations cited in §1.4.
