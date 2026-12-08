# Phase 15 — Formalization-Ready Conditional Bridge HD′ → Unbounded ν-Hits

**Status.** Design note only. No Lean file was edited, and **nothing below is an
unconditional proof** of Erdős 479, `ReciprocalFourPrimeSupply k`, or
`(A k).Infinite` for any `k ∈ K_remaining`. The document designs a conditional
bridge with the following exact shape:

> **[CONDITIONAL, assumed]** averaged character cancellation at the level
> `Err(X) ≤ (1/2)·Main(X)` eventually, together with `Main(X) → ∞`
> **⟹ [PROVED-INFORMAL, finite combinatorics]** for every `B` there is an
> admissible prime `p > B` with `ν(p) > 0`.

Labels used throughout: **[PROVED-INFORMAL]** = finite/combinatorial or
orthogonality argument proved in prose here (formalization pending),
**[CONDITIONAL]** = analytic hypothesis assumed, not proved,
**[OPEN]** = unknown for actual `k ∈ K_remaining`,
**[CORRECTION]** = a flaw in the Phase 11/12 formulation that this design fixes.

Primary variant: even `k`, base `4`, matching the existing Lean definitions
`admissibleFourPrimes`, `ReciprocalFourPrimeSupply` and the HD′ of
`research/phase11/PHASE11_AVERAGE_SUPPLY.md` §2.3 /
`research/phase12/PHASE12_ANALYTIC_CONDITIONAL.md` §3. The base-`2` variant
(prompt's `d_p = ord_p(2)`, `N_p = 2^p − k`) is treated in §1.3; the bridge
proof is identical once the admissible set is defined correctly there.

---

## 0. Executive summary: the sharpest assumed estimate

With the definitions of §2 (`MainFour`, `ErrSumFour` for fixed `k`), the
**recommended Lean hypothesis** is the conjunction **[CONDITIONAL]**:

> **HD′½ (`HDPrimeHalf k`).**
> (i) `Filter.Tendsto (MainFour k) Filter.atTop Filter.atTop`, i.e.
> `MainFour k X → ∞` as `X → ∞`;
> (ii) `∃ X₀, ∀ X ≥ X₀, ErrSumFour k X ≤ (1/2) * MainFour k X`.
>
> where, writing `d_p = ord_p(4)`, `ω(p)` for the reduced count of §2.3 and
> `T_p(χ)` for the character sums of §2.5,
> `Main(X) = Σ_{p ∈ P_k, p ≤ X} ω(p)/φ(d_p)` and
> `Err(X) = Σ_{p ∈ P_k, p ≤ X} (1/φ(d_p)) Σ_{χ ≠ 1} |T_p(χ)|`.

Then **[PROVED-INFORMAL]** (proof in §4): `∀ B, ∃ p > B, p ∈ P_k ∧ ν(p) > 0`,
and hence (translation lemma §4, Step F) `ReciprocalFourPrimeSupply k`.

Remarks on sharpness, proved/discussed in §3:

- The constant `1/2` is arbitrary: **any** fixed `ε₀ < 1` in (ii) works. The
  `IsLittleO` form `Err = o(Main)` of Phase 12 is strictly stronger than needed.
- Clause (i) `Main(X) → ∞` is the correct non-degeneracy/divergence input. It
  **replaces** Phase 12's pair "`Σ 1/φ(d_p) = ∞` and `ω(p) ≥ 1`": the latter
  pair is **[OPEN]** and, without the `ω(p) ≥ 1` clause, Phase 12's HD′ is
  insufficient (§3.4, §8.1).
- Even weaker, per-bound form: `∀ B, ∃ X ≥ B, Main(X) − Err(X) > NuSum(B)`
  (§3.3). It is the logically weakest hypothesis for this proof shape but is
  close to assuming the conclusion; HD′½ is the recommended analytic target
  because `Main`/`Err` do not involve `ν`.

---

## 1. Target, admissible sets, and the two base variants

### 1.1 Primary variant (even `k`, base 4) — existing Lean objects

Fix `k : ℤ` arbitrary for the bridge (no parity hypothesis is needed for the
bridge itself; parity enters only downstream via
`reciprocalFourPrimeSupply_implies_infinite`). The admissible set is the
existing definition (`Phase9PrimePairConstruction.lean:40`):

```lean
def admissibleFourPrimes (k : ℤ) : Set ℕ :=
  { p : ℕ | p.Prime ∧ 2 < p ∧ ¬ (p : ℤ) ∣ k ∧
      orderOf (k : ZMod p) = orderOf (4 : ZMod p) }
```

For `p ∈ P_k := admissibleFourPrimes k` write

- `d_p := orderOf (4 : ZMod p)` — total function of `p` alone;
- `a_p` — the unique `a < d_p` with `(4 : ZMod p)^a = (k : ZMod p)`
  (existence from `orderOf (k) = orderOf (4)`, uniqueness
  `four_discreteLog_unique`);
- `N_p := (4:ℤ)^p − k`.

**Facts used (existing Lean, names verified in the repository):**

- `exists_discreteLog_four_of_orderOf_dvd` (`Phase9ReciprocalOrders.lean:235`):
  gives `a_p`. **[PROVED-LEAN]**
- `gcd_pow_discreteLog_orderOf` (`Phase12SupplyEquivalence.lean:107`):
  `Nat.gcd a_p d_p = 1` for `p ∈ P_k`. **[PROVED-LEAN]** This is what makes
  `a_p` a unit modulo `d_p`, without which orthogonality (§4 Step A) is false.
- `orderOf_four_dvd_half` (`Phase12SupplyEquivalence.lean:42`):
  `d_p ∣ (p−1)/2`. Not needed for the bridge; recorded for context. **[PROVED-LEAN]**
- `four_pow_sub_dvd_iff_modEq_discreteLog` (`Phase12SupplyEquivalence.lean:65`):
  the supply dictionary `p ∣ 4^q − k ↔ q ≡ a_p [MOD d_p]`. Used in Step F. **[PROVED-LEAN]**

The conclusion of the bridge is

```lean
∀ B : ℕ, ∃ p : ℕ, B < p ∧ p ∈ admissibleFourPrimes k ∧ 0 < nuFour k p
```

with `nuFour` defined in §2.4. By Step F this implies the existing
`ReciprocalFourPrimeSupply k` (`Phase9PrimePairConstruction.lean:468`),
which for even `k ≠ 0` implies `(solutionSet k).Infinite` by the existing
`reciprocalFourPrimeSupply_implies_infinite`. Those last two implications are
already formalized; this design only supplies the missing first arrow,
conditionally.

### 1.2 What `ν(p) > 0` means

`ν(p) > 0` iff there is a prime `q > p` with `q ∣ 4^p − k` and
`q ≡ a_p (mod d_p)`. By the supply dictionary, the congruence is equivalent to
`p ∣ 4^q − k`, so `(p, q)` is a reciprocal pair and `2pq ∈ A(k)` (even `k`).
Thus unbounded `ν`-hits are exactly `ReciprocalFourPrimeSupply`. The point of
HD′ is to prove unboundedness of hits *on average*, without exhibiting any
individual hit.

### 1.3 Base-2 variant (odd track) — precise definition, with a warning

The prompt's variant is: `d_p = ord_p(2)`, `a_p` the `log_2 k` modulo `p`
"when `k ∈ ⟨2⟩`", `N_p = 2^p − k`, `ν(p) = #{q prime : q ∣ N_p, q > p,
q ≡ a_p (mod d_p)}`.

**Warning [CORRECTION-shaped precision].** Membership `k ∈ ⟨2⟩ (mod p)` alone
does **not** suffice for the character bridge: orthogonality needs
`(a_p, d_p) = 1`, i.e. `ord_p(k) = ord_p(2)` exactly. So the correct admissible
set for the HD′ bridge in the base-2 variant is the *new* definition

```lean
def admissibleTwoPrimes (k : ℤ) : Set ℕ :=
  { p : ℕ | p.Prime ∧ 2 < p ∧ ¬ (p : ℤ) ∣ k ∧
      orderOf (k : ZMod p) = orderOf (2 : ZMod p) }
```

(not currently in the codebase; do not confuse with `SelfLogSupplyOdd` /
`selfLog_mem_A`, which use a different mechanism where the partner *is* the
discrete log). With `P_k^{(2)}` so defined, `gcd(a_p, d_p) = 1` follows by the
same `orderOf_pow'` argument as `gcd_pow_discreteLog_orderOf` with `4`
replaced by `2` (a new lemma `gcd_pow_discreteLog_orderOf_two`, same proof).
All definitions in §2 and the proof in §4 then go through verbatim with
`4 ↦ 2`, `N_p = 2^p − k`, `P_k ↦ P_k^{(2)}`. The conclusion translates to a
base-2 supply statement: `q ∣ 2^p − k ∧ q ≡ a_p (mod ord_p(2)) ⟹ p ∣ 2^q − k`
(needs base-2 analogue of `four_pow_sub_dvd_iff_modEq_discreteLog`; **[OPEN]**
as a formalization item, mathematical proof identical). Infinitude of
`P_k^{(2)}` is **not** needed for the conditional bridge (divergence is
assumed in `Main → ∞`) and should not be assumed either.

**Recommendation:** implement the bridge once for base `4` (primary, existing
infrastructure). Parametrize by base only if the lead wants the odd track for
free; otherwise §7 skeleton is base-4 throughout and the base-2 version is a
mechanical copy with the two substitutions above plus the two new lemmas named.

---

## 2. Lean-friendly definitions

Design principles: (a) every definition is **total** on all `k : ℤ`, `p : ℕ`
(junk values outside the admissible set are harmless because all sums restrict
to `admLeFour`); (b) `ν`/`ω` are cardinalities of explicit `Finset`s built from
`Nat.primeFactors`; (c) `a_p` is a total `Classical.choose` function, but all
lemmas about it are stated under `p ∈ P_k`; (d) names below are collision-free
in namespace `ProofGen.Erdos479` (checked against the current tree).

### 2.1 Admissible primes up to `X`

```lean
def admFourBool (k : ℤ) (p : ℕ) : Bool :=
  decide (p.Prime ∧ 2 < p ∧ ¬ (p : ℤ) ∣ k ∧
    orderOf (k : ZMod p) = orderOf (4 : ZMod p))

def admLeFour (k : ℤ) (X : ℕ) : Finset ℕ :=
  (Finset.Icc 0 X).filter fun p => admFourBool k p
```

Lemma `mem_admLeFour_iff : p ∈ admLeFour k X ↔ p ≤ X ∧ p ∈ admissibleFourPrimes k`
(unfold `admissibleFourPrimes`, `Finset.mem_filter`, `Finset.mem_Icc`, `decide_eq_true_eq`).
The `Bool` wrapper avoids `DecidablePred` friction in `Finset.filter`;
alternatively `open Classical` at the section head also works.

### 2.2 Order and discrete log

```lean
def ordFour (p : ℕ) : ℕ := orderOf (4 : ZMod p)

noncomputable def discLogFour (k : ℤ) (p : ℕ) : ℕ :=
  if h : ∃ a : ℕ, a < ordFour p ∧ (4 : ZMod p) ^ a = (k : ZMod p)
  then Classical.choose h else 0
```

Lemmas (statements; proofs in §7):

- `discLogFour_spec {k p} (hp : p ∈ admissibleFourPrimes k) :
  discLogFour k p < ordFour p ∧ (4 : ZMod p) ^ discLogFour k p = (k : ZMod p)`.
  Proof: existence via `exists_discreteLog_four_of_orderOf_dvd` (needs
  `orderOf (k) ∣ orderOf (4)`, from equality in `hp`), then `dif_pos` +
  `Classical.choose_spec`. Uniqueness is *not* needed here.
- `ordFour_pos_of_mem_admFour {k p} (hp : p ∈ admissibleFourPrimes k) : 0 < ordFour p`.
  Note: the existing helper `orderOf_four_mod_prime_pos` is **`private`** in
  `Phase9ReciprocalOrders.lean:54` and inaccessible from a new file; reprove
  inline by the pattern in `Phase12SupplyEquivalence.lean:117–121`:
  `orderOf (4 : ZMod p) ∣ p − 1` (`ZMod.orderOf_dvd_card_sub_one`, needs
  `(4 : ZMod p) ≠ 0`, same proof as `four_ne_zero_zmod` usage) and
  `Nat.pos_of_dvd_of_pos`.
- `discLogFour_coprime (hp : p ∈ admissibleFourPrimes k) :
  Nat.Coprime (discLogFour k p) (ordFour p)` — `gcd_pow_discreteLog_orderOf`
  applied to `discLogFour_spec`. **[PROVED-LEAN input]** (§1.1)

### 2.3 Large prime divisors and `ω` (the reduced count `ω_*`)

```lean
def bigPrimeDivsFour (k : ℤ) (p : ℕ) : Finset ℕ :=
  (((4 : ℤ) ^ p - k).natAbs.primeFactors).filter
    fun q => p < q ∧ ¬ q ∣ ordFour p

def omegaFour (k : ℤ) (p : ℕ) : ℕ := (bigPrimeDivsFour k p).card
```

This is Phase 11's `ω(p) = #{q prime : q ∣ N_p, q > p, q ∤ d_p}`. **[CORRECTION
note]** The prompt's raw `ω(p) = #{q ∣ 2^p − k : q > p}` (no `q ∤ d_p`
condition) is **not** the correct main-term count: every Dirichlet character
mod `d_p` vanishes at `q` with `(q, d_p) > 1`, so such `q` contribute `0` to
all `T_p(χ)` including the principal one. The principal term is exactly the
reduced count `omegaFour` above. Keep the raw count, if wanted at all, as a
separate definition `omegaRawFour`; do not use it in `Main`.

Characterization lemma:

```lean
lemma mem_bigPrimeDivsFour_iff {k p q} :
  q ∈ bigPrimeDivsFour k p ↔
    q.Prime ∧ p < q ∧ ¬ q ∣ ordFour p ∧ (q : ℤ) ∣ (4 : ℤ) ^ p - k
```

Proof: `Nat.mem_primeFactors` (`q ∈ n.primeFactors ↔ q.Prime ∧ q ∣ n ∧ n ≠ 0`)
plus `Int.natCast_dvd : (m : ℤ) ∣ n ↔ m ∣ n.natAbs`. Careful: if
`4^p − k = 0` then `primeFactors = ∅` and both sides are false, consistently —
the `n ≠ 0` clause is absorbed because `(q:ℤ) ∣ 0` holds for all `q`, so the
forward direction needs the `n ≠ 0` from `mem_primeFactors`, and the reverse
direction must exclude `N_p = 0` by noting `q ∣ 0.natAbs = 0` is possible but
then `q ∣ ordFour p`… — cleanest formal route: prove the lemma under the
extra hypothesis `hN : (4:ℤ)^p − k ≠ 0` (automatic for `p ∈ P_k`, large `p`,
when `k ≠ 4^p`; in all bridge applications `p ∈ P_k` and we may additionally
restrict to `p > log₄|k|`… but simpler: inside the lemma, case-split on
`N_p = 0`; in that case LHS is empty and RHS `q ∣ 0` holds, so state the lemma
with `(hN : ((4:ℤ)^p − k) ≠ 0)` explicit. **[PROVED-INFORMAL]** bookkeeping;
flag for the lead.)

### 2.4 Hits and `ν`

```lean
def hitPrimeDivsFour (k : ℤ) (p : ℕ) : Finset ℕ :=
  (bigPrimeDivsFour k p).filter
    fun q => q ≡ discLogFour k p [MOD ordFour p]

def nuFour (k : ℤ) (p : ℕ) : ℕ := (hitPrimeDivsFour k p).card
```

Facts: `hitPrimeDivsFour k p ⊆ bigPrimeDivsFour k p` (filter ⊆), hence
`nuFour k p ≤ omegaFour k p` (`Finset.card_le_card`). The condition
`¬ q ∣ ordFour p` in `bigPrimeDivsFour` is **redundant for hits**: if
`q ≡ a_p (mod d_p)`, `(a_p, d_p) = 1` (§2.2), and `q ∣ d_p` with `q` prime,
then `q ∣ a_p` (since `a_p ≡ q ≡ 0 (mod q)`) and `q ∣ d_p`, contradicting
coprimality. It is kept in `bigPrimeDivsFour` because orthogonality needs the
domain to be exactly the `q` coprime to `d_p` (§4 Step A). **[PROVED-INFORMAL]**

Existential form (bridge to supply, §7):

```lean
lemma zero_lt_nuFour_iff {k p} (hp : p ∈ admissibleFourPrimes k) :
  0 < nuFour k p ↔ ∃ q : ℕ, q.Prime ∧ p < q ∧ (q : ℤ) ∣ (4 : ℤ) ^ p - k ∧
    q ≡ discLogFour k p [MOD ordFour p]
```

(forward: `Finset.card_pos` → `∃ q ∈ hit…` → `mem_bigPrimeDivsFour_iff`;
reverse: `Finset.card_pos.mpr ⟨q, mem_filter…⟩`, supplying `¬ q ∣ ordFour p`
by the redundancy argument above.)

### 2.5 Character sums

```lean
noncomputable def charSumFour (k : ℤ) (p : ℕ)
    (χ : DirichletCharacter ℂ (ordFour p)) : ℂ :=
  ∑ q ∈ bigPrimeDivsFour k p, χ (q : ZMod (ordFour p))
```

This is `T_p(χ)` of Phase 11/12. The principal character is
`(1 : DirichletCharacter ℂ (ordFour p))` — Mathlib's `DirichletCharacter` is a
multiplicative group (`MulChar`), identity `1`, *not* a notation `χ₀`
(Phase 11/12's `χ₀` is this `1`; its `χ₀` in `DirichletCharacter.χ₀`
`Basic.lean:129` is something else, the primitive inducing character — avoid).

```lean
lemma charSumFour_one {k p} (hp : p ∈ admissibleFourPrimes k) :
    charSumFour k p 1 = (omegaFour k p : ℂ)
```

Proof: `MulChar.one_apply` (needs `IsUnit (q : ZMod (ordFour p))` for each
`q ∈ bigPrimeDivsFour`: `q` prime, `¬ q ∣ d_p` ⟹ `Nat.Coprime q d_p`
(`Nat.Prime.coprime_iff_not_dvd`) ⟹ unit (`ZMod.isUnit_iff_coprime`)),
so the sum is `∑ q ∈ …, 1 = card`. **[PROVED-INFORMAL]**

### 2.6 Real-valued summed quantities

```lean
noncomputable def mainTermFour (k : ℤ) (p : ℕ) : ℝ :=
  (omegaFour k p : ℝ) / (Nat.totient (ordFour p) : ℝ)

noncomputable def errFour (k : ℤ) (p : ℕ) : ℝ :=
  (Nat.totient (ordFour p) : ℝ)⁻¹ *
    ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
      ‖charSumFour k p χ‖

noncomputable def mainFour (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeFour k X, mainTermFour k p

noncomputable def errSumFour (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeFour k X, errFour k p

noncomputable def nuSumFour (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeFour k X, (nuFour k p : ℝ)
```

All terms are `≥ 0` on `admLeFour k X` (`mainTermFour`: quotient of nonneg by
`totient ≥ 0` cast; `errFour`: inverse of cast `≥ 0` times sum of norms).
Junk values for `p ∉ P_k` (e.g. `totient 0 = 0`, inverse `0⁻¹ = 0` in `ℝ`)
never enter the sums. Monotonicity in `X` (`admLeFour_mono : X ≤ Y →
admLeFour k X ⊆ admLeFour k Y`, then `Finset.sum_le_sum_of_subset_of_nonneg`)
gives `Monotone (mainFour k)`, `Monotone (errSumFour k)`, `Monotone (nuSumFour k)`.
**[PROVED-INFORMAL]** (routine `Finset` API, §6).

---

## 3. The hypothesis HD′: sharp form, equivalents, and insufficiency warnings

### 3.1 Recommended form (implement this)

```lean
def HDPrimeHalf (k : ℤ) : Prop :=
  Filter.Tendsto (mainFour k) Filter.atTop Filter.atTop ∧
  ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → errSumFour k X ≤ (1 / 2) * mainFour k X
```

Both clauses are **[CONDITIONAL]** — assumed, not proved, for every
`k ∈ K_remaining` (indeed for every `k`; if `P_k` were finite, clause (i)
would be false, so HD′½ is vacuously unprovable there — no issue).

### 3.2 The `IsLittleO` form implies HD′½

Phase 12's HD′ first clause is
`ErrSumFour k =o[atTop] MainFour k`. In Lean:
`Asymptotics.IsLittleO Filter.atTop (errSumFour k) (mainFour k)`.
By `Asymptotics.isLittleO_iff` (alias `IsLittleO.bound`):
`∀ ⦃c⦄, 0 < c → ∀ᶠ X in atTop, ‖errSumFour k X‖ ≤ c * ‖mainFour k X‖`;
both sides are nonnegative reals (§2.6), so norms are identity
(`Real.norm_of_nonneg` / `norm_of_nonneg`), and `c = 1/2` gives clause (ii) of
HD′½ modulo `Filter.eventually_atTop`. Lemma name in skeleton:
`hdPrimeLittleO_implies_half`. **[PROVED-INFORMAL]** (API conversion).
Conversely HD′½ does not give `=o[·]`; the bridge never needs the little-o.

### 3.3 Weakest forms (for the record)

In decreasing strength (each implies the next, given §2):

1. **HD′_o** (Phase 12): `Err =o(Main)` ∧ `Main → ∞`. (Phase 12 stated the
   second clause as `Σ 1/φ(d_p) = ∞`; see §3.4 for why that is the wrong
   divergence and insufficient alone.)
2. **HD′½** (§3.1): same with fixed `ε₀ = 1/2` eventually. Any `ε₀ < 1` works.
3. **HD′_liminf**: `Main → ∞` ∧ `liminf_{X→∞} Err(X)/Main(X) < 1`
   (exists unbounded set of `X` with `Err(X) ≤ ε₀ Main(X)` for some fixed
   `ε₀ < 1`, and `Main(X) → ∞` along it — since `Main` is monotone, plain
   `Main → ∞` suffices). The proof in §4 only ever picks *one* large `X`, so
   this suffices. **[PROVED-INFORMAL]** that HD′½ ⇒ conclusion is proved with
   room to spare; HD′_liminf also suffices by the same proof.
4. **HD′_perB** (logically weakest for this argument shape):
   `∀ B : ℕ, ∃ X ≥ B, mainFour k X − errSumFour k X > nuSumFour k B`.
   **[PROVED-INFORMAL]** HD′_perB ⇒ conclusion: given the putative bound `B₀`
   from the negation, `nuSumFour k X ≥ mainFour − errSumFour` (§4 Step C)
   `> nuSumFour k B₀`, while `X ≥ B₀` and `ν = 0` above `B₀` force
   `nuSumFour k X = nuSumFour k B₀` (§4 Step E) — contradiction. HD′_perB is
   near-tautological (its RHS mentions `nuSumFour`), so it is **not**
   recommended as the analytic target; it is recorded to show HD′½ is not
   sharp in an absolute sense, only sharp among `ν`-free ratio hypotheses.

Also record the corollary form actually proved en route:
**[PROVED-INFORMAL given HD′½]** `∀ᶠ X in atTop, (1/2) * mainFour k X ≤ nuSumFour k X`,
i.e. `liminf NuSum/Main ≥ 1/2` when `Main → ∞`. This is the correct version of
Phase 12 §5's "Estimate E" (see §8.2 for the sign correction).

### 3.4 Non-degeneracy: `Main → ∞` is the divergence that matters

Phase 12 §3 replaces `Main → ∞` by "`Σ_{p∈P_k} 1/φ(d_p) = ∞`", justified by
"`ω(p) ≥ 1`". **[CORRECTION]** `ω(p) ≥ 1` for all large `p ∈ P_k` is
**[OPEN]** and unjustified: `ω(p) = 0` means every prime divisor `> p` of
`4^p − k` is absent, i.e. `4^p − k` is `p`-smooth up to the `q ∤ d_p`
restriction — no known theorem excludes this for infinitely many `p`
(Phase 11 §2.3 already flagged this caveat; Phase 12 §3 dropped it).

Concretely, Phase 12's HD′ as literally stated (`Err = o(Main)` ∧
`Σ 1/φ(d_p) = ∞`) is **insufficient as a statement about the counting
sequences linked only by orthogonality**: consider abstract sequences with
`ω(p) = 0` for all `p` (hence `T_p(χ) = 0` for all `χ`, `Err ≡ 0 = o(Main)`,
`ν ≡ 0` by orthogonality), `Σ 1/φ(d_p) = ∞` arranged freely, and `Main ≡ 0`.
Both Phase-12 clauses hold, the conclusion fails. This countermodel is at the
level of sequences (not claimed realizable by an actual `k`); its purpose is
to show the *clauses as stated* do not logically yield the conclusion without
an ω-nondegeneracy input. The fix is clause (i) of HD′½: `Main(X) → ∞`
does not hold in the countermodel. **[PROVED-INFORMAL]** (logical audit).

Sufficient route back to Phase 12's shape, if ever `ω(p) ≥ 1` eventually were
proved: then `mainTermFour k p ≥ 1/φ(d_p)` eventually, so
`Σ_{p∈P_k} 1/φ(d_p) = ∞` (as `Tendsto` of partial sums) implies `Main → ∞`.
Both ingredients remain **[OPEN]**; `Σ_{p∈P_k} 1/p = ∞` would imply the
`1/φ` divergence since `φ(d_p) ≤ d_p ≤ p`, but that too is **[OPEN]**
(Phase 11 Remark 2.2). The bridge must not assume any of them separately —
hence `Main → ∞` as a single clause.

---

## 4. Proof of the implication (all steps)

Assume `HDPrimeHalf k` (§3.1). Goal:
`∀ B, ∃ p, B < p ∧ p ∈ admissibleFourPrimes k ∧ 0 < nuFour k p`.

### Step A — orthogonality/counting identity per `p` **[PROVED-INFORMAL]**

Fix `p ∈ P_k`, put `d := ordFour p ≥ 1` (§2.2), `a := discLogFour k p`.
Then `(a : ZMod d)` is a unit: `Nat.Coprime a d` (§2.2) →
`ZMod.isUnit_iff_coprime`. For each `q ∈ bigPrimeDivsFour k p`:
`q` prime and `¬ q ∣ d`, so `Nat.Coprime q d` (`Nat.Prime.coprime_iff_not_dvd`)
and `(q : ZMod d)` is a unit.

Mathlib orthogonality (`DirichletCharacter.sum_char_inv_mul_char_eq`,
`Mathlib/NumberTheory/DirichletCharacter/Orthogonality.lean:82`):

```
∑ χ : DirichletCharacter ℂ d, χ ((a : ZMod d)⁻¹) * χ (q : ZMod d)
  = if (a : ZMod d) = (q : ZMod d) then (d.totient : ℂ) else 0
```

hypotheses: `[NeZero d]` (supply `haveI : NeZero (ordFour p) := ⟨ordFour_pos…⟩`
locally per `p`), `[HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod d)ˣ)]`
(see §6 flag — instance for `ℂ` should come from algebraic closedness of `ℂ`;
lead must verify synthesis, this is a formalization detail, not mathematics),
`IsUnit (a : ZMod d)` as above. Equality in `ZMod d` is `Nat.ModEq`:
`ZMod.natCast_eq_natCast_iff : (a : ZMod d) = (q : ZMod d) ↔ a ≡ q [MOD d]`;
`q ≡ a [MOD d]` in `hitPrimeDivsFour` is symmetric, fine.

Divide by `(d.totient : ℂ) ≠ 0` (`Nat.totient_pos` from `d ≥ 1`): the LHS
divided is the indicator `1` if `q ≡ a (mod d)` else `0`. Sum over
`q ∈ bigPrimeDivsFour k p` and swap the two finite sums (`Finset.sum_comm`
over `bigPrimeDivsFour ×ˢ univ` characters, or `Finset.sum_sigma'`; both
finsets are finite, no convergence issue):

```
(nuFour k p : ℂ) = ∑ q ∈ big…, (indicator)          [Finset.sum_boole / card_filter]
  = (1/φ(d)) ∑ χ, χ((a:ZMod d)⁻¹) * T_p(χ)
```

### Step B — principal term and remainder bound **[PROVED-INFORMAL]**

Split off `χ = 1` (`Finset.add_sum_erase` on `Finset.univ`):
`T_p(1) = ω(p)` (§2.5) and `1 ((a:ZMod d)⁻¹) = 1` (unit, `MulChar.one_apply`),
so the principal contribution is exactly `(omegaFour k p : ℂ)/(φ(d) : ℂ)`.
For `χ ≠ 1`, `‖χ ((a : ZMod d)⁻¹)‖ = 1` since `(a:ZMod d)⁻¹` is a unit
(`DirichletCharacter.unit_norm_eq_one`, applied via `IsUnit.unit`).
Triangle inequality (`norm_sum_le`) on the finite character sum:

```
‖(nuFour k p : ℂ) − mainTermFour k p‖   [both viewed in ℂ via ofReal]
  ≤ (1/φ(d)) ∑_{χ ≠ 1} ‖χ((a)⁻¹)‖ ‖T_p(χ)‖
  = errFour k p
```

Casting back to `ℝ` (`Complex.norm_real`/`norm_ofReal`, `Complex.ofReal_sub`)
gives the real inequality used below:

```
mainTermFour k p − errFour k p ≤ (nuFour k p : ℝ)      (★)
```

No analytic input is used in Steps A–B; this is finite character orthogonality
plus `|χ| ≤ 1`-type bounds that Mathlib already has. **[PROVED-INFORMAL]**

### Step C — sum over `p ≤ X` **[PROVED-INFORMAL]**

Sum (★) over `p ∈ admLeFour k X` (`Finset.sum_le_sum`, terms are real):

```
mainFour k X − errSumFour k X ≤ nuSumFour k X          (★★)
```

for **every** `X`, unconditionally. This is the entire bridge inequality.

### Step D — apply HD′½(ii) **[CONDITIONAL → PROVED-INFORMAL]**

For `X ≥ X₀` from HD′½(ii), `errSumFour k X ≤ (1/2) mainFour k X`, so by (★★)

```
(1/2) * mainFour k X ≤ nuSumFour k X,   for all X ≥ X₀.   (★★★)
```

### Step E — divergence contradiction **[PROVED-INFORMAL given HD′½(i)]**

Suppose the conclusion fails. By classical logic (`by_contra`, `push_neg`)
there is `B₀` with `∀ p > B₀, p ∈ P_k → nuFour k p = 0`. Then the integer sum
is constant beyond `B₀`:

```
nuSumFour k X = nuSumFour k B₀   for all X ≥ B₀
```

(`Finset.sum_subset`: `admLeFour k B₀ ⊆ admLeFour k X` by `admLeFour_mono`,
and every term in the difference has `p > B₀`, `p ∈ admLeFour k X` gives
`p ∈ P_k`, hence term `0`.) By HD′½(i),
`Filter.Tendsto.eventually_gt_atTop` gives `X` with
`X ≥ max X₀ B₀` and `mainFour k X > 2 * nuSumFour k B₀`. Then (★★★) gives
`nuSumFour k B₀ < (1/2) mainFour k X ≤ nuSumFour k X = nuSumFour k B₀`,
contradiction. ∎ (of the bridge, modulo HD′½)

Note where each hypothesis is used: (ii) in Step D to get a *positive fraction*
of the main term surviving; (i) to make that fraction exceed any fixed finite
prefix `nuSumFour k B₀`. Neither clause is removable (§3.3–3.4).

### Step F — from `ν(p) > 0` to `ReciprocalFourPrimeSupply k` **[PROVED-INFORMAL]**

Given `B`, Step E yields `p > B`, `p ∈ P_k`, `0 < nuFour k p`. By
`zero_lt_nuFour_iff` (§2.4) get `q` prime, `p < q`, `(q:ℤ) ∣ 4^p − k`,
`q ≡ discLogFour k p [MOD ordFour p]`. Assemble the tuple
`⟨p, q, discLogFour k p, …⟩` for `ReciprocalFourPrimeSupply k`
(`discLogFour_spec` supplies `a < ordFour p` and `(4:ZMod p)^a = (k:ZMod p)`).
No new number theory. **[PROVED-INFORMAL]**

---

## 5. Status separation

| Ingredient | Status |
|---|---|
| Definitions §2, membership/card characterizations | **[PROVED-INFORMAL]** (routine, to formalize) |
| `discLogFour_spec`, coprimality, `ordFour_pos` | **[PROVED-INFORMAL]** from existing **[PROVED-LEAN]** lemmas; `ordFour_pos` needs re-proof (private helper) |
| Step A orthogonality identity | **[PROVED-INFORMAL]** modulo Mathlib instance check (§6) |
| Step B remainder bound (★), Step C sum (★★) | **[PROVED-INFORMAL]** |
| Step E contradiction, Step F supply translation | **[PROVED-INFORMAL]** |
| HD′½(i) `mainFour k → atTop` | **[CONDITIONAL]** — assumed; **[OPEN]** for actual `k` |
| HD′½(ii) `errSumFour ≤ (1/2)·mainFour` eventually | **[CONDITIONAL]** — assumed; **[OPEN]** for actual `k` |
| `ω(p) ≥ 1` eventually; `Σ 1/φ(d_p) = ∞`; `Σ_{P_k} 1/p = ∞` | **[OPEN]**, *not* assumed (sufficient-but-unproved routes to HD′½(i), §3.4) |
| Base-2 admissible infinitude / supply dictionary | **[OPEN]**/new lemma, *not* needed for base-4 bridge (§1.3) |

The **[CONDITIONAL]** content is exactly HD′½. In particular the bridge does
**not** prove averaged cancellation; it proves that averaged cancellation
*plus* main-term divergence is sufficient, with the constant `1/2` and the
little-o both collapsible to the sharp forms of §3.3.

---

## 6. Mathlib API map (exact names, pinned tree)

| Purpose | Name | Notes / pitfalls |
|---|---|---|
| Prime divisors finset | `Nat.primeFactors`, `Nat.mem_primeFactors : p ∈ n.primeFactors ↔ p.Prime ∧ p ∣ n ∧ n ≠ 0` | `Data/Nat/PrimeFin.lean:42` |
| ℤ-dvd ↔ ℕ-dvd | `Int.natCast_dvd : (m:ℤ) ∣ n ↔ m ∣ n.natAbs` | `Data/Int/Basic.lean:72` (this Mathlib version) |
| Character orthogonality | `DirichletCharacter.sum_char_inv_mul_char_eq` | `NumberTheory/DirichletCharacter/Orthogonality.lean:82`; needs `[NeZero n]`, `[HasEnoughRootsOfUnity R (Monoid.exponent (ZMod n)ˣ)]`, `IsUnit a` |
| Characters count = totient | `DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity` | only if needed; orthogonality already returns totient |
| `Fintype (DirichletCharacter R n)` | instance in `Orthogonality.lean:29` | no `NeZero` needed for the Fintype itself |
| Principal char value | `MulChar.one_apply (hx : IsUnit x) : (1 : MulChar _ _) x = 1` | `NumberTheory/MulChar/Basic.lean:265`; non-unit: `MulChar.map_nonunit` |
| `‖χ a‖ = 1` for unit `a` | `DirichletCharacter.unit_norm_eq_one` (`@[simp]`) | `NumberTheory/DirichletCharacter/Bounds.lean:35`; general bound `.norm_le_one` ibid. 44 |
| Unit in `ZMod` from coprime | `ZMod.isUnit_iff_coprime` | already used in-repo (`Phase9ReciprocalOrders.lean:308`) |
| Coprime prime ↔ ¬dvd | `Nat.Prime.coprime_iff_not_dvd` | |
| `ZMod` equality ↔ `ModEq` | `ZMod.natCast_eq_natCast_iff` | already used in-repo |
| Split sum at `χ = 1` | `Finset.add_sum_erase`, `Finset.sum_erase_add` | `Finset.univ.erase 1` in `errFour` matches |
| Finite sum swap | `Finset.sum_comm` | Step A double sum over `bigPrimeDivsFour ×ˢ univ` |
| Indicator = card | `Finset.card_filter`, `Finset.sum_boole` | Step A: `∑ q, (if q ≡ a then (1:ℂ) else 0) = (hit…card : ℂ)` |
| Triangle ineq. | `norm_sum_le` | Step B |
| Real↔complex norm | `Complex.norm_real`, `norm_ofReal` (simp set) | Step B cast-back |
| Monotone partial sums | `Finset.sum_le_sum_of_subset_of_nonneg`, `Finset.sum_subset` | §2.6, Step E constancy |
| `Tendsto … atTop atTop` extraction | `Filter.Tendsto.eventually_gt_atTop`, `Filter.eventually_atTop` | Step E |
| Little-o ⇒ ε-bound | `Asymptotics.isLittleO_iff`, `Asymptotics.IsLittleO.bound` | §3.2; `Analysis/Asymptotics/Defs.lean:185,187` |
| `orderOf` positivity | `ZMod.orderOf_dvd_card_sub_one`, `Nat.pos_of_dvd_of_pos` | reprove `ordFour_pos` (§2.2); private `orderOf_four_mod_prime_pos` is inaccessible |
| `totient > 0` | `Nat.totient_pos` | Step A division legitimacy |

**Instance flag (formalization, not math) [OPEN-detail].**
`sum_char_inv_mul_char_eq` at `R = ℂ` needs
`HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod d)ˣ)` for varying `d`.
`Mathlib/RingTheory/RootsOfUnity/AlgebraicallyClosed.lean` provides instances
for separably/algebraically closed fields — lead should check whether
`Complex.isAlgClosed` makes instance synthesis succeed for `ℂ` after importing
`Mathlib.NumberTheory.DirichletCharacter.Orthogonality` (plus whatever proves
`IsAlgClosed ℂ` available), and if not, add a local
`haveI : HasEnoughRootsOfUnity ℂ _ := …` via `IsPrimitiveRoot` in `ℂ`
(`Complex.isPrimitiveRoot_exp` / `IsPrimitiveRoot.exists` for `AlgClosed`).
Until this is checked, Step A is **[PROVED-INFORMAL]** modulo that instance.

---

## 7. Lean theorem skeleton (statements + proof outlines)

Namespace `ProofGen.Erdos479`; file suggestion
`ProofGen/Erdos479/Phase15HDBridge.lean`, importing
`Phase12SupplyEquivalence` (for `gcd_pow_discreteLog_orderOf`,
`four_pow_sub_dvd_iff_modEq_discreteLog`) and
`Mathlib.NumberTheory.DirichletCharacter.Orthogonality`,
`Mathlib.NumberTheory.DirichletCharacter.Bounds`,
`Mathlib.Analysis.Asymptotics.Defs` (or the umbrella imports the lead prefers).
Bodies are omitted by design; outlines refer to §4 steps. **No incomplete-proof
placeholder is intended anywhere** — each outline is a complete proof at prose level.

```lean
-- §2 definitions: admFourBool, admLeFour, ordFour, discLogFour,
-- bigPrimeDivsFour, omegaFour, hitPrimeDivsFour, nuFour,
-- charSumFour, mainTermFour, errFour, mainFour, errSumFour, nuSumFour
-- §3.1 hypothesis:
def HDPrimeHalf (k : ℤ) : Prop := …   -- as in §3.1
```

1. `mem_admLeFour_iff : p ∈ admLeFour k X ↔ p ≤ X ∧ p ∈ admissibleFourPrimes k`
   — `simp [admLeFour, admFourBool, admissibleFourPrimes, Finset.mem_filter]`.
2. `admLeFour_mono : X ≤ Y → admLeFour k X ⊆ admLeFour k Y` — filter subset, `Finset.Icc_subset_Icc_right`.
3. `discLogFour_spec (hp : p ∈ admissibleFourPrimes k) :
   discLogFour k p < ordFour p ∧ (4 : ZMod p) ^ discLogFour k p = (k : ZMod p)`
   — existence from `exists_discreteLog_four_of_orderOf_dvd hp.1 (by omega) hp.2.2.1 (le_of_eq hp.2.2.2)`; `rw [discLogFour, dif_pos hex]`; `exact Classical.choose_spec hex`.
4. `ordFour_pos_of_mem_admFour (hp : p ∈ admissibleFourPrimes k) : 0 < ordFour p`
   — pattern `Phase12SupplyEquivalence.lean:117` (`ZMod.orderOf_dvd_card_sub_one` + `Nat.pos_of_dvd_of_pos`), needs `(4 : ZMod p) ≠ 0`.
5. `discLogFour_coprime (hp : …) : Nat.Coprime (discLogFour k p) (ordFour p)`
   — `gcd_pow_discreteLog_orderOf hp.1 (by omega) hp.2.2.2 (discLogFour_spec hp).2`.
6. `mem_bigPrimeDivsFour_iff (hN : (4:ℤ)^p − k ≠ 0) : …` (§2.3) — `Nat.mem_primeFactors`, `Int.natCast_dvd`, `Finset.mem_filter`. (Decide whether to carry `hN` or case-split; §2.3 note.)
7. `hitPrimeDivsFour_subset : hitPrimeDivsFour k p ⊆ bigPrimeDivsFour k p` — `Finset.filter_subset`. Corollary `nuFour_le_omegaFour`.
8. `not_dvd_ordFour_of_hit {q} (hp : …) (hq : q ∈ hitPrimeDivsFour k p) : ¬ q ∣ ordFour p` — redundancy argument §2.4 (`Nat.Coprime` + `Nat.ModEq` ⇒ `q ∣ a_p`).
9. `zero_lt_nuFour_iff (hp : …) : 0 < nuFour k p ↔ ∃ q, …` (§2.4) — `Finset.card_pos`, lemmas 6+8.
10. `charSumFour_one (hp : …) : charSumFour k p 1 = (omegaFour k p : ℂ)` (§2.5) — `Finset.sum_const`-style after `MulChar.one_apply`; unit via `ZMod.isUnit_iff_coprime` + `Nat.Prime.coprime_iff_not_dvd`.
11. `nuFour_cast_eq_main_add (hp : …) :
    (nuFour k p : ℂ) = (omegaFour k p : ℂ) / (Nat.totient (ordFour p) : ℂ) +
      (Nat.totient (ordFour p) : ℂ)⁻¹ * ∑ χ ∈ univ.erase 1,
        χ ((discLogFour k p : ZMod (ordFour p))⁻¹) * charSumFour k p χ`
    — Step A: `haveI : NeZero (ordFour p)` from lemma 4; per-`q` apply
    `DirichletCharacter.sum_char_inv_mul_char_eq ℂ _ (unit from lemma 5)`;
    sum over `q`, `Finset.sum_comm`; split `χ = 1` via `Finset.add_sum_erase`
    + lemma 10. **Hardest formal step; budget accordingly.**
12. `mainTermFour_sub_errFour_le (hp : …) :
    mainTermFour k p − errFour k p ≤ (nuFour k p : ℝ)`
    — Step B: from lemma 11, triangle inequality `norm_sum_le`,
    `DirichletCharacter.unit_norm_eq_one` for `‖χ ((a)⁻¹)‖ = 1`,
    push casts (`Complex.ofReal_div`, `Complex.norm_real`).
13. `mainFour_sub_errSumFour_le_nuSumFour (k X) :
    mainFour k X − errSumFour k X ≤ nuSumFour k X`
    — Step C: `Finset.sum_le_sum` with lemma 12 (needs `p ∈ admLeFour k X →
    p ∈ admissibleFourPrimes k`, lemma 1); `Finset.sum_sub_distrib`.
14. `nuSumFour_eq_of_forall_zero_gt {B₀} (h : ∀ p > B₀, p ∈ admissibleFourPrimes k → nuFour k p = 0) :
    ∀ X ≥ B₀, nuSumFour k X = nuSumFour k B₀`
    — Step E constancy: `Finset.sum_subset (admLeFour_mono) (terms zero)`.
15. `hdPrimeHalf_unbounded {k} (H : HDPrimeHalf k) :
    ∀ B, ∃ p, B < p ∧ p ∈ admissibleFourPrimes k ∧ 0 < nuFour k p`
    — Step D+E: `by_contra`/`push_neg` to get `B₀`; `H.1.eventually_gt_atTop`
    + `H.2` choose `X`; combine with lemmas 13–14; `linarith`.
16. `hdPrimeHalf_reciprocalFourPrimeSupply {k} (H : HDPrimeHalf k) :
    ReciprocalFourPrimeSupply k`
    — Step F: apply lemma 15, lemma 9, lemma 3; assemble tuple in the exact
    field order of `ReciprocalFourPrimeSupply` (`Phase9PrimePairConstruction.lean:468`).
17. (optional) `hdPrimeLittleO_implies_half :
    Asymptotics.IsLittleO atTop (errSumFour k) (mainFour k) →
    ∃ X₀, ∀ X ≥ X₀, errSumFour k X ≤ (1/2) * mainFour k X`
    — §3.2 via `Asymptotics.IsLittleO.bound` at `c = 1/2`, nonnegativity of both sums.

Suggested implementation order: 1–10 (definitions/facts), 13–14 (pure
Finset/order, independent of characters), 11–12 (orthogonality, the only
genuinely new analysis formalization), 15–16 (assembly). After lemma 16,
run `#print axioms hdPrimeHalf_reciprocalFourPrimeSupply` and confirm only
`propext`, `Classical.choice`, `Quot.sound` (HDPrimeHalf is a hypothesis
argument, so no incomplete-proof axiom should appear; if it does, a step above
was left incomplete — per project rules AGENTS.md §1/§4 this must be fixed,
not shipped).

---

## 8. Corrections to Phase 11/12 carried by this design

1. **[CORRECTION] `ω(p) ≥ 1` dropped.** Phase 12 §3 infers
   `Main(X) ≥ Σ 1/φ(d_p)` from "`ω(p) ≥ 1` (trivial)". It is not trivial and
   not known; Phase 11 Bridge 2.6 correctly kept it as a caveat. Fix: assume
   `Main(X) → ∞` directly (HD′½(i)). Countermodel to the un-fixed statement:
   §3.4.
2. **[CORRECTION] Phase 12 §5 "Estimate E" sign.** As written there
   (`signed sum ≤ −δ·Main`, claimed equivalent to `Σν ≥ δ·Σω/φ`), the
   inequality direction gives the *upper* bound `ν ≤ (1−δ)·main`. The correct
   sufficient forms are: absolute `Err ≤ (1−δ)·Main`, or signed
   `Re(signed err) ≥ −(1−δ)·Main`. This design uses the absolute form
   (HD′½(ii) with `δ = 1/2`), which needs no complex-signed hypothesis.
3. **[CORRECTION] Raw vs reduced `ω`.** The main term counts only
   `q ∤ d_p` (§2.3). Any statement of HD′ with the raw count
   `#{q > p : q ∣ N_p}` as main term is off by the `q ∣ d_p` prime divisors
   (finitely many per `p`, but they break the exact identity).
4. **[CORRECTION] Base-2 admissibility.** `k ∈ ⟨2⟩ (mod p)` is insufficient;
   exact order equality is required for coprimality of the discrete log (§1.3).
5. **Notational.** Phase 11/12's `χ₀` (principal character) is `(1 : DirichletCharacter ℂ d)`
   in Mathlib; `DirichletCharacter.χ₀` is a different defined notion (primitive
   inducer) and must not be used for the principal-character split (§2.5).

---

## 9. Bottom line for the lead

- Implement lemmas 1–17 of §7 in order; the mathematics is complete in §4 and
  every analytic input is isolated in the single hypothesis `HDPrimeHalf k`.
- The **sharpest assumed estimate** to report upstream is HD′½:
  `mainFour k → ∞` and eventually `errSumFour k X ≤ (1/2)·mainFour k X`
  (any constant `< 1` works; little-o not needed).
- Nothing here proves HD′½ for any `k ∈ K_remaining`; both clauses remain
  **[OPEN]**, as do the sufficient routes `ω(p) ≥ 1` eventually and
  `Σ_{P_k} 1/φ(d_p) = ∞` (§3.4). The bridge is conditional and is labelled so
  in every statement above.
