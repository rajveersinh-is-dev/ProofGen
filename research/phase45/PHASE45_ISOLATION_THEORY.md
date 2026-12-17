# Phase 45 — S1 (ψ_K Isolation Theory)

**Scope.** Paper verification of the isolation decomposition proposed in
Phase 44 S3 (`research/phase44/PHASE44_PSIK_REDTEAM.md` §3.2): for a Galois
number field `K`, grouping `ψ_K(x)` by the rational prime below each prime
ideal isolates `n·θ_split(x)` (`n = [K:ℚ]`) up to an error `O(√x log x)`, so
PIT(K) implies `θ_split(x) ~ x/n` and `π_split(x)/π(x) → 1/n`. This note
verifies (1) the case analysis and exactly where Galois uniformity is used,
(2) the split-prime remainder bound `R_p`, (3) the error/`x → 0` and
θ→π steps, and (4) the Mathlib Galois instance chain over `𝓞 K`. No project
Lean files were modified. A scratch file in the temp dir confirms the
instance chain compiles (§4.3); a Python spot-check is in
`research/phase45/computational/phase45_isolation_check.py` (§2.3).

Conventions (Phase 44 S3 §2/§4, audited against
`ProofGen/Erdos479/Phase44SplitDensity.lean:38-81`):

- `primeIdealsLe K x` = nonzero prime ideals `𝔭` of `𝓞 K` with `N𝔭 ≤ x`
  (the `I ≠ ⊥` clause is essential; Phase44SplitDensity.lean:38-40).
- `psiK` in the project file is the double-sum form
  `Σ_𝔭 Σ_{e∈Icc 1 (Nat.log N𝔭 x)} log N𝔭` (:70-73); S3's single-sum form
  `Σ_𝔭 (Nat.log N𝔭 x : ℝ)·log N𝔭` is equal (`psiKds_eq_psiK`, S3 §2 compiled).
  This note uses the single-sum form. **`log_p x` below always means
  `Nat.log p x` (the integer floor), and `log p` means `Real.log p`.**
- `splitCompletely K p` is S3's membership form (not yet in the project file;
  it is the recommended §4 definition):
  `p.Prime ∧ ∀ 𝔭, 𝔭.IsPrime → (p : 𝓞 K) ∈ 𝔭 → 𝔭.ramificationIdx ℤ = 1 ∧ 𝔭.inertiaDeg ℤ = 1`.
  The weaker `absNorm 𝔭 = p` form is **not** equivalent (it detects `f = 1`
  only; e.g. `(1+i)` above `2` in `ℚ(i)` has norm `2`, `f = 1`, `e = 2`).
- `n := Module.finrank ℚ K ≥ 1`, `e_𝔭 := 𝔭.ramificationIdx ℤ`,
  `f_𝔭 := 𝔭.inertiaDeg ℤ`, `N𝔭 := Ideal.absNorm 𝔭`,
  `p_𝔭 := Ideal.absNorm (𝔭.under ℤ)` (rational prime below `𝔭`).

## Verdict

**[decomposition correct as stated]** — the constant `2n·π(√x) + n·|D|`, the
bound `|R_p| ≤ n·log x` with vanishing for `p > √x`, the `f ≥ 2` vanishing for
unramified nonsplit `p`, and the finiteness of the ramified contribution are
all correct, and PIT(K) + `[IsGalois ℚ K]` does imply
`π_split/π → 1/n` via this route. No constant or case correction is needed.
Four precision notes (formalization must adopt them; none changes the bound):

1. **Domain.** `Ψ_p = n·log p + R_p` and "`R_p = 0` iff `p > √x`" hold for
   `p ≤ x` (the summation range). For `p > x` the fiber is empty and the
   formula `R_p := n·(Nat.log p x − 1)·log p` would give a negative number;
   the decomposition only ever sums over `p ≤ x`.
2. **Case predicate.** Formally split cases on `(p : ℤ) ∣ discr K` versus
   `¬ ∣`, not on "`∃𝔭, e_𝔭 ≥ 2`": the bound needs only `¬∣ ⇒ e_𝔭 = 1 ∀𝔭|p`
   (discriminant criterion + `ramificationIdx_eq_one_of_isUnramifiedAt`), and
   `∣` gives a finite set. The two predicates are mathematically equivalent
   here, but proving that equivalence is extra work the proof does not need.
3. **√x.** Read `π(√x)` as the count of primes `≤ Nat.sqrt x` (equivalently
   `≤ ⌊√x⌋₊`); the operative condition is `x < p²`, i.e.
   `Nat.sqrt x < p` (`Nat.sqrt_lt'`), versus `p ≤ Nat.sqrt x ↔ p² ≤ x`
   (`Nat.le_sqrt'`). Boundary `p² = x` belongs to the error side.
4. **Sign.** Every error contribution is `≥ 0`, so `E(x) ≥ 0` and `|E| = E`;
   the absolute value in S3 is harmless but unnecessary.

---

## 1. Task 1 — Decomposition, cases, and uses of Galois uniformity

### 1.1 Step 0: grouping by the prime below (no Galois needed)

For `𝔭 ∈ primeIdealsLe K x`, `p_𝔭` is prime (`Nat.absNorm_under_prime`,
`RingTheory/Ideal/Int.lean:120`, needs `[NeZero 𝔭]`, i.e. `𝔭 ≠ ⊥` supplied)
and `p_𝔭 ∣ N𝔭` (`Int.absNorm_under_dvd_absNorm`, :90), with `0 < N𝔭 ≤ x`;
hence `p_𝔭 ≤ x` and `p_𝔭` is a prime `≤ x`
(S3 §3.2 Step 0, `Finset.sum_fiberwise_of_maps_to`). Writing

`Ψ_p(x) := Σ_{𝔭 ∈ primeIdealsLe K x, p_𝔭 = p} (Nat.log N𝔭 x)·log N𝔭`,

`ψ_K(x) = Σ_{p prime, p ≤ x} Ψ_p(x)` ✓.

The three formulations of "`𝔭` lies over `p`" coincide for `p` prime:

- `p_𝔭 = p`: `𝔭.LiesOver (span {(p_𝔭 : ℤ)})` is an instance
  (`Int.liesOver_span_absNorm`, Int.lean:58), so `p_𝔭 = p` gives
  `LiesOver (span {(p : ℤ)})`; conversely `LiesOver` gives
  `𝔭.under ℤ = span {(p : ℤ)}` (`Ideal.LiesOver.over` / `liesOver_iff`), and
  `(span {(p:ℤ)}).absNorm = p` (`absNorm_eq_natCard` + `Int.card_ideal_quot`,
  S3 §2 compiled example).
- `LiesOver (span {(p:ℤ)}) ↔ ((p:ℤ) : 𝓞 K) ∈ 𝔭`
  (`Ideal.liesOver_span_iff`, S3 compiled `mem_liesOver_span_iff`), and the
  Nat cast `(p : 𝓞 K) ∈ 𝔭` is the same after `Int.cast_natCast` simp.

So the fiber `{𝔭 ∈ primeIdealsLe K x | p_𝔭 = p}` is exactly
`{𝔭 prime over p | N𝔭 ≤ x}`, and it injects into the `primesOver` subtype.

### 1.2 Fiber cardinality ≤ n; split fiber = n (no Galois needed)

`Σ_{𝔭|p} e_𝔭 f_𝔭 = n` is `Ideal.sum_ramification_inertia_eq_finrank`
(`RingTheory/RamificationInertia/Basic.lean:72-74`) with
`finrank ℤ (𝓞 K) = finrank ℚ K` (`NumberField.RingOfIntegers.rank`); S3 §2
compiled the specialization. Each term is `≥ 1` (`ramificationIdx_pos`,
`inertiaDeg_pos`, both compiled for `𝔞` over `ℤ`, S3 §1.2–1.3), hence

- `#{𝔭|p} ≤ n` (S3 compiled `natCard_primesOver_le_finrank`), so every fiber
  in `primeIdealsLe` has card `≤ n` ✓;
- if `p` is split (the ∀-definition: `e_𝔭 = f_𝔭 = 1` for **all** `𝔭|p`),
  the sum is `#{𝔭|p}·1 = n`, i.e. the fiber card is exactly `n` ✓.
  **Galois uniformity is not used here**: the split hypothesis already
  quantifies over all `𝔭|p`. (Uniformity would be needed only for a split
  definition based on a single `𝔭`, which S3 rightly rejects.)
- Existence of `𝔭|p` is not vacuous: `primesOver` is nonempty for integral
  extensions (`Ideal.nonempty_primesOver`, `RingTheory/Ideal/GoingUp.lean:356`,
  needs `[Algebra.IsIntegral ℤ (𝓞 K)] [FaithfulSMul ℤ (𝓞 K)]` and the
  instance `(span {(p:ℤ)}).IsPrime`, which must be supplied by
  `Ideal.span_singleton_prime` — see §4.3 caveat). In the nonsplit branch
  below, the witness `𝔭₀` from `¬splitCompletely` supplies existence anyway.

### 1.3 Case taxonomy (formal predicates)

For prime `p ≤ x`, exactly one of:

| Case | Formal predicate | Consequence used |
|---|---|---|
| Split | `splitCompletely K p` | §2: `Ψ_p = n·log p + R_p` |
| Unramified nonsplit | `¬splitCompletely K p ∧ ¬(p:ℤ) ∣ discr K` | `e_𝔭 = 1 ∀𝔭|p`, and (Galois) `f_𝔭 ≥ 2 ∀𝔭|p` |
| Ramified (discriminant) | `(p:ℤ) ∣ discr K` (and `¬split`, automatic in case order below) | `p ∈ D`, finite |

In `¬∣` case: `NumberField.not_dvd_discr_iff_forall_mem`
(`NumberTheory/NumberField/Discriminant/Different.lean:200-202`) gives
`IsUnramifiedAt ℤ 𝔭` for every prime `𝔭 ∋ p`, and
`Ideal.ramificationIdx_eq_one_of_isUnramifiedAt`
(`NumberTheory/RamificationInertia/Unramified.lean:34-37`, needs
`[Algebra.EssFiniteType ℤ (𝓞 K)]` ✓ instance, S3 §1.6) gives `e_𝔭 = 1`.
S3 §2 compiled the contrapositive bridge
(`dvd_discr_of_two_le_ramificationIdx`: some `e_𝔭 ≥ 2` forces `p ∣ discr`),
so mathematically "ramified" `= ∃𝔭|p, e_𝔭 ≥ 2` `=` the `∣` case; the proof
only needs the `⇒` directions above (precision note 2).

### 1.4 Unramified nonsplit ⟹ f ≥ 2 — the one essential uniformity use

Claim: if `p` is unramified (in the sense of §1.3, `e_𝔭 = 1 ∀𝔭|p`) and not
split, then **every** `f_𝔭 ≥ 2`, using Galois uniformity exactly once. ✓

*Proof.* Since `p` is prime, `¬splitCompletely K p` unfolds (negating the
∀-statement) to a witness prime `𝔭₀` with `(p : 𝓞 K) ∈ 𝔭₀` and
`¬(e_{𝔭₀} = 1 ∧ f_{𝔭₀} = 1)`. Unramified gives `e_{𝔭₀} = 1`, so
`f_{𝔭₀} ≠ 1`; with `f_{𝔭₀} ≥ 1` (`inertiaDeg_pos`), `f_{𝔭₀} ≥ 2`.
Galois uniformity
(`Ideal.inertiaDeg_eq_of_isGaloisGroup`,
`NumberTheory/RamificationInertia/Galois.lean:146-149`, applied with
`G = Gal(K/ℚ)`, `A = ℤ`, `B = 𝓞 K`, §4) gives `f_𝔭 = f_{𝔭₀}` for every
`𝔭|p`, hence `f_𝔭 ≥ 2 ∀𝔭|p`. ∎

Edge checks, as requested:

- `f = 1 ∀𝔭|p` + `e = 1 ∀𝔭|p` ⟺ split: this is *definitionally* the
  membership form of `splitCompletely` (plus `p.Prime`, given), after the
  `∈ ↔ LiesOver` conversion of §1.1. No Galois input. ✓
- Vacuity: if no `𝔭` lay over `p`, split would hold vacuously — but §1.2
  shows `𝔭|p` exist, and in this branch `𝔭₀` is an explicit witness, so
  uniformity is always applied to a genuine pair `(𝔭, 𝔭₀)`. The pairwise
  lemma needs both primes' `IsPrime`/`LiesOver` instances; for `𝔭, 𝔭₀` from
  the fiber/membership these are supplied by §1.1 glue (§4.3). ✓
- `e`-uniformity is *not* needed here (unramified already gives `e_𝔭 = 1`
  for all `𝔭`, from the discriminant criterion). Only `f`-uniformity is
  load-bearing.
- Vanishing: for `𝔭|p`, `N𝔭 = p^{f_𝔭} ≥ p²` (`Ideal.pow_inertiaDeg`,
  `RingTheory/RamificationInertia/Inertia.lean:215-217`:
  `p ^ P.inertiaDeg ℤ = absNorm P` for `[P.IsPrime] [P.LiesOver span{(p:ℤ)}]`).
  If `x < p²` (i.e. `p > √x`, §Verdict note 3) then `N𝔭 > x` for all `𝔭|p`,
  the fiber in `primeIdealsLe K x` is empty, and `Ψ_p(x) = 0`. ✓ Otherwise
  `0 ≤ Ψ_p ≤ n·log x` by the per-term bound (§2.1) times fiber card `≤ n`.
  At the boundary `p² = x` the prime stays on the error side (counted in
  `π(√x)`), correctly: e.g. `f = 2` gives `N𝔭 = x`, term `= log x`.

### 1.5 Ramified case, including f = 1 (no uniformity needed for the bound)

Let `D := (NumberField.discr K).natAbs.divisors` (S3 §3.2(iii)).
`discr K ≠ 0` (`NumberField.discr_ne_zero`,
`NumberTheory/NumberField/Discriminant/Defs.lean:41`), so `D` is a finite
finset, and `(p:ℤ) ∣ discr K` with `p` prime implies
`p ∣ (discr K).natAbs` (`Int.natAbs_dvd_natAbs`), i.e. `p ∈ D`. Hence
`#{ramified p} ≤ |D|` ✓ (using all divisors, not just prime ones, only
inflates the bound; `|D| = 1` when `discr = ±1`, correctly overcounting the
empty ramified set).

For any such `p`, regardless of `e, f`:
`0 ≤ Ψ_p(x) ≤ n·log x` (per-term bound §2.1 × fiber card `≤ n`). ✓

The `f = 1` subcase flagged in the task: a ramified prime can have
`f_𝔭 = 1` (then `N𝔭 = p`, e.g. `ℚ(i)`, `p = 2`, `e = 2`, `f = 1`, `g = 1`),
and for `√x < p ≤ x` its per-`𝔭` term is exactly `log p`, so
`Ψ_p = g·log p` with `g = #{𝔭|p}` — genuinely of order `log p`, like a split
prime's main term. This does **not** leak into the density because there are
only `≤ |D|` such primes in total: contribution `≤ n·|D|·log x = o(x)`. ✓
(Sharper, with Galois uniformity `g·e·f = n`: `f = 1, e ≥ 2` gives
`g ≤ n/2`, so `Ψ_p ≤ (n/2)·log x` here; the crude `n·log x` bound suffices
and needs no uniformity. The prompt's "`~n·log p`" is a safe overestimate.)

### 1.6 Uniformity usage inventory (where Galois is / is not used)

| # | Step | Galois uniformity? |
|---|---|---|
| U1 | Unramified nonsplit ⟹ all `f ≥ 2` ⟹ `Ψ_p = 0` for `p > √x` (§1.4) | **Essential** (`inertiaDeg_eq_of_isGaloisGroup`) |
| U2 | Split fiber card `= n` (§1.2) | No (∀-definition of split + `Σef = n`) |
| U3 | Every fiber card `≤ n`; per-term bound (§2.1) | No (`Σef = n` + positivity) |
| U4 | Ramified bound `Ψ_p ≤ n·log x`, finiteness via `discr` (§1.5) | No |
| U5 | Trichotomy `(e,f,g)` with `gef = n` (`Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn`, Galois.lean:221-222) | Conceptual only; the proof above uses the general `Σef` (§1.2) instead |

That U1 is essential is exactly S3 §3.1's counterexample mechanism: for
non-Galois `K = ℚ(∛2)`, type `(1,2)` primes have one `f = 1` prime ideal
contributing `log p` for arbitrarily large `p`; PIT sees only the weighted
sum `Σ_p g₁(p) log p ~ x` with mixed weights `g₁ ∈ {0,1,3}`, which cannot
isolate `θ_split`. Galois forces `g₁(p) ∈ {0, n}` off the finite ramified
set. PIT + Galois are both needed; PIT is a hypothesis
(`PrimeIdealTheoremHyp`, Phase44SplitDensity.lean:80-81), not proved here.

---

## 2. Task 2 — The split remainder `R_p` and per-term bound

### 2.1 Per-ideal term bound (all cases)

For `𝔭 ∈ primeIdealsLe K x` (so `2 ≤ N𝔭 ≤ x`):

`(Nat.log N𝔭 x : ℝ) · log N𝔭 ≤ log x`.

*Proof.* `Nat.log N𝔭 x · log N𝔭 = log (N𝔭^{Nat.log N𝔭 x})`
(`Nat.cast_pow`, `Real.log_pow`) `≤ log x` since
`N𝔭^{Nat.log N𝔭 x} ≤ x` (`Nat.pow_log_le_self`, signature
`∀ (b) {x}, x ≠ 0 → b ^ Nat.log b x ≤ x`, #check-verified §4.3) and `log` is
monotone on positives. S3 §2 compiled exactly this (`hlog` inside
`log_mul_sub_one_le`, :403-406) plus the `−1` refinement below. ✓

### 2.2 Split fiber: `Ψ_p = n·log p + R_p`

Let `p ≤ x` be split. For every `𝔭|p`: `f_𝔭 = 1`, so
`N𝔭 = p^{f_𝔭} = p` (`Ideal.pow_inertiaDeg`, §1.4), hence `N𝔭 = p ≤ x` and
**every** `𝔭|p` is in the `primeIdealsLe K x` fiber (§1.1). Fiber card `= n`
(§1.2). Let `k := Nat.log p x ≥ 1` (`Nat.log_pos`: `1 < b → b ≤ n → 0 < Nat.log b n`;
here `2 ≤ p ≤ x`). Every term equals `k·log p`, so

`Ψ_p(x) = n·k·log p = n·log p + R_p`, `R_p := n·(k − 1)·log p` ✓.

- `R_p ≥ 0`: `k ≥ 1`, `log p ≥ 0`. ✓
- `R_p ≤ n·log x`: it suffices `(k−1)·log p ≤ log x`. Since `log p ≥ 0`,
  `(k−1)·log p ≤ k·log p = log(p^k) ≤ log x` by `p^k ≤ x`
  (`Nat.pow_log_le_self`, `x ≥ p ≥ 2` so `x ≠ 0`). This is S3's compiled
  `log_mul_sub_one_le` (`2 ≤ N ≤ x` hypotheses, :399-411). ✓
  (Note the task's cited fact `p^{log_p x} ≤ x` gives the bound for
  `k·log p`; passing to `(k−1)·log p` additionally uses `log p ≥ 0`.)
- Vanishing: `R_p = 0 ↔ k ≤ 1` (using `n ≥ 1`, `log p > 0`) `↔ k = 1`
  (using `k ≥ 1`, i.e. `p ≤ x`) `↔ p ≤ x < p²` (`Nat.log` characterization:
  `k = 1 ↔ p¹ ≤ x < p²`) `↔ p ≤ x ∧ p > √x`. ✓ Within the summation range
  `p ≤ x` this is "`R_p = 0` iff `p > √x`" as stated; boundary `p² = x`
  gives `k = 2`, `R_p = n·log p ≠ 0`, counted on the error side. ✓

### 2.3 Computational spot-check

`research/phase45/computational/phase45_isolation_check.py` (run:
exit 0, "ALL CHECKS PASS") verifies exhaustively for primes `p ≤ x ≤ 2000`
(329,253 pairs): `k·log p ≤ log x`, `(k−1)·log p ≤ log x` (max excess
`−0.693`), and `R_p = 0 ↔ p² > x ↔ p > √x`; plus `π(isqrt x) ≤ isqrt x`
for `x ≤ 5000` and the `g·e·f = n` type arithmetic of §1.5. Finite-range
sanity only — the proofs above are the verification.

---

## 3. Task 3 — Error assembly, `E/x → 0`, and θ → π → density

### 3.1 Assembly with exact constants

`ψ_K(x) = Σ_{split} Ψ_p + Σ_{unram.\ nonsplit} Ψ_p + Σ_{ramified} Ψ_p`
(case order of §1.3; the three classes are disjoint as predicates)
`= n·Σ_{split p≤x} log p + E(x) = n·θ_split(x) + E(x)`, where

`E(x) := Σ_{split p≤x} R_p + Σ_{unram.\ nonsplit p≤x} Ψ_p + Σ_{ramified p≤x} Ψ_p ≥ 0`

(each summand `≥ 0`: `R_p ≥ 0` by §2.2, `Ψ_p ≥ 0` as a sum of nonnegative
terms). Bounding each piece for `x ≥ 2` (so `log x ≥ 0`):

- Split remainders: `R_p ≠ 0` only for `p ≤ √x` (§2.2), each `≤ n·log x`,
  at most `π(√x)` such primes: `≤ n·π(√x)·log x`.
- Unramified nonsplit: `Ψ_p = 0` for `p > √x` (§1.4), each `≤ n·log x`:
  `≤ n·π(√x)·log x`.
- Ramified: each `≤ n·log x`, at most `|D|` primes (§1.5):
  `≤ n·|D|·log x`.

Total: **`|E(x)| ≤ (2n·π(√x) + n·|D|)·log x`** ✓ — the factor `2` is the two
distinct `π(√x)`-counts (split-remainder primes and unramified-nonsplit
primes, disjoint classes); the ramified count is taken over all of `D`
without a `√x` restriction, which is valid (a superset bound) and still
`O(log x)`. With `π(y) ≤ y` for `y = Nat.sqrt x` (card of
`{p ∈ Ioc 0 y}` `≤ y`; §2.3 checked numerically) and
`Nat.sqrt x ≤ √x` in `ℝ` (`Real.nat_sqrt_le_real_sqrt`,
`Analysis/Real/Sqrt.lean:411`), for `x ≥ 1`:

`|E(x)| ≤ (2n + n·|D|)·√x·log x = O(√x·log x)` ✓,

with `K`-dependent constant `C_K = 2n + n|D|` (`|D|·log x ≤ |D|·√x·log x`
since `√x ≥ 1`). This holds **unconditionally** (no PIT, no Galois except
in the unramified-nonsplit vanishing); PIT enters only in §3.2.

### 3.2 `E(x)/x → 0` and `θ_split(x) ~ x/n`

`0 ≤ E(x)/x ≤ 2n·(log x/√x) + n|D|·(log x)/x` for `x ≥ 1`.
Both terms `→ 0`: `log t/t → 0` as `t → ∞`
(`Real.isLittleO_log_id_atTop`, `Analysis/SpecialFunctions/Log/Basic.lean:450`,
grep-verified), applied at `t = x` and at `t = √x → ∞`
(`log x = 2·log √x` for `x > 0`), composed along `ℕ → ℝ`. ✓
(Numerics: `log x/√x` at `x = 10^k` is `0.0921, 0.0138, 0.0018, 0.0002,…`
for `k = 4, 6, 8, 10`; §2.3.)

PIT (`ψ_K(x)/x → 1` over `ℕ`) and the exact identity
`ψ_K = n·θ_split + E` give
`θ_split(x)/x = (ψ_K(x)/x − E(x)/x)/n → (1 − 0)/n = 1/n` ✓
(`n ≥ 1` as a real is nonzero; `Module.finrank_pos`).

### 3.3 θ_split → π_split (Chebyshev subset lemma) → density `1/n`

Mathlib already has the subset step, no manual monotonicity:
`Chebyshev.isLittleO_card_prime_with_mul_log_sum_prime_log_with`
(`NumberTheory/Chebyshev.lean:934-936`):

`(fun t:ℝ ↦ #{p ∈ Ioc 0 ⌊t⌋₊ | p.Prime ∧ P p}·log t − Σ_{p} log p) =o[atTop] id`

#check-verified (§4.3). S3 §2 compiled the `ℕ`-indexed form
(`isLittleO_card_split_mul_log_sub_sum_log_nat`, composing with
`t = (X:ℝ)`, `⌊(X:ℝ)⌋₊ = X`). With `P := splitCompletely K` (under
`classical` for `DecidablePred`; the counting finset shape must be
`(Finset.Ioc 0 X).filter (fun p => p.Prime ∧ splitCompletely K p)` verbatim,
S3 §3.2(iv)): `π_split(X)·log X − θ_split(X) = o(X)`, hence
`π_split(X)·log X/X = θ_split(X)/X + o(1) → 1/n`. ✓

Finally the prime number theorem in the form
`π(X)·log X/X → 1` (`Nat.isEquivalent_primeCounting`, S3 §2 compiled
`tendsto_primeCounting_mul_log_div_nat`) and, for `X ≥ 2`,
`π_split/π = (π_split·logX/X)/(π·logX/X)` (denominators nonzero:
`π(X) ≥ 1`, `log X > 0`) give by `Tendsto.div`

`π_split(X)/π(X) → (1/n)/1 = 1/n` ✓.

Finset-shape glue (mathematically trivial, formally one lemma):
`θ_split` from §3.1 sums over primes `≤ x`, i.e. `primesLE x` filtered by
split; Chebyshev sums over `Ioc 0 x` filtered by `Prime ∧ P`. Equal sets
(`primesLE_eq_filter_Ioc_zero`, used inside Chebyshev.lean:947).

---

## 4. Task 4 — Galois instances for `𝓞 K` over `ℤ`

### 4.1 The chain (exact Mathlib names)

All paths in `.lake/packages/mathlib/Mathlib/`. Assume ambient
`[Field K] [NumberField K]` and the single extra hypothesis `[IsGalois ℚ K]`.

1. **Field level.** `IsGaloisGroup.of_isGalois`
   (`FieldTheory/Galois/IsGaloisGroup.lean:81-84`) is an **instance**:
   `instance of_isGalois [IsGalois K L] : IsGaloisGroup Gal(L/K) K L`;
   its `#check` signature requires only
   `[Field K] [Field L] [Algebra K L] [IsGalois K L]` (the standard
   `MulSemiringAction Gal(L/K) L` action is used internally in the proof).
   At `(ℚ, K)`: `IsGaloisGroup Gal(K/ℚ) ℚ K`. `Algebra ℚ K` is synthesized
   (CharZero from `NumberField`).
2. **Ring level.** The anonymous instance at
   `FieldTheory/Galois/IsGaloisGroup.lean:56-59`:
   `instance (L) [Field L] [NumberField L] (G) [Group G]
   [MulSemiringAction G L] [IsGaloisGroup G ℚ L] :
   IsGaloisGroup G ℤ (𝓞 L) := IsGaloisGroup.of_isFractionRing G ℤ (𝓞 L) ℚ L`.
   At `G = Gal(K/ℚ)`, `L = K`: `IsGaloisGroup Gal(K/ℚ) ℤ (𝓞 K)`. ✓
3. **Action on `𝓞 K`.** `NumberField.RingOfIntegers.instMulSemiringAction`
   (`NumberTheory/NumberField/Basic.lean:125-126`, anonymous instance in
   `namespace RingOfIntegers`):
   `instance {G} [Group G] [MulSemiringAction G K] : MulSemiringAction G (𝓞 K)`.
   Note: **no Galois hypothesis at all** — any group acting on `K` preserves
   the integral closure. For `G = Gal(K/ℚ)` the field action is standard.
   Companion: `SMulDistribClass G (𝓞 K) K` (:128), needed by step 2's proof.
4. **Finiteness.** `Finite Gal(K/ℚ)` synthesized (from
   `FiniteDimensional ℚ K`, part of `NumberField K`) — required by the
   uniformity lemmas' `[Finite G]`.
5. **Uniformity lemmas.**
   `Ideal.inertiaDeg_eq_of_isGaloisGroup` /
   `Ideal.ramificationIdx_eq_of_isGaloisGroup`
   (`NumberTheory/RamificationInertia/Galois.lean:139-149`), section variables
   :118-120: `[Group G] [Finite G] [MulSemiringAction G B]
   [IsGaloisGroup G A B]`, primes `[P.IsPrime] [P.LiesOver p]`,
   `[Q.IsPrime] [Q.LiesOver p]` as **instance arguments**. At
   `A = ℤ`, `B = 𝓞 K`, `G = Gal(K/ℚ)`: all typeclass arguments synthesize
   from `[IsGalois ℚ K]`; the `IsPrime`/`LiesOver` instances for the two
   specific primes are the caller's responsibility (§4.3).

### 4.2 Hidden-hypothesis audit of `of_isFractionRing`

`IsGaloisGroup.of_isFractionRing`
(`RingTheory/IsGaloisGroup/Basic.lean:88-89`, section variables :59-62)
additionally requires, beyond `[IsGaloisGroup G K L]`:
`[MulSemiringAction G B]`, `[Algebra A B]`, `[Algebra A K]`, `[Algebra B L]`,
`[Algebra A L]`, `[IsFractionRing A K]`, `[IsFractionRing B L]`,
`[IsScalarTower A K L]`, `[IsScalarTower A B L]`, `[MulSemiringAction G L]`,
`[SMulDistribClass G B L]`, `[IsIntegrallyClosed A]`, `[Algebra.IsIntegral A B]`.
At `(G,A,B,K,L) = (Gal(K/ℚ), ℤ, 𝓞 K, ℚ, K)` every one is a standard
instance: `IsFractionRing ℤ ℚ`, `IsFractionRing (𝓞 K) K`
(`IsIntegralClosure.isFractionRing_of_finite_extension`),
`IsIntegrallyClosed ℤ`, `Algebra.IsIntegral ℤ (𝓞 K)`, scalar towers by
construction. **Conclusion: no hidden mathematical hypothesis.** The chain
`[IsGalois ℚ K] ⟹ MulSemiringAction Gal(K/ℚ) (𝓞 K)` and
`IsGaloisGroup Gal(K/ℚ) ℤ (𝓞 K)` synthesizes with only the ambient
`[Field K] [NumberField K] [IsGalois ℚ K]`. ✓ (S3 §1.4's claim confirmed
and independently re-checked, §4.3.)

### 4.3 Scratch verification record

Scratch: `C:\Users\davea\AppData\Local\Temp\opencode\phase45scratch\Scratch45.lean`
(imports `NumberTheory.RamificationInertia.Galois`,
`FieldTheory.Galois.IsGaloisGroup`, `NumberField.Discriminant.Different`,
`NumberTheory.Chebyshev`). Command from repo root:
`lake env lean …\Scratch45.lean` → **exit code 0**, zero errors, one
style-linter warning (`haveI`→`have` suggestion at :70, Prop goal,
harmless). Under `variable (K) [Field K] [NumberField K] [IsGalois ℚ K]`
all of the following elaborated by `inferInstance` alone:
`MulSemiringAction Gal(K/ℚ) (𝓞 K)`, `IsGaloisGroup Gal(K/ℚ) ℚ K`,
`IsGaloisGroup Gal(K/ℚ) ℤ (𝓞 K)`, `Finite Gal(K/ℚ)`,
`SMulDistribClass Gal(K/ℚ) (𝓞 K) K`, `Algebra ℚ K`, `FaithfulSMul ℤ (𝓞 K)`,
`Algebra.IsIntegral ℤ (𝓞 K)`, `Algebra.EssFiniteType ℤ (𝓞 K)`,
`Module.Finite ℤ (𝓞 K)`, `Module.Flat ℤ (𝓞 K)`.
The two uniformity equalities and `Ideal.pow_inertiaDeg` compiled both with
`[LiesOver]` instance assumptions (S3 §2 form) and with `LiesOver` derived
from membership `(p : 𝓞 K) ∈ 𝔭` via `Ideal.liesOver_span_iff`
(`haveI` glue, §1.1). `#check` confirmed signatures of
`Ideal.inertiaDeg_eq_of_isGaloisGroup`, `Ideal.ramificationIdx_eq_of_isGaloisGroup`,
`IsGaloisGroup.of_isGalois`, `IsGaloisGroup.of_isFractionRing`,
`Ideal.ramificationIdx_eq_one_of_isUnramifiedAt`, `Ideal.pow_inertiaDeg`,
`NumberField.not_dvd_discr_iff_forall_mem`,
`Chebyshev.isLittleO_card_prime_with_mul_log_sum_prime_log_with`,
`NumberField.RingOfIntegers.instMulSemiringAction`,
`Real.nat_sqrt_le_real_sqrt`, `Nat.sqrt_lt'`, `Nat.le_sqrt'`, `Nat.log_pos`,
`Nat.pow_log_le_self`.

Instance-plumbing caveats found (glue, not hypotheses; the lead must supply
these `haveI`s in the isolation proof):

- `Nonempty ((span {(p:ℤ)}).primesOver (𝓞 K))` is **not** synthesized from
  `Fact p.Prime` alone (tested: `synthInstanceFailed`); it needs
  `(span {(p:ℤ)}).IsPrime` supplied via
  `(Ideal.span_singleton_prime (p:ℤ)≠0).mpr (Nat.prime_iff_prime_int.mp hp)`
  first — after which `Ideal.nonempty_primesOver` fires. (In the §1.4 branch
  the witness `𝔭₀` makes existence moot.)
- `Fintype ((span {(p:ℤ)}).primesOver (𝓞 K))` needed by
  `sum_ramification_inertia_eq_finrank` is not an instance (S3 §1.3 trap);
  supply `(Algebra.QuasiFinite.finite_primesOver _).fintype` via `letI`.
- `LiesOver` instances for primes named by membership/fiber conditions:
  supply from `mem_liesOver_span_iff` (§1.1) before applying uniformity.

---

## 5. Formalization checklist for the lead (isolation theorem)

Statement (S3 §4 fix): `[IsGalois ℚ K]`, `PrimeIdealTheoremHyp K` ⟹
`Tendsto (fun X => (splitPrimesLe K X).card / π(X)) atTop (𝓝 (1/n))`,
finset shapes exactly `(Finset.Ioc 0 X).filter (fun p => p.Prime ∧ splitCompletely K p)`
under `classical`. Proof skeleton verified above:

1. Step 0 fiberwise sum (§1.1) — `Finset.sum_fiberwise_of_maps_to`, `maps_to`
   from `under_prime_and_dvd` (S3 compiled).
2. Per-term bound (§2.1) — S3 compiled `log_mul_sub_one_le` (reuse).
3. Split fiber identity + `R_p` bound/vanishing (§2.2) — S3 compiled pieces
   (`log_mul_sub_one_le`, `le_sqrt_of_two_le_log`); remaining glue: fiber =
   `primesOver` subtype and card `= n` via `sum_ef_eq_finrank` (S3 compiled
   at subtype level; injection glue is S3 §5 item 1, ~30 lines estimated).
4. Unramified nonsplit vanishing (§1.4) — needs U1 uniformity + §4.3 glue.
5. Ramified bound + finiteness (§1.5) — S3 compiled
   `dvd_discr_of_two_le_ramificationIdx`; `D := (discr K).natAbs.divisors`
   membership via `Int.natAbs_dvd_natAbs` + `Nat.mem_divisors`.
6. Error assembly + `E/x → 0` (§3.1–3.2), θ→π (§3.3) — S3 compiled the
   Chebyshev ℕ-form and PNT ℕ-form; remaining: `Nat.sqrt`/`Real.sqrt`
   limit algebra (elementary).

No step requires weakening any statement, and no `sorry`/extra axiom enters
this mathematical route; PIT(K) itself remains an open hypothesis (its
discharge via `ζ_K` is Phase 44/45 ζ_K scope, Mathlib has no prime ideal
theorem — unchanged by this audit).

**Final verdict: [decomposition correct as stated]** (precision notes 1–4
in the Verdict box are formalization requirements, not corrections to the
mathematics or the constants).
