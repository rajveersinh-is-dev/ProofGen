# Phase 44 — S3 (ψ_K Isolation Red Team)

**Scope.** Audit of the lead plan for `Phase44SplitDensity.lean`: definitions
`primeIdealsLe`, `psiK`, `PrimeIdealTheoremHyp`, `splitCompletely`, and the
isolation theorem PIT(K) ⟹ split-prime density `1/[K:ℚ]`, for a fixed number
field `K`. No Lean files in the project were modified. All API claims below
were checked against the Mathlib v4.36.0 checkout in `.lake/packages/mathlib`
and, where marked **compiled**, against a scratch file (command and exit
status in §6) importing `ProofGen.Erdos479.Phase43Split`.

**Headline verdicts.**

| # | Item | Verdict |
|---|---|---|
| 1 | Isolation theorem as stated for arbitrary `K` | **FALSE — BLOCKER.** Needs `[IsGalois ℚ K]`. Counterexample §3.1 (non-Galois cubic, density `1/6 ≠ 1/3`). Downstream fields `K_{m,n}/ℚ` *are* Galois (Phase43 SPLIT_THEORY §6.2–6.3), so the fix is compatible. |
| 2 | `primeIdealsLe` via `Set.toFinset {I \| IsPrime ∧ absNorm ≤ x}` | Compiles with fixes: use `finite_absNorm_le` (not `le₀`) and **add `I ≠ ⊥`** (else `⊥` is counted: `ψ_K` value unaffected but the cardinality bound and the fiber map break). §1, §2. |
| 3 | `psiK` double-sum shape | Correct mathematically; recommend the equivalent single-sum form as primary def (compiled eq lemma bridges them). §2. |
| 4 | `PrimeIdealTheoremHyp` over `ℕ` | GO. Compiled. `psiK ≤ 2x` eventually and the `log 2` cardinality bound are compiled. §2. |
| 5 | `splitCompletely` via `absNorm 𝔭 = p` alone | **Incorrect shape**: norm `= p` gives `f = 1` but not `e = 1`. Use the membership form `e = f = 1` for all `𝔭 ∋ p` (compiled def). §2, §4. |
| 6 | Σ_{𝔭∣p} e_𝔭 f_𝔭 = finrank | Exists: `Ideal.sum_ramification_inertia_eq_finrank`, specialized and compiled, incl. `#{𝔭|p} ≤ finrank`. §1, §2. |
| 7 | Ramified primes finite via discriminant | Works; compiled bridge `e ≥ 2 → (p:ℤ) ∣ discr K`. §2, §3.2(iii). |
| 8 | θ_split → π_split step | **Mathlib already has the subset lemma** (`Chebyshev.isLittleO_card_prime_with_mul_log_sum_prime_log_with`); ℕ-indexed form compiled. No manual monotonicity argument needed. §3.2(iv). |
| 9 | Lead's `Completion/Ramification.lean:105 inertiaDeg` citation | **Wrong object**: that is `NumberField.InfinitePlace.inertiaDeg` (archimedean places/completions), unrelated to prime ideals. Use `Ideal.inertiaDeg` (§1). |

---

## 1. Prime-ideal API inventory (exact names)

All paths relative to `.lake/packages/mathlib/Mathlib/`. Signatures below are
as printed by `#check` in scratch (v1/v2 checks) unless noted.

### 1.1 Absolute norm

- `Ideal.absNorm : Ideal S →*₀ ℕ` — `RingTheory/Ideal/Norm/AbsNorm.lean:261`,
  `noncomputable def Ideal.absNorm [IsDedekindDomain S]`. It is a bundled
  `MonoidWithZeroHom`, applied as `Ideal.absNorm I` (also `I.absNorm`).
  Junk value `absNorm ⊥ = 0` (`Ideal.absNorm_bot`, :275);
  `Ideal.absNorm_top = 1` (:279).
- Finiteness (in `namespace Ring.HasFiniteQuotients`, needs
  `[Ring.HasFiniteQuotients S] [IsDedekindDomain S]`):
  - `Ring.HasFiniteQuotients.finite_absNorm_le (B : ℕ) : {I : Ideal S | I.absNorm ≤ B}.Finite` (:304). **This is the right lemma for `primeIdealsLe`.**
  - `Ring.HasFiniteQuotients.finite_absNorm_le₀ (B : ℕ) : {I : (Ideal S)⁰ | absNorm ↑I ≤ B}.Finite` (:316) — about the *nonzero-ideal subtype* `(Ideal S)⁰`; awkward for a `Finset (Ideal (𝓞 K))`.
  - `Ring.HasFiniteQuotients.finite_absNorm_eq (B : ℕ) : {I | absNorm I = B}.Finite` (:311).
- Correction to the lead's citation: `NumberField/DedekindZeta.lean:89-90`
  uses `finite_absNorm_eq` (inside `Finset.card_preimage_eq_sum_card_image_eq`),
  not `le₀`. The `le₀` pattern occurs at
  `NumberTheory/NumberField/Ideal/Asymptotics.lean:141`, where the counting
  set is `{I : (Ideal (𝓞 K))⁰ // absNorm ↑I ≤ s}` — hence the subtype version.
  For a plain `Finset (Ideal (𝓞 K))`, `finite_absNorm_le` + `Set.Finite.subset`
  + `Set.Finite.toFinset` is direct (compiled, §2).
- Norm `≥ 2` characterization (compiled):
  `Ideal.absNorm_eq_zero_iff : absNorm I = 0 ↔ I = ⊥` (AbsNorm.lean:399,
  needs `[Ring.HasFiniteQuotients S]`) and
  `Ideal.absNorm_eq_one_iff : absNorm I = 1 ↔ I = ⊤` (:332, simp).
  Hence prime + `≠ ⊥` ⟹ `2 ≤ absNorm` (prime gives `≠ ⊤` via
  `Ideal.IsPrime.ne_top'`).
- `Ideal.absNorm_eq_natCard : absNorm I = Nat.card (S ⧸ I)` (:295);
  `Int.card_ideal_quot (n : ℕ) : Nat.card (ℤ ⧸ span {(n:ℤ)}) = n`
  (`RingTheory/Ideal/Int.lean:34`) — together: `(span {(p:ℤ)}).absNorm = p`
  (compiled).

### 1.2 Inertia degree and ramification index — two APIs exist; use the new one

**Use (new, unprimed):**
`Ideal.inertiaDeg (q : Ideal S) (R) [Algebra R S] : ℕ` —
`RingTheory/RamificationInertia/Inertia.lean:45` (namespace `Ideal`;
junk `0` if `q` not prime, via `dite` on `q.IsPrime` with `Classical`).
Key lemmas there: `Ideal.inertiaDeg_pos [q.IsPrime] [Module.Finite R S]`
(:65); `Ideal.absNorm_pow_inertiaDeg (p q) [Module.Finite R S] [q.IsPrime]
[q.LiesOver p] [IsDedekindDomain R] [IsDedekindDomain S] [Infinite R] [Infinite S] :
p.absNorm ^ q.inertiaDeg R = q.absNorm` (:195); specialized
`Ideal.pow_inertiaDeg (p : ℕ) (P) [P.IsPrime] [P.LiesOver (span {(p:ℤ)})] :
p ^ P.inertiaDeg ℤ = absNorm P` (:215) and
`Ideal.natAbs_pow_inertiaDeg (p : ℤ)` (:208). Both compiled in the
`𝓞 K` specialization (§2, GaloisUniform examples).

`Ideal.ramificationIdx (q : Ideal S) (R) : ℕ` —
`RingTheory/RamificationInertia/Ramification.lean:53`. Key lemmas:
`Ideal.ramificationIdx_pos [q.IsPrime] [Algebra.IsIntegral R S]
[IsNoetherianRing (Localization.AtPrime q ⧸ ...)]` (:196; the
`IsNoetherianRing` instance *is* found for `ℤ → 𝓞 K` — compiled);
`Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count` (:215);
`Ideal.ramificationIdx_eq_one_of_isUnramifiedAt` is in
`NumberTheory/RamificationInertia/Unramified.lean:34`:
`[p.IsPrime] [Algebra.IsUnramifiedAt R p] [Algebra.EssFiniteType R S] →
p.ramificationIdx R = 1`.

**Do not use (deprecated):** `Ideal.inertiaDeg' (p P)` and
`Ideal.sum_ramification_inertia` in
`NumberTheory/RamificationInertia/{Inertia,Basic}.lean` — marked
`@[deprecated "Use Ideal.inertiaDeg instead." (since := "2026-08-14")]`
(Inertia.lean:66), with the *opposite argument order* (`inertiaDeg' p P`
vs `P.inertiaDeg R`) and an explicit ring-hom variable. Likewise the
`'In` variants below are current, but the plain primed degree/index are not.

**Trap cited by the lead:** `NumberTheory/NumberField/Completion/Ramification.lean:105`
`protected def inertiaDeg` lives in `namespace NumberField.InfinitePlace`
(:39) — full name `NumberField.InfinitePlace.inertiaDeg`, the inertia
degree of an *infinite place* over a completion. It has nothing to do with
prime ideals of `𝓞 K`. (Verified by `#check` once that file is imported;
unknown identifier without the import.)

### 1.3 The sum formula Σ e·f = finrank

`Ideal.sum_ramification_inertia_eq_finrank (p : Ideal R) [p.IsPrime] (S)
[IsDomain R] [Module.Finite R S] [Module.Flat R S] [Fintype (p.primesOver S)] :
∑ q : p.primesOver S, q.1.ramificationIdx R * q.1.inertiaDeg R = Module.finrank R S`
— `RingTheory/RamificationInertia/Basic.lean:72`. For `R = ℤ`, `S = 𝓞 K`:
`Module.finrank ℤ (𝓞 K) = Module.finrank ℚ K` is
`NumberField.RingOfIntegers.rank` (`NumberTheory/NumberField/Basic.lean:416`).
Specialization compiled (§2 `sum_ef_eq_finrank`), including the corollary
`Nat.card ((span {(p:ℤ)}).primesOver (𝓞 K)) ≤ Module.finrank ℚ K`
(`natCard_primesOver_le_finrank`, compiled) — this is task item (ii)'s
`#{𝔭|p} ≤ finrank`.

**Fintype trap (tested):** `Fintype (p.primesOver (𝓞 K))` is *not* found by
instance search for `p = span {(2:ℤ)}`, even with `[Fact (Nat.Prime 2)]`.
The Dedekind-domain instance at `RingTheory/DedekindDomain/Ideal/Lemmas.lean:1146`
sits under section variables (:1072–1073) including an explicit hypothesis
`hpb : p ≠ ⊥` and `[Module.IsTorsionFree A B]` (the latter is a theorem
`IsIntegralClosure.isTorsionFree` for `𝓞 K`, not an instance) — TC cannot
discharge these. **Working route (compiled):**
`Algebra.QuasiFinite.finite_primesOver (I) : (I.primesOver S).Finite`
(`RingTheory/QuasiFinite/Basic.lean:83`, needs `[Algebra.QuasiFinite R S]`;
instance `Algebra.QuasiFinite.instOfFinite` found for `ℤ → 𝓞 K`), then
`.fintype`. Because the sum is over the subtype, the `Fintype` must be an
explicit binder in the auxiliary lemma statement (compiled form in §2);
state counting corollaries with `Nat.card` to avoid the instance in
statements. `Ideal.primesOver p B : Set (Ideal B) := {P | P.IsPrime ∧
P.LiesOver p}` (`RingTheory/Ideal/Over.lean:379`), with instances
`primesOver.isPrime` / `primesOver.liesOver` on the subtype (:384–388) —
so `q.1.IsPrime` and `q.1.LiesOver p` are automatic for `q : p.primesOver S`.

### 1.4 Galois uniformity of e and f

For `G` with `[MulSemiringAction G B] [IsGaloisGroup G A B]`:
`Ideal.inertiaDeg_eq_of_isGaloisGroup (p) (P Q) [P.IsPrime] [P.LiesOver p]
[Q.IsPrime] [Q.LiesOver p] (G) : P.inertiaDeg A = Q.inertiaDeg A` and the
`ramificationIdx` analogue — `NumberTheory/RamificationInertia/Galois.lean:139,146`.
The packaged constants are `Ideal.inertiaDegIn p B` (:67) /
`Ideal.ramificationIdxIn p B` (:58) with
`Ideal.inertiaDegIn_eq_inertiaDeg` (:169) / `ramificationIdxIn_eq_ramificationIdx`
(:153). For `G = Gal(K/ℚ)`, `A = ℤ`, `B = 𝓞 K`: all instances synthesized
under `[IsGalois ℚ K]` —
`MulSemiringAction Gal(K/ℚ) (𝓞 K)` (`NumberField.RingOfIntegers.instMulSemiringAction`),
`Finite Gal(K/ℚ)`, `IsGaloisGroup Gal(K/ℚ) ℤ (𝓞 K)`
(`FieldTheory/Galois/IsGaloisGroup.lean:56-59` instance from
`IsGaloisGroup Gal(K/ℚ) ℚ K`, itself `IsGaloisGroup.of_isGalois` :81).
Uniformity examples compiled (§2).

### 1.5 Primes below, `LiesOver`, discriminants

- `Ideal.LiesOver` is a class (`P.LiesOver p`). For rational primes:
  `Ideal.liesOver_span_iff (hP : P ≠ ⊤) (hp : Prime p) :
  P.LiesOver (span {p}) ↔ algebraMap R S p ∈ P`
  (`RingTheory/KrullDimension/Basic.lean:204`, needs `[Ring.KrullDimLE 1 R]`;
  for `R = ℤ` fine). Compiled specialization `mem_liesOver_span_iff` (§2).
  Note the cast friction: the RHS is `((p:ℤ) : 𝓞 K) ∈ P`, while the
  Nat-cast `(p : 𝓞 K) ∈ P` needs `simpa` (`Int.cast_natCast`) — hit and
  fixed in compilation (§2, `dvd_discr_of_two_le_ramificationIdx`).
- Rational prime below 𝔭: `p𝔭 := Ideal.absNorm (𝔭.under ℤ)`.
  `Nat.absNorm_under_prime (P) [P.IsPrime] [NeZero P] :
  Nat.Prime (absNorm (under ℤ P))` (`RingTheory/Ideal/Int.lean:120`) and
  `Int.absNorm_under_dvd_absNorm (I) : absNorm (under ℤ I) ∣ absNorm I`
  (:90). Compiled together as `under_prime_and_dvd` (§2). Consequences:
  `p𝔭 ≤ absNorm 𝔭` (for `𝔭 ≠ ⊥`, norms positive) — the fiber map lands in
  primes `≤ x`. Also `Int.liesOver_span_absNorm` (:58): every `I` lies over
  `span {(absNorm (under ℤ I) : ℤ)}`.
- Discriminant: `NumberField.discr K : ℤ`, `NumberField.discr_ne_zero`
  (`NumberTheory/NumberField/Discriminant/Defs.lean:41`). The ramification
  criterion (namespace `NumberField`, file
  `NumberTheory/NumberField/Discriminant/Different.lean`):
  `NumberField.not_dvd_discr_iff_forall_mem (K) (𝒪) [IsIntegralClosure 𝒪 ℤ K]
  (hp : Prime p) : ¬ p ∣ discr K ↔ ∀ (P : Ideal 𝒪) (_ : P.IsPrime),
  ↑p ∈ P → Algebra.IsUnramifiedAt ℤ P` (:200); also
  `..._iff_forall_liesOver` (:164, maximal-ideal form) and
  `..._iff_isUnramifiedIn` (:190). There is no `NumberField.ramified`
  predicate for rational primes (grep: only `InfinitePlace.IsRamified`,
  a different notion). Alternative route via the different ideal:
  `dvd_differentIdeal_iff` in `RingTheory/DedekindDomain/Different.lean:970`
  (`P ∣ differentIdeal A B ↔ ¬ IsUnramifiedAt A P`) with
  `NumberField.absNorm_differentIdeal` (`Discriminant/Different.lean:41`);
  the compiled discr route is shorter — use it.
- `Nat.prime_iff_prime_int : p.Prime ↔ Prime (p : ℤ)` — used to feed
  `Prime (p:ℤ)` hypotheses.

### 1.6 Instances for `𝓞 K` (all synthesized; tested)

`IsDedekindDomain (𝓞 K)` ✓, `Ring.HasFiniteQuotients (𝓞 K)` ✓,
`Module.Finite ℤ (𝓞 K)` ✓, `Module.Flat ℤ (𝓞 K)` ✓
(`Module.FaithfullyFlat.of_isIntegral_of_isDomain.toFlat`),
`Module.Free ℤ (𝓞 K)` ✓, `Infinite (𝓞 K)` ✓,
`Algebra.IsIntegral ℤ (𝓞 K)` ✓, `Algebra.EssFiniteType ℤ (𝓞 K)` ✓,
`Algebra.QuasiFinite ℤ (𝓞 K)` ✓. The notation `𝓞 K` needs
`open scoped NumberField` (`NumberTheory/NumberField/Basic.lean:106`).

### 1.7 Chebyshev θ, PNT, subset little-o

- `Chebyshev.theta (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, log p`
  (`NumberTheory/Chebyshev.lean:76`); `theta_eq_sum_primesLE_log (n : ℕ) :
  θ n = ∑ p ∈ primesLE n, log p` (:104); `theta_le_log4_mul_x` (:190).
- `Chebyshev.isLittleO_primeCounting_mul_log_sub_theta :
  (fun x ↦ π ⌊x⌋₊ * log x - θ x) =o[atTop] id` (:924) — standalone, as the
  lead hoped.
- **Stronger, directly usable:**
  `Chebyshev.isLittleO_card_prime_with_mul_log_sum_prime_log_with
  (P : ℕ → Prop) [DecidablePred P] :
  (fun x:ℝ ↦ #{p ∈ Ioc 0 ⌊x⌋₊ | p.Prime ∧ P p} * log x -
    ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ P p, log p) =o[atTop] id` (:934).
  This is exactly the θ_split → π_split step for an arbitrary subset —
  no manual monotonicity needed. ℕ-indexed corollary compiled (§2).
- `Nat.isEquivalent_primeCounting : (fun x:ℝ ↦ π ⌊x⌋₊) ~[atTop] fun x ↦ x/log x`
  (`NumberTheory/LSeries/WeakPNT.lean:143`); ℕ form
  `π(X)·log X / X → 1` compiled (§2). `Nat.primeCounting` is the `π`
  already used in Phase43 (`Nat.primeCounting X`).
- `Nat.log` facts: `Nat.pow_log_le_self (b) (hx : x ≠ 0) : b ^ log b x ≤ x`
  (`Data/Nat/Log.lean:170`); `Nat.log_pos : 1 < b → b ≤ n → 0 < log b n`;
  `Nat.le_sqrt' : m ≤ sqrt n ↔ m^2 ≤ n` (`Data/Nat/Sqrt.lean:41`). All used
  in compiled term bounds (§2).

---

## 2. Compiled scratch (definitions + elementary lemmas)

Scratch file: temp dir `phase44scratch/Scratch44v4.lean`, importing
`ProofGen.Erdos479.Phase43Split` plus the RamificationInertia/Different
modules. Command (from repo root):
`lake env lean …/Scratch44v4.lean` → **exit 0**, no errors, no `sorry`;
three style-linter warnings only (recorded verbatim in §6). Everything in
the block below compiled as-is (namespace is `Scratch44`; in
`Phase44SplitDensity.lean` use `namespace ProofGen.Erdos479` as in
Phase43Split). Two fixes relative to the lead sketch are load-bearing:
`I ≠ ⊥` in `primeIdealsLe`, and `finite_absNorm_le` with an explicitly
annotated finite set (an unannotated `.subset (fun I hI => …)` fails to
elaborate — the subset target set is not determined).

```lean
module

public import ProofGen.Erdos479.Phase43Split
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.NumberTheory.NumberField.Completion.Ramification

@[expose] public section

open scoped NumberField Topology
open Filter Asymptotics

namespace Scratch44

variable (K : Type*) [Field K] [NumberField K]

/-- Discharge helper: Fintype for primes over a rational prime. -/
noncomputable def fintypePrimesOverSpanInt (p : ℕ) :
    Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
  (Algebra.QuasiFinite.finite_primesOver _).fintype

theorem sum_ef_eq_finrank (p : ℕ) (hp : p.Prime)
    [Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K))] :
    ∑ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
        q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ
      = Module.finrank ℚ K := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Ideal.sum_ramification_inertia_eq_finrank, NumberField.RingOfIntegers.rank]

theorem natCard_primesOver_le_finrank (p : ℕ) (hp : p.Prime) :
    Nat.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K))
      ≤ Module.finrank ℚ K := by
  letI := fintypePrimesOverSpanInt K p
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.card_eq_fintype_card]
  calc Fintype.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K))
      = ∑ _q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), 1 := by simp
    _ ≤ ∑ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
          q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ := by
        apply Finset.sum_le_sum
        intro q _
        have he : 0 < q.1.ramificationIdx ℤ := q.1.ramificationIdx_pos ℤ
        have hf : 0 < q.1.inertiaDeg ℤ := q.1.inertiaDeg_pos ℤ
        have hpos := Nat.mul_pos he hf
        omega
    _ = Module.finrank ℚ K := sum_ef_eq_finrank K p hp

/-- Nonzero prime ideals of norm ≤ x. -/
noncomputable def primeIdealsLe (x : ℕ) : Finset (Ideal (𝓞 K)) :=
  (show {I : Ideal (𝓞 K) | I.IsPrime ∧ I ≠ ⊥ ∧ Ideal.absNorm I ≤ x}.Finite from
    (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K) x).subset
      fun _ hI => hI.2.2).toFinset

theorem mem_primeIdealsLe {x : ℕ} {I : Ideal (𝓞 K)} :
    I ∈ primeIdealsLe K x ↔ I.IsPrime ∧ I ≠ ⊥ ∧ Ideal.absNorm I ≤ x := by
  simp [primeIdealsLe]

theorem two_le_absNorm_of_mem_primeIdealsLe {x : ℕ} {I : Ideal (𝓞 K)}
    (hI : I ∈ primeIdealsLe K x) : 2 ≤ Ideal.absNorm I := by
  obtain ⟨hprime, hbot, -⟩ := (mem_primeIdealsLe K).mp hI
  have h0 : Ideal.absNorm I ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact hbot
  have h1 : Ideal.absNorm I ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact hprime.ne_top'
  omega

/-- ψ_K, simplified single-sum form (recommended primary def). -/
noncomputable def psiK (x : ℕ) : ℝ :=
  ∑ 𝔭 ∈ primeIdealsLe K x, (Nat.log (Ideal.absNorm 𝔭) x : ℝ) * Real.log (Ideal.absNorm 𝔭)

/-- ψ_K, von Mangoldt double-sum form (lead's shape). -/
noncomputable def psiKds (x : ℕ) : ℝ :=
  ∑ 𝔭 ∈ primeIdealsLe K x, ∑ _e ∈ Finset.Icc 1 (Nat.log (Ideal.absNorm 𝔭) x),
    Real.log (Ideal.absNorm 𝔭)

theorem psiKds_eq_psiK (x : ℕ) : psiKds K x = psiK K x := by
  unfold psiKds psiK
  apply Finset.sum_congr rfl
  intro 𝔭 _
  rw [Finset.sum_const, Nat.card_Icc]
  simp [nsmul_eq_mul]

/-- Prime ideal theorem hypothesis for K. -/
def PrimeIdealTheoremHyp : Prop :=
  Tendsto (fun x : ℕ => psiK K x / (x : ℝ)) atTop (𝓝 1)

theorem psiK_nonneg (x : ℕ) : 0 ≤ psiK K x := by
  unfold psiK
  apply Finset.sum_nonneg
  intro 𝔭 h𝔭
  apply mul_nonneg (Nat.cast_nonneg _)
  apply Real.log_nonneg
  have h2 := two_le_absNorm_of_mem_primeIdealsLe K h𝔭
  exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) h2)

theorem eventually_psiK_le_two_mul (hPIT : PrimeIdealTheoremHyp K) :
    ∀ᶠ x : ℕ in atTop, psiK K x ≤ 2 * (x : ℝ) := by
  have hlt := hPIT.eventually_lt_const (show (1 : ℝ) < 2 by norm_num)
  filter_upwards [hlt, eventually_ge_atTop 1] with x hx hx1
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
  exact ((div_lt_iff₀ hxpos).mp hx).le

theorem card_primeIdealsLe_mul_log_two_le (y : ℕ) :
    ((primeIdealsLe K y).card : ℝ) * Real.log 2 ≤ psiK K y := by
  have hcard : ((primeIdealsLe K y).card : ℝ) * Real.log 2
      = ∑ _𝔭 ∈ primeIdealsLe K y, Real.log 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hcard]
  unfold psiK
  apply Finset.sum_le_sum
  intro 𝔭 h𝔭
  obtain ⟨-, -, hnorm⟩ := (mem_primeIdealsLe K).mp h𝔭
  have h2 := two_le_absNorm_of_mem_primeIdealsLe K h𝔭
  have hlog1 : 1 ≤ Nat.log (Ideal.absNorm 𝔭) y :=
    Nat.log_pos h2 hnorm
  have hlognn : 0 ≤ Real.log (Ideal.absNorm 𝔭 : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) h2))
  have hle : Real.log 2 ≤ Real.log (Ideal.absNorm 𝔭 : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast h2)
  calc Real.log 2 ≤ Real.log (Ideal.absNorm 𝔭 : ℝ) := hle
    _ = 1 * Real.log (Ideal.absNorm 𝔭 : ℝ) := (one_mul _).symm
    _ ≤ (Nat.log (Ideal.absNorm 𝔭) y : ℝ) * Real.log (Ideal.absNorm 𝔭 : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hlog1) hlognn

theorem card_primeIdealsLe_le_psiK_div_log_two (y : ℕ) :
    ((primeIdealsLe K y).card : ℝ) ≤ psiK K y / Real.log 2 := by
  rw [le_div_iff₀ (Real.log_pos one_lt_two)]
  exact card_primeIdealsLe_mul_log_two_le K y

/-- Complete splitting, membership form (recommended). -/
def splitCompletely (p : ℕ) : Prop :=
  p.Prime ∧ ∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime → (p : 𝓞 K) ∈ 𝔭 →
    𝔭.ramificationIdx ℤ = 1 ∧ 𝔭.inertiaDeg ℤ = 1

theorem dvd_discr_of_two_le_ramificationIdx {p : ℕ} (hp : p.Prime)
    {𝔭 : Ideal (𝓞 K)} (h𝔭 : 𝔭.IsPrime) (hmem : (p : 𝓞 K) ∈ 𝔭)
    (he : 2 ≤ 𝔭.ramificationIdx ℤ) :
    (p : ℤ) ∣ NumberField.discr K := by
  have := h𝔭
  by_contra hdvd
  rw [NumberField.not_dvd_discr_iff_forall_mem K (𝓞 K)
    (Nat.prime_iff_prime_int.mp hp)] at hdvd
  have hmem' : ((p : ℤ) : 𝓞 K) ∈ 𝔭 := by simpa using hmem
  have hunr : Algebra.IsUnramifiedAt ℤ 𝔭 := hdvd 𝔭 h𝔭 hmem'
  have h1 : 𝔭.ramificationIdx ℤ = 1 :=
    @Ideal.ramificationIdx_eq_one_of_isUnramifiedAt ℤ (𝓞 K) _ _ _ 𝔭 _ hunr _
  omega

theorem mem_liesOver_span_iff {p : ℕ} (hp : p.Prime) {𝔭 : Ideal (𝓞 K)}
    (h𝔭 : 𝔭.IsPrime) :
    𝔭.LiesOver (Ideal.span {(p : ℤ)}) ↔ (p : 𝓞 K) ∈ 𝔭 := by
  have h := Ideal.liesOver_span_iff (R := ℤ) (S := 𝓞 K) h𝔭.ne_top'
    (Nat.prime_iff_prime_int.mp hp)
  rw [h]
  simp

/-- Power-error term bound (single 𝔭): (log_N x - 1)·log N ≤ log x. -/
theorem log_mul_sub_one_le {N x : ℕ} (hN : 2 ≤ N) (hNx : N ≤ x) :
    ((Nat.log N x : ℝ) - 1) * Real.log (N : ℝ) ≤ Real.log (x : ℝ) := by
  have hx0 : x ≠ 0 := by omega
  have hpow : N ^ Nat.log N x ≤ x := Nat.pow_log_le_self N hx0
  have hlog : (Nat.log N x : ℝ) * Real.log (N : ℝ) ≤ Real.log (x : ℝ) := by
    have h := Real.log_le_log (show (0:ℝ) < (N ^ Nat.log N x : ℕ) by positivity)
      (show ((N ^ Nat.log N x : ℕ) : ℝ) ≤ (x : ℝ) by exact_mod_cast hpow)
    rwa [Nat.cast_pow, Real.log_pow] at h
  have hlognn : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hN))
  have hk1 : (1 : ℝ) ≤ (Nat.log N x : ℝ) := by
    exact_mod_cast Nat.log_pos hN hNx
  nlinarith [hlog, hlognn, hk1]

/-- If the power count is ≥ 2 then N ≤ √x. -/
theorem le_sqrt_of_two_le_log {N x : ℕ} (hN : 2 ≤ N) (h : 2 ≤ Nat.log N x) :
    N ≤ Nat.sqrt x := by
  rw [Nat.le_sqrt']
  calc N ^ 2 ≤ N ^ Nat.log N x :=
        Nat.pow_le_pow_right (by omega) h
    _ ≤ x := Nat.pow_log_le_self N (by rintro rfl; simp at h)

/-- The rational prime below a nonzero prime ideal. -/
theorem under_prime_and_dvd {𝔭 : Ideal (𝓞 K)} [𝔭.IsPrime] (h𝔭 : 𝔭 ≠ ⊥) :
    Nat.Prime (Ideal.absNorm (𝔭.under ℤ)) ∧
      Ideal.absNorm (𝔭.under ℤ) ∣ Ideal.absNorm 𝔭 := by
  have : NeZero 𝔭 := ⟨h𝔭⟩
  exact ⟨Nat.absNorm_under_prime 𝔭, Int.absNorm_under_dvd_absNorm 𝔭⟩

/-- ℕ-indexed form of Mathlib's subset θ→π little-o lemma. -/
theorem isLittleO_card_split_mul_log_sub_sum_log_nat (P : ℕ → Prop) [DecidablePred P] :
    (fun X : ℕ => ((Finset.Ioc 0 X).filter (fun p => p.Prime ∧ P p)).card * Real.log X
        - ∑ p ∈ (Finset.Ioc 0 X).filter (fun p => p.Prime ∧ P p), Real.log (p : ℝ))
      =o[atTop] fun X : ℕ => (X : ℝ) := by
  have h := Chebyshev.isLittleO_card_prime_with_mul_log_sum_prime_log_with P
  have h2 := h.comp_tendsto tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using h2

/-- ℕ-indexed PNT in the form π(X)·log X / X → 1. -/
theorem tendsto_primeCounting_mul_log_div_nat :
    Tendsto (fun X : ℕ => (Nat.primeCounting X : ℝ) * Real.log X / (X : ℝ))
      atTop (𝓝 1) := by
  have heq0 := Nat.isEquivalent_primeCounting.comp_tendsto tendsto_natCast_atTop_atTop
  have hz : ∀ᶠ X : ℕ in atTop, ((X : ℝ) / Real.log (X : ℝ)) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 2] with X hX
    have hX0 : (X : ℝ) ≠ 0 := by
      have hpos : 0 < X := by omega
      exact_mod_cast hpos.ne'
    have hlog : Real.log (X : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < X))).ne'
    exact div_ne_zero hX0 hlog
  refine ((Asymptotics.isEquivalent_iff_tendsto_one
    (u := fun X : ℕ => (Nat.primeCounting X : ℝ)) hz).mp ?_).congr' ?_
  · simpa [Function.comp_def] using heq0
  · filter_upwards [eventually_ge_atTop 2] with X hX
    have hX0 : (X : ℝ) ≠ 0 := by
      have hpos : 0 < X := by omega
      exact_mod_cast hpos.ne'
    have hlog : Real.log (X : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < X))).ne'
    simp only [Pi.div_apply]
    field_simp

section GaloisUniform
variable [IsGalois ℚ K] {p : ℕ} (hp : p.Prime)
  {𝔭 𝔮 : Ideal (𝓞 K)} [𝔭.IsPrime] [𝔮.IsPrime]
  [𝔭.LiesOver (Ideal.span {(p : ℤ)})] [𝔮.LiesOver (Ideal.span {(p : ℤ)})]

example : 𝔭.inertiaDeg ℤ = 𝔮.inertiaDeg ℤ :=
  Ideal.inertiaDeg_eq_of_isGaloisGroup (Ideal.span {(p : ℤ)}) 𝔭 𝔮 Gal(K/ℚ)

example : 𝔭.ramificationIdx ℤ = 𝔮.ramificationIdx ℤ :=
  Ideal.ramificationIdx_eq_of_isGaloisGroup (Ideal.span {(p : ℤ)}) 𝔭 𝔮 Gal(K/ℚ)

example : p ^ 𝔭.inertiaDeg ℤ = Ideal.absNorm 𝔭 :=
  Ideal.pow_inertiaDeg p 𝔭

example : (Ideal.span {(p : ℤ)}).absNorm = p := by
  rw [Ideal.absNorm_eq_natCard, Int.card_ideal_quot]

end GaloisUniform

end Scratch44
```

Notes on the compiled block:

- `psiKds_eq_psiK`: the lead's double sum equals the single sum
  (`Finset.sum_const` + `Nat.card_Icc`). Recommend adopting the single sum
  as the definition and keeping the double sum only as a lemma if the
  von-Mangoldt shape is wanted for readability. **Notation warning:**
  throughout this report `e` denotes the *power* exponent in ψ_K and
  `e_𝔭`, `f_𝔭` the ramification index / inertia degree — do not conflate.
- `eventually_psiK_le_two_mul` uses
  `Filter.Tendsto.eventually_lt_const (h : v < u) (hf : Tendsto … (𝓝 v))`
  (the dual `eventually_const_lt` is for lower bounds).
- `card_primeIdealsLe_le_psiK_div_log_two` is task 2's bound
  `#{𝔭 : N𝔭 ≤ y} ≤ ψ_K(y)/log 2`; the multiplicative form is proved first.
- The `fintypePrimesOverSpanInt` def triggers a semireducibility linter
  warning (§6); inlining `(Algebra.QuasiFinite.finite_primesOver _).fintype`
  at each `letI` site avoids it. Either is fine.

---

## 3. Isolation decomposition audit

### 3.1 BLOCKER: the isolation theorem is false without `IsGalois`

**Claim under audit:** for any number field `K`,
PIT(K) ⟹ `#{p ≤ X : splitCompletely K p}/π(X) → 1/[K:ℚ]`.

**Counterexample.** Let `K = ℚ(∛2)`, degree `n = 3`, non-Galois, Galois
closure of degree 6 with group `S₃`. PIT(K) is a *true theorem* (prime
ideal theorem for number fields), so the hypothesis is satisfiable — yet
by Chebotarev for the closure, the density of completely split primes is
the identity-class density `1/6 ≠ 1/3 = 1/n`. The mechanism is visible at
the θ_K level: writing `g₁(p) = #{𝔭|p : f_𝔭 = 1}`, PIT gives
`Σ_{p≤x} g₁(p) log p ~ x`, i.e. `3·(1/6) + 1·(1/2) + 0·(1/3) = 1` over the
three splitting types `(1,1,1)`, `(1,2)`, `(3)` — one weighted equation,
two unknown densities; `θ_split ~ x/3` does not follow. For Galois `K`
all `e_𝔭, f_𝔭` over a given `p` coincide (§1.4), so `g₁(p) ∈ {0, n}` off
the finite ramified set, and the isolation goes through.

**Fix:** add `[IsGalois ℚ K]` to the isolation theorem (not to the
definitions). This matches the project's own Phase43 theory
(`research/phase43/PHASE43_SPLIT_THEORY.md` §6.3 states the Frobenius
density theorem for *finite Galois* extensions, for exactly the fields
`K_{m,n}` consumed downstream, which are Galois by construction §6.2).
Remark: `K = ℚ` (`n = 1`) satisfies the conclusion trivially and is Galois.

### 3.2 Recommended decomposition (direct ψ_K grouping; Galois case)

Group ψ_K by the rational prime below each 𝔭. Set
`p𝔭 := Ideal.absNorm (𝔭.under ℤ)`, `n := Module.finrank ℚ K`, and for a
rational prime `p ≤ x` let
`Ψ_p(x) := Σ_{𝔭 ∈ primeIdealsLe K x, p𝔭 = p} (Nat.log (N𝔭) x : ℝ) · log N𝔭`.

**Step 0 (fiberwise decomposition).**
`ψ_K(x) = Σ_{p ∈ primesLE x} Ψ_p(x)` via `Finset.sum_fiberwise_of_maps_to`
with `f := fun 𝔭 => p𝔭`. The `maps_to` proof is compiled
(`under_prime_and_dvd`): `p𝔭` is prime and `p𝔭 ∣ N𝔭 ≤ x`, `N𝔭 > 0`, so
`p𝔭 ≤ x`. (`Mathlib`'s `Nat.primesLE` finset, or use
`(Finset.Ioc 0 x).filter Nat.Prime` to match §3.2(iv).)
Per-fiber bounds, cases on `p`:

| Case | `Ψ_p(x)` bound | Why |
|---|---|---|
| `p` split completely (`e=f=1` ∀𝔭\|p) | `= n·⌊log_p x⌋·log p = n·log p + R_p`, `0 ≤ R_p ≤ n·log x`, and `R_p = 0` unless `p ≤ √x` | §(ii) card below; `N𝔭 = p`; excess bound compiled (`log_mul_sub_one_le`); vanishing for `p > √x` from compiled `le_sqrt_of_two_le_log` (contrapositive: if `Nat.log p x ≥ 2` then `p ≤ √x`) |
| `p` unramified, not split (Galois ⇒ uniform `f ≥ 2`) | `= 0` if `p > √x`; `≤ n·log x` always | `N𝔭 = p^f` (`Ideal.pow_inertiaDeg`, compiled) `≥ p² > x` ⇒ fiber empty; per-𝔭 term `⌊log_{N𝔭}x⌋·log N𝔭 ≤ log x` (the `hlog` inside compiled `log_mul_sub_one_le`, via `Nat.pow_log_le_self`); fiber card `≤ n` by (ii) |
| `p` ramified (`p ∈ D`, finite) | `≤ n·log x` | same term bound + (ii); finiteness by (iii) |

Summing: `ψ_K(x) = n·θ_split(x) + E(x)` with
`θ_split(x) := Σ_{split p ≤ x} log p` and
`|E(x)| ≤ (2n·π(√x) + n·|D|)·log x ≤ C_K·√x·log x = o(x)`
(using `π(y) ≤ y` for `y = √x`, elementary card bound). PIT(K) then gives
`θ_split(x)/x → 1/n` by dividing by `n·x` (squeeze/`Asymptotics` algebra).
Formalization notes per item:

**(i) Power-exponent error (`e ≥ 2` terms).** In this grouping it is
absorbed into `R_p` above; the compiled single-𝔭 bounds are
`(Nat.log N x − 1)·log N ≤ log x` and `Nat.log N x ≥ 2 → N ≤ √x`.
*θ-route variant* (if lead prefers `ψ_K → θ_K` first): the correct global
shape is
`Σ_{e≥2} ≤ (log x / log 2) · ψ_K(√x)`,
from term `≤ log x` on `{N𝔭 ≤ √x}` and `log N𝔭 ≥ log 2` against the
`e = 1` part of `ψ_K(√x)` (compiled card/term bounds give the pieces).
⚠️ The lead's "`log2(x)·psiK(√x)`" is ambiguous: read as `log₂(x)` it
coincides with `(log x)/(log 2)`; read as `(log 2)·x`-type quantities it
is wrong. Write the constant explicitly. The direct route avoids this
step entirely — recommended.

**(ii) Fiber cardinality `≤ n`.** Compiled at the `primesOver` level:
`Nat.card ((span {(p:ℤ)}).primesOver (𝓞 K)) ≤ finrank ℚ K`
(§2), from `Ideal.sum_ramification_inertia_eq_finrank` + positivity
`ramificationIdx_pos`/`inertiaDeg_pos` (both compiled for 𝔞 over ℤ).
Remaining glue (not yet compiled; routine): the fiber cardinal
`#{𝔭 ∈ primeIdealsLe K x | p𝔭 = p}` injects into the `primesOver`
subtype (`𝔭 ↦ ⟨𝔭, prime, liesOver⟩`, using compiled
`mem_liesOver_span_iff` and `under = span` from `p𝔭 = p` via
`Int.ideal_span_absNorm_eq_self`), hence `≤ n`; and for split `p` the
fiber *equals* the subtype (all `N𝔭 = p ≤ x`), so with every term
`e·f = 1` the sum formula gives fiber card `= n`. Budget ~30 lines.

**(iii) Ramified primes are finite.** Compiled bridge:
`2 ≤ 𝔭.ramificationIdx ℤ → (p:ℤ) ∣ discr K` for `𝔭 ∋ p`
(`dvd_discr_of_two_le_ramificationIdx`), via contrapositive of
`NumberField.not_dvd_discr_iff_forall_mem` + 
`Ideal.ramificationIdx_eq_one_of_isUnramifiedAt`. Hence every ramified
rational prime lies in the finite set
`D := (NumberField.discr K).natAbs.divisors` (`discr_ne_zero` gives
`natAbs ≠ 0`; `p ∣ natAbs` from `(p:ℤ) ∣ discr` by `Int.natAbs_dvd_natAbs`).
Contribution `≤ |D|·n·log x = o(x)`. (Same bound works for the
θ-route's ramified `f = 1` contribution.)

**(iv) θ_split → π_split.** No manual argument needed: Mathlib's
`Chebyshev.isLittleO_card_prime_with_mul_log_sum_prime_log_with`
(§1.7) with `P := splitCompletely K` (after `classical` for
`DecidablePred`), in the compiled ℕ form
`π_split(X)·log X − θ_split(X) = o(X)`. Combined with
`θ_split(X)/X → 1/n` from Step 0 and compiled
`π(X)·log X/X → 1` (`tendsto_primeCounting_mul_log_div_nat`):
`π_split(X)·log X/X → 1/n`, and
`π_split/π = (π_split·logX/X)/(π·logX/X)` eventually (denominators
`≠ 0` for `X ≥ 2`), so `Tendsto.div` gives density `1/n`. Mind the
finset shape: the compiled little-o is stated for
`(Finset.Ioc 0 X).filter (fun p => p.Prime ∧ P p)`; define the split
counting finset in exactly that shape (any `Icc 2 X`-style variant needs
one card-equality lemma).

### 3.3 What PIT alone does *not* give (θ-route warning)

If the lead instead splits `θ_K` by `f = 1` vs `f ≥ 2` *without* Galois
uniformity, the `f = 1` sum is `Σ_p g₁(p) log p` with `g₁(p)` varying
(`0 ≤ g₁ ≤ n`) — §3.1's weights show this cannot isolate `θ_split`.
Even in the Galois case the `f ≥ 2` bound
`Σ_{f≥2} log N𝔭 ≤ n·θ(√x)` needs the same fiber argument as (ii) plus
per-fiber `Σ_{𝔭|p} f_𝔭 ≤ Σ e_𝔭f_𝔭 = n`; the direct ψ_K grouping in
§3.2 needs strictly fewer decompositions. Either route needs
`[IsGalois ℚ K]`.

---

## 4. Recommended definitions for `Phase44SplitDensity.lean`

```lean
variable (K : Type*) [Field K] [NumberField K]

noncomputable def primeIdealsLe (x : ℕ) : Finset (Ideal (𝓞 K)) :=
  (show {I : Ideal (𝓞 K) | I.IsPrime ∧ I ≠ ⊥ ∧ Ideal.absNorm I ≤ x}.Finite from
    (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K) x).subset
      fun _ hI => hI.2.2).toFinset

noncomputable def psiK (x : ℕ) : ℝ :=
  ∑ 𝔭 ∈ primeIdealsLe K x,
    (Nat.log (Ideal.absNorm 𝔭) x : ℝ) * Real.log (Ideal.absNorm 𝔭)

def PrimeIdealTheoremHyp : Prop :=
  Tendsto (fun x : ℕ => psiK K x / (x : ℝ)) atTop (𝓝 1)

/-- Complete splitting, membership form. -/
def splitCompletely (p : ℕ) : Prop :=
  p.Prime ∧ ∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime → (p : 𝓞 K) ∈ 𝔭 →
    𝔭.ramificationIdx ℤ = 1 ∧ 𝔭.inertiaDeg ℤ = 1
```

Remarks:

- `splitCompletely`: the `absNorm 𝔭 = p` variant in the lead sketch
  detects `f_𝔭 = 1` only (via `Ideal.pow_inertiaDeg` + `inertiaDeg_pos`);
  a ramified prime with `e = 2, f = 1` (e.g. `(1+i)` above `2` in
  `ℚ(i)`) has norm `p` but must not count as split — the `e = 1` clause
  is essential, and the membership form avoids `LiesOver` instance
  arguments in the ∀-statement (bridge lemma compiled:
  `mem_liesOver_span_iff`). The ∀ over all ideals is vacuously true if
  no 𝔭 lies over `p`; for prime `p` a 𝔭 exists
  (`Ideal.nonempty_primesOver` instance,
  `RingTheory/Ideal/GoingUp.lean:356` — grep-verified, not compiled
  here), and in any case split ⇒ fiber card `= n ≥ 1` via §3.2(ii).
- Counting split primes: use
  `(Finset.Ioc 0 X).filter (fun p => p.Prime ∧ splitCompletely K p)`
  under `classical`, to match §3.2(iv) verbatim.
- Isolation theorem statement (Galois fix):
  `theorem tendsto_split_density [IsGalois ℚ K] (hPIT : PrimeIdealTheoremHyp K) :
  Tendsto (fun X : ℕ => ((splitPrimesLe K X).card : ℝ) / Nat.primeCounting X)
    atTop (𝓝 (1 / (Module.finrank ℚ K : ℝ)))`
  (`finrank ≥ 1` by `Module.finrank_pos`, so no junk-value issue).

## 5. Remaining formalization risks (not compiled here)

1. **Fiber ↔ primesOver conversions** (§3.2(ii) glue): `Finset.card_le_card_of_injOn`
   into the subtype + `Nat.card` comparisons; the equality case for split
   `p`. No API obstruction found; expect the largest single chunk.
2. **`Finset.sum_fiberwise_of_maps_to` signature** in current Mathlib —
   standard lemma, but verify its exact form (filter predicate shape)
   before writing Step 0 against it.
3. **`o(x)` bound algebra:** `(√x · log x)/x → 0` over `ℕ` and
   `π(√x) ≤ √x` (card of `Ioc 0 ⌊√x⌋₊`); `Nat.sqrt` tendsto atTop
   (`tendsto_atTop_atTop` + `Nat.le_sqrt'`: `b ≤ √x` for `x ≥ b*b`) if the
   θ-route variant is chosen. All elementary; names to confirm at write time.
4. **Decidability:** `splitCompletely` is a ∀ over an infinite type —
   `Finset.filter` needs `classical`/`Classical.decPred` locally
   (Phase43Split already uses `open Classical`).
5. **ℕ vs ℝ PIT:** the ℕ-indexed `PrimeIdealTheoremHyp` is the right
   form for isolation. If a later subtask needs real-variable PIT
   (e.g. Wiener–Ikehara route), transfer via `⌊x⌋₊` composition — not
   needed for this deliverable.
6. `DedekindZeta`/`WienerIkehara` route to *prove* PIT(K) is out of
   scope here (PIT is a hypothesis); Mathlib has the Dedekind zeta
   residue (`NumberTheory/NumberField/DedekindZeta.lean:78`) but no
   prime ideal theorem (cf. Phase43 SPLIT_THEORY §6.4) — unchanged by
   anything in this audit.

## 6. Verification record

- Scratch: `Scratch44v4.lean` (temp dir
  `C:\Users\davea\AppData\Local\Temp\opencode\phase44scratch\`),
  `public import ProofGen.Erdos479.Phase43Split` + RamificationInertia.Basic,
  NumberTheory.RamificationInertia.Galois, NumberField.Discriminant.Different,
  RingTheory.Ideal.Int, NumberField.Completion.Ramification.
- Command: `lake env lean C:\Users\davea\AppData\Local\Temp\opencode\phase44scratch\Scratch44v4.lean`
  from repo root `C:\Users\davea\OneDrive\Desktop\ProofGen`.
- Result: **exit code 0**, zero errors, zero `sorry` warnings. Three
  style-linter warnings verbatim:
  (a) `Definition ⋯ `fintypePrimesOverSpanInt` of class type is
  semireducible…` (:19); (b) `Try this: letI̵ … let is preferred over
  letI` (:35, the `Nat.card` proof — Prop goal, harmless);
  (c) `automatically included section variable(s) unused … [NumberField K]`
  in `mem_liesOver_span_iff` (:153).
- Earlier iterations (v1–v3) established the negative results cited:
  `Fintype (primesOver)` not synthesized; `NumberField.InfinitePlace.inertiaDeg`
  unknown without its import; unannotated `.subset (fun I hI => …)`
  elaboration failure.
- No project Lean files were edited (`lake build` of the project was not
  run — per brief, scratch checks only; the Phase44 file itself remains
  to be written by the lead).
