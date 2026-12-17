# Phase 41 — S3 Möbius Identity Red Team (Erdős Problem 479)

**Label:** [FORMALIZATION AUDIT — scratch-compiled + Mathlib grep]
**Scope:** the Möbius-identity route of the Phase 41 lead plan
(`levelCountFour`, per-prime indicator sub-lemma, extension
`divisors → Icc 1 X`, summed identity over `Icc 3 X`), against
`ProofGen/Erdos479/Phase40Sector.lean` and the as-found on-disk snapshot of
`ProofGen/Erdos479/Phase41UB.lean`. No Lean files edited; all Lean checks are
scratch files in `%TEMP%\opencode\phase41s3\` (imports of Mathlib only, or of
`ProofGen.Erdos479.Phase40Sector`), plus one read-only compile of the actual
`Phase41UB.lean`.
**Toolchain:** `leanprover/lean4:v4.36.0` (`lean-toolchain`), Mathlib as pinned
in this repo (`.lake/packages/mathlib`), Phase40 oleans prebuilt.

## Verdict summary

| # | Item | Verdict |
|---|------|---------|
| 1 | Möbius name `Nat.ArithmeticFunction.moebius` | **FAIL (as briefed)** — unknown constant (negative probe, §1.1). Correct name: `ArithmeticFunction.moebius`. The as-found `Phase41UB.lean` already uses the correct name |
| 2 | `\|μ m\| ≤ 1` lemma name | **PASS** — `ArithmeticFunction.abs_moebius_le_one`, signature verified by `#check` (§1.2) |
| 3 | `Σ_{m∣N} μ m = [N=1]` named Mathlib lemma | **ABSENT as a named lemma** (grep, §1.3); **PASS as a 3-line derivation** from `ArithmeticFunction.moebius_mul_coe_zeta` + `coe_mul_zeta_apply` + `one_apply`. Compiled independently and present in `Phase41UB.lean:40` |
| 4 | Per-prime sub-lemma `Σ_{m∣t} μ(m)[g^(t/m)=1] = [orderOf g = t]` | **PASS** — fully scratch-compiled (§2, generic monoid version needs `[DecidableEq G]`; for `g : ZMod p` free). Case `d = orderOf g = 0` needs **no separate branch** in the unified proof; the as-found file's separate `d = 0` branch (via `orderOf_eq_zero_iff` + `isOfFinOrder_iff_pow_eq_one`) is also correct |
| 5 | Filter identity `(t.divisors).filter (· ∣ t/d) = (t/d).divisors` | **PASS** — compiled in two independent ways (§2): via `Nat.dvd_div_iff_mul_dvd` twice (filter on `d ∣ t/m`), and the as-found file's filter on `m ∣ t/d` with an `obtain ⟨c, rfl⟩` divisibility iff |
| 6 | Extension `Σ_{m∣t} F = Σ_{m∈Icc 1 X} F` | **PASS only with the `m ∣ t` conjunct retained** in the summand (compiled, §3). With `[g^(t/m)=1]` alone: **FAIL**, compiled counterexample `t=6, m=5, g=1` |
| 7 | Lead `levelCountFour` over `Finset.range (X+1)` (briefed form) | **FAIL — fatal `p = 2` trap** (§4): `p=2` satisfies the predicate for **all** `m,n,k` (here `t=0`). Summed identity over `Icc 1 X` is then false, e.g. at `k=1, X=3` (LHS `2`, sector card `1`). **The as-found `Phase41UB.lean:136` already uses Fix A (`Finset.Icc 3 X`) and is not affected** |
| 8 | Fix A: base finset `Icc 3 X` | **PASS** — full summed identity scratch-compiled end-to-end (§6.3, exit 0, standard axioms) independently of the as-found file's proof. Recommended; matches as-found file |
| 9 | Fix B: keep `range (X+1)`, add `2 < p` | **PASS with extra friction** — range→`Icc 3 X` filter conversion compiled (§4.3), but then the redundant `2<p` conjunct must be stripped per-prime. Fix A is strictly simpler |
| 10 | Sector card `= Σ_{p∈Icc 3 X} [sectorTwoFour k p]` in `ℤ` | **PASS** — compiled via `Finset.sum_boole` (scratch) and, in the as-found file, via `Finset.card_filter` + `push_cast` (`Phase41UB.lean:293`). `Finset.card_eq_sum_ones` (briefed) exists with the expected signature but is the clunkier route |
| 11 | `sectorTwoFour k p ↔ orderOf 4 = orderOf k = (p-1)/2` for prime `p ≥ 3` | **PASS** — compiled (§6.2). Two non-`omega` ingredients: `p` odd (for `2t=p-1`) and `¬(p:ℤ)∣k` forced by `orderOf (k:ZMod p)=t≥1` via `ZMod.intCast_zmod_eq_zero_iff_dvd` |
| 12 | `Finset.sum_comm` twice to swap `∑_m∑_n∑_p → ∑_p∑_m∑_n` | **PASS** — compiled in both proofs (inner swap under `m`, then outer swap) |
| 13 | Decidability context for restating sector filter/`if` | **PASS with watch** — works only under `open Classical` (Phase40 line 33; as-found Phase41 line 37). Reproduced failure without it (§6.4, negative probe). The level-count predicate itself has concrete decidable instances and needs no Classical |
| 14 | As-found `Phase41UB.lean` identity section (lines 39–330) | **PASS** — extracted to scratch, compiles, axioms `[propext, choice, Quot.sound]` only; no `sorry`/custom axioms (grep). Only warnings: deprecated `if_pos`/`if_neg`, unused `hN`, `haveI` style (§7) |
| 15 | As-found `Phase41UB.lean` as a whole | **PASS at final recheck (warnings only)** — an initial snapshot during this audit (664 lines) had downstream errors from line 373 onward (`sum_inv_sq_le`/UB packaging, outside S3 scope); the lead revised those sections during the audit, and at the last recheck the whole file compiles under `lake env lean` with exit 0 and **no errors** (deprecation/unused-variable warnings only). The identity section (lines 39–330) was unchanged across snapshots and re-extracted/recompiled after the revision (§7) |

**Bottom line:** the Möbius route is mathematically and formally sound
**provided Fix A is used**. The briefed `range (X+1)` definition would have
sunk the summed identity at `p = 2`; the as-found file already contains
Fix A, the correct `ArithmeticFunction.moebius` namespace, a correct
three-case indicator proof, a correct extension (dvd conjunct retained), and
a correct `sum_comm`×2 finish. Residual items are warnings/style only
(downstream snapshot errors seen initially were fixed by the lead during
the audit; §7). Per project rules, final sign-off still requires the
lead's own `lake build` after the final edit — this audit ran
`lake env lean` on the file and on extracted sections, not `lake build`.

---

## 1. Exact Mathlib names (all `#check`-verified)

Scratch probe (exit 0):

```
lake env lean C:\Users\davea\AppData\Local\Temp\opencode\phase41s3\Scratch1.lean
```

### 1.1 The Möbius function: `ArithmeticFunction.moebius`, not `Nat.…`

`.lake/packages/mathlib/Mathlib/NumberTheory/ArithmeticFunction/Moebius.lean`:

- line 45: `namespace ArithmeticFunction`
- line 53: `def moebius : ArithmeticFunction ℤ`
- line 57: scoped notation `μ` for it in `ArithmeticFunction.Moebius`

Negative probe (exit 1, verbatim):

```
$ lake env lean …\ScratchWrong.lean        -- contains: #check @Nat.ArithmeticFunction.moebius
…\ScratchWrong.lean:4:8: error(lean.unknownIdentifier): Unknown constant `Nat.ArithmeticFunction.moebius`
```

Grep of the whole Mathlib tree for `Nat.ArithmeticFunction` finds **zero**
hits. Write `ArithmeticFunction.moebius m` (type `ℤ` via the `FunLike`
coercion of `ArithmeticFunction ℤ = ZeroHom ℕ ℤ`; `Defs.lean:51`).

### 1.2 Bound `|μ m| ≤ 1`

`Moebius.lean:107`, inside `namespace ArithmeticFunction`:

```
@ArithmeticFunction.abs_moebius_le_one : ∀ {n : ℕ}, |ArithmeticFunction.moebius n| ≤ 1
@ArithmeticFunction.abs_moebius : ∀ {n : ℕ}, |ArithmeticFunction.moebius n| = if Squarefree n then 1 else 0
ArithmeticFunction.moebius_eq_or : ∀ (n : ℕ), ArithmeticFunction.moebius n = 0 ∨ … = 1 ∨ … = -1
```

Product bound downstream (compiled, Scratch7): `|μ m * μ n| ≤ 1` by
`abs_mul` (`Mathlib/Algebra/Order/Ring/Abs.lean:52` — **not** transitively
imported by a minimal Moebius-only import; add
`Mathlib.Algebra.Order.Ring.Abs`) and `mul_le_mul … (abs_nonneg _) zero_le_one`.
Trap encountered: the textbook name `mul_le_one` is an **unknown identifier**
in that minimal context — do not reach for it; the `mul_le_mul` route above
compiles.

### 1.3 `Σ_{m∣N} μ m = [N = 1]`: no direct lemma; 3-line derivation

Negative grep over `.lake/packages/mathlib/Mathlib` for
`sum_divisors_moebius`, `divisors, μ`, `moebius.*divisors`: the only hits are
`IsMultiplicative.prodPrimeFactors_one_sub` (sums `μ d * f d`),
`ArithmeticFunction.sum_moebius_mul_log_eq` (`VonMangoldt.lean:133`, involves
`log`), and `inv_selbergTerms_eq_sum_divisors_moebius_nu`
(`SelbergSieve.lean:300`, different statement). **There is no Mathlib lemma
stating `∑ d ∈ N.divisors, μ d = if N = 1 then 1 else 0`.**

It is the evaluation-at-`N` of the Dirichlet-convolution identity
`μ * ζ = 1`. Exact names (all `@[simp]`-adjacent, `#check`-verified):

```
ArithmeticFunction.moebius_mul_coe_zeta : ArithmeticFunction.moebius * ↑ArithmeticFunction.zeta = 1
    -- Moebius.lean:176, @[simp]
ArithmeticFunction.coe_zeta_mul_moebius : ↑ArithmeticFunction.zeta * ArithmeticFunction.moebius = 1
    -- Moebius.lean:190
@ArithmeticFunction.coe_mul_zeta_apply : ∀ {R} [Semiring R] {f : ArithmeticFunction R} {x : ℕ},
    (f * ↑ArithmeticFunction.zeta) x = ∑ i ∈ x.divisors, f i      -- Zeta.lean:88
@ArithmeticFunction.coe_zeta_mul_apply : (↑ζ * f) x = ∑ i ∈ x.divisors, f i   -- Zeta.lean:84
@ArithmeticFunction.one_apply : (1 : ArithmeticFunction R) x = if x = 1 then 1 else 0
    -- Defs.lean:106 (protected theorem ArithmeticFunction.one_apply)
```

Compiled derivation (Scratch2, exit 0; identical in substance to as-found
`Phase41UB.lean:40–47`, whose `hN : 1 ≤ N` hypothesis is in fact unnecessary —
the identity also holds at `N = 0`: `divisors 0 = ∅`, both sides `0`):

```lean
theorem sum_moebius_divisors_eq (N : ℕ) :
    ∑ m ∈ N.divisors, ArithmeticFunction.moebius m = if N = 1 then (1 : ℤ) else 0 := by
  have h : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) N
      = (1 : ArithmeticFunction ℤ) N := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  exact h
```

### 1.4 `orderOf` API (exact signatures, `Mathlib/GroupTheory/OrderOfElement.lean`)

```
@orderOf_dvd_iff_pow_eq_one : ∀ {G} [Monoid G] {x : G} {n : ℕ}, orderOf x ∣ n ↔ x ^ n = 1   -- line 274
@isOfFinOrder_iff_pow_eq_one : IsOfFinOrder x ↔ ∃ n, 0 < n ∧ x ^ n = 1                          -- line 72
@orderOf_eq_zero_iff : orderOf x = 0 ↔ ¬IsOfFinOrder x                                          -- line 208 (simp)
@orderOf_eq_zero_iff' : orderOf x = 0 ↔ ∀ n, 0 < n → x ^ n ≠ 1                                  -- line 212
@orderOf_pos_iff : 0 < orderOf x ↔ IsOfFinOrder x                                               -- line 240
orderOf_zero : ∀ (M₀) [MonoidWithZero M₀] [Nontrivial M₀], orderOf 0 = 0                        -- line 220, explicit M₀ arg
```

Notes: `orderOf_dvd_iff_pow_eq_one` needs **no** positivity side-condition
(it is correct and useful also for `orderOf x = 0`, where it reads
`0 ∣ n ↔ n = 0`). For `orderOf_eq_zero_iff'` the two scratch-proven usages
need exponent positivity `0 < t/m` from `m ∣ t`, `t ≥ 1`:
`Nat.div_pos (Nat.le_of_dvd …) (Nat.pos_of_dvd_of_pos …)`.

### 1.5 Nat/divisor/finset names used and verified

```
@Nat.dvd_div_iff_mul_dvd : ∀ {a b c : ℕ}, c ∣ b → (a ∣ b / c ↔ c * a ∣ b)     -- core lemma; see §2
@Nat.div_dvd_of_dvd : ∀ {n m : ℕ}, n ∣ m → m / n ∣ m
@Nat.mem_divisors : n ∈ m.divisors ↔ n ∣ m ∧ m ≠ 0                            -- NumberTheory/Divisors.lean:109
@Nat.dvd_of_mem_divisors : n ∈ m.divisors → n ∣ m
@Nat.pos_of_mem_divisors : m ∈ n.divisors → 0 < m
@Nat.pos_of_dvd_of_pos : m ∣ n → 0 < n → 0 < m
@Nat.le_of_dvd : 0 < n → m ∣ n → m ≤ n
@Nat.div_pos : b ≤ a → 0 < b → 0 < a / b
@Finset.sum_subset : s₁ ⊆ s₂ → (∀ x ∈ s₂, x ∉ s₁ → f x = 0) → ∑ x ∈ s₁, f x = ∑ x ∈ s₂, f x
@Finset.sum_comm : ∑ x ∈ s, ∑ y ∈ t, f x y = ∑ y ∈ t, ∑ x ∈ s, f x y
@Finset.sum_mul_sum : (∑ i ∈ s, f i) * ∑ j ∈ t, g j = ∑ i ∈ s, ∑ j ∈ t, f i * g j
@Finset.card_eq_sum_ones : #s = ∑ _x ∈ s, 1
@Finset.sum_boole : (∑ x ∈ s, if p x then 1 else 0) = ↑({x ∈ s | p x}.card)
@Finset.natCast_card_filter : ↑({x ∈ s | p x}.card) = ∑ a ∈ s, if p a then 1 else 0
ZMod.intCast_zmod_eq_zero_iff_dvd (a : ℤ) (b : ℕ) : (a : ZMod b) = 0 ↔ (b : ℤ) ∣ a  -- Data/ZMod/Basic.lean:512
ZMod.nontrivial (n) [Fact (1 < n)] : Nontrivial (ZMod n)                            -- Data/ZMod/Basic.lean:697, instance
@Nat.Prime.odd_of_ne_two : p.Prime → p ≠ 2 → Odd p
```

Name-collision warning: `Nat.div_dvd_div_iff_left`
(`Data/Nat/GCD/Basic.lean:277`): `k / m ∣ k / n ↔ n ∣ m` looks similar to the
filter equivalence needed below but is a **different** statement (a quotient
on the left of `∣`). Do not grab it for §2; the correct tool is
`Nat.dvd_div_iff_mul_dvd` applied twice.

---

## 2. Sub-lemma: fully compiled (two independent proofs)

Scratch2 (imports: `Mathlib.NumberTheory.ArithmeticFunction.Moebius`,
`Mathlib.GroupTheory.OrderOfElement`, `Mathlib.Data.Nat.GCD.Basic`), exit 0:

```
lake env lean C:\Users\davea\AppData\Local\Temp\opencode\phase41s3\Scratch2.lean
'sum_moebius_divisors_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'moebius_order_eq_indicator' depends on axioms: [propext, Classical.choice, Quot.sound]
'filter_divisors_dvd_div_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'sum_pow_indicator_eq_sum_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Trap hit during scratch development (worth recording): the generic-monoid
statement `(if g ^ (t/m) = 1 then …)` **fails to elaborate** without
`[DecidableEq G]` (`failed to synthesize Decidable (g ^ (t / m) = 1)`).
Specialising to `g : ZMod p` (as the lead plan and as-found file do) makes
the instance automatic. Also: `rw [hEq]` with
`hEq : (t / orderOf g = 1) ↔ orderOf g = t` inside an `ite` condition fails
with `motive is not type correct` (the `Decidable` instance mentions the
rewritten proposition); the fix used below is two sequential
`simp only [h1, ↓reduceIte]` steps. `if_neg` is deprecated in favour of
`ite_eq_right` (compiler hint; the as-found file still uses `if_neg`/`if_pos`
— warnings only, §7).

```lean
/-- The crux filter identity, from `Nat.dvd_div_iff_mul_dvd` twice + `mul_comm`.
    Given `d ∣ t`, `t ≥ 1`: `d ∣ t/m ↔ m ∣ t/d` for `m ∣ t`, since both are
    equivalent to `m * d ∣ t` (`Nat.dvd_div_iff_mul_dvd hmt : d ∣ t/m ↔ m*d ∣ t`;
    `Nat.dvd_div_iff_mul_dvd hd : m ∣ t/d ↔ d*m ∣ t`). -/
theorem filter_divisors_dvd_div_eq {d t : ℕ} (hd : d ∣ t) (ht : 1 ≤ t) :
    t.divisors.filter (fun m => d ∣ t / m) = (t / d).divisors := by
  have ht0 : t ≠ 0 := by omega
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  ext m
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hmt, -⟩, hdtm⟩
    refine ⟨?_, ?_⟩
    · have h1 : m * d ∣ t := (Nat.dvd_div_iff_mul_dvd hmt).mp hdtm
      rw [Nat.mul_comm] at h1
      exact (Nat.dvd_div_iff_mul_dvd hd).mpr h1
    · exact (Nat.div_pos (Nat.le_of_dvd (by omega) hd) hdpos).ne'
  · rintro ⟨hmtdiv, -⟩
    refine ⟨⟨dvd_trans hmtdiv (Nat.div_dvd_of_dvd hd), ht0⟩, ?_⟩
    have h1 : d * m ∣ t := (Nat.dvd_div_iff_mul_dvd hd).mp hmtdiv
    rw [Nat.mul_comm] at h1
    exact (Nat.dvd_div_iff_mul_dvd (dvd_trans hmtdiv (Nat.div_dvd_of_dvd hd))).mpr h1

theorem moebius_order_eq_indicator {G : Type*} [Monoid G] [DecidableEq G] (g : G) (t : ℕ) (ht : 1 ≤ t) :
    (∑ m ∈ t.divisors,
        ArithmeticFunction.moebius m * (if g ^ (t / m) = 1 then (1 : ℤ) else 0))
      = if orderOf g = t then (1 : ℤ) else 0 := by
  by_cases hdvd : orderOf g ∣ t
  · -- d ∣ t case (this forces d ≥ 1 since t ≥ 1)
    have hsum :
        (∑ m ∈ t.divisors,
            ArithmeticFunction.moebius m * (if g ^ (t / m) = 1 then (1 : ℤ) else 0))
          = ∑ m ∈ (t / orderOf g).divisors, ArithmeticFunction.moebius m := by
      rw [← filter_divisors_dvd_div_eq hdvd ht, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      by_cases hpow : g ^ (t / m) = 1
      · have hd : orderOf g ∣ t / m := orderOf_dvd_iff_pow_eq_one.mpr hpow
        simp [hpow, hd]
      · have hd : ¬ orderOf g ∣ t / m := by
          rw [orderOf_dvd_iff_pow_eq_one]; exact hpow
        simp [hpow, hd]
    rw [hsum, sum_moebius_divisors_eq]
    have hEq : (t / orderOf g = 1) ↔ orderOf g = t := by
      constructor
      · intro h
        have hmul := Nat.mul_div_cancel' hdvd
        rw [h, mul_one] at hmul
        exact hmul
      · intro h
        rw [← h]
        exact Nat.div_self (by omega)
    by_cases h : orderOf g = t
    · have h1 : t / orderOf g = 1 := hEq.mpr h
      simp only [h1, ↓reduceIte]
      simp only [h, ↓reduceIte]
    · have h1 : ¬ t / orderOf g = 1 := fun hh => h (hEq.mp hh)
      simp only [h1, ↓reduceIte]
      simp only [h, ↓reduceIte]
  · -- d ∤ t case; subsumes d = 0 (since 0 ∤ t for t ≥ 1)
    have hne : orderOf g ≠ t := by
      rintro rfl
      exact hdvd dvd_rfl
    rw [ite_eq_right hne]
    refine Finset.sum_eq_zero (fun m hm => ?_)
    have hmt : m ∣ t := Nat.dvd_of_mem_divisors hm
    have hpow : g ^ (t / m) ≠ 1 := by
      intro hpow
      exact hdvd (dvd_trans (orderOf_dvd_iff_pow_eq_one.mpr hpow) (Nat.div_dvd_of_dvd hmt))
    simp [hpow]
```

Case audit against the lead's suggested skeleton:

- **`d = 0`.** No separate case needed: `0 ∤ t` (`t ≥ 1`), so it falls in the
  `d ∤ t` branch, and there `g^(t/m)=1 → d ∣ t/m ∣ t` already contradicts
  `d ∤ t` (note `t/m ∣ t` is `Nat.div_dvd_of_dvd hmt`; no exponent-positivity
  argument is needed on this route). The as-found file's separate branch
  (`Phase41UB.lean:54–66`: exponent `≥ 1` via `Nat.div_pos`, then
  `isOfFinOrder_iff_pow_eq_one.mpr` + `orderOf_eq_zero_iff.mp`) is equally
  correct. Either is fine; do not mix the two in one proof.
- **`d ∤ t`, `d > 0`.** All terms vanish, as above; RHS `0` since `d ≠ t`.
- **`d ∣ t`, `d < t`.** Filter equals `(t/d).divisors` with `t/d > 1`;
  sum `= [t/d = 1] = 0`; RHS `0`. Covered by `hEq`.
- **`d = t`.** Filter `= (1).divisors = {1}`; sum `= μ 1 = 1`; RHS `1`.
- **`t = 1`.** `d ∣ 1 → d = 1 = t`; consistent.

The as-found file's alternative proof of the same sub-lemma
(`moebius_indicator_eq`, `Phase41UB.lean:49–131`) instead filters on
`m ∣ t / orderOf g` and proves `(g^(t/m)=1) ↔ m ∣ t/orderOf g` by two
`obtain ⟨c, rfl⟩` substitutions (`hmt` forwards, `hdt` backwards, with
`Nat.mul_div_cancel_left`). It compiles in the extracted section (§7). This
is a genuine independent cross-check of the statement: two different proofs,
same statement shape, both axiom-clean.

---

## 3. Extension `divisors → Icc 1 X`: the conjunct is load-bearing

Compiled (Scratch2): for `1 ≤ t ≤ X` and any `F` with `F m = 0` whenever
`m ∤ t`, `∑_{m ∈ t.divisors} F m = ∑_{m ∈ Icc 1 X} F m` by
`Finset.sum_subset` with `t.divisors ⊆ Icc 1 X` via
`Nat.dvd_of_mem_divisors`, `Nat.pos_of_mem_divisors`,
`Nat.le_of_dvd (0<t)`. The specialisation actually needed downstream keeps
the divisibility conjunct inside the indicator:

```lean
theorem sum_pow_indicator_eq_sum_Icc {G : Type*} [Monoid G] [DecidableEq G] (g : G) {t X : ℕ}
    (ht : 1 ≤ t) (htX : t ≤ X) :
    (∑ m ∈ t.divisors,
        ArithmeticFunction.moebius m * (if g ^ (t / m) = 1 then (1 : ℤ) else 0))
      = ∑ m ∈ Finset.Icc 1 X,
          ArithmeticFunction.moebius m *
            (if m ∣ t ∧ g ^ (t / m) = 1 then (1 : ℤ) else 0) := by
  have h := sum_divisors_eq_sum_Icc_one ht htX
    (F := fun m => ArithmeticFunction.moebius m *
      (if m ∣ t ∧ g ^ (t / m) = 1 then (1 : ℤ) else 0)) (by
      intro m hm
      simp [hm])
  rw [← h]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hmt : m ∣ t := Nat.dvd_of_mem_divisors hm
  simp [hmt]
```

**FAILURE MODE (compiled counterexample, Scratch3):** `[g^(t/m)=1]` alone
does **not** vanish for `m ∤ t`. With `t = 6`, `m = 5 ∤ 6`, `g = 1`:
`t/m = 1`, indicator `1`, `μ 5 = -1`, product `-1 ≠ 0`:

```lean
example :
    ArithmeticFunction.moebius 5 *
        (if (1 : ZMod 5) ^ (6 / 5) = 1 then (1 : ℤ) else 0) = -1 ∧ ¬ (5 ∣ 6) := by
  constructor
  · simp [ArithmeticFunction.moebius_apply_prime (show Nat.Prime 5 by norm_num)]
  · norm_num
```

(For `m > t` it is even worse: `t/m = 0`, so `g^(t/m) = 1` for **every** `g`.)
Hence the extension must be applied to
`μ m * [m ∣ t ∧ g^(t/m)=1]`, where vanishing off `t.divisors` is by the
first conjunct alone. The as-found file does exactly this
(`Phase41UB.lean:227–274`: two `Finset.sum_subset` steps, outer `m` then
inner `n`, indicator retaining `m ∣ t ∧ n ∣ t`; then the conjuncts are
stripped on `t.divisors` by `if_pos`/`if_neg` tuple constructions, lines
261–274). Bounds used: `1 ≤ t` and `t ≤ X` from `3 ≤ p ≤ X` by `omega`
(`(p-1)/2 ≤ X` needs only `p ≤ X`).

Also note `m = 0` is excluded by `Icc 1 X` throughout; at `m = 0` the
exponent `t/0 = 0` would make the power condition vacuous — another reason
the `Icc 1 X` (not `range`, not `Icc 0 X`) form is essential. (`μ 0 = 0`
would save the product, but relying on that while also carrying the
`0 ∣ t` junk is needless friction.)

---

## 4. The `p = 2` trap in the briefed `levelCountFour` (fatal), and fixes

### 4.1 Briefed definition fails

Briefed: filter `(Finset.range (X+1))` by
`p.Prime ∧ m ∣ (p-1)/2 ∧ n ∣ (p-1)/2 ∧ (4:ZMod p)^(((p-1)/2)/m)=1 ∧ (k:ZMod p)^(((p-1)/2)/n)=1`.

At `p = 2`: `t = (2-1)/2 = 0`; `m ∣ 0` and `n ∣ 0` hold for **all** `m,n`
(including `0`); both exponents `0/m = 0`; both powers `1`. So `p = 2` is
counted in **every** `levelCountFour k X m n` with `X ≥ 2`, any `k`. Compiled
(Scratch3, `simp [Nat.prime_two]` discharges the predicate; membership in
the filter by `Nat.prime_two` + the hypotheses, which at `p=2` are
`m ∣ 0` etc.):

```lean
example (k : ℤ) :
    (2 : ℕ).Prime ∧ 1 ∣ ((2 : ℕ) - 1) / 2 ∧ 1 ∣ ((2 : ℕ) - 1) / 2 ∧
      (4 : ZMod 2) ^ ((((2 : ℕ) - 1) / 2) / 1) = 1 ∧
      (k : ZMod 2) ^ ((((2 : ℕ) - 1) / 2) / 1) = 1 := by
  simp [Nat.prime_two]
```

Consequence, exactly: `leadLevelCount = fixedLevelCountA + (if 2 ≤ X then 1 else 0)`
for all `m,n,k` (the two definitions agree on primes `≥ 3` and on
non-primes; they differ only at `p=2`). The briefed double sum is therefore

```
Σ_{m,n ∈ Icc 1 X} μ m μ n · leadLevelCount
  = (sectorLeFour k X).card + [2 ≤ X] · (Σ_{m≤X} μ m)²
```

**Concrete disproof of the briefed summed identity** (`k=1`, `X=3`):
sector card `= 1` (only candidate `p=3`: `4 ≡ 1 [ZMOD 3]`,
`orderOf (4:ZMod 3) = orderOf (1:ZMod 3) = 1`, `orderOf ((1:ℤ):ZMod 3) = 1`,
`¬ (3:ℤ) ∣ 1`, `2·1 = 3-1`). Lead double sum: `p=2` contributes to all
`9` pairs, `p=3` (`t=1`) only to `(m,n)=(1,1)`; total
`(Σ_{m=1}^3 μ m)² + μ1² = (-1)² + 1 = 2 ≠ 1`. The Möbius sum
`Σ_{m∈Icc 1 3} μ m = -1` is scratch-compiled (Scratch5; use
`Nat.prime_two`/`Nat.prime_three` — bare `norm_num` does not discharge
`Nat.Prime 3` under a minimal Moebius-only import, trap hit and fixed):

```lean
example : (∑ m ∈ Finset.Icc 1 3, ArithmeticFunction.moebius m) = -1 := by
  have h2 : Nat.Prime 2 := Nat.prime_two
  have h3 : Nat.Prime 3 := Nat.prime_three
  have hset : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hset]
  simp [ArithmeticFunction.moebius_apply_prime h2,
    ArithmeticFunction.moebius_apply_prime h3]
```

Accidental rescues do not save the briefed statement as a `∀ X` identity:
for `X < 2` the extra term is absent, and at `X = 2` it vanishes
(`Σ_{m≤2} μ m = 0`) — but the per-prime step
(“`levelCountFour` cast `= Σ_{p∈Icc 3 X} [predicate]`”) is already false at
the membership level whenever `2 ≤ X`, and the identity fails at `X = 3`.

### 4.2 Fix A (recommended; already in as-found file, line 136)

Base finset `Finset.Icc 3 X`, predicate unchanged. No range→Icc conversion
anywhere downstream. This is the form used in the fully compiled summed
identity of §6.3 and in `Phase41UB.lean:135–138`.

### 4.3 Fix B (keep `range`, add `2 < p`): works, more friction

Generic conversion compiled (Scratch3):

```lean
theorem filter_range_succ_eq_filter_Icc_three {P : ℕ → Prop} [DecidablePred P]
    (hP : ∀ p, P p → 3 ≤ p) (X : ℕ) :
    (Finset.range (X + 1)).filter P = (Finset.Icc 3 X).filter P := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨hpX, hPp⟩
    exact ⟨⟨hP p hPp, by omega⟩, hPp⟩
  · rintro ⟨⟨-, hpX⟩, hPp⟩
    exact ⟨by omega, hPp⟩
```

with `hP` from the `2 < p` conjunct (`.2.1` of the predicate tuple). Cost
vs Fix A: one conversion lemma **plus** stripping the now-redundant
`2 < p` conjunct inside every per-prime indicator. No reason to pay it.

Type note: `k` must be `ℤ` (as in Phase40's `sectorTwoFour k`) for
`(k : ZMod p)` and for the final link to `sectorLeFour k X`; both scratch
definitions and the as-found file use `(k : ℤ)`. `(4 : ZMod p)` is an
`OfNat` literal and is fine at every `p`.

---

## 5. Sector card as an `Icc 3 X` indicator sum

Phase40 definitions (for the tuple-destructuring below):
`sectorTwoFour k p := p ∈ admissibleFourPrimes k ∧ 2 * ordFour p = p - 1`
(`Phase40Sector.lean:36`), `admissibleFourPrimes k = {p | p.Prime ∧ 2 < p ∧
¬(p:ℤ) ∣ k ∧ orderOf (k:ZMod p) = orderOf (4:ZMod p)}`
(`Phase9PrimePairConstruction.lean:40`), `ordFour p := orderOf (4 : ZMod p)`
(`Phase15HDBridge.lean:48`, definitionally — ascribing
`2 * orderOf (4:ZMod p) = p-1` to a hypothesis of type
`2 * ordFour p = p-1` works by `defeq`, no unfolding lemma needed; used in
both scratch and as-found proofs). So sector `→ 2 < p` is
`h.1.2.1` after destructuring admissibility, i.e. the brief's
“`sectorTwoFour.1 adm → prime.2.1`”.

Compiled (Scratch3, exit 0, importing `Phase40Sector`, under `open Classical`):

```lean
theorem sector_ge_three {k : ℤ} {p : ℕ} (h : sectorTwoFour k p) : 3 ≤ p := by
  obtain ⟨⟨-, h2p, -, -⟩, -⟩ := h
  omega

theorem sectorLeFour_eq_filter_Icc_three (k : ℤ) (X : ℕ) :
    sectorLeFour k X = (Finset.Icc 3 X).filter (sectorTwoFour k) := by
  ext p
  simp only [mem_sectorLeFour_iff, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hpX, hsec⟩
    exact ⟨⟨sector_ge_three hsec, hpX⟩, hsec⟩
  · rintro ⟨⟨-, hpX⟩, hsec⟩
    exact ⟨hpX, hsec⟩

theorem sector_card_eq_sum_Icc_three {k : ℤ} {X : ℕ} :
    ((sectorLeFour k X).card : ℤ)
      = ∑ p ∈ Finset.Icc 3 X, if sectorTwoFour k p then (1 : ℤ) else 0 := by
  rw [sectorLeFour_eq_filter_Icc_three]
  exact (Finset.sum_boole _ _).symm
```

The briefed `Finset.card_eq_sum_ones` route (`#s = ∑ _ ∈ s, 1` in `ℕ`,
then cast) also works but needs a `Nat.cast_sum`/`push_cast` step; the
`sum_boole`/`natCast_card_filter` route above is direct in `ℤ`. The as-found
file uses a third variant, `Finset.card_filter` under `congrArg Nat.cast`
+ `push_cast` (`Phase41UB.lean:293–299`, same device for `levelCountFour`
at lines 317–329) — compiled in the extracted section.

Edge cases: `X < 3` gives empty `Icc 3 X` and empty sector; the identity is
`0 = 0` and every step above is vacuous-safe.

---

## 6. Summed identity audit

### 6.1 Per-prime sector ↔ two orders (prime case)

Compiled (Scratch3). This is the step the brief gestures at with
“`sectorTwoFour.1 adm → prime.2.1`” plus two genuine extra ingredients:
(i) `2 * ((p-1)/2) = p-1` needs `p` **odd** (`Nat.Prime.odd_of_ne_two`,
then `omega` on `p = 2s+1`); (ii) admissibility's `¬(p:ℤ) ∣ k` is **forced**
by `orderOf (k:ZMod p) = t ≥ 1`: if `(p:ℤ) ∣ k` then `(k:ZMod p) = 0`
(`ZMod.intCast_zmod_eq_zero_iff_dvd`) and `orderOf 0 = 0` (`orderOf_zero`,
needs the `Nontrivial (ZMod p)` instance from `Fact (1 < p)` —
`ZMod.nontrivial`).

```lean
theorem sectorTwoFour_iff_orders_of_prime {k : ℤ} {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    sectorTwoFour k p ↔
      orderOf (4 : ZMod p) = (p - 1) / 2 ∧ orderOf (k : ZMod p) = (p - 1) / 2 := by
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have ht1 : 1 ≤ (p - 1) / 2 := by omega
  constructor
  · intro h
    obtain ⟨⟨-, -, -, hord⟩, h2⟩ := h
    have h2' : 2 * orderOf (4 : ZMod p) = p - 1 := h2
    constructor
    · omega
    · omega
  · rintro ⟨h4, hk⟩
    refine ⟨⟨hp, by omega, ?_, by rw [hk, h4]⟩, ?_⟩
    · intro hdvd
      have hk0 : (k : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mpr hdvd
      rw [hk0, orderOf_zero] at hk
      omega
    · have hodd : Odd p := hp.odd_of_ne_two (by omega)
      obtain ⟨s, hs⟩ := hodd
      have h2' : 2 * orderOf (4 : ZMod p) = p - 1 := by omega
      exact h2'
```

The as-found file proves the same content inline in
`sector_indicator_eq_sum` (prime case, lines 176–209), with a variant of
(ii): `pow_orderOf_eq_one` at exponent `t`, `zero_pow (t ≠ 0)`, then
`zero_ne_one` under `Fact (1 < p)` (`haveI`, style warning only). Both
routes compiled.

### 6.2 The `¬Prime` per-prime case is not optional

In the `Icc 3 X` sum, composite `p` occur. For them the product of the two
order-indicators can be `1` while `sectorTwoFour` is false (admissibility
requires primality). The level predicate's `p.Prime` conjunct is what kills
these terms: the `4`-factor (resp. `k`-factor) is `0` by
`Finset.sum_eq_zero` + `simp [hprime]` when `¬p.Prime`, and sector is
false by `h.1.1`. Both proofs handle this explicitly (scratch §6.3;
as-found lines 210–217). Dropping `p.Prime` from the level predicate would
break the per-prime identity — regression warning.

### 6.3 Full summed identity, independently scratch-compiled (Fix A)

Scratch4 = Scratch2 + Scratch3 bodies + the three theorems below
(imports `Phase40Sector` + Moebius), exit 0, no warnings after removing a
redundant `<;> ring` (the 32-case `simp` in the factorisation closes every
goal by itself):

```
lake env lean C:\Users\davea\AppData\Local\Temp\opencode\phase41s3\Scratch4.lean
'summed_identity_fixedA' depends on axioms: [propext, choice, Quot.sound]
```

Step map: cast of card via `Finset.natCast_card_filter`; distribute
`μ m * μ n` into the `p`-sum by `Finset.mul_sum`; swap sums by
`Finset.sum_comm` under `m` (inner `n↔p`), then `Finset.sum_comm` on the
outer pair (`m↔p`) — the brief's “`sum_comm` twice”, verified;
factorise the double sum by `Finset.sum_mul_sum` (backwards) with a
32-case `by_cases`/`simp` indicator identity; evaluate each factor by
strip-`Prime` → extension §3 → sub-lemma §2; close with §5/§6.1.

```lean
theorem factor_eq_indicator_of_prime {p X : ℕ} (hp : p.Prime) (hpX : p ≤ X) (hp3 : 3 ≤ p)
    (g : ZMod p) :
    (∑ m ∈ Finset.Icc 1 X, ArithmeticFunction.moebius m *
        (if p.Prime ∧ m ∣ (p - 1) / 2 ∧ g ^ (((p - 1) / 2) / m) = 1 then (1 : ℤ) else 0))
      = if orderOf g = (p - 1) / 2 then (1 : ℤ) else 0 := by
  have ht1 : 1 ≤ (p - 1) / 2 := by omega
  have htX : (p - 1) / 2 ≤ X := by omega
  have hstrip :
      (∑ m ∈ Finset.Icc 1 X, ArithmeticFunction.moebius m *
          (if p.Prime ∧ m ∣ (p - 1) / 2 ∧ g ^ (((p - 1) / 2) / m) = 1 then (1 : ℤ) else 0))
        = ∑ m ∈ Finset.Icc 1 X, ArithmeticFunction.moebius m *
            (if m ∣ (p - 1) / 2 ∧ g ^ (((p - 1) / 2) / m) = 1 then (1 : ℤ) else 0) := by
    refine Finset.sum_congr rfl (fun m _ => ?_)
    by_cases h : m ∣ (p - 1) / 2 ∧ g ^ (((p - 1) / 2) / m) = 1 <;> simp [hp, h]
  rw [hstrip, ← sum_pow_indicator_eq_sum_Icc g ht1 htX]
  exact moebius_order_eq_indicator g _ ht1

theorem perPrime_double_eq_sector_indicator {k : ℤ} {p X : ℕ}
    (hp3 : 3 ≤ p) (hpX : p ≤ X) :
    (∑ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.moebius m *
        ArithmeticFunction.moebius n *
        (if p.Prime ∧ m ∣ (p - 1) / 2 ∧ n ∣ (p - 1) / 2 ∧
            (4 : ZMod p) ^ (((p - 1) / 2) / m) = 1 ∧
            (k : ZMod p) ^ (((p - 1) / 2) / n) = 1 then (1 : ℤ) else 0))
      = if sectorTwoFour k p then (1 : ℤ) else 0 := by
  have hfactor :
      (∑ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.moebius m *
          ArithmeticFunction.moebius n *
          (if p.Prime ∧ m ∣ (p - 1) / 2 ∧ n ∣ (p - 1) / 2 ∧
              (4 : ZMod p) ^ (((p - 1) / 2) / m) = 1 ∧
              (k : ZMod p) ^ (((p - 1) / 2) / n) = 1 then (1 : ℤ) else 0))
        = (∑ m ∈ Finset.Icc 1 X, ArithmeticFunction.moebius m *
              (if p.Prime ∧ m ∣ (p - 1) / 2 ∧
                  (4 : ZMod p) ^ (((p - 1) / 2) / m) = 1 then (1 : ℤ) else 0)) *
            (∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.moebius n *
              (if p.Prime ∧ n ∣ (p - 1) / 2 ∧
                  (k : ZMod p) ^ (((p - 1) / 2) / n) = 1 then (1 : ℤ) else 0)) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ => ?_))
    by_cases hprime : p.Prime <;> by_cases hm : m ∣ (p - 1) / 2 <;>
      by_cases hn : n ∣ (p - 1) / 2 <;>
      by_cases h4 : (4 : ZMod p) ^ (((p - 1) / 2) / m) = 1 <;>
      by_cases hk : (k : ZMod p) ^ (((p - 1) / 2) / n) = 1 <;>
      simp [hprime, hm, hn, h4, hk]
  by_cases hp : p.Prime
  · rw [hfactor, factor_eq_indicator_of_prime hp hpX hp3 (4 : ZMod p),
      factor_eq_indicator_of_prime hp hpX hp3 (k : ZMod p)]
    by_cases h4 : orderOf (4 : ZMod p) = (p - 1) / 2 <;>
      by_cases hk : orderOf (k : ZMod p) = (p - 1) / 2 <;>
      simp [h4, hk, sectorTwoFour_iff_orders_of_prime hp hp3]
  · have hfact0 :
        (∑ m ∈ Finset.Icc 1 X, ArithmeticFunction.moebius m *
            (if p.Prime ∧ m ∣ (p - 1) / 2 ∧
                (4 : ZMod p) ^ (((p - 1) / 2) / m) = 1 then (1 : ℤ) else 0)) = 0 :=
      Finset.sum_eq_zero (fun m _ => by simp [hp])
    have hsec : ¬sectorTwoFour k p := fun hsec => hp hsec.1.1
    rw [hfactor, hfact0]
    simp [hsec]

theorem summed_identity_fixedA (k : ℤ) (X : ℕ) :
    (∑ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.moebius m *
        ArithmeticFunction.moebius n * ((fixedLevelCountFourA k X m n : ℕ) : ℤ))
      = ((sectorLeFour k X).card : ℤ) := by
  have hcast : ∀ m n : ℕ, ((fixedLevelCountFourA k X m n : ℕ) : ℤ)
      = ∑ p ∈ Finset.Icc 3 X,
          (if p.Prime ∧ m ∣ (p - 1) / 2 ∧ n ∣ (p - 1) / 2 ∧
              (4 : ZMod p) ^ (((p - 1) / 2) / m) = 1 ∧
              (k : ZMod p) ^ (((p - 1) / 2) / n) = 1 then (1 : ℤ) else 0) := by
    intro m n
    unfold fixedLevelCountFourA
    exact Finset.natCast_card_filter _ _
  calc (∑ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.moebius m *
          ArithmeticFunction.moebius n * ((fixedLevelCountFourA k X m n : ℕ) : ℤ))
      = ∑ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X, ∑ p ∈ Finset.Icc 3 X,
          ArithmeticFunction.moebius m * ArithmeticFunction.moebius n *
            (if p.Prime ∧ m ∣ (p - 1) / 2 ∧ n ∣ (p - 1) / 2 ∧
                (4 : ZMod p) ^ (((p - 1) / 2) / m) = 1 ∧
                (k : ZMod p) ^ (((p - 1) / 2) / n) = 1 then (1 : ℤ) else 0) := by
        refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ => ?_))
        rw [hcast m n, Finset.mul_sum]
    _ = ∑ m ∈ Finset.Icc 1 X, ∑ p ∈ Finset.Icc 3 X, ∑ n ∈ Finset.Icc 1 X,
          ArithmeticFunction.moebius m * ArithmeticFunction.moebius n *
            (if p.Prime ∧ m ∣ (p - 1) / 2 ∧ n ∣ (p - 1) / 2 ∧
                (4 : ZMod p) ^ (((p - 1) / 2) / m) = 1 ∧
                (k : ZMod p) ^ (((p - 1) / 2) / n) = 1 then (1 : ℤ) else 0) :=
        Finset.sum_congr rfl (fun m _ => Finset.sum_comm)
    _ = ∑ p ∈ Finset.Icc 3 X, ∑ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X,
          ArithmeticFunction.moebius m * ArithmeticFunction.moebius n *
            (if p.Prime ∧ m ∣ (p - 1) / 2 ∧ n ∣ (p - 1) / 2 ∧
                (4 : ZMod p) ^ (((p - 1) / 2) / m) = 1 ∧
                (k : ZMod p) ^ (((p - 1) / 2) / n) = 1 then (1 : ℤ) else 0) :=
        Finset.sum_comm
    _ = ∑ p ∈ Finset.Icc 3 X, if sectorTwoFour k p then (1 : ℤ) else 0 := by
        refine Finset.sum_congr rfl (fun p hpMem => ?_)
        obtain ⟨hp3, hpX⟩ := Finset.mem_Icc.mp hpMem
        exact perPrime_double_eq_sector_indicator hp3 hpX
    _ = ((sectorLeFour k X).card : ℤ) := sector_card_eq_sum_Icc_three.symm
```

(`fixedLevelCountFourA` is Fix A of §4.2.) The as-found file proves the same
identity as `sectorCard_eq_moebius` (`Phase41UB.lean:277–330`), orientation
card `=` double sum, via `sector_indicator_eq_sum` (per-prime, divisor form
then extension calc) instead of the factorisation above. Two independent
proofs of the same statement — strong cross-validation.

### 6.4 Decidability context (reproduced trap)

Negative probe (Scratch6, deliberate exit 1) — a file importing
`Phase40Sector` **without** `open Classical` cannot even state the sector
filter or sector indicator:

```
…\Scratch6.lean:11:38: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  DecidablePred (sectorTwoFour k)
…\Scratch6.lean:13:31: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  Decidable (sectorTwoFour k p)
```

(Phase40 gets away with it via file-local `open Classical`,
`Phase40Sector.lean:33`.) Requirements for Phase41UB: keep `open Classical`
(as-found line 37 does) or `open Classical in` on each affected statement.
By contrast the level-count predicate (Prime/dvd/`ZMod` equality) elaborates
with concrete instances and no Classical — verified in the same probe (no
error on that example). Do not rely on instance-mismatch being defeq:
restate sector filters/`if`s only inside the Classical context of the file.

---

## 7. As-found `Phase41UB.lean` snapshot (identity section)

The file was being revised by the lead during this audit (untracked in git
at audit time; downstream UB sections changed at least twice, line count
664 → 669). Identity-section statements/proofs at lines 39–330 were stable
across snapshots; the extract below was re-run after the last downstream
revision. Re-run it if the file changes again.

- Whole-file read-only compile, history: an initial snapshot gave
  **exit 1** with first errors at line 373 (`sum_inv_sq_le` goal), 393
  (`Finset.Ico_succ_right` unknown), 464/490 (`hordk`/`hord4` unknown),
  621/633 (UB estimate `apply` unification) — and **no errors at lines
  ≤ 330**. After the lead's downstream revision, at the final recheck
  `lake env lean ProofGen/Erdos479/Phase41UB.lean` gives **exit 0**
  (warnings only: deprecated `if_pos`/`if_neg`, unused `hN` at line 40,
  unused `k` at line 333, `haveI` style hints). Lines 332+ (bad sets,
  FinPass, UB hypotheses) are outside S3 scope; no claim is made here
  about their correctness beyond “compiles at final recheck”.
  This is a single-file `lean` check, not the project-rule `lake build`.
- Identity section extracted verbatim (lines 39–330) into scratch importing
  only `Phase40Sector`, plus `#print axioms`: **compiles** (warnings only),
  and

```
'ProofGen.Erdos479.sum_divisors_moebius_eq' depends on axioms: [propext, choice, Quot.sound]
'ProofGen.Erdos479.moebius_indicator_eq' depends on axioms: [propext, choice, Quot.sound]
'ProofGen.Erdos479.sector_indicator_eq_sum' depends on axioms: [propext, choice, Quot.sound]
'ProofGen.Erdos479.sectorCard_eq_moebius' depends on axioms: [propext, choice, Quot.sound]
```

(`choice` is the printed name of `Classical.choice` in this build.)
Grep of the file for `sorry|admit|axiom|native_decide|Nat.ArithmeticFunction`:
zero hits.

- Warnings in the identity section (all benign, fix opportunistically):
  deprecated `if_pos`/`if_neg` → `ite_eq_left`/`ite_eq_right` (compiler
  hints at lines 55, 94–95, 113, 119, 123, 180, 188–189, 208–209, 273–274);
  unused-variable `hN` (line 40 — the hypothesis is unnecessary, §1.3;
  rename `_hN` or drop it); `haveI` style hint (line 202).
- Fragility note (not a failure): the file imports only
  `ProofGen.Erdos479.Phase40Sector` (line 3) and reaches
  `ArithmeticFunction.moebius` etc. transitively. It compiles as-is; an
  explicit `public import Mathlib.NumberTheory.ArithmeticFunction.Moebius`
  would make the dependency robust against Phase40-chain refactors.

## 8. Checklist for the lead (identity route only)

1. **Keep Fix A** (`Finset.Icc 3 X` base, predicate unchanged). Never
   “simplify” back to `Finset.range (X+1)`: that reintroduces the `p=2`
   term `[2≤X]·(Σμ)²` and falsifies the summed identity at `(k,X)=(1,3)`
   (§4.1). A cheap regression check is that counterexample.
2. Use `ArithmeticFunction.moebius` (never `Nat.…`); `|μ|≤1` is
   `ArithmeticFunction.abs_moebius_le_one`; `Σ_{d∣N} μ d = [N=1]` must be
   proved locally (§1.3) — there is no Mathlib lemma to import. The local
   proof in the file (lines 40–47) is correct.
3. Keep the `m ∣ t` (resp. `n ∣ t`) conjuncts inside every indicator that
   gets extended from `t.divisors` to `Icc 1 X` (§3), and keep `p.Prime`
   inside the level predicate (§6.2) and `1 ≤ m,n` (`Icc 1 X`, §3).
4. Keep `open Classical` in the file (§6.4); state the indicator sub-lemma
   for `g : ZMod p` (or carry `[DecidableEq G]` generically, §2).
5. Replace deprecated `if_pos`/`if_neg` with `ite_eq_left`/`ite_eq_right`
   when touching those lines; rename `hN` to `_hN` (line 40).
6. Downstream (out of S3 scope): the initial-snapshot errors at lines
   373/393/464/490/621/633 were fixed by the lead during the audit (whole
   file `lake env lean` exit 0 at final recheck, §7). The identity section
   itself needs no changes beyond item 5; final project sign-off still
   requires the lead's `lake build` after the last edit.
