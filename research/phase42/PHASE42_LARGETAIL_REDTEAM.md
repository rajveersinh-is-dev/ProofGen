# Phase 42 — Large-Tail Formalization Red Team (S3)

**Scope.** Audit of the lead plan for `Phase42LargeTail.lean` (generic Lemma A
divisor counting ⟹ `LargeTailHypFour`, `ProofGen/Erdos479/Phase41UB.lean:602-605`),
against the actual Mathlib (v4.36.0) names and against small cases.
**Deliverable:** this file only. No Lean files in the repo were edited.

**Method / verification.** Scratch Lean file(s) in
`C:\Users\davea\AppData\Local\Temp\opencode\phase42_scratch2.lean` importing
`ProofGen.Erdos479.Phase41UB`, compiled with
`lake env lean C:\Users\davea\AppData\Local\Temp\opencode\phase42_scratch2.lean`
**exit 0, no errors, no warnings** (final run; an earlier run had 1 unused-variable
linter warning for a hypothesis since removed). `#print axioms` on the main scratch
theorems (`card_primeFactors_le_log2`, `lemmaA_corrected`,
`lemmaA_of_two_le_natAbs`, `sum_log2_le`, `not_lemmaA_a1`, `not_lemmaA_a_neg1`)
each report only `[propext, Classical.choice, Quot.sound]` — no `sorryAx`, no custom
axioms. Name-existence probes (`#check`) are in `phase42_scratch1.lean` /
`phase42_scratch3.lean` in the same temp dir (exit 1 there only from the *intentional*
probes of non-existent names, whose failure is itself evidence). No `lake build` is
claimed: no repo Lean was changed, so there is nothing to build. Python numerics in
§5 are labelled computational evidence, not proof.

---

## 0. Verdict summary

| # | Lead-plan item | Verdict |
|---|---|---|
| F1 | Lemma A as stated, ∀`a` | **FALSE** (a=1 and a=−1 counterexamples, Lean-compiled §1). Needs hypothesis `∀ d∈Icc 1 Y, a^d−1≠0`, or `a=0 ∨ 2≤a.natAbs`. |
| F2 | `Nat.log2 ((\|k\|+1)^d) = d·Nat.log2(\|k\|+1)` | **FALSE** (3² counterexample, compiled). `Nat.log_pow` is `log b (b^x)=x`, not a power rule. Use `log2 (m^d) ≤ d·(log2 m + 1)` (compiled §2). |
| F3 | Choice of `Y` | **Trap.** `Y=⌊√X⌋₊` is too big (bound ~X vs ε·π(X)~εX/logX). Must use the *quotient* bound `Y=⌊√X/log X⌋₊` (§3). Do not reuse Phase 41's `Z=√X·logX` (the ℓ-threshold) as Y. |
| F4 | Scope in `k` | Lemma A route proves the k-branch only for `k∉{1,−1}` (k=0 included). Phase 42's theorem **must carry** e.g. `(hk : k ≠ 1 ∧ k ≠ -1)` / `(2 ≤ k.natAbs ∨ k = 0)`. Numerics suggest `LargeTailHypFour (±1)` is likely false anyway (§5). |
| — | `card ≤ Σ_d #(primeFactors (a^d−1).natAbs)` skeleton | **Compiles** (given F1 fix), and the `∩ Icc 3 X` in the biUnion target is unnecessary — drop it (§1.3). |
| — | `#{p∈primeFactors N} ≤ log2 N` in Mathlib | **Does not exist.** 10-line proof compiled (§1.2). |
| — | natAbs bound, divisibility step, log monotonicity | All names below verified; proofs compiled (§§1–2, Appendix). |
| — | Asymptotics names | `Real.isLittleO_log_id_atTop` exists but is the wrong tool for the final `2C/log X ≤ ε` step; use `Real.tendsto_log_atTop` + Phase 39's already-proved `primeCounting_bounds_eventually` (§3). |

---

## 1. Lemma A

### 1.1 FATAL: the statement as planned is false

Planned: ∀`(a:ℤ)(X Y:ℕ)`, `#{p∈Icc 3 X : p prime, 1≤ord_p(a)≤Y} ≤ Σ_{d≤Y} log2|a^d−1|`.

- **a=1, X=3, Y=1:** LHS=1 (p=3, `orderOf (1:ZMod 3)=1`); RHS=`log2|1−1|=log2 0=0`.
- **a=−1, X=5, Y=2:** LHS=2 (p=3,5 both have `orderOf (−1)=2`); RHS=`log2|−2|+log2|1−1|=1+0=1`.

Both are **Lean-compiled theorems** in scratch (`not_lemmaA_a1`, `not_lemmaA_a_neg1`,
Appendix). Root cause: if `a^d−1=0` then *every* prime divides `a^d−1`, but
`Nat.primeFactors 0 = ∅` (`Nat.primeFactors_zero`, `Mathlib/Data/Nat/PrimeFin.lean:74`)
and `Nat.log2 0 = 0`, so the RHS sees nothing while the LHS counts all such primes.
The step `p ∈ primeFactors ((a^d−1).natAbs)` needs the third conjunct `N≠0` of
`Nat.mem_primeFactors` — this is exactly where `a^d=1` breaks it.

**Fix (compiled `lemmaA_corrected`):** add
`(ha : ∀ d ∈ Finset.Icc 1 Y, a ^ d - 1 ≠ 0)`.
Sufficient discharge, also compiled (`lemmaA_of_two_le_natAbs`,
`lemmaA_of_zero_or_two_le_natAbs`): `2 ≤ a.natAbs` (then `|a|^d ≥ 2`, so `a^d≠1` for
`d≥1`, via `Int.natAbs_pow` + `Nat.le_self_pow`), or `a=0` (then `a^d−1=−1≠0`).
Together: exactly `a∉{1,−1}` for integers. Applications:

| branch | a | ha? |
|---|---|---|
| 4-branch of `largeBadSetFour` | 4 | ✓ `2≤4.natAbs` |
| k-branch, `\|k\|≥2` | k | ✓ |
| k-branch, `k=0` | 0 | ✓ (ha form; **not** via `2≤natAbs`) |
| k-branch, `k=±1` | ±1 | ✗ ha fails (all d for 1; even d for −1) |

### 1.2 The `card primeFactors ≤ log2` step: no Mathlib lemma, proof is fine

Grep for `card_primeFactors` / `primeFactors.*log2` in Mathlib finds only
`isPrimePow_iff_card_primeFactors_eq_one` and Carmichael-number material — there is
**no** `Nat.card_primeFactors_le_log2` (`#check` fails, scratch1). The planned proof
works verbatim; compiled as `card_primeFactors_le_log2 {N} (hN : N≠0)`:

- `Nat.prod_primeFactors_dvd (n) : ∏ p ∈ n.primeFactors, p ∣ n` ✓ exists
  (`Mathlib/Data/Nat/Factorization/Basic.lean:349`).
- `Nat.le_of_dvd : 0 < n → m ∣ n → m ≤ n` ✓ (applied to N; needs `0<N`, i.e. `hN`).
  (The scratch also proves `hprod_pos` via `Finset.prod_pos`; it is not needed for
  `le_of_dvd` and can be dropped in the port.)
- `2^card ≤ ∏ p` : `Finset.prod_const : ∏ _x∈s, b = b^s.card` (rewrite ←) then
  `Finset.prod_le_prod` ✓ (`Mathlib/Algebra/Order/BigOperators/Group/Finset.lean:121`;
  the primed `Finset.prod_le_prod'` is now a **deprecated alias**, line 124 — use the
  unprimed name. No `prod_const_le_prod` needed.)
- `Nat.pow_le_pow_iff_right : 1 < a → (a^n ≤ a^m ↔ n ≤ m)` ✓ exists (`#check`), but
  unnecessary: `Nat.le_log_of_pow_le : 1 < b → b^x ≤ y → x ≤ Nat.log b y`
  (`Mathlib/Data/Nat/Log.lean:166`) after `Nat.log2_eq_log_two : Nat.log2 n = Nat.log 2 n`
  (`Log.lean:310`) is one step. (Generic variants `pow_le_pow_iff_right₀`,
  `pow_le_pow_iff_right'` also exist; the cleanest here is `le_log_of_pow_le`.)
- Edge N=0: statement `0 ≤ log2 0` is true (`primeFactors_zero`, `Nat.log2_zero`) but
  the product proof needs `N≠0`; in Lemma A, `ha` supplies it. Keep `(hN : N≠0)`.

Note `Nat.mem_primeFactors : p ∈ n.primeFactors ↔ p.Prime ∧ p ∣ n ∧ n ≠ 0`
(`PrimeFin.lean:42`, `@[simp, grind]`); helpers `Nat.prime_of_mem_primeFactors`,
`Nat.dvd_of_mem_primeFactors`, `Nat.Prime.mem_primeFactors` all ✓.

### 1.3 The skeleton step compiles; drop the `∩ Icc 3 X`

Compiled `hstep` inside `lemmaA_corrected`: filter ⊆ biUnion over `d∈Icc 1 Y` of the
*full* `primeFactors ((a^d−1).natAbs)`, then `Finset.card_biUnion_le`
(`(s.biUnion t).card ≤ Σ a∈s, (t a).card` ✓) and `Finset.card_le_card` ✓.
Intersecting with `Icc 3 X` as planned only adds a `Finset.mem_inter`/`mem_Icc`
obligation in the subset proof and buys nothing (the card bound uses the full
primeFactors card anyway). **Recommendation: no intersection.**

Divisibility sub-step (compiled `dvd_natAbs_of_pow_eq_one`, no primality needed):
`(a:ZMod p)^d=1 → (((a^d−1:ℤ)):ZMod p)=0` by `push_cast; rw [h, sub_self]`, then
`ZMod.intCast_zmod_eq_zero_iff_dvd (a:ℤ)(b:ℕ) : (↑a : ZMod b)=0 ↔ ↑b∣a` ✓ (same name
Phase 41 uses), then `(p:ℤ)∣x → p∣x.natAbs` via `Int.natCast_natAbs : ↑n.natAbs=|n|` ✓,
`dvd_abs : a∣|b|↔a∣b` ✓, `Int.natCast_dvd_natCast : ↑m∣↑n↔m∣n` ✓.
Direction warning: to get `(a:ZMod p)^(orderOf)=1` use `pow_orderOf_eq_one` directly
(the iff `orderOf_dvd_iff_pow_eq_one` is `orderOf x∣n ↔ x^n=1`; `.mpr` is pow→dvd,
`.mp` is dvd→pow — Phase 41 uses both directions, cf. `Phase41UB.lean:129,478`).

Also: `classical` at proof start (filter decidability) — Phase 41 files do
`open Classical`; keep consistent.

---

## 2. natAbs bound and the log bound

### 2.1 natAbs bound: names ✓, one induction caveat

Compiled (`pow_add_one_le`, `natAbs_pow_sub_one_le`), ∀`a:ℤ`, `1≤d`:
`(a^d−1).natAbs ≤ (a.natAbs+1)^d`. Names: `Int.natAbs_pow : (n^k).natAbs = n.natAbs^k` ✓;
`Int.natAbs_add_le : (a+b).natAbs ≤ a.natAbs + b.natAbs` ✓. There is **no**
`Int.natAbs_sub_le` (grep: none) — use `a^d−1 = a^d+(−1)` by `ring`, as compiled.
Caveat: the intermediate `n^d+1 ≤ (n+1)^d` is **false at d=0** (2≤1); the induction
must be stated for `1≤d` (in the sum, `d∈Icc 1 Y` gives it). No `k≠±1` hypothesis is
needed for this bound itself — nonvanishing (§1) is a separate issue. The d=0 case of
the final displayed bound (0≤1) is true but irrelevant.

### 2.2 FATAL (fixable): the log₂ power rule does not exist

Planned `Nat.log2 ((|k|+1)^d) = d * Nat.log2 (|k|+1)` is **false**: `m=3,d=2` gives
`log2 9=3` vs `2·log2 3=2` (compiled `log2_pow_ne` by `decide`; floor losses are real).
`Nat.log_pow` in Mathlib is `Nat.log_pow (hb:1<b)(x) : Nat.log b (b^x) = x`
(`Log.lean:218`) — a statement about powers *of the base*, **not** a power rule.
(`Real.log_pow` is an equality, but for `Real.log`, a different function.)

Compiled substitute (`log2_pow_le`, `log2_natAbs_le`, `sum_log2_le`):
`Nat.log2 (m^d) ≤ d * (Nat.log2 m + 1)` for `1≤d` (the hypothesis `1≤m` turned out
unnecessary), hence `Σ_{d∈Icc 1 Y} log2|a^d−1| ≤ Y²·(log2(a.natAbs+1)+1)`.
Ingredients, all verified: `Nat.log2_eq_log_two` then `Nat.log_mono_right : n≤m →
Nat.log b n ≤ Nat.log b m` (`Log.lean:246`; there is no `Nat.log2_le_log2` — go through
`Nat.log 2`); `Nat.lt_pow_succ_log_self (hb:1<b)(x) : x < b^(Nat.log b x).succ`
(`Log.lean:195`); `Nat.pow_lt_pow_left : a<b → n≠0 → a^n<b^n` ✓;
`Nat.log_lt_of_lt_pow' : x≠0 → y<b^x → Nat.log b y < x` (`Log.lean:178`).
⚠️ Signature trap hit during scratch compile: in `log_lt_of_lt_pow'` the `≠0`
hypothesis is on the **exponent** `x`, not on `y` (the unprimed `log_lt_of_lt_pow`
takes `y≠0`). Sum bound uses `Finset.sum_le_sum`, `Finset.sum_const`, `Nat.card_Icc`
(`(Icc a b).card = b+1−a` ✓), `smul_eq_mul`. The `+1` per term only changes the
constant `C_a = log2(a.natAbs+1)+1` (fixed once `a` is fixed) — asymptotics unaffected.

---

## 3. From Lemma A to `LargeTailHypFour`: the Y-choice and asymptotics

This is where the lead plan is most likely to silently fail. Recall
`largeBadSetFour` (`Phase41UB.lean:347-351`): `p∈Icc 3 X` prime, `∃ℓ` prime with
`√X·log X < ℓ`, `ℓ∣t:=(p−1)/2`, and `4^(t/ℓ)=1` or `k^(t/ℓ)=1` in `ZMod p`.
Compiled one-branch step (`order_mem_of_largeBad_branch`): from `a^(t/ℓ)=1`,
`orderOf_dvd_iff_pow_eq_one.mpr` gives `ord∣t/ℓ`; `t/ℓ≥1` since `ℓ∣t`, `t≥1`
(`Nat.div_pos`, `Nat.le_of_dvd`); hence `1≤ord≤t/ℓ` (`Nat.pos_of_dvd_of_pos`,
`Nat.le_of_dvd`). Also bridge the cast: `largeBadSetFour` writes `(4 : ZMod p)`
(OfNat) while Lemma A uses `((4:ℤ):ZMod p)` — compiled example:
`(((4:ℤ):ZMod p)) = (4:ZMod p)` by `norm_num`.

Uniform bound: `(t:ℝ)/ℓ ≤ (X/2)/(√X·log X) = √X/(2·log X) ≤ √X/log X`.
So with **`Y := ⌊√X / log X⌋₊`** (real floor) one gets `ord ≤ Y` via
`Nat.le_floor : ↑n ≤ a → n ≤ ⌊a⌋₊` ✓ (to land in the floor) — the cast of the nat
quotient: use `Nat.cast_div (hℓ∣t) (ℓ≠0) : ↑(t/ℓ)=↑t/↑ℓ` ✓ (equality, cleaner than
`Nat.cast_div_le : ↑(m/n)≤↑m/↑n` ✓, which also exists), and `↑t ≤ X/2` from
`Nat.cast_div_le` on `(p−1)/2` plus `p≤X`. Then

`largeBadSetFour k X ⊆ filter₄ ∪ filter_k`, card ≤ `Y²·(C₄+C_k)` by §2
(`Finset.card_union_le` ✓), with `C_a` fixed.

**Why `Y=⌊√X⌋₊` (or worse, reusing `Z=√X·logX`) fails:** then the bound is
`≍ X·C` (resp. `X(logX)²C`) while the target is `ε·π(X) ≍ εX/logX` — ratio
`≍ logX → ∞`. The whole point is that the *order* is ≤ `t/ℓ`, i.e. `≲√X/logX`,
two logs below X. Variable-name collision with Phase 41's `Z` is a real risk.

**Final ε-step (recommended route, avoids re-proving PNT):**
Phase 39 already proves (`ProofGen/Erdos479/Phase39Density.lean:38-41`, imported
transitively by Phase41UB)
`primeCounting_bounds_eventually : ∃Xπ, ∀X≥Xπ, X/(2·log X) ≤ π(X) ∧ …`.
Take `X₀ = max Xπ (max 3 (threshold))`. `(Y:ℝ)² ≤ X/(log X)²` via
`Nat.floor_le (0≤a) : ↑⌊a⌋₊ ≤ a` ✓ (**`Nat.cast_floor_le` does not exist** — `#check`
failed; `Nat.floor_le` is the name), `pow_le_pow_left₀ (0≤a)(a≤b)(n)` ✓, `div_pow` ✓,
`Real.sq_sqrt (0≤x) : √x^2=x` ✓ (`Real.sqrt_pos` ✓). It then suffices that
`C_tot·X/(logX)² ≤ ε·X/(2·logX)`, i.e. (cancel `X>0`, `logX>0`) `log X ≥ 2·C_tot/ε`;
obtain eventually from `Real.tendsto_log_atTop : Tendsto Real.log atTop atTop` ✓
(`Mathlib/Analysis/SpecialFunctions/Log/Basic.lean:350`) composed with naturals
(`tendsto_natCast_atTop_atTop` ✓, pattern at `Phase39Density.lean:53-58`) via
`Filter.Tendsto.eventually_ge_atTop` ✓, then `Filter.eventually_atTop.mp`.
Cast the final ℕ-card inequality with `exact_mod_cast`.

**`Real.isLittleO_log_id_atTop` assessment:** it exists exactly as guessed
(`Real.log =o[atTop] id`, `Log/Basic.lean:450-451`; also `isLittleO_pow_log_id_atTop`,
`Real.isLittleO_logb_id_atTop`). But `log =o id` says `logX/X→0` — the wrong
direction for `2C/logX≤ε`. (`Asymptotics.IsLittleO.tendsto_div_nhds_zero` ✓ exists;
`Real.inv_log_isLittleO_one : (fun x=>(log x)⁻¹)=o[atTop] 1` also exists in
`Log/InvLog.lean:81` if a little-o formulation is preferred.) The direct
`tendsto_log_atTop` route above is shorter and avoids a translation layer. Full PNT
`Nat.isEquivalent_primeCounting : (fun x:ℝ => π⌊x⌋₊) ~[atTop] (x/log x)` ✓ exists
(`Mathlib/NumberTheory/LSeries/WeakPNT.lean:143`) but re-deriving the two-sided bound
from it would duplicate Phase 39 — reuse `primeCounting_bounds_eventually`.

Edge conditions to enforce via `X₀`: `X≥3` (so `logX>0`, `√X>0`, `t≥1` arguments and
divisions are honest); `Nat.floor_le` needs `0 ≤ √X/logX` (fine for X≥3). `Y=0` cases
are absorbed by the eventual `X₀` (or note the Lemma A sum is then empty and the
order bound forces the filter empty — either way thresholds make it moot).

---

## 4. Name-by-name verdict table

| Guessed name | Status | Exact name / signature |
|---|---|---|
| `card_primeFactors ≤ log2` lemma | **none in Mathlib** | prove it (§1.2, compiled) |
| `Nat.prod_primeFactors_dvd` | ✓ | `∀(n:ℕ), ∏ p∈n.primeFactors, p ∣ n` |
| prod ≤ N | ✓ | `Nat.le_of_dvd : 0<n → m∣n → m≤n` |
| `Finset.prod_le_prod'` | ✓ deprecated | use `Finset.prod_le_prod (h:∀i∈s, f i≤g i)`; `Finset.prod_const b : ∏ _∈s,b=b^s.card` |
| `Nat.pow_le_pow_iff_right` | ✓ exists | `1<a → (a^n≤a^m ↔ n≤m)` (not needed; `Nat.le_log_of_pow_le` cleaner) |
| `Nat.log2_pow` | **✗** | `Nat.log_pow : 1<b → Nat.log b (b^x)=x`; power-rule false (§2.2) |
| log2 monotonicity | ✓ via rewrite | `Nat.log2_eq_log_two`; `Nat.log_mono_right : n≤m → Nat.log b n≤Nat.log b m` |
| `orderOf_dvd_iff_pow_eq_one.mp` | direction ⚠️ | `orderOf x∣n ↔ x^n=1`; pow from order: `pow_orderOf_eq_one` |
| `ZMod.intCast_zmod_eq_zero_iff_dvd` | ✓ | `∀(a:ℤ)(b:ℕ), ↑a=0 ↔ (↑b:ℤ)∣a` |
| `Int.natCast_dvd_natCast` | ✓ | `(↑m∣↑n) ↔ m∣n` |
| `Int.natCast_natAbs` | ✓ | `↑n.natAbs = \|n\|` (then `dvd_abs`, `abs_dvd` ✓) |
| `Int.natAbs_pow`, `Int.natAbs_add_le` | ✓ both | no `Int.natAbs_sub_le`; use `a^d+(−1)` |
| `Int.natAbs_ne_zero` | ✓ | `a.natAbs≠0 ↔ a≠0` |
| `Nat.le_floor` | ✓ | `↑n≤a → n≤⌊a⌋₊` |
| `Nat.cast_floor_le` | **✗** | correct: `Nat.floor_le : 0≤a → ↑⌊a⌋₊≤a` |
| `Nat.cast_div_le` | ✓ | `↑(m/n)≤↑m/↑n`; sharper when dvd: `Nat.cast_div` (equality) |
| `Real.sq_sqrt` | ✓ | `0≤x → √x^2=x` |
| `Real.isLittleO_log_id_atTop` | ✓ exists, wrong tool | use `Real.tendsto_log_atTop` (§3) |
| `Nat.log2_le_log2` | **✗** (not found) | as above via `Nat.log 2` |
| `Nat.lt_pow_succ_log_self`, `Nat.pow_log_le_self` | ✓ | `Log.lean:195,170` |
| `Nat.log_lt_of_lt_pow'` | ✓ ⚠️ arg is exponent≠0 | `Log.lean:178` |
| `Finset.card_biUnion_le`, `card_le_card`, `card_union_le`, `sum_le_sum`, `Nat.card_Icc` | ✓ all | `#check` scratch3 |
| `orderOf_eq_prime` (for −1 counterex.) | ✓ | needs `[Fact p.Prime]` instance; `OrderOfElement.lean:522` |

---

## 5. Scope warning: `k=±1` (numerics, not proof)

`LargeTailHypFour k` is *stated* for all `k:ℤ` (`Phase41UB.lean:603`), and the Erdős
target quantifies over `k≠1`, which includes `k=−1`. Two independent problems:

1. **Method:** §1 kills the Φ_d/divisor-counting proof for `k=±1` (Lemma A false).
   Any `Phase42LargeTail` theorem proving `LargeTailHypFour k` this way **must**
   assume `k≠1 ∧ k≠−1` (equivalently `k=0 ∨ 2≤k.natAbs`), and downstream assembly of
   `SectorUBHypFour k` must propagate that hypothesis. (`k=1` is excluded by the
   Erdős statement anyway; `k=−1` is not.)
2. **Statement plausibly false there:** counting `largeBadSetFour`-type primes by
   sieve in Python (factor `t=(p−1)/2`, `ℓ`=prime divisor `>√X·logX`; k=1-branch
   condition is automatic `1^q=1`, k=−1-branch needs `t/ℓ` even):

   | X | π(X) | k=1 branch / π | k=−1 branch / π |
   |---|---|---|---|
   | 10⁴ | 1229 | 0.121 | 0.029 |
   | 10⁵ | 9592 | 0.180 | 0.061 |
   | 10⁶ | 78498 | 0.236 | 0.092 |

   Ratios *increasing*, consistent with a twin-prime-heuristic Θ(π(X)) count
   (`Σ_{s≤√X/logX} X/(s·(logX)²) ≍ X/(2logX)`), i.e. **not** `o(π(X))`. This is
   heuristic evidence only — but it strongly suggests `LargeTailHypFour (±1)` should
   not be attacked head-on; at minimum it is sieve-hard (two simultaneous primality
   conditions), not divisor counting. (Relatedly, for `k=−1` the sector itself is
   finite: admissible needs `ord_p(−1)=ord_p(4)=2` and sector needs `2·ord_p(4)=p−1`,
   forcing `p=5`; so `SectorUBHypFour (−1)` is false by the proved
   `SectorUBHypFour ⟹ SectorDensityHypFour` of Phase 41 — but that alone does not
   decide the large-tail conjunct.)

---

## 6. Recommended Phase42LargeTail.lean skeleton

1. `card_primeFactors_le_log2` (no Mathlib lemma; §1.2).
2. `dvd_natAbs_of_pow_eq_one` (§1.3).
3. `lemmaA_corrected` with `(ha : ∀ d ∈ Finset.Icc 1 Y, a^d−1≠0)`; corollaries
   `lemmaA_of_two_le_natAbs`, `lemmaA_of_zero_or_two_le_natAbs`.
   **Do not** state the ∀a version (false, §1.1).
4. `pow_add_one_le` (1≤d), `natAbs_pow_sub_one_le`, `log2_pow_le`,
   `log2_natAbs_le`, `sum_log2_le` (§2). **Do not** use a log₂ power equality.
5. `order_mem_of_largeBad_branch` + cast bridge `((4:ℤ):ZMod p)=(4:ZMod p)`.
6. Assembly with `Y:=⌊√X/logX⌋₊` (§3): subset → union bound → `Y²(C₄+C_k)` →
   `primeCounting_bounds_eventually` → `Real.tendsto_log_atTop` threshold.
   Theorem hypothesis: `(hk : k = 0 ∨ 2 ≤ k.natAbs)` (for the k-branch; a=4 free).
7. Verify with full `lake build` + `#print axioms` on every new declaration before
   claiming completion (project rules §3–4); scratch axiom audit here found only the
   standard three axioms.

**Postscript (concurrent lead file).** During this audit a
`ProofGen/Erdos479/Phase42LargeTail.lean` appeared in the tree (lead session's work,
not reviewed or built here — out of scope for S3, no Lean edits made by S3). From a
name-level grep it already adopts the corrected forms recommended above:
`pow_ne_one_of_ne` discharging `a^d≠1` from `a≠±1`, the `d·(log2+1)` log bound
(stated with `Nat.log 2`), `Y=⌊√X/(2·log X)⌋₊`, and
`LargeTailHypFour_of_ne (hk1 : k≠1) (hkm1 : k≠−1)`. The lead should still run the
full `lake build` + axiom audit on it before sign-off; one cosmetic note: its
`Finset.prod_le_prod'` use is the deprecated alias (§1.2) — the unprimed
`Finset.prod_le_prod` is current.

---

## Appendix: scratch-compiled Lean (verbatim, exit 0)

File: temp `phase42_scratch2.lean`, header
`module / public import ProofGen.Erdos479.Phase41UB`, namespace `Phase42Scratch`.
Highlights are copied below in full; the two counterexample theorems are included
because they are the load-bearing evidence for F1.

```lean
theorem card_primeFactors_le_log2 {N : ℕ} (hN : N ≠ 0) :
    N.primeFactors.card ≤ Nat.log2 N := by
  have hprod_pos : 0 < ∏ p ∈ N.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hprod_le : (∏ p ∈ N.primeFactors, p) ≤ N :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.prod_primeFactors_dvd N)
  have h2le : 2 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have h2N : 2 ^ N.primeFactors.card ≤ N := le_trans h2le hprod_le
  rw [Nat.log2_eq_log_two]
  exact Nat.le_log_of_pow_le (by norm_num) h2N

theorem dvd_natAbs_of_pow_eq_one {a : ℤ} {p d : ℕ}
    (h : (a : ZMod p) ^ d = 1) : p ∣ (a ^ d - 1).natAbs := by
  have hcast : (((a ^ d - 1 : ℤ) : ZMod p)) = 0 := by
    push_cast
    rw [h, sub_self]
  have hdvdZ : (p : ℤ) ∣ a ^ d - 1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
  have hdvdAbs : (p : ℤ) ∣ (((a ^ d - 1).natAbs : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]
    exact (dvd_abs (p : ℤ) (a ^ d - 1)).mpr hdvdZ
  exact Int.natCast_dvd_natCast.mp hdvdAbs

theorem lemmaA_corrected {a : ℤ} {X Y : ℕ}
    (ha : ∀ d ∈ Finset.Icc 1 Y, a ^ d - 1 ≠ 0) :
    ((Finset.Icc 3 X).filter (fun p => p.Prime ∧
        1 ≤ orderOf (a : ZMod p) ∧ orderOf (a : ZMod p) ≤ Y)).card ≤
      ∑ d ∈ Finset.Icc 1 Y, Nat.log2 ((a ^ d - 1).natAbs) := by
  classical
  have hstep : ((Finset.Icc 3 X).filter (fun p => p.Prime ∧
        1 ≤ orderOf (a : ZMod p) ∧ orderOf (a : ZMod p) ≤ Y)).card ≤
      ∑ d ∈ Finset.Icc 1 Y, ((a ^ d - 1).natAbs).primeFactors.card := by
    refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
    intro p hp
    obtain ⟨-, hpPrime, h1, hY⟩ := Finset.mem_filter.mp hp
    set d := orderOf (a : ZMod p) with hd
    have hdmem : d ∈ Finset.Icc 1 Y := Finset.mem_Icc.mpr ⟨h1, hY⟩
    refine Finset.mem_biUnion.mpr ⟨d, hdmem, ?_⟩
    have hpow : (a : ZMod p) ^ d = 1 := by rw [hd]; exact pow_orderOf_eq_one _
    have hdvd : p ∣ (a ^ d - 1).natAbs := dvd_natAbs_of_pow_eq_one hpow
    have hne : (a ^ d - 1).natAbs ≠ 0 := by
      rw [Int.natAbs_ne_zero]
      exact ha d hdmem
    exact Nat.mem_primeFactors.mpr ⟨hpPrime, hdvd, hne⟩
  refine le_trans hstep (Finset.sum_le_sum ?_)
  intro d hd
  apply card_primeFactors_le_log2
  rw [Int.natAbs_ne_zero]
  exact ha d hd

theorem lemmaA_of_two_le_natAbs {a : ℤ} (ha2 : 2 ≤ a.natAbs) {X Y : ℕ} :
    ((Finset.Icc 3 X).filter (fun p => p.Prime ∧
        1 ≤ orderOf (a : ZMod p) ∧ orderOf (a : ZMod p) ≤ Y)).card ≤
      ∑ d ∈ Finset.Icc 1 Y, Nat.log2 ((a ^ d - 1).natAbs) := by
  apply lemmaA_corrected
  intro d hd hzero
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have h1 : (a ^ d).natAbs = 1 := by
    have : a ^ d = 1 := by rw [← sub_eq_zero]; exact hzero
    rw [this]; rfl
  rw [Int.natAbs_pow] at h1
  have hle : a.natAbs ≤ a.natAbs ^ d := Nat.le_self_pow (by omega) _
  omega

theorem lemmaA_of_zero_or_two_le_natAbs {a : ℤ} (ha : a = 0 ∨ 2 ≤ a.natAbs) {X Y : ℕ} :
    ((Finset.Icc 3 X).filter (fun p => p.Prime ∧
        1 ≤ orderOf (a : ZMod p) ∧ orderOf (a : ZMod p) ≤ Y)).card ≤
      ∑ d ∈ Finset.Icc 1 Y, Nat.log2 ((a ^ d - 1).natAbs) := by
  rcases ha with rfl | h2
  · apply lemmaA_corrected
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    simp [zero_pow (show d ≠ 0 by omega)]
  · exact lemmaA_of_two_le_natAbs h2

-- Counterexample a = 1 (compiled, see scratch for proof body):
theorem not_lemmaA_a1 :
    ¬ ∀ (a : ℤ) (X Y : ℕ),
      ((Finset.Icc 3 X).filter (fun p => p.Prime ∧
          1 ≤ orderOf (a : ZMod p) ∧ orderOf (a : ZMod p) ≤ Y)).card ≤
        ∑ d ∈ Finset.Icc 1 Y, Nat.log2 ((a ^ d - 1).natAbs) := by
  intro h
  have hle := h 1 3 1
  -- … filter = {3} (card 1) via orderOf_one; RHS simp to 0; omega contradiction …
  -- (proof body elided in this excerpt; complete in scratch, see §1.1)

theorem pow_add_one_le {n : ℕ} : ∀ {d : ℕ}, 1 ≤ d → n ^ d + 1 ≤ (n + 1) ^ d := by
  intro d
  induction d with
  | zero => intro h; omega
  | succ d ih =>
    intro _
    cases d with
    | zero => simp
    | succ d =>
      have ih' := ih (by omega)
      by_cases hn : n = 0
      · subst hn; simp
      · have hnpos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
        have hmul := Nat.mul_le_mul_left n ih'
        have hpow1 : 1 ≤ (n + 1) ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
        rw [pow_succ (n + 1) (d + 1), pow_succ n (d + 1)]
        nlinarith [hmul, hpow1, hnpos]

theorem natAbs_pow_sub_one_le {a : ℤ} {d : ℕ} (hd : 1 ≤ d) :
    (a ^ d - 1).natAbs ≤ (a.natAbs + 1) ^ d := by
  refine le_trans ?_ (pow_add_one_le hd)
  have heq : a ^ d - 1 = a ^ d + (-1) := by ring
  calc (a ^ d - 1).natAbs = (a ^ d + (-1)).natAbs := by rw [heq]
    _ ≤ (a ^ d).natAbs + (-1).natAbs := Int.natAbs_add_le _ _
    _ = a.natAbs ^ d + 1 := by simp [Int.natAbs_pow]

theorem log2_pow_ne : Nat.log2 (3 ^ 2) ≠ 2 * Nat.log2 3 := by decide

theorem log2_pow_le {m d : ℕ} (hd : 1 ≤ d) :
    Nat.log2 (m ^ d) ≤ d * (Nat.log2 m + 1) := by
  simp only [Nat.log2_eq_log_two]
  have hm_lt : m < 2 ^ (Nat.log 2 m + 1) := by
    have h := Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) m
    rwa [Nat.succ_eq_add_one] at h
  have hlt : m ^ d < 2 ^ (d * (Nat.log 2 m + 1)) := by
    calc m ^ d < (2 ^ (Nat.log 2 m + 1)) ^ d :=
          Nat.pow_lt_pow_left hm_lt (by omega)
      _ = 2 ^ (d * (Nat.log 2 m + 1)) := by
          rw [← pow_mul]; congr 1; ring
  have hne : d * (Nat.log 2 m + 1) ≠ 0 :=
    Nat.mul_ne_zero (by omega) (by omega)
  exact le_of_lt (Nat.log_lt_of_lt_pow' hne hlt)

theorem log2_natAbs_le {a : ℤ} {d : ℕ} (hd : 1 ≤ d) :
    Nat.log2 ((a ^ d - 1).natAbs) ≤ d * (Nat.log2 (a.natAbs + 1) + 1) := by
  refine le_trans ?_ (log2_pow_le hd)
  simp only [Nat.log2_eq_log_two]
  exact Nat.log_mono_right (natAbs_pow_sub_one_le hd)

theorem sum_log2_le {a : ℤ} {Y : ℕ} :
    (∑ d ∈ Finset.Icc 1 Y, Nat.log2 ((a ^ d - 1).natAbs)) ≤
      Y ^ 2 * (Nat.log2 (a.natAbs + 1) + 1) := by
  set C := Nat.log2 (a.natAbs + 1) + 1 with hC
  calc (∑ d ∈ Finset.Icc 1 Y, Nat.log2 ((a ^ d - 1).natAbs))
      ≤ ∑ d ∈ Finset.Icc 1 Y, d * C := by
        apply Finset.sum_le_sum
        intro d hd
        exact log2_natAbs_le (Finset.mem_Icc.mp hd).1
    _ ≤ ∑ _d ∈ Finset.Icc 1 Y, Y * C := by
        apply Finset.sum_le_sum
        intro d hd
        exact Nat.mul_le_mul_right C (Finset.mem_Icc.mp hd).2
    _ = Y * (Y * C) := by
        rw [Finset.sum_const, Nat.card_Icc]
        simp [smul_eq_mul]
    _ = Y ^ 2 * C := by ring

theorem order_mem_of_largeBad_branch {a : ℤ} {p ℓ : ℕ}
    (hℓ0 : 0 < ℓ) (hℓdvd : ℓ ∣ (p - 1) / 2) (htpos : 0 < (p - 1) / 2)
    (hpow : (a : ZMod p) ^ (((p - 1) / 2) / ℓ) = 1) :
    1 ≤ orderOf (a : ZMod p) ∧ orderOf (a : ZMod p) ≤ ((p - 1) / 2) / ℓ := by
  have hdvd : orderOf (a : ZMod p) ∣ ((p - 1) / 2) / ℓ :=
    orderOf_dvd_iff_pow_eq_one.mpr hpow
  have hqpos : 0 < ((p - 1) / 2) / ℓ :=
    Nat.div_pos (Nat.le_of_dvd htpos hℓdvd) hℓ0
  exact ⟨Nat.pos_of_dvd_of_pos hdvd hqpos, Nat.le_of_dvd hqpos hdvd⟩

example (p : ℕ) : (((4 : ℤ) : ZMod p)) = (4 : ZMod p) := by norm_num
```

> **Appendix integrity note.** The elision comment above appears **only** inside this
> report's `not_lemmaA_a1` excerpt — it is not in any Lean file.
> The scratch proof of `not_lemmaA_a1` (filter `={3}`, RHS `=0`) and of
> `not_lemmaA_a_neg1` (`orderOf_eq_prime` at 3,5; RHS `=1<2`) are complete in
> `phase42_scratch2.lean` and compiled exit 0 with standard axioms only. The lead
> should copy from that scratch file (or re-derive), never from this excerpt.
