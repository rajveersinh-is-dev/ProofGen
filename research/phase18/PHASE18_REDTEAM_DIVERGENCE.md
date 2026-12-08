# Phase 18 — Red-Team Divergence Audit of T1′–T3′ (Erdős 479)

**Role/scope.** S3 (Red-Team Referee), statement-level audit only. This file is the sole deliverable. **No Lean edits were made and no `lake build` was run**, per assignment; this is therefore not an AGENTS.md §3 verification sign-off for any Lean theorem. Existing Lean definitions/lemmas were inspected at source; their prior verification was not re-run. Python finite checks (exact `Fraction` arithmetic on modeled definitions) were used for sanity evidence and counterexamples to dropped-hypothesis variants; they are not Lean verification.

**Verdict meanings.** `CONFIRMED` = the statement *as written* is mathematically true over the stated definitions and the natural proof route is sound (the new lemma is not yet formalized). `FALSE`/`UNSUPPORTED` below are used for explicitly labelled *variants* obtained by dropping/changing a hypothesis, not for the as-written statements unless stated.

## Executive summary

Normalized ambient binders assumed (as in the brief): T1′ has fixed `{k p}`; T2′ fixed `{k B₀ X}`; T3′ fixed `{k B₀}`, with `hω` referring to that same `B₀` and all sums referring to that same `k`.

| # | Statement | Verdict | Load-bearing point |
|---|---|---|---|
| T1′ | `inv_totient_le_mainTermFour_of_omegaFour_pos` | **CONFIRMED** | `hp` ⇒ `ordFour p > 0` ⇒ `totient > 0` (real cast); `0 < omegaFour` in ℕ ⇒ `(1:ℝ) ≤ omegaFour`. Dropping `0 < omegaFour` is **FALSE** (realizable: `p=3, k=64`). |
| T2′ | `sum_inv_totient_le_mainFour_add_prefix` | **CONFIRMED** | Split must be exactly `p ≤ B₀` (prefix) vs `p > B₀` (tail); after cancelling the prefix `inv` sums the proof still needs `mainFour k B₀ ≥ 0` (already proved: `mainFour_nonneg`). |
| T3′ | `tendsto_mainFour_of_omegaFour_pos_eventually_of_tendsto_sum_inv` | **CONFIRMED** | Squeeze `mainFour k X ≥ sumInv X − C` only for `X ≥ B₀`, with `C = sumInv B₀` a fixed finite constant; `atTop` absorbs the initial segment. No monotonicity and no circularity needed. |

**Counts (as-written verdicts): 3 CONFIRMED, 0 SCOPE ERROR, 0 UNSUPPORTED, 0 FALSE, 0 CIRCULAR.**

**Top finding.** The only easy-to-miss formal step is in T2′: cancelling the identical prefix `∑_{p≤B₀} (totient)⁻¹` on both sides does **not** finish the proof — one still needs the prefix main term to be nonnegative (`mainFour_nonneg`, equivalently termwise `mainTermFour_nonneg`). Coupled with this is an exact off-by-one: the split predicate must be `(· ≤ B₀)`, matching the strict `p > B₀` in `hω`. Putting `p = B₀` in the tail makes the termwise subclaim false in a realizable case (`k=64, p=B₀=3`: `inv = 1`, `mainTerm = 0`), even though T2′ itself still holds there because that term belongs to the prefix on both sides. Secondary surprise (scope note, not an error): `hp` in T1′ and `B₀ ≤ X` in T2′ are not strictly necessary for *truth* under Lean's junk conventions / sum monotonicity (see §T1′/§T2′), but they are the clean hypotheses for the intended proof routes — keep them as written.

## Definitions/lemmas relied on (inspected at source)

- `admissibleFourPrimes k = {p | p.Prime ∧ 2 < p ∧ ¬(p:ℤ)∣k ∧ orderOf (k:ZMod p) = orderOf (4:ZMod p)}` — `Phase9PrimePairConstruction.lean:40-41`.
- `admLeFour`, `ordFour p = orderOf (4:ZMod p)`, `omegaFour`, `mainTermFour k p = (omegaFour k p:ℝ)/(Nat.totient (ordFour p):ℝ)`, `mainFour` — `Phase15HDBridge.lean:43-87`.
- `mem_admLeFour_iff : p ∈ admLeFour k X ↔ p ≤ X ∧ p ∈ admissibleFourPrimes k` — `Phase15HDBridge.lean:108-110`. This is the bridge the formalizer must use to extract admissibility from Finset membership.
- `admLeFour_mono (hXY : X ≤ Y) : admLeFour k X ⊆ admLeFour k Y` — `Phase15HDBridge.lean:112-116`.
- `ordFour_pos_of_mem_admFour (hp : p ∈ admissibleFourPrimes k) : 0 < ordFour p` — `Phase15HDBridge.lean:130-141`.
- `mainTermFour_nonneg : 0 ≤ mainTermFour k p` (unconditional) — `Phase15HDBridge.lean:411-414`; `mainFour_nonneg : 0 ≤ mainFour k X` — `Phase15HDBridge.lean:421-424`.
- `HDPrimeHalf k` is the conjunction of `Tendsto (mainFour k) atTop atTop` with an eventual error-half clause — `Phase15HDBridge.lean:104-106`. T3′ supplies only the first conjunct (see §T3′).
- The proved orthogonality bound `mainTermFour_sub_errFour_le` (`Phase15HDBridge.lean:194-324`) is **not needed** for T1′–T3′; these three are pure `omega ≥ 1` / finite-split / squeeze arguments. Citing it would be unnecessary, not circular.
- There is no pre-existing named `sumInvFour`-style definition in `Phase15HDBridge.lean`; the `∑ p ∈ admLeFour k X, ((Nat.totient (ordFour p):ℝ))⁻¹` in T2′/T3′ must be kept syntactically identical (or unfolded from any new auxiliary definition the lead introduces).

Below write `S(X) := ∑ p ∈ admLeFour k X, ((Nat.totient (ordFour p):ℝ))⁻¹` and `M(X) := mainFour k X`.

---

## T1′ — `inv_totient_le_mainTermFour_of_omegaFour_pos`

Proposed (normalized binders):

```lean
theorem inv_totient_le_mainTermFour_of_omegaFour_pos {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k) (hω : 0 < omegaFour k p) :
    ((Nat.totient (ordFour p) : ℝ))⁻¹ ≤ mainTermFour k p
```

**Verdict: CONFIRMED.**

### Proof check

From `hp`, `ordFour_pos_of_mem_admFour hp` gives `0 < ordFour p`, hence `Nat.totient_pos.mpr` gives `0 < Nat.totient (ordFour p)` in ℕ, hence `(0:ℝ) < (Nat.totient (ordFour p):ℝ)`. Put `t` for that cast and `ω` for `(omegaFour k p:ℝ)`. The hypothesis `0 < omegaFour k p` in ℕ gives `(1:ℝ) ≤ ω` by casting. Unfolding `mainTermFour`, the goal is `t⁻¹ ≤ ω / t`, i.e. `1/t ≤ ω/t`, which follows by dividing `1 ≤ ω` by the positive `t`. No other hypothesis (`k≠0`, `hN : 4^p−k≠0`, error/nu terms) is used or needed.

### Hidden hypotheses / junk analysis

- **Totient `= 0` junk is excluded by `hp` for the intended proof.** Outside admissibility `ordFour p` can be `0` (e.g. `p=2`: `(4:ZMod 2)=0`, no positive power is `1`, so `orderOf = 0`; then `Nat.totient 0 = 0`). For admissible `p`, `ordFour p > 0` and `totient > 0`, so `t⁻¹` is a genuine positive real, not Lean's `0⁻¹ = 0` convention.
- **Scope note (not an error): `hp` is not necessary for Lean-truth of the inequality.** The stronger variant `∀ k p, 0 < omegaFour k p → ((totient (ordFour p):ℝ))⁻¹ ≤ mainTermFour k p` is also true in Lean semantics, by cases on `(totient … : ℝ) = 0`: if zero, both sides are `0` (`0⁻¹=0`, `ω/0=0`); if nonzero, the cast is positive and the argument above applies. Recommendation: **keep `hp` as written**. It is the hypothesis actually available at every application site in T2′/T3′ (via `mem_admLeFour_iff`), it avoids a junk case split, and it keeps the statement in the intended non-degenerate regime. Do not advertise `hp` as "load-bearing for truth in Lean"; advertise it as load-bearing for the clean proof.
- **`0 < omegaFour` is essential.** Dropped variant is **FALSE**, realizably: `p=3, k=64`. Admissible (`3` prime `>2`, `3∤64`, `(64:ZMod 3)=1` and `(4:ZMod 3)=1`, both of order `1`), `ordFour 3 = 1`, `totient 1 = 1`, but `4^3−64=0` so `primeFactors 0 = ∅`, `omegaFour = 0`, `mainTermFour = 0`, while LHS `= 1`. So `1 ≤ 0` fails. (Also `k=10, p=3`: `4^3−10=54=2·3³`, no prime factor `>3`, same failure.) Python broad scan below found 46 admissible `omega=0` cases in range, every one violating the dropped variant since LHS `>0` and `mainTerm=0`.
- No `hN` subtlety: `omegaFour > 0` already implies the prime-factor set is nonempty; the `N=0` case is subsumed by `omega=0`.

### Python evidence

Modeled definitions exactly (`orderOf` mod prime, `primeFactors` with `primeFactors 0 = ∅`, filter `q>p ∧ q∤ord`, exact fractions): primes `p∈{3,5,7,11,13}`, `-120≤k≤300`: **562 admissible cases, ord/totient positive in all 562; 516 with `omega>0`, 0 failures of T1′; 46 with `omega=0`, all 46 failures of the dropped-`hω` variant.** Specifics `(p,k)=(3,64),(3,10),(3,−98)` all give `ord=1, totient=1, omega=0, inv=1, main=0`.

---

## T2′ — `sum_inv_totient_le_mainFour_add_prefix`

Proposed (normalized binders):

```lean
theorem sum_inv_totient_le_mainFour_add_prefix {k : ℤ} {B₀ X : ℕ}
    (hω : ∀ p > B₀, p ∈ admissibleFourPrimes k → 0 < omegaFour k p)
    (hBX : B₀ ≤ X) :
    (∑ p ∈ admLeFour k X, ((Nat.totient (ordFour p):ℝ))⁻¹)
      ≤ mainFour k X + ∑ p ∈ admLeFour k B₀, ((Nat.totient (ordFour p):ℝ))⁻¹
```

**Verdict: CONFIRMED.**

### Proof check (split, tail bound, prefix nonnegativity)

1. **Filter-split identity — confirmed.** For `B₀ ≤ X`,
   `admLeFour k B₀ = (admLeFour k X).filter (· ≤ B₀)`.
   Proof by `Finset.ext` + `mem_admLeFour_iff`: LHS membership is `p ≤ B₀ ∧ adm`; RHS membership is `(p ≤ X ∧ adm) ∧ p ≤ B₀`; these agree exactly because `p ≤ B₀` implies `p ≤ X` (using `B₀ ≤ X`). The predicate must be `(· ≤ B₀)` (non-strict), so the complementary tail is `¬(p ≤ B₀)`, i.e. `B₀ < p`, matching the strict `p > B₀` in `hω` on the nose.
2. **Sum split.** Apply the filter split (e.g. `Finset.sum_filter_add_sum_filter_not`, or `Finset.sum_sdiff` with `admLeFour_mono hBX`) to both `S(X)` and `M(X)` (unfolding `mainFour` for the latter):
   `S(X) = S(B₀) + S_tail`, `M(X) = M(B₀) + M_tail`, where the tail is over `{p ∈ admLeFour k X | B₀ < p}`.
3. **Tail termwise bound.** For `p` in the tail: `p ∈ admLeFour k X` gives admissibility via `(mem_admLeFour_iff.mp ·).2` (a formal step that must not be skipped — Finset membership in the Bool-filter does not definitionally wear the `Set` membership), and `B₀ < p`, so `hω` gives `0 < omegaFour k p`; T1′ gives `((totient (ordFour p):ℝ))⁻¹ ≤ mainTermFour k p`. Sum over the tail: `S_tail ≤ M_tail` (`Finset.sum_le_sum`).
4. **Prefix cancellation still needs nonnegativity — yes, `mainTermFour_nonneg` is needed.** After steps 1–3 the goal reduces (by `linarith` on finite reals) to `S(B₀) + S_tail ≤ M(B₀) + M_tail + S(B₀)`, which follows from `S_tail ≤ M_tail` **plus** `0 ≤ M(B₀)`. That last fact is the already-proved `mainFour_nonneg` at `B₀` (or, termwise on the prefix, `mainTermFour_nonneg` giving `inv ≤ mainTerm + inv` for each prefix `p`). Algebraically the step is essential: with abstract numbers `S(B₀)=10`, `M(B₀)=−5`, `S_tail=M_tail=1` one gets LHS `11` ≤ RHS `6`, false. Such a negative prefix main term is *not realizable* under the definitions (`omega/totient ≥ 0`, and `mainTermFour_nonneg` is unconditional in Lean, junk denominator included) — but the formal proof cannot omit the lemma invocation; `linarith` does not invent it. Note a naive `Finset.sum_le_sum` over all of `admLeFour k X` does not even type-align, because the RHS has an extra sum over the different index set `admLeFour k B₀`; the split in steps 1–2 is mandatory.
5. `mainTermFour_sub_errFour_le` is not used at any step.

### Edge cases

- **`B₀ = 0` — fine.** `admLeFour k 0 = ∅`: membership would give `p ≤ 0 ∧ adm`, i.e. `p=0` admissible, contradicting primality/`2<p`. Hence `S(0)=M(0)=0`, the statement becomes `S(X) ≤ M(X)`, and `hω` with `B₀=0` covers every admissible summand (admissible `p≥3>0`). The filter `(· ≤ 0)` over `admLeFour k X` is likewise empty. Python: `admLe(k,0)=[]`, `S(0)=M(0)=0` for sampled `k∈{64,10,2,−40}` (and the identity/`B₀=0` subsets below).
- **`B₀ = X` — fine, and it isolates step 4.** Tail is empty; the inequality is exactly `S ≤ M + S`, i.e. `0 ≤ M(B₀)`. If a formalizer's proof works for `B₀=X` without invoking nonnegativity somewhere, it is wrong.
- **Boundary `p = B₀` (the off-by-one trap).** `p=B₀` belongs to the prefix, where it appears identically (`inv`) on both sides and needs no `omega>0`. `hω` does not cover it (strict `>`), and `omegaFour k B₀` may be `0`. Realizable sharp instance: `k=64, B₀=X=3`: `admLeFour 64 3 = {3}`, `S(3)=1`, `M(3)=0`, `S(B₀)=S(3)=1`, so T2′ reads `1 ≤ 0+1` ✓, but the mistaken tail subclaim `inv ≤ mainTerm` at `p=3` is `1 ≤ 0` ✗. Correspondingly the wrong split predicate `(· < B₀)` gives `∅ ≠ {3} = admLeFour 64 3`. A `<B₀` split or non-strict tail is a genuine formalization error even though the correctly-split statement is true.
- **`X < B₀` (dropped `hBX`) — statement still true, proof route changes.** The filter identity then fails in general (prefix on the right of the identity would exceed the whole `admLeFour k X`), so steps 1–3 are invalid. But the inequality itself survives by the opposite argument: `admLeFour k X ⊆ admLeFour k B₀` with nonnegative `inv` terms gives `S(X) ≤ S(B₀) ≤ M(X)+S(B₀)` (using `mainFour_nonneg`). So `B₀ ≤ X` is **necessary for the split proof, not for truth** — same status as `hp` in T1′. Keep it as written (it is the intended regime and the T3′ application only needs `X ≥ B₀` eventually); if the lead ever wants the `∀ X B₀` strengthening, the proof must case-split on `le_total B₀ X` and add the monotonicity argument. Not a scope error.
- **Dropping `hω` — FALSE (finite, realizable).** `k=64, B₀=0, X=3`: `S(3)=1`, `M(3)=0`, `S(0)=0`, so T2′ would read `1 ≤ 0`. Here tail `p=3>0` is admissible with `omega=0`, exactly what `hω` excludes. (Python first hits in its scan: `(k,B₀,X)=(−32,0,3)` with `S=1,M=0,S(B₀)=0`; `−32` is admissible at `p=3` since `−32≡1 (mod 3)`, and `4³+32=96=2⁵·3` has no prime factor `>3`.)
- **Totient junk inside the sums — none.** Every summand ranges over `admLeFour`, hence over admissible `p`, for which `ordFour p>0` and `totient>0`; `(totient:ℝ)⁻¹` is a genuine positive real throughout T2′/T3′. Junk values at non-admissible `p` never enter either sum, and the prefix sum is over the same admissible-only Finset. No extra hypothesis about `k` (e.g. `k∉{−1,0,1}`, infinitude of admissibles) is needed; if `admLeFour` is empty both sides are `0`-friendly and the argument is vacuous.

### Python evidence

Modeled exact fractions, `k∈[−40,120]` (161 values), all `0≤B₀,X≤17` (233 admissible `(k,p)` pairs with `p≤17`):

- Filter-split identity for `B₀≤X`: **27,531 checks, 0 failures**. For `B₀>X` the identity fails in **10,870 / 24,633** pairs (it holds only accidentally when no admissible prime lies in `(X,B₀]`), confirming `hBX` is needed for the split route.
- T2′ under the finite-window analogue of `hω` (all tail `B₀<p≤X` admissible have `omega>0`; the global `hω` beyond `X` is irrelevant to a single finite instance): **26,360 cases, 0 failures**, including **2,525 cases with `B₀=0`** and **2,898 cases with `B₀=X`**.
- T2′ with no `hω` restriction: **1,169 failures / 27,531** instances (overlapping instances, all driven by an `omega=0` admissible tail prime), first example `(k,B₀,X)=(−32,0,3)`.

---

## T3′ — `tendsto_mainFour_of_omegaFour_pos_eventually_of_tendsto_sum_inv`

Proposed (normalized binders; `C` below is only a name for the fixed prefix sum):

```lean
theorem tendsto_mainFour_of_omegaFour_pos_eventually_of_tendsto_sum_inv {k : ℤ} {B₀ : ℕ}
    (hω : ∀ p > B₀, p ∈ admissibleFourPrimes k → 0 < omegaFour k p)
    (hS : Filter.Tendsto (fun X => ∑ p ∈ admLeFour k X, ((Nat.totient (ordFour p):ℝ))⁻¹)
            Filter.atTop Filter.atTop) :
    Filter.Tendsto (mainFour k) Filter.atTop Filter.atTop
```

**Verdict: CONFIRMED.**

### Proof check (squeeze with a fixed constant)

Let `C := S(B₀)`, a fixed finite real (a Finset sum at the fixed `B₀`; finiteness is automatic, no matter how large `B₀` is). For every `X ≥ B₀`, T2′ (same `k, B₀`, given `hω`) says `S(X) ≤ M(X) + C`, i.e. `M(X) ≥ S(X) − C`. Now let `b:ℝ` be arbitrary. From `hS`, eventually `S(X) ≥ b + C` (e.g. via `Tendsto.eventually_ge_atTop`); intersect with the eventually-true `X ≥ B₀`; then `M(X) ≥ b`. Hence `M → atTop` by the `atTop` characterization (`∀ b, ∀ᶠ X, b ≤ M(X)`). That is the whole proof: T2′ pointwise on `X ≥ B₀` plus the assumed divergence of `S`. No monotonicity of `S` or `M` is needed (both are in fact monotone, but proving that would add `inv`-nonnegativity/subset-sum steps for nothing), and no limit-of-a-constant lemma is needed beyond absorbing `C` into the bound `b+C`.

### Prefix-constant identification and quantifier/order audit

- **Prefix constant — correct as stated, with one care point.** `C = S(B₀)` does not depend on `X`; in the T2′ conclusion it is already evaluated at `B₀`, so the T3′ proof needs **no** rewriting of `S(B₀)` into "the part of `S(X)` below `B₀`". If a formalizer does rewrite via the filter identity, it is valid only for the given `X ≥ B₀` — for `X < B₀` the identity `admLeFour k B₀ = (admLeFour k X).filter (·≤B₀)` is false in general (Python: fails in 10,870 finite pairs with `B₀>X`). This is harmless for `Tendsto`, because only the eventual statement `∀ᶠ X in atTop, …` is used and `X ≥ B₀` is eventually true; the initial segment `X<B₀` is invisible to `atTop`. But the formalizer must apply T2′ only under its `B₀ ≤ X` hypothesis — i.e. inside the eventually/intersection step — not "for all X".
- **Binder order/scope — no error as normalized, brittle if re-bound.** `k` and `B₀` must be fixed outer parameters, shared by `hω`, by the `∑ p ∈ admLeFour k X` lambda (same `k`; its bound `X` is a dummy distinct from any ambient variable), and by `mainFour k`. If `B₀` were re-quantified *inside* (e.g. `∃ B₀` after the `Tendsto` hypothesis, or chosen depending on `X`/the bound `b`), then `C` would no longer be a constant and the squeeze collapses. As transcribed in the brief ("`hω` as above → `Tendsto …` → `Tendsto …`" with ambient `k, B₀`) there is no scope error; the Lean statement must make `{k : ℤ} {B₀ : ℕ}` explicit outer binders.
- **Filter types match.** `mainFour k : ℕ → ℝ` (definition at `Phase15HDBridge.lean:86-87`) and the lambda in `hS` has domain `ℕ` (forced by `admLeFour k X`), codomain `ℝ`; both `atTop`s are atTop on `ℕ` mapping to atTop on `ℝ`. (In the file's style these are `Filter.Tendsto`/`Filter.atTop`; whether `Tendsto`/`atTop` unqualified elaborates depends only on `open Filter` in the lead's module — notation, not scope.)
- **`B₀ = 0` edge — fine, and simplest.** `C = S(0) = 0` (empty Finset, §T2′), T2′ gives `M(X) ≥ S(X)` for all `X ≥ 0`, squeeze with no constant. No special junk: `p=0` is never admissible/summed.
- **No hidden extra hypotheses.** No infinitude/nonemptiness of `admissibleFourPrimes k`, no `k∉{−1,0,1}`, no `hN`. If admissibles are finite/empty for some `k`, then `S` is eventually constant and `hS` is simply false — the implication is then vacuous, while the squeeze proof from `hS` remains valid as a proof of the implication. `B₀` may be arbitrarily large; `C` grows but stays fixed, which divergence ignores.

### Circularity / downstream scope

- **Not circular.** The chain is T3′ ⇐ T2′ ⇐ T1′ ⇐ definitions + `ordFour_pos_of_mem_admFour` only. The divergence of `S` is an explicit hypothesis (`hS`), not derived from the conclusion. The tempting reverse route — prove `hS` from divergence of `M` — would be **UNSUPPORTED**: `mainTerm = omega · inv` with `omega ≥ 1` gives `M ≥ S` on the tail, but no upper bound on `omega`, so `M→∞` does not imply `S→∞` (e.g. abstractly `omega` large, `inv` summable). The stated direction (divergent `S` + `omega≥1` eventually ⇒ divergent `M`) is the correct, provable one.
- **Downstream warning (not a flaw in T3′):** the conclusion is exactly the first conjunct of `HDPrimeHalf k` (`Phase15HDBridge.lean:105`). T3′ does **not** provide the eventual `errSumFour ≤ (1/2)·mainFour` clause (`:106`); packaging `HDPrimeHalf` from T3′ still requires a separate error estimate. Nothing in T3′ smuggles that in.

### Dropping `hω` in T3′ — UNSUPPORTED as an implication schema

Keeping only the numerical relations `inv = 1/totient`, `mainTerm = omega/totient` that the proof uses, the dropped-`hω` variant is refuted by an abstract countermodel: terms with `totient=1, omega=0` give `inv=1, mainTerm=0`, so after `N` terms `S=N → ∞` while `M=0` does not diverge (Python illustration: `N=10,100,1000 ↦ (S,M)=(N,0)`). Hence no proof from those relations can omit `hω`; it must stay. Precision note: this abstract pattern is **not** claimed to be realized by `omegaFour k p` for a fixed concrete `k` with infinitely many admissible `omega=0` primes (that realizability is a separate, possibly open, question) — so the dropped variant is labelled UNSUPPORTED (unprovable from the stated route / false as a pure numerical implication), not FALSE about the concrete sequence. The finite analogue (dropping `hω` in T2′) *is* concretely FALSE per §T2′.

### Python evidence

Finite checks cannot test `Tendsto` directly; they test the pointwise squeeze that drives it. On the §T2′ finite window (`k∈[−40,120]`, `0≤B₀≤X≤17`, window-`hω`): **`M(X) ≥ S(X) − S(B₀)` held in all 26,360 cases, 0 failures** (this is the T2′ inequality rearranged, so it is the same finite evidence, stated in squeeze form). The asymptotic step `S(X)−C → ∞` from `S(X)→∞` is elementary filter arithmetic, not a finite check.

---

## Consolidated finite-check counts

All Python checks modeled the Lean definitions directly (multiplicative orders mod prime `p`, `Nat.primeFactors` with `primeFactors 0 = ∅`, the `q>p ∧ q∤ordFour p` filter, exact `Fraction` sums). No Lean code was run.

| Check | Range/model | Result |
|---|---|---|
| T1′ (`omega>0`) | `p∈{3,5,7,11,13}`, `k∈[−120,300]`, admissible | 562 cases (all `ord,totient>0`); 516 with `omega>0`, **0 failures** |
| T1′ dropped-`omega>0` variant | same range | 46 admissible `omega=0` cases, **all violate** the inequality (LHS `>0`, `mainTerm=0`); canonical `(p,k)=(3,64)` |
| Filter-split identity, `B₀≤X` | `k∈[−40,120]`, `0≤B₀,X≤17` (233 adm. pairs) | **27,531 checks, 0 failures** |
| Filter-split identity, `B₀>X` | same | identity **fails 10,870 / 24,633** pairs |
| T2′ under window-`hω` | same, `B₀≤X` | **26,360 cases, 0 failures** (subsets: `B₀=0`: 2,525; `B₀=X`: 2,898) |
| T2′ with no `hω` restriction | same, `B₀≤X` | **1,169 failures / 27,531**; first `(k,B₀,X)=(−32,0,3)` |
| T3′ finite squeeze `M ≥ S−S(B₀)` | same window-`hω` cases | **26,360 checks, 0 failures** (rearranged T2′) |
| Boundary/off-by-one | `k=64, B₀=X=3` | `admLe={3}`, `S=1, M=0, S(B₀)=1`: T2′ `1≤1` ✓; tail subclaim at `p=B₀`: `1≤0` ✗; filter `(·<3)` gives `∅≠{3}` |
| Junk `totient=0` convention | `omega∈{1,2,5}` | Lean `0⁻¹=0`, `omega/0=0`: LHS `=` RHS `=0` (illustrates T1′ strengthening; the §T1′ case argument is the proof) |
| T3′ dropped-`hω` abstract schema | `totient=1, omega=0` terms | `N=1000`: `S=1000`, `M=0` (schema countermodel only; no concrete realization claimed) |

## Bottom line for the lead

Formalize T1′–T3′ as written, with these fixings:

1. **Binders:** make `{k p}` (T1′), `{k B₀ X}` (T2′), `{k B₀}` (T3′) explicit and shared; in T3′ the `B₀` of `hω`, the prefix constant `C=S(B₀)`, and T2′'s `B₀` must be one fixed parameter.
2. **T1′:** `hp → ordFour_pos_of_mem_admFour → Nat.totient_pos` (cast to ℝ `>0`), plus cast of `0 < omegaFour` to `(1:ℝ) ≤ omegaFour`; divide. Keep `hp` (it is proof-route-necessary and available at all uses, even though a junk-case strengthening is also true in Lean).
3. **T2′:** extract admissibility via `mem_admLeFour_iff`; split with predicate `(· ≤ B₀)` exactly (tail `¬≤` ⟺ `B₀ < p`); prove the tail bound by T1′ + `hω`; **finish with `mainFour_nonneg` at `B₀`** (or termwise `mainTermFour_nonneg` on the prefix) — cancelling the prefix `inv` sums alone is insufficient. Keep `hBX : B₀ ≤ X` for this proof (the `X<B₀` case is true by a separate monotonicity argument if ever wanted).
4. **T3′:** set `C := S(B₀)`; apply T2′ only eventually (`X ≥ B₀`); squeeze via the assumed divergence of `S` at bound `b+C`. No monotonicity lemmas, no rewriting `S(B₀)` as a moving prefix, and do not claim the `errSumFour ≤ (1/2)·mainFour` half of `HDPrimeHalf`.
5. **Not needed / not to be cited:** `mainTermFour_sub_errFour_le` and the orthogonality machinery are irrelevant to T1′–T3′. Keep `hω` everywhere — dropping it is FALSE for T1′/T2′ (concrete `k=64,p=3`) and UNSUPPORTED for T3′.

No statement as written is false, circular, or mis-scoped. The false nearby variants are T1′/T2′ without `omega>0`/`hω` (realizable counterexamples above) and the `p=B₀`-in-tail off-by-one subclaim; the two hypotheses that look essential but are only proof-route-essential are `hp` (T1′) and `B₀ ≤ X` (T2′), each flagged with its strengthening argument above so the lead does not "simplify" them away inadvertently.
