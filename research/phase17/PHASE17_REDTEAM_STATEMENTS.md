# Phase 17 — Red-Team Audit of Proposed T1–T4 Statements (Erdős 479)

**Role/scope.** S3 (Red-Team Referee), statement-level audit only. This file is the sole deliverable. **No Lean edits were made and no `lake build` was run**, per assignment. Existing Lean definitions/lemmas were inspected at source; their prior verification was not re-run. Python finite checks were used for sanity searches and counterexamples to dropped-hypothesis variants; they are not Lean verification.

**Verdict meanings.** `CONFIRMED` = the statement *as written* is mathematically true and the cited proof route is sound (the new lemma is not yet formalized). `FALSE`/`SCOPE ERROR` below are used for explicitly labelled *variants* obtained by dropping/changing a hypothesis, not for the as-written statements unless stated.

## Executive summary

| # | Statement | Verdict | Load-bearing point |
|---|---|---|---|
| T1 | `not_dvd_ordFour_of_gt` | **CONFIRMED** | Admissibility gives prime `p>2`; hence `ordFour p ∣ (p-1)/2` with positive RHS. No primality of `q` is needed. |
| T2 | `omegaFour_eq_zero_iff_smooth` | **CONFIRMED as stated** | `hp` **and** `hN : (4:ℤ)^p - k ≠ 0` are both load-bearing. Dropping `hN` makes it **FALSE** (realizable: `p=3, k=64`). |
| T3 | `mainTermFour_le_errFour_of_nuFour_eq_zero` | **CONFIRMED** | Immediate from proved `mainTermFour_sub_errFour_le` + `nuFour=0`. No `hN` needed. |
| T4 | `bounded_mainFour_of_bounded_hits` | **CONFIRMED** | Correct constant is `C = 2 * nuSumFour k B₀`, not `nuSumFour k B₀`. Threshold `max B₀ X₀` is sound. |

**Counts (as-written verdicts): 4 CONFIRMED, 0 SCOPE ERROR, 0 UNSUPPORTED, 0 FALSE, 0 CIRCULAR.**

**Top finding.** T2's `hN` is not junk bookkeeping: `4^p = k` occurs under admissibility (e.g. `p=3, k=64=4^3`), where `omegaFour=0` because `primeFactors 0 = ∅`, while the smoothness RHS is false (every prime `>p` divides `0`). Dropping `hN` therefore falsifies T2. A second formalization trap, almost as sharp: in T4 the witness must be `2 * nuSumFour k B₀`; `C := nuSumFour k B₀` is refuted by the sharp arithmetic witness `S=3, main=6, err=3` below.

## Definitions/lemmas relied on (inspected at source)

- `admissibleFourPrimes k = {p | p.Prime ∧ 2 < p ∧ ¬(p:ℤ)∣k ∧ orderOf (k:ZMod p) = orderOf (4:ZMod p)}` — `Phase9PrimePairConstruction.lean:40-41`.
- `ordFour p := orderOf (4:ZMod p)`, `bigPrimeDivsFour`, `omegaFour`, `nuFour`, `mainTermFour`, `errFour`, `mainFour`, `errSumFour`, `nuSumFour` — `Phase15HDBridge.lean:48-95`.
- `orderOf_four_dvd_half : p.Prime → p ≠ 2 → orderOf (4:ZMod p) ∣ (p-1)/2` — `Phase12SupplyEquivalence.lean:42-54`.
- `mem_bigPrimeDivsFour_iff (hN : (4:ℤ)^p - k ≠ 0)` — `Phase15HDBridge.lean:149-159`. Note it already carries `hN`; this is necessary, see T2.
- `mainTermFour_sub_errFour_le (hp : p ∈ admissibleFourPrimes k) : mainTermFour k p - errFour k p ≤ (nuFour k p : ℝ)` — `Phase15HDBridge.lean:194-324` (taken as already proved per brief).
- `nuSumFour_eq_of_forall_zero_gt : (∀ p > B₀, p ∈ admissibleFourPrimes k → nuFour k p = 0) → ∀ X ≥ B₀, nuSumFour k X = nuSumFour k B₀` — `Phase15HDBridge.lean:340-352`.
- `errFour_nonneg` — `Phase15HDBridge.lean:407-409`.

---

## T1 — `not_dvd_ordFour_of_gt`

Proposed (normalized binders):

```lean
theorem not_dvd_ordFour_of_gt {k : ℤ} {p q : ℕ}
    (hp : p ∈ admissibleFourPrimes k) (h : p < q) : ¬ q ∣ ordFour p
```

**Verdict: CONFIRMED.** In fact stronger than a prime-divisor version: no assumption `q.Prime`, `q ∣ 4^p-k`, or `k≠0` is needed.

### Proof check

From `hp` unfold to get `p.Prime` and `2 < p`; hence `p ≠ 2` and `p ≥ 3`. Then `orderOf_four_dvd_half` gives `ordFour p ∣ (p-1)/2`. If `q ∣ ordFour p` and `p < q`, transitivity gives `q ∣ (p-1)/2`. Since `p ≥ 3`, `(p-1)/2 ≥ 1 > 0` (minimum at `p=3`, value `1`), so `Nat.le_of_dvd` yields `q ≤ (p-1)/2 < p < q`, contradiction.

Hidden steps a formalizer must not skip: (i) extract `p ≠ 2` from `2 < p` (the cited lemma requires it); (ii) positivity of `(p-1)/2` for `Nat.le_of_dvd` (or `ordFour_pos_of_mem_admFour` + divisibility chain). Both are supplied by admissibility.

### Edge cases

- **`p=3`, `ordFour=1`:** works. `(3-1)/2=1`, `ordFour 3 = orderOf (1 : ZMod 3) = 1`, and `q>3` cannot divide `1`. The filter condition `¬q∣ordFour p` in `bigPrimeDivsFour` is redundant here (as for all admissible `p`, `q>p`).
- **`q=2`:** vacuous under the hypotheses: admissible `p>2` contradicts `p<2`. No special case needed; conversely T1 must never be invoked for `q ≤ p` divisors.
- **`(p-1)/2 = 0`:** only for `p≤2` (natural division). Excluded by `2<p`. This is exactly where a proof using `le_of_dvd` would break without admissibility.
- **`ordFour p = 0` junk:** impossible under admissibility (`ordFour_pos_of_mem_admFour`, and `ordFour p ∣ (p-1)/2` with positive RHS plus `4≠0` in `ZMod p`). Outside admissibility the statement is false: model example `p=2`: `(4:ZMod 2)=0`, no positive power equals `1`, so Lean's `orderOf` is `0`; then `q=3>p` and `3∣0`, refuting the conclusion. So `hp` is load-bearing, not decorative.
- **`k` a power of 4:** irrelevant beyond admissibility (and `k=4^p` with that same `p` can be admissible, see T2; T1 still holds).

### Python evidence

Modelled `ordFour` for odd primes `p≤500` (94 primes): `ord>0` and `ord∣(p-1)/2` in all cases; checked all `(p,q)` with `p<q≤1000`: **72,466 pairs, 0 failures**. Dropped-hypothesis junk check: `p=2` gives ord-model `0`, `(p-1)//2=0`, and `3∣0` — a counterexample to T1 without admissibility/positivity.

### Intended-meaning match

Matches intent and is usable to delete the `¬q∣ordFour p` filter condition for admissible `p` and `q>p`. No scope error; the missing `q.Prime` hypothesis is a (true) strengthening, not a gap.

---

## T2 — `omegaFour_eq_zero_iff_smooth`

Proposed (normalized; `q : ℕ` inside the RHS):

```lean
theorem omegaFour_eq_zero_iff_smooth {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k) (hN : (4:ℤ)^p - k ≠ 0) :
    omegaFour k p = 0 ↔ ∀ q : ℕ, q.Prime → (q:ℤ) ∣ (4:ℤ)^p - k → q ≤ p
```

**Verdict: CONFIRMED as stated (with `hp` and `hN`). FALSE if `hN` is dropped.**

### Proof check, direction by direction

Let `N = (4:ℤ)^p - k`, `d = ordFour p`.

- **Forward (`omega=0 → smooth`), needs `hN` and T1.** Suppose prime `q ∣ N` with `q > p` (otherwise done). Since `N≠0` (uses `hN`), `q ∈ (|N|).primeFactors`; by T1, `¬ q∣d`; hence `q ∈ bigPrimeDivsFour k p` by the existing `mem_bigPrimeDivsFour_iff` (which itself requires `hN`), so `omega ≥ 1`, contradiction. Without T1/`hp` this step fails: a prime divisor `q>p` with `q∣d` would be filtered out of `bigPrimeDivsFour` and invisible to `omega`.
- **Reverse (`smooth → omega=0`), does not semantically need `hN`.** If `q ∈ bigPrimeDivsFour k p`, then directly from the filter/`Nat.mem_primeFactors` definition `q` is prime and `(q:ℤ)∣N` with `p<q`, contradicting smoothness. Membership in `primeFactors` already carries `|N|≠0` for that element, so no global `hN` is needed for this implication. (If the formalizer proves it via the packaged `mem_bigPrimeDivsFour_iff`, they will invoke the global `hN` anyway — harmless since it is in the statement — but it is not mathematically required for this direction.)

So: the iff needs `hN` because of the forward direction; the reverse direction alone does not.

### Counterexample to dropping `hN` (realizable, not junk)

Take `p=3`, `k=64=4^3`.

- Admissible: `3` prime, `2<3`, `3∤64`; `(64:ZMod 3)=1` and `(4:ZMod 3)=1`, both order `1`.
- `N = 4^3-64 = 0`, so `primeFactors 0 = ∅`, `bigPrimeDivsFour = ∅`, `omegaFour = 0` (LHS true).
- RHS false: prime `q=5` satisfies `(5:ℤ)∣0` but `5≤3` is false.

Hence LHS↛RHS; the equivalence fails. The failing direction is forward (`omega=0 → smooth`); the reverse implication is vacuously true here because its antecedent (smoothness) is false. Python confirms the same phenomenon for every odd prime `p≤31` with `k=4^p`: admissible, `omega=0`, smooth `False`. Mechanism: `4^p≡4 (mod p)` (Fermat), so `orderOf(k mod p)=orderOf(4 mod p)`, and `p∤4^p` for odd `p`.

### Edge cases

- **`|N|=1`:** both sides true; no problem. `hN` holds (`±1≠0`), `primeFactors = ∅` so `omega=0`, and no prime divides `±1`, so smoothness is vacuous. Concrete admissible instance found by search: `p=11`, `k=4^11-1=4194303`, `N=1` (`ordFour 11=5`; `k≡3 (mod 11)` also has order `5`; `11∤k`).
- **`p=3`, `ordFour=1`:** `¬q∣1` is automatic for `q>3`; equivalence reduces to “no prime factor `>3`”, correct.
- **`q=2`:** RHS includes `2∣N ⇒ 2≤p`, automatic since admissible `p>2`. In the forward proof `q>p≥3` excludes `2` automatically. No need for the divisor-dichotomy lemma (which excludes `q=2`) here.
- **`ordFour=0` junk:** excluded by `hp`. Without it the filter `¬q∣0` removes everything (every `q∣0`), making `omega=0` uninformative while smoothness can fail — another reason `hp`/T1 is load-bearing.
- **“Smooth” ≠ bounded:** `omega=0` only says all prime factors are `≤p`; e.g. `N=162=2·3²` (`p=3,k=-98`) has `omega=0` and is smooth but `|N|>1`. Do not downstream-read T2 as `|N|=1` or a size bound. (This is a naming/usage warning, not a flaw in the stated iff.)

### Python evidence

Broad finite check, modeled directly from the Lean definitions (`primeFactors`, filter `p<q ∧ ¬q∣ord`, admissibility via multiplicative orders): primes `p∈{3,5,7,11,13}`, `-120≤k≤300`: **562 admissible cases, 561 with `N≠0`, 0 equivalence failures**; among the `N≠0` cases, 45 have `omega=0` and exactly those 45 are smooth. The single remaining admissible case in the range is `(p,k)=(3,64)`, the `N=0` counterexample above. `|N|=1` admissible search (`k=4^p±1`, `p≤101` prime): 13 hits, first at `p=11`.

---

## T3 — `mainTermFour_le_errFour_of_nuFour_eq_zero`

Proposed:

```lean
theorem mainTermFour_le_errFour_of_nuFour_eq_zero {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k) (hν : nuFour k p = 0) :
    mainTermFour k p ≤ errFour k p
```

**Verdict: CONFIRMED.** This is a one-line corollary of the already-proved per-prime bound: `mainTermFour_sub_errFour_le hp` gives `mainTermFour k p - errFour k p ≤ (nuFour k p : ℝ) = 0` (cast of `hν`), then `linarith`. No new analysis and no circularity.

### Edge cases / hidden hypotheses

- **No `hN` needed.** If `N=0`: `bigPrimeDivsFour=∅`, `omega=nu=0`, `mainTerm=0/φ(d)=0` (`φ(d)>0` under admissibility), and `err≥0` (`errFour_nonneg`), so `0≤err` holds; the corollary proof above also covers it without case-splitting. `|N|=1` is identical (`omega=nu=0`).
- **`p=3` (`ord=1`) / `p=5` (`ord=2`):** then `φ(ord)=1`, the character sum has only the principal character, `errFour=0`, and `nuFour=omegaFour` (for `ord=1` the hit congruence mod `1` is automatic; for `ord=2` every `q>p≥3` is odd, i.e. `≡1≡a (mod 2)`). T3 becomes `omega≤0`, equivalent to `nu=0` — correct, and the general corollary already proves it uniformly. Python check in exactly these `err=0` cases: `p=3`: 234 admissible `k∈[-200,500]`, `p=5`: 140; **0 failures** of `nu=omega` / `nu=0⇒omega=0`.
- **`ordFour=0` junk / `φ(0)=0`:** excluded by `hp` (which inside the cited lemma yields `ord>0`, `φ(ord)>0`). Outside admissibility Lean's `x/0=0`, `0⁻¹=0` conventions make both terms `0`, but the statement rightly does not rely on that.
- **`q=2`:** irrelevant (no divisor quantification in T3).

### Scope note

Python did not model general `errFour` character sums; that is unnecessary here because the implication is deduced deductively from the stated/proved Lean lemma. The finite `ord∈{1,2}` checks above are the numerically sensitive cases (where `err=0` forces `main=0`).

---

## T4 — `bounded_mainFour_of_bounded_hits`

Proposed (binders/type must be made explicit):

```lean
theorem bounded_mainFour_of_bounded_hits {k : ℤ} {B₀ X₀ : ℕ}
    (hν : ∀ p > B₀, p ∈ admissibleFourPrimes k → nuFour k p = 0)
    (herr : ∀ X ≥ X₀, errSumFour k X ≤ (1/2) * mainFour k X) :
    ∃ C : ℝ, ∀ X ≥ max B₀ X₀, mainFour k X ≤ C
```

**Verdict: CONFIRMED**, with witness `C := 2 * nuSumFour k B₀` (see constant warning below).

### Proof check (threshold and constant logic)

For any `X ≥ B₀`:

1. Summed per-prime bound (existing `mainFour_sub_errSumFour_le_nuSumFour` via `hdPerPrimeBound_all`, or summed directly): `mainFour k X - errSumFour k X ≤ nuSumFour k X`.
2. Constancy (existing `nuSumFour_eq_of_forall_zero_gt`, whose hypothesis is exactly `hν` with strict `p>B₀`): `nuSumFour k X = nuSumFour k B₀ =: S`.
   Hence `mainFour k X ≤ errSumFour k X + S`. This is the brief's “`mainFour ≤ errSum + nuSumFour B₀`”.
3. For `X ≥ max B₀ X₀` also `X≥X₀`, so `herr` gives `errSumFour k X ≤ (1/2)·mainFour k X`. Therefore
   `main ≤ (1/2)·main + S`, i.e. `(1/2)·main ≤ S`, i.e. `main ≤ 2S`.
   Pure linear arithmetic (`linarith`); no nonnegativity/division-by-main step is needed. `C=2S` is independent of `X` (depends only on `k,B₀`), as required for `∃C, ∀X≥…`.

Alternative split-sum route (also sound): prefix `p≤B₀` uses the original bound `mainTerm-err≤nu`; tail `B₀<p≤X` uses T3 (`nu=0 ⇒ mainTerm≤err`). **Warning:** T3 must not be applied to the prefix `p≤B₀`, where `nu` need not vanish; the brief's shorthand “via T3 summed” is only sound with this split (or via steps 1–2 above, which avoid T3 entirely). An off-by-one split at `<B₀` vs `≤B₀` would also be wrong: `admLeFour k B₀` includes `p=B₀`, matching `nuSumFour k B₀`, and the tail is exactly `p>B₀`.

### Constant sharpness — `C=S` would be FALSE

`C := nuSumFour k B₀` (without the factor 2) does **not** follow: abstract sharp witness at the level of the two inequalities used, `S=3`, `main=6`, `errSum=3`: `main-errSum=3≤S` ✓, `errSum=3≤(1/2)·6` ✓, but `main=6≰S=3`. With `C=2S=6` it holds with equality. Generally a ratio `err≤ε·main` (`ε<1`) forces `C=S/(1-ε)`; `ε=1/2` gives `2S`. The statement only asserts `∃C`, so it is true — but the formalizer must supply the factor `2`. Also annotate `C : ℝ` (as written `∃C` will elaborate to `ℝ` from comparison with `mainFour`, but explicit annotation avoids a `ℕ`-cast detour).

### Edge cases / scope

- **`S=0`:** conclusion forces `mainFour k X ≤ 0` (hence `=0`, terms being nonnegative) for `X≥max B₀ X₀`. Correct: if all hits vanish and `err≤half·main`, the summed bound gives `main≤err≤main/2`.
- **Threshold `max B₀ X₀` is sufficient, not claimed minimal.** Constancy needs `X≥B₀`; the half-bound needs `X≥X₀`. (For `X≥X₀` but `X<B₀` one could still bound via monotonicity `nuSumFour k X ≤ S`, but that is not asserted and not needed.)
- **No divergence hypothesis — and no circularity.** T4 does not assume or prove `mainFour→∞`. It is the contrapositive core of the HD bridge: to recover unbounded hits later one must additionally supply unboundedness of `mainFour` (e.g. `Tendsto … atTop`) and derive a contradiction from T4's bound at large `X`. T4 alone does not yield `ReciprocalFourPrimeSupply`. Used that way there is no circularity: `herr` and `hν` are explicit hypotheses, `C` is explicit.
- **Junk admissibility:** sums range over `admLeFour` only, so non-admissible/`ord=0` junk never enters. `k` a power of 4 / `N=0` at isolated `p` contributes `mainTerm=err=nu=0`; no effect.
- Binders: as transcribed in the brief, `B₀, X₀, k` are free; the Lean statement must bind them (`{k B₀ X₀}` or explicit). With that standard fixing, there is no scope error.

### Python evidence

Finite-window sanity (modelled `nuFour`/`nuSumFour` from definitions, admissible primes `≤19`): in all **590** `(k,B₀)` cases where the vanishing premise held inside the window, `nuSumFour` was constant from `B₀` to `19` (**4,732 checks, 0 failures**) — sanity only; the proof is the existing `Finset.sum_subset` lemma. Algebra: 200,000 random integer triples satisfying `M-E≤S ∧ E≤M/2` all satisfied `M≤2S` (0 failures), and the `S=3,M=6,E=3` witness above refutes `C=S`.

---

## Consolidated finite-check counts

| Check | Range/model | Result |
|---|---|---|
| T1 divisor bound | odd primes `p≤500` (94), all `p<q≤1000` | 72,466 pairs, 0 failures; `p=3→ord=1` |
| T2 equivalence (`hN` present) | `p∈{3,5,7,11,13}`, `-120≤k≤300`, admissible | 562 cases (561 with `N≠0`), 0 failures; 45 `omega=0`⇔smooth |
| T2 dropped-`hN` variant | `k=4^p`, odd primes `p≤31` | 10/10 admissible with `omega=0`, smooth false ⇒ iff **false** without `hN` |
| T2 `\|N\|=1` admissible search | `k=4^p±1`, primes `p≤101` | 13 hits (first `p=11`); both sides true |
| T3 `err=0` cases (`ord=1,2`) | `p=3` (234 k's), `p=5` (140 k's) in `[-200,500]` | 0 failures of `nu=omega`, `nu=0⇒omega=0` |
| T4 constancy (finite window) | primes `≤19`, `k∈[-30,80]` | 590 premise cases, 4,732 checks, 0 failures |
| T4 algebra | 200,000 random integer triples | 0 failures for `M≤2S`; `C=S` refuted by `(3,6,3)` |

## Bottom line for the lead

Formalize T1–T4 as written, with these non-negotiable fixings:

1. **T2:** keep `hp` and `hN`. Cite `mem_bigPrimeDivsFour_iff` (needs `hN`) + T1 for the forward direction; the reverse direction does not need `hN` mathematically. Never drop `hN` on the grounds that `4^p=k` “won't happen” — it does, admissibly.
2. **T4:** use `C := 2 * nuSumFour k B₀ : ℝ`, threshold `max B₀ X₀`, and either the global summed bound + `nuSumFour_eq_of_forall_zero_gt`, or a `≤B₀`/`>B₀` split (original bound on the prefix, T3 only on the tail).
3. **T1/T3:** no extra hypotheses needed beyond admissibility (T1 needs no primality of `q`; T3 needs no `hN`).

No statement as written is false, circular, or mis-scoped; the two false nearby variants are T2-without-`hN` and T4-with-`C=nuSumFour k B₀`, both refuted above.
