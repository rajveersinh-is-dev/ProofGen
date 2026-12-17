# Phase 36 — Composite Supply Red Team (S3)

**Scope.** Audit of the planned composite-supply formalization (base 4, even `k`):

- `compHitDivsFour k p` — filter of `((4:ℤ)^p − k).natAbs.divisors` by
  (`1 < M ∧ Odd M ∧ Squarefree M ∧ Nat.Coprime p M ∧ (∀r, r.Prime → r∣M → r−1∣M−1) ∧ M ≡ discLogFour k p [MOD ordFour p]`),
  with `Classical` decidability;
- `mem_A_of_compHit` — via `carmichael_divisor_mem_A` (Phase 13) with
  `a := discLogFour k p`, `discLogFour_spec` supplying `ha_lt ∧ ha_eq`, and
  `hMdvd` cast from `M ∣ natAbs (4^p − k)`;
- `CompSupplyHypFour k := ∀B, ∃p>B, p ∈ admissibleFourPrimes k ∧ (compHitDivsFour k p).Nonempty`;
- `solutionSet_infinite_of_CompSupplyHypFour` — witness `n = 2pM > B`, `n ∈ A k`,
  infinitude via `solutionSet_eq_A`.

**Method.** No repo Lean was edited. All checks are scratch files in
`C:\Users\davea\AppData\Local\Temp\opencode\phase36s3\`
(`Probe_imports.lean`, `Probe_discLog.lean`, `Probe_decid.lean`,
`Probe_def_noclassical.lean`, `Scratch_comp.lean`, `Verbatim_draft.lean`,
`census.py`), compiled with `lake env lean <file>` against the built oleans.
The in-repo draft `ProofGen/Erdos479/Phase36Comp.lean` was compiled read-only
in place (no `-o`, so no build artifacts written by S3).

**Snapshot disclosure (parallel work).** `Phase36Comp.lean` is untracked and
was being edited by the lead/formalizer during this audit. The first-read
snapshot contained three compile defects (§7, F1–F3); the current on-disk
version (SHA-256 `AAAB27C774525A450872D13D4E83EEEF7BC528E7E709AD0679284B32F2E4F62A`,
mtime 2026-12-09 01:48:29) fixes all three and compiles. Findings below are
stated against the current version unless marked "first-read snapshot".
`ProofGen.lean:97` already imports `Phase36Comp`. Full `lake build` sign-off
remains the integrator's (per project rules S3 does not claim it); S3's
evidence is file-level `lake env lean` exit 0 plus clean scratch axioms.

## Verdict summary

| Item | Verdict |
|---|---|
| `compHitDivsFour` definition (Classical filter) | **PASS** — elaborates iff `open Classical` present; `noncomputable` required and present |
| DecidablePred components | **PASS with note** — concrete instances exist for every conjunct except the unbounded `∀r`; Classical is load-bearing for exactly that conjunct (§3) |
| `mem_A_of_compHit` proof | **PASS** — compiles; hypothesis match against Phase 13 is exact (§1); axioms `[propext, choice, Quot.sound]` |
| `CompSupplyHypFour` definition | **PASS** — plain `Prop`, no decidability burden |
| `solutionSet_infinite_of_CompSupplyHypFour` | **PASS** — compiles; `hk1 : k ≠ 1` is redundant given `hk_even` (derivably), `k ≠ 0` is not needed (§5, T7) |
| Import requirement | **FAIL for "Phase 13 alone"** — `discLogFour`/`ordFour`/`discLogFour_spec` are *not* available from `Phase13FactorizedTarget`; `Phase15HDBridge` (direct, recommended) or the `Phase35TopT1` chain (current draft) is required (§4) |
| Traps T1–T4, T6, T8–T10 | **CLEARED** (§5) |
| "Composite" naming | **MISLEADING, not unsound** — prime `M` (even `M ≤ p`) satisfy the filter; the supply hypothesis is strictly weaker than prime-hit supply (§5, T5). Fix language, keep definition |

**Bottom line:** the plan is sound and, in its current on-disk form, compiles.
No statement weakening, no hidden hypothesis, no junk-value leak into
`mem_A_of_compHit`. The two real risks are prose-level: (i) anyone
re-deriving the file from "import Phase 13" alone will fail (§4); (ii) anyone
describing the mechanism as genuinely composite overstates novelty (§5, T5).

---

## 1. Hypothesis-match audit: filter vs `carmichael_divisor_mem_A`

Reference signature (`ProofGen/Erdos479/Phase13FactorizedTarget.lean:69-76`):

```lean
theorem carmichael_divisor_mem_A {k : ℤ} {p M a : ℕ} (hk_even : Even k)
    (hp : p.Prime) (hp2 : 2 < p) (hM : 1 < M) (hM_odd : Odd M)
    (hcop : Nat.Coprime p M)
    (hsqf : Squarefree M) (hcarm : ∀ r : ℕ, r.Prime → r ∣ M → r - 1 ∣ M - 1)
    (ha_lt : a < orderOf (4 : ZMod p)) (ha_eq : (4 : ZMod p) ^ a = (k : ZMod p))
    (hMa : M ≡ a [MOD orderOf (4 : ZMod p)])
    (hMdvd : (M : ℤ) ∣ (4 : ℤ) ^ p - k) :
    2 * p * M ∈ A k
```

| # | Required hypothesis | Supplied by | Match |
|---|---|---|---|
| 1 | `hk_even : Even k` | theorem's own `hk_even` | exact |
| 2 | `hp : p.Prime` | `admissibleFourPrimes` conjunct 1 (`Phase9PrimePairConstruction.lean:40-41`) | exact |
| 3 | `hp2 : 2 < p` | admissible conjunct 2 | exact |
| 4 | `hM : 1 < M` | filter conjunct 1 | exact (T1) |
| 5 | `hM_odd : Odd M` | filter conjunct 2 | exact (T2) |
| 6 | `hcop : Nat.Coprime p M` | filter conjunct 4, same argument order `p M` | exact |
| 7 | `hsqf : Squarefree M` | filter conjunct 3 | exact |
| 8 | `hcarm : ∀r, r.Prime → r∣M → r−1∣M−1` | filter conjunct 5 | syntactically identical |
| 9 | `ha_lt : a < orderOf (4:ZMod p)`, `a := discLogFour k p` | `discLogFour_spec` (`Phase15HDBridge.lean:118-119`): `discLogFour k p < ordFour p ∧ …`; `ordFour p := orderOf (4:ZMod p)` (`Phase15HDBridge.lean:48`) | modulo unfolding the plain (semireducible) def `ordFour`; elaborator accepts via `apply … ha_lt` — **compiled**, no `show`/`unfold` needed (T9) |
| 10 | `ha_eq : (4:ZMod p)^a = (k:ZMod p)` | `discLogFour_spec.2` | exact type |
| 11 | `hMa : M ≡ a [MOD orderOf (4:ZMod p)]` | filter conjunct 6: `M ≡ discLogFour k p [MOD ordFour p]` | modulo `ordFour` defeq — **compiled** |
| 12 | `hMdvd : (M:ℤ) ∣ (4:ℤ)^p − k` | `Nat.mem_divisors.1 : M ∣ natAbs (4^p−k)`, cast (§2) | exact; the `natAbs ≠ 0` half of `Nat.mem_divisors` is correctly discarded (membership is impossible when `natAbs = 0`, since `Nat.divisors 0 = ∅`) |

No surplus conjuncts in the filter (in particular **no** `¬ M.Prime`,
**no** `p < M`, **no** `¬q ∣ ordFour p` — see T5 for why this matters), and no
missing conjuncts. `admissibleFourPrimes` destructuring
`⟨hprime, hp2, -, -⟩` is legitimate: membership in the `setOf` unfolds to the
conjunction (same pattern as `discLogFour_spec`'s own proof,
`Phase15HDBridge.lean:120`).

## 2. Compiled snippets (scratch, exit 0)

Commands run (from repo root):

```
lake env lean C:\Users\davea\AppData\Local\Temp\opencode\phase36s3\Scratch_comp.lean   → EXIT=0
lake env lean C:\Users\davea\AppData\Local\Temp\opencode\phase36s3\Verbatim_draft.lean → EXIT=0  (import swapped to Phase15HDBridge)
lake env lean ProofGen\Erdos479\Phase36Comp.lean                                        → EXIT=0  (original Phase35TopT1 import, no warnings)
```

`Scratch_comp.lean` imports `Phase13FactorizedTarget` **and**
`Phase15HDBridge` directly, and reproduces the draft's declarations with
three independent fixes (the draft's own cast route also compiles — see
below). The `hMdvd` step, both routes compiled:

```lean
-- Route A (current draft, Phase36Comp.lean:51-54):
have h2 : (M : ℤ) ∣ (((4 : ℤ) ^ p - k).natAbs : ℤ) :=
  Int.natCast_dvd_natCast.mpr hMdvdNat.1
rw [Int.natCast_natAbs] at h2        -- ((n.natAbs : ℤ)) = |n|
exact (dvd_abs _ _).mp h2

-- Route B (scratch, one step; Mathlib/Data/Int/Basic.lean:72):
exact Int.natCast_dvd.mpr hMdvdNat.1 -- (↑m ∣ n) ↔ m ∣ n.natAbs
```

Warnings for whoever maintains this: `Int.cast_natAbs` **does not exist** in
this Mathlib (`unknownIdentifier`, verified by probe); the lemma is
`Int.natCast_natAbs : ∀ (n : ℤ), ↑n.natAbs = |n|`
(`Mathlib/Algebra/Order/Group/Unbundled/Int.lean:44`). Route B is preferable
(fewer moving parts) but Route A is fine.

Full compiled core (scratch version; identical statements to the draft):

```lean
noncomputable def compHitDivsFour (k : ℤ) (p : ℕ) : Finset ℕ :=
  (((4 : ℤ) ^ p - k).natAbs.divisors).filter (fun M =>
    1 < M ∧ Odd M ∧ Squarefree M ∧ Nat.Coprime p M ∧
    (∀ r : ℕ, r.Prime → r ∣ M → r - 1 ∣ M - 1) ∧
    M ≡ discLogFour k p [MOD ordFour p])

theorem mem_A_of_compHit {k : ℤ} (hk_even : Even k) {p M : ℕ}
    (hp : p ∈ admissibleFourPrimes k) (hM : M ∈ compHitDivsFour k p) :
    2 * p * M ∈ A k := by
  have hspec := discLogFour_spec hp
  obtain ⟨hprime, hp2, -, -⟩ := hp
  rw [compHitDivsFour, Finset.mem_filter] at hM
  obtain ⟨hMdvdNat, hM1, hModd, hsqf, hcop, hcarm, hclass⟩ := hM
  rw [Nat.mem_divisors] at hMdvdNat
  obtain ⟨ha_lt, ha_eq⟩ := hspec
  apply carmichael_divisor_mem_A hk_even hprime hp2 hM1 hModd hcop hsqf hcarm
    ha_lt ha_eq hclass
  exact Int.natCast_dvd.mpr hMdvdNat.1

def CompSupplyHypFour (k : ℤ) : Prop :=
  ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p ∈ admissibleFourPrimes k ∧
    (compHitDivsFour k p).Nonempty

theorem solutionSet_infinite_of_CompSupplyHypFour {k : ℤ}
    (hk_even : Even k) (hk1 : k ≠ 1) (h : CompSupplyHypFour k) :
    (solutionSet k).Infinite := by
  rw [solutionSet_eq_A hk1]
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨p, hpB, hpAdm, ⟨M, hM⟩⟩ := h B
  refine ⟨2 * p * M, mem_A_of_compHit hk_even hpAdm hM, ?_⟩
  have hM1 : 1 < M := (Finset.mem_filter.mp hM).2.1
  nlinarith [hpB, hM1]
```

Bonus compiled characterization (useful for any future census formalization):

```lean
theorem mem_compHitDivsFour_iff {k : ℤ} {p M : ℕ} :
    M ∈ compHitDivsFour k p ↔
      M ∣ ((4 : ℤ) ^ p - k).natAbs ∧ ((4 : ℤ) ^ p - k).natAbs ≠ 0 ∧
      1 < M ∧ Odd M ∧ Squarefree M ∧ Nat.Coprime p M ∧
      (∀ r : ℕ, r.Prime → r ∣ M → r - 1 ∣ M - 1) ∧
      M ≡ discLogFour k p [MOD ordFour p] := by
  simp only [compHitDivsFour, Finset.mem_filter, Nat.mem_divisors]
  tauto
```

Axiom audit (scratch `#print axioms`, all clean):
`mem_A_of_compHit`, `solutionSet_infinite_of_CompSupplyHypFour`,
`mem_compHitDivsFour_iff` each depend only on `[propext, choice, Quot.sound]`
(the lead's built audit `research/phase36/computational/axiom_audit_phase36.txt:856-857`
records the same dependency spelled `Classical.choice`). No `sorryAx`, no
custom axioms. The `choice` dependency enters through `discLogFour`
(`Classical.choose`, `Phase15HDBridge.lean:52-54`) and the Classical filter —
expected and permitted.

## 3. Decidability audit

Probed with `#synth` **without** `open Classical` (`Probe_decid.lean`):

| Predicate | Instance found |
|---|---|
| `fun M => 1 < M` | `Nat.decLt 1` ✓ |
| `fun M => Odd M` | `Nat.instDecidablePredOdd` ✓ |
| `fun M => Squarefree M` | `Nat.instDecidablePredSquarefree` ✓ **exists** |
| `fun M => Nat.Coprime 5 M` | `Nat.instDecidableCoprime 5` ✓ |
| `fun M => M ≡ 3 [MOD 7]` | `Nat.instDecidableModEq` ✓ |
| `fun M => ∀ r : ℕ, r.Prime → r∣M → r−1∣M−1` | **fails** (`failed to synthesize DecidablePred …`) |

Consequences, all verified by compilation probes:

1. The unbounded `∀r` conjunct is the *only* non-decidable component.
   Without `open Classical` the whole `filter` fails to elaborate
   (`Probe_def_noclassical.lean`: `synthInstanceFailed` for the full
   conjunction — one bad component poisons `instDecidableAnd`). With
   `open Classical` it elaborates (`Scratch_comp.lean`, draft).
2. `noncomputable def` is mandatory and present. It would be mandatory
   anyway: `discLogFour` itself is noncomputable (`Classical.choose`,
   `Phase15HDBridge.lean:52`).
3. Instance-mixing is harmless: `Decidable` is a subsingleton, and
   `Finset.mem_filter` characterizes membership without mentioning the
   instance. The compiled `mem_compHitDivsFour_iff` above is the
   instance-free interface consumers should use.
4. Optional robustness (not required): restricting `∀r` to `r ∈ M.primeFactors`
   (or `r ∣ M` over divisors) would make that conjunct decidable
   (`Finset.decidableBAll`). Since the definition is noncomputable regardless
   (`discLogFour`), this buys nothing semantically; Classical is the simpler
   and correct choice. **Keep as is.**

## 4. Import audit — "Phase 13 alone" is insufficient

`Probe_discLog.lean` (imports only `ProofGen.Erdos479.Phase13FactorizedTarget`)
fails with exit 1:

```
error(lean.unknownIdentifier): Unknown identifier `discLogFour`
error(lean.unknownIdentifier): Unknown identifier `ordFour`
error(lean.unknownIdentifier): Unknown identifier `discLogFour_spec`
```

`carmichael_divisor_mem_A`, `compositeSharp_of_squarefree_carmichael`,
`admissibleFourPrimes`, `solutionSet_eq_A`, `A` *are* available from Phase 13
alone (`Probe_imports.lean`, exit 0) — but the discrete-log apparatus lives in
`Phase15HDBridge.lean:47-54,118-128`, which Phase 13 does not import
(Phase 13 → Phase 12 → Phase 11 → …; Phase 15 is a later sibling importing
Phase 12).

Resolution in the current draft: `public import ProofGen.Erdos479.Phase35TopT1`
(`Phase36Comp.lean:3`), which transitively provides the Phase 15 names —
verified by the in-place compile (exit 0). This works but drags in the whole
Phase 32–35 top-block chain for three declarations.

**Recommendation (low severity):** import `ProofGen.Erdos479.Phase15HDBridge`
directly instead of (or in addition to, for the record) `Phase35TopT1`.
Scratch evidence: `Scratch_comp.lean` with exactly
`Phase13FactorizedTarget + Phase15HDBridge` compiles exit 0. Any text that
says "scratch-compile with `import ProofGen.Erdos479.Phase13FactorizedTarget`"
must be corrected to avoid a guaranteed unknown-identifier failure for the
next formalizer.

## 5. Trap audit

**T1 — `M = 1` excluded. CLEARED.**
Filter conjunct 1 is `1 < M`. Scratch example compiled:
`example {k : ℤ} {p : ℕ} : (1:ℕ) ∉ compHitDivsFour k p := by simp [compHitDivsFour]`.
The conjunct is load-bearing, not cosmetic: `1 ∣ natAbs` always (when
`natAbs ≠ 0`), and `carmichael_divisor_mem_A` requires `1 < M` (its proof
route needs `M > 1` for `M − 1` reasoning; `compositeSharp_…` at `M = 1` would
also be vacuous-but-useless). Without conjunct 1, `compHitDivsFour` would be
nonempty at every admissible `p` with `4^p ≠ k` via `M = 1` satisfying every
other conjunct except the class condition `1 ≡ a [MOD d]` — which holds iff
`a ≡ 1` — so the damage would have been partial, but the filter as written is
correct.

**T2 — Even `M` excluded; odd-part existence. CLEARED (as a supply-side constraint).**
`Odd M` conjunct present. For even `k` and `p ≥ 1`, `4^p − k` is even, so
`natAbs` is even; odd divisors `> 1` exist iff the odd part of `natAbs` is
`> 1`, i.e. iff `natAbs` is not a power of two (and not `0`). This is a
restriction on which `p` can witness `CompSupplyHypFour`, not a soundness
issue: the hypothesis simply demands a `p > B` whose odd part cooperates.
No repair needed; refuters of the hypothesis must include the
"odd part `= 1`" obstruction case.

**T3 — Unbounded `∀r` decidability. CLEARED via Classical** (§3). `open Classical`
at `Phase36Comp.lean:30` activates `Classical.propDecidable`; definition is
correctly `noncomputable`.

**T4 — `natAbs = 0` when `k = 4^p`. CLEARED.**
`Nat.divisors_zero : Nat.divisors 0 = ∅` (`#check` verified), so
`compHitDivsFour = ∅` in this case — no crash, no junk hits. Spot case
verified by compiled scratch examples:

```lean
example : compHitDivsFour 64 3 = ∅ := by simp [compHitDivsFour]
example : 3 ∈ admissibleFourPrimes (64 : ℤ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  have h1 : ((64 : ℤ) : ZMod 3) = 1 := by decide
  have h2 : (4 : ZMod 3) = 1 := by decide
  rw [h1, h2]
example : ordFour 3 = 1 := by
  have h4 : (4 : ZMod 3) = 1 := by decide
  simp [ordFour, h4]
```

So `k = 64, p = 3` is genuinely admissible (`ord₃(k) = ord₃(4) = 1`, `3 ∤ 64`)
yet `4^3 − 64 = 0` makes the hit set empty. Admissibility (`p ∤ k`) does
**not** exclude `4^p = k`. This is harmless for `CompSupplyHypFour` (a single
`p`; the hypothesis quantifies `∃p > B` for each `B`) and for
`mem_A_of_compHit` (vacuous at such `p`, hypothesis `hM` unsatisfiable).
Note `discLogFour 64 3 = 0` is forced by the spec (`a < ordFour 3 = 1`), the
endpoint case — but the class condition is moot on the empty divisor set.
Python census independently confirms: `k=64,p=3 admissible: True | 4^3−64 = 0 | hits: []`.

**T5 — Prime `M` are NOT excluded (naming trap; hypothesis weaker than it looks).**
Nothing in the filter requires `M` composite, and prime `M = q` satisfies
every conjunct whenever `q ∣ 4^p − k`, `q` odd, `p ∤ q`, and
`q ≡ a_p [MOD d_p]`: `Squarefree q` and the Carmichael condition hold
trivially. Compiled scratch proof:

```lean
theorem carmichael_of_prime {q : ℕ} (hq : q.Prime) :
    ∀ r : ℕ, r.Prime → r ∣ q → r - 1 ∣ q - 1 := by
  intro r hr hrdvd
  rcases (Nat.dvd_prime hq).mp hrdvd with h1 | hrq
  · have h2 := hr.two_le; omega
  · rw [← hrq]

example {q : ℕ} (hq : q.Prime) :
    Squarefree q ∧ ∀ r : ℕ, r.Prime → r ∣ q → r - 1 ∣ q - 1 :=
  ⟨hq.prime.squarefree, carmichael_of_prime hq⟩
```

Comparison with the existing prime-hit apparatus
(`hitPrimeDivsFour`, `Phase15HDBridge.lean:63-65`, over
`bigPrimeDivsFour` :56-58): prime supply there requires `q` prime, `p < q`,
`¬ q ∣ ordFour p`, `q ≡ a [MOD d]`, `q ∣ 4^p − k`. Every such prime witness
is also a `compHitDivsFour` hit (odd since `q > p > 2`; coprime to `p` since
distinct primes; Carmichael/Squarefree by the lemma above; `q ∣ natAbs`
with `natAbs ≠ 0` automatic from `q` being a prime factor). Hence:

- `CompSupplyHypFour` is **strictly weaker** (easier to satisfy) than the
  prime-supply hypothesis: it additionally allows `q ≤ p` prime hits
  (census finds such, e.g. `k=−26, p=5, q=3, d=2`; `k=4, p=5, q=3`) and
  composite Carmichael `M`.
- This is *good* for the infinitude implication (weaker hypothesis ⇒
  stronger theorem) and *bad* for novelty framing: descriptions like
  "composite hit", "outside prime-hit HD′" (draft header,
  `Phase36Comp.lean:12,18-19`) overstate the mechanism. A genuinely composite
  Korselt `M` automatically has `≥ 3` prime factors, but the definition
  admits 1-prime-factor `M`, and in the toy census (§6) **every** hit was
  prime. Any claim that this route escapes prime-hit equidistribution must
  be re-argued: what is actually escaped is only the `p < q ∧ q ∤ d`
  packaging and single-prime restriction, i.e. the hypothesis is "some
  Carmichael divisor in class", prime or composite.
- **Recommendation:** keep the definition (weakening the hypothesis is
  strictly beneficial for the implication), but fix all prose that calls
  hits composite or claims independence from prime supply. If a genuinely
  composite variant is ever wanted for novelty accounting, add `¬ M.Prime`
  as a separate definition — do **not** silently strengthen
  `compHitDivsFour`, which would weaken the infinitude theorem.

**T6 — Junk values off admissibility. CLEARED.**
`compHitDivsFour` is total for all `(k,p)`, including junk regimes
(`ordFour 2 = orderOf (4 : ZMod 2) = 0`, where `[MOD 0]` collapses to equality;
`discLogFour` defaults to `0` outside its existence case,
`Phase15HDBridge.lean:52-54`). No junk leaks: `mem_A_of_compHit` extracts
`p.Prime ∧ 2 < p` and `discLogFour_spec` from the admissibility hypothesis
`hp`, and `CompSupplyHypFour` only quantifies over admissible `p`. Fine.

**T7 — `k = 0` and the `hk1`/`hk0` bookkeeping. CLEARED with a doc nit.**
- `admissibleFourPrimes 0 = ∅`: admissible requires `¬(p:ℤ) ∣ k`, impossible
  at `k = 0` since `p ∣ 0`. Compiled scratch:
  `example {p : ℕ} : p ∉ admissibleFourPrimes (0:ℤ) := fun hp => hp.2.2.1 (dvd_zero _)`.
  Hence `CompSupplyHypFour 0` is false and
  `solutionSet_infinite_of_CompSupplyHypFour` at `k = 0` is vacuous — no
  false infinitude is (or could be) claimed.
- `solutionSet_eq_A` needs `k ≠ 1` (`Statement.lean:61`), which is what the
  draft assumes (`hk1`). Given `hk_even`, `hk1` is derivable and `k ≠ 0` is
  unnecessary: even integers are `≠ 1` (`¬Even (1:ℤ)` by `decide`). Scratch
  variant with hypothesis `(hk_even) (_hk0 : k ≠ 0)` compiled (using `hk1`
  derived from `hk_even`, `hk0` unused). The prompt's phrasing "even `k≠0`"
  is therefore harmless but imprecise: for this implication, **even alone
  suffices** (`k ≠ 0` matters only for whether the *hypothesis* could ever
  hold, via admissibility infinitude `k ∉ {−1,0,1}` — a supply-side fact,
  not used here).
- Doc nit in current draft: the docstring at `Phase36Comp.lean:62` says
  "(even k≠0, k≠1)" although `k ≠ 0` is not a hypothesis. Recommend deleting
  "k≠0," from the docstring (or deriving `hk1` internally and dropping the
  argument). Low severity; statement itself is correct.

**T8 — `hMdvd` cast. CLEARED** (§2, both routes compiled). `Nat.mem_divisors`
gives `M ∣ natAbs ∧ natAbs ≠ 0`; only `.1` is needed.

**T9 — `ordFour` vs `orderOf (4:ZMod p)` defeq. CLEARED, mild fragility note.**
`ha_lt` and `hMa` cross the `ordFour ≡ orderOf` boundary by definitional
unfolding (`ordFour` is a plain `def`, `Phase15HDBridge.lean:48`). Compiled
in both draft-current and scratch. Fragility: if `ordFour` is ever changed to
`irreducible` or redefined, these two application sites break first — they
are the canary. Acceptable as is; `show` conversions would be more robust but
noisier.

**T10 — Witness bound `2pM > B`. CLEARED.** From `B < p` and `1 < M`:
`2·p·M ≥ 4p > p > B` (for `p ≥ 1`). `nlinarith [hpB, hM1]` compiles (draft
line 74 and scratch). `Set.infinite_of_forall_exists_gt` needs no
injectivity/distinctness across `B` — correct as used.

## 6. Independent census (Python, toy box only)

`census.py` mirrors the Lean definitions exactly (multiplicative orders mod
`p`, existence-checked discrete log `a < d`, divisor enumeration of
`|4^p − k|`, all six filter conjuncts) over even `k ∈ [−40, 80] ∖ {0}`,
primes `p ≤ 13`, and **semantically verifies** every hit by checking
`2^(2pM) ≡ k [MOD 2pM]` directly:

```
k=64,p=3 admissible: True | 4^3-64 = 0 | ord_3(4) = 1 ord_3(64) = 1
k=64,p=3 hits: [] (divisors of 0 = empty)
{'adm_pairs': 80, 'any_hit': 43, 'prime_only_hit': 43, 'hits_checked_in_A': 52}
composite examples (k,p,d,a,Ms): []
prime hits excluded by q>p/q|d conditions (k,p,q,d):
  [(-26, 5, 3, 2), (-26, 7, 5, 3), (-16, 13, 5, 6), (-2, 11, 3, 5), (4, 5, 3, 2), (4, 13, 7, 6)]
```

Reading: in this box the hit set is nonempty at 43/80 admissible pairs, every
hit is prime (no composite Carmichael divisor of `4^p − k` appears at these
tiny sizes — unsurprising, composite Korselt needs `≥ 3` prime factors), all
52 hits genuinely land in `A k`, and several prime hits have `q ≤ p`, i.e.
live in `compHitDivsFour` but outside `hitPrimeDivsFour`. This corroborates
T5 quantitatively and gives no counterexample to any statement audited here.
(The box is illustrative only; no equidistribution claim is made or needed.)

## 7. Findings ledger

**First-read snapshot defects (all fixed in current on-disk draft; recorded so
the fixes are not regressed and the failure modes are on file):**

- **F1 (fixed).** `obtain ⟨hprime, hp2, -, -⟩ := hp` *before*
  `discLogFour_spec hp` — `rcases`/`obtain` consumes `hp`, producing
  `Unknown identifier 'hp'`. Fix: `have hspec := discLogFour_spec hp` first.
- **F2 (fixed).** `Int.cast_natAbs` — unknown constant in this Mathlib.
  Correct name `Int.natCast_natAbs` (draft's current route), or the one-step
  `Int.natCast_dvd.mpr` (scratch route).
- **F3 (fixed).** Term-mode `obtain ⟨p, …⟩ := by obtain …; exact ⟨…⟩` for
  destructuring `(compHitDivsFour k p).Nonempty` — `Exists.casesOn can only
  eliminate into Prop` against an undetermined motive (`?m`). Fix: direct
  nested `obtain ⟨p, hpB, hpAdm, ⟨M, hM⟩⟩ := h B`.

The verbatim copy of the *current* draft (only import swapped
`Phase35TopT1 → Phase15HDBridge` for build speed) compiles exit 0, and the
draft in place with its original imports compiles exit 0.

**Open recommendations (none blocking):**

- **R1 (import hygiene, §4):** prefer direct
  `public import ProofGen.Erdos479.Phase15HDBridge`; correct any
  "Phase 13 alone suffices" text.
- **R2 (terminology, T5):** stop calling hits/definition "composite" without
  qualification; state explicitly that prime `M` (including `M ≤ p`) are
  included and that `CompSupplyHypFour` is weaker than prime-hit supply.
  Novelty accounting must not count prime hits as a new mechanism.
- **R3 (docstring, T7):** remove "k≠0" from
  `solutionSet_infinite_of_CompSupplyHypFour`'s docstring, or derive `hk1`
  from `hk_even` internally. Statement unchanged either way.
- **R4 (cast route, optional):** consider the one-step
  `Int.natCast_dvd.mpr hMdvdNat.1` for `hMdvd` — fewer lemmas to break.
- **R5 (canary, T9):** if `ordFour` is ever touched, expect
  `mem_A_of_compHit`'s `apply` to be the first failure; that is by design of
  the defeq, not a logic error.

## 8. Evidence index

| Check | Artifact | Result |
|---|---|---|
| Phase 13 alone provides `carmichael_…`, `admissible…`, `solutionSet_eq_A` | `Probe_imports.lean` | exit 0, signatures printed |
| Phase 13 alone lacks `discLogFour`/`ordFour`/`discLogFour_spec` | `Probe_discLog.lean` | exit 1, 3× `unknownIdentifier` |
| Decidability per conjunct (no Classical) | `Probe_decid.lean` | all ✓ except `∀r`; `Squarefree` instance `Nat.instDecidablePredSquarefree` exists |
| Definition without `open Classical` | `Probe_def_noclassical.lean` | exit 1, `synthInstanceFailed` |
| Full replica (Phase13+Phase15): defs, both theorems, iff lemma, `k≠0` variant, prime-Carmichael, `admissible…0` empty, `64/3` examples, `1 ∉ compHit…` | `Scratch_comp.lean` | **exit 0**; axioms `[propext, choice, Quot.sound]` ×3 |
| Current draft verbatim (import-swapped) | `Verbatim_draft.lean` | **exit 0** |
| Current draft in place, original imports | `lake env lean ProofGen\Erdos479\Phase36Comp.lean` | **exit 0**, no warnings/output |
| Semantic census + `64/3` trap + `q ≤ p` prime hits | `census.py` | 80 adm. pairs, 43 hit-pairs (all prime), 52 hits verified ∈ `A k` |

**Sign-off.** The composite-supply formalization plan is **sound as
formalized**: definitions elaborate, `mem_A_of_compHit` matches Phase 13
exactly with no weakened statements, `CompSupplyHypFour ⟹ infinite` is
proved, and every trap in the audit list (M=1, even M, Classical
decidability, the `4^p = k` divisors-of-zero case, junk values, cast step,
witness bound) is cleared by compiled evidence. Remaining actions are
prose-level (R1–R3); the hypothesis `CompSupplyHypFour` itself remains open,
as intended — nothing here proves or disproves it.
