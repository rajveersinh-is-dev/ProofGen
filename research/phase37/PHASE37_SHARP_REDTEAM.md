# Phase 37 — Sharp Formalization Red Team (S3)

**Scope.** Audit of the planned sharp-composite formalization (base 4, even `k`):

- `sharpCompHitDivsFour k p` — filter of `((4:ℤ)^p − k).natAbs.divisors` by
  (`1 < M ∧ Odd M ∧ Nat.Coprime p M ∧ CompositeSharp p M ∧ M ≡ discLogFour k p [MOD ordFour p]`),
  **no `Squarefree` conjunct** (lead plan), `Classical` decidability;
- `mem_A_of_sharpCompHit` — via `composite_spectrum_mem_A` (Phase 11) with
  `a := discLogFour k p`, `discLogFour_spec` supplying `ha_lt ∧ ha_eq`,
  `hMdvd` cast from `M ∣ natAbs (4^p − k)` (Phase 36 route), `hsharp` from the filter;
- `compHitDivsFour k p ⊆ sharpCompHitDivsFour k p` — via
  `compositeSharp_of_squarefree_carmichael` (Phase 13);
- `SharpCompSupplyHypFour k := ∀B, ∃p>B, p ∈ admissibleFourPrimes k ∧ (sharpCompHitDivsFour k p).Nonempty`;
- `solutionSet_infinite_of_SharpCompSupplyHypFour` — witness `n = 2pM > B`.

**Method.** No repo Lean was edited by S3. All checks are scratch files in
`C:\Users\davea\AppData\Local\Temp\opencode\phase37s3\`
(`Scratch_sharp.lean`, `Probe_decid_ok.lean`, `Probe_decid_fail.lean`,
`Probe_noClassical_def.lean`, `Probe_classical_synth.lean`, `Probe_extract.lean`,
`Probe_prime_sharp.lean`, `Probe_actual_edges.lean`, `census_sharp.py`),
compiled with `lake env lean <file>` against the built oleans.

**Snapshot disclosure (parallel work).** During this audit the lead committed
the actual module `ProofGen/Erdos479/Phase37Sharp.lean` (HEAD `5387623`,
"Phase 37: sharp (exact) composite supply formalized"). Findings below are
stated against that committed file (95 lines), which S3 compiled read-only in
place. S3's independent scratch skeleton (importing only `Phase36Comp`) matches
it statement-for-statement (§2). S3 did **not** run `lake build`; the parallel
`PHASE37_VERIFICATION_REPORT.md` claims `lake build` exit 0 / 8352 jobs —
that is the integrator's evidence, not S3's. S3's evidence is file-level
`lake env lean` exit codes plus clean scratch/`#print axioms` output (§8).

## Verdict summary

| Item | Verdict |
|---|---|
| `sharpCompHitDivsFour` definition | **PASS** — verbatim lead plan; elaborates iff `open Classical` in the defining file; `noncomputable` present (`Phase37Sharp.lean:32,35`) |
| Import requirement | **PASS for `Phase36Comp` alone** — scratch importing only `ProofGen.Erdos479.Phase36Comp` supplies `CompositeSharp`, `composite_spectrum_mem_A`, `compositeSharp_of_squarefree_carmichael`, `discLogFour_spec`, `solutionSet_eq_A` (§4) |
| `mem_A_of_sharpCompHit` proof | **PASS** — compiles in place and in scratch; hypothesis match against Phase 11 exact (§1); axioms standard (3) |
| Subset `compHitDivsFour ⊆ sharpCompHitDivsFour` | **PASS** — compiles; unconditional in `(k,p)`; filter-order trap cleared (§5, §6-T3) |
| `SharpCompSupplyHypFour` definition | **PASS** — plain `Prop`, no decidability burden |
| Bridge CompSupply ⟹ SharpSupply | **PASS** — actual name `sharpCompSupplyHypFour_of_compSupplyHypFour` (`Phase37Sharp.lean:73`) |
| `solutionSet_infinite_of_SharpCompSupplyHypFour` | **PASS** — compiles; `hk1 : k ≠ 1` redundant given `hk_even` (scratch variant compiled, §6-T7) |
| Decidability | **Classical load-bearing for exactly the `CompositeSharp` conjunct** — without it both `#synth` and the def fail (§3) |
| `M = 1` vacuity | **CLEARED** — `CompositeSharp p 1` is vacuously true (compiled), but `1 < M` filter excludes it (§6-T1) |
| `4^p = k` edge | **CLEARED** — `natAbs = 0`, divisors `∅`, sharp set `∅` (actual-def probe, §6-T3) |
| "Composite" naming / prime `M` | **MISLEADING, not unsound** — prime `M` satisfy `CompositeSharp` (compiled lemma, §6-T4); census: 52/59 sharp hits prime in toy box |
| Doc nits in actual file | Low severity: `(even k≠0, k≠1)` docstring at `:81` (`k≠0` not a hypothesis); `r^e‖M` at `:12` should be `∣`; "sharpness covers prime powers" at `:18` needs qualification (§7) |

**Bottom line:** the committed formalization is sound and matches the lead
plan exactly. No statement weakening, no hidden hypothesis, no
junk-value leak. Sharp supply is **provably weaker** than Carmichael supply
(compiled bridge), so the sharp infinitude theorem is the stronger
implication; the hypothesis itself remains open, as intended.

---

## 1. Hypothesis-match audit: filter vs `composite_spectrum_mem_A`

Reference signature (`ProofGen/Erdos479/Phase11DivisorSpectrum.lean:180-186`),
with `CompositeSharp` from `Phase10ReciprocalNetworks.lean:297-299`
(`∀ r e, r.Prime → 1 ≤ e → r^e ∣ M → orderOf (4 : ZMod (r^e)) ∣ p * (M - 1)`):

```lean
theorem composite_spectrum_mem_A {k : ℤ} {p M a : ℕ} (hk_even : Even k)
    (hp : p.Prime) (hp2 : 2 < p) (hM : 1 < M) (hM_odd : Odd M)
    (hcop : Nat.Coprime p M)
    (_ha_lt : a < orderOf (4 : ZMod p)) (ha_eq : (4 : ZMod p) ^ a = (k : ZMod p))
    (hMa : M ≡ a [MOD orderOf (4 : ZMod p)])
    (hMdvd : (M : ℤ) ∣ (4 : ℤ) ^ p - k) (hsharp : CompositeSharp p M) :
    2 * p * M ∈ A k
```

| # | Required hypothesis | Supplied by | Match |
|---|---|---|---|
| 1 | `hk_even : Even k` | theorem's own `hk_even` | exact |
| 2 | `hp : p.Prime` | `admissibleFourPrimes` conjunct 1 (`Phase9PrimePairConstruction.lean:40-41`) | exact |
| 3 | `hp2 : 2 < p` | admissible conjunct 2 | exact |
| 4 | `hM : 1 < M` | sharp filter conjunct 1 | exact (T1) |
| 5 | `hM_odd : Odd M` | sharp filter conjunct 2 | exact |
| 6 | `hcop : Nat.Coprime p M` | sharp filter conjunct 3, same argument order `p M` | exact |
| 7 | `_ha_lt : a < orderOf (4:ZMod p)`, `a := discLogFour k p` | `discLogFour_spec` (`Phase15HDBridge.lean:118-119`): `discLogFour k p < ordFour p ∧ …`; `ordFour p := orderOf (4:ZMod p)` (`:48`) | modulo unfolding plain def `ordFour` — **compiled** (T8) |
| 8 | `ha_eq : (4:ZMod p)^a = (k:ZMod p)` | `discLogFour_spec.2` | exact type |
| 9 | `hMa : M ≡ a [MOD orderOf (4:ZMod p)]` | sharp filter conjunct 5: `M ≡ discLogFour k p [MOD ordFour p]` | modulo `ordFour` defeq — **compiled** |
| 10 | `hMdvd : (M:ℤ) ∣ (4:ℤ)^p − k` | `Nat.mem_divisors.1 : M ∣ natAbs (4^p−k)`, cast (§2) | exact; the `natAbs ≠ 0` half correctly discarded |
| 11 | `hsharp : CompositeSharp p M` | sharp filter conjunct 4, same `p` (outer admissible prime) | exact |

No surplus conjuncts (in particular **no** `Squarefree`, **no** Korselt,
**no** `¬M.Prime`, **no** `p < M`, **no** `¬M ∣ ordFour p`) and no missing
conjuncts. Dropping `Squarefree` is safe *because* `composite_spectrum_mem_A`
never asks for it — sharpness is assumed directly as conjunct 4.

**Argument-order warning (trap for whoever edits the proof).** Phase 36's
`mem_A_of_compHit` applies `carmichael_divisor_mem_A` (Phase 13 wrapper,
`Phase13FactorizedTarget.lean:69-78`) in the order
`… hcop hsqf hcarm ha_lt ha_eq hclass [hMdvd]`, whereas the Phase 11 spectrum
theorem wants `… hcop ha_lt ha_eq hclass hMdvd hsharp`. Copying the Phase 36
`apply` line verbatim and swapping the head constant **fails** (the
`hsqf/hcarm` slots do not exist, and `hsharp` is last, not second). The
committed proof (`Phase37Sharp.lean:50-55`) uses `apply … hclass` leaving
goals `hMdvd` then `hsharp` in that order — correct, compiled. S3's scratch
variant `refine composite_spectrum_mem_A … hclass ?_ hsharp` (one goal)
also compiles; either form is fine, do not churn the committed file.

`admissibleFourPrimes` destructuring `⟨hprime, hp2, -, -⟩` is legitimate, but
must come **after** `have hspec := discLogFour_spec hp` — `obtain` consumes
`hp` (Phase 36 finding F1). Both committed (`:44-45`) and scratch proofs
respect this.

## 2. Compiled snippets (scratch + actual file, exit 0)

Commands run (from repo root):

```
lake env lean C:\Users\davea\AppData\Local\Temp\opencode\phase37s3\Scratch_sharp.lean      → EXIT=0
lake env lean ProofGen\Erdos479\Phase37Sharp.lean                                           → EXIT=0 (no output)
lake env lean C:\Users\davea\AppData\Local\Temp\opencode\phase37s3\Probe_actual_edges.lean  → EXIT=0
```

`Scratch_sharp.lean` imports **only** `ProofGen.Erdos479.Phase36Comp` and
reproduces the committed declarations with two cosmetic variants (mem proof
via `refine … ?_ hsharp`; bridge via `hne.mono subset` named
`SharpCompSupplyHypFour.of_compSupplyHypFour`). All statements are identical.
The `hMdvd` step, committed route (`Phase37Sharp.lean:51-54`), compiled:

```lean
have h2 : (M : ℤ) ∣ (((4 : ℤ) ^ p - k).natAbs : ℤ) :=
  Int.natCast_dvd_natCast.mpr hMdvdNat.1
rw [Int.natCast_natAbs] at h2        -- ((n.natAbs : ℤ)) = |n|
exact (dvd_abs _ _).mp h2
```

(`Int.natCast_natAbs`/`dvd_abs`/`Nat.divisors_zero` `#check`-verified in
scratch. Phase 36's one-step alternative `Int.natCast_dvd.mpr` also exists;
the committed route is fine and mirrors Phase 36.)

### Recommended exact statements (= committed `Phase37Sharp.lean`, verbatim core)

```lean
module

public import ProofGen.Erdos479.Phase36Comp

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- Sharp composite hits at p (base 4): relaxed filter, exact criterion. -/
noncomputable def sharpCompHitDivsFour (k : ℤ) (p : ℕ) : Finset ℕ :=
  (((4 : ℤ) ^ p - k).natAbs.divisors).filter (fun M =>
    1 < M ∧ Odd M ∧ Nat.Coprime p M ∧ CompositeSharp p M ∧
    M ≡ discLogFour k p [MOD ordFour p])

/-- A sharp hit at an admissible prime gives an element of A k (even k). -/
theorem mem_A_of_sharpCompHit {k : ℤ} (hk_even : Even k) {p M : ℕ}
    (hp : p ∈ admissibleFourPrimes k) (hM : M ∈ sharpCompHitDivsFour k p) :
    2 * p * M ∈ A k := by
  have hspec := discLogFour_spec hp
  obtain ⟨hprime, hp2, -, -⟩ := hp
  rw [sharpCompHitDivsFour, Finset.mem_filter] at hM
  obtain ⟨hMdvdNat, hM1, hModd, hcop, hsharp, hclass⟩ := hM
  rw [Nat.mem_divisors] at hMdvdNat
  obtain ⟨ha_lt, ha_eq⟩ := hspec
  apply composite_spectrum_mem_A hk_even hprime hp2 hM1 hModd hcop ha_lt ha_eq hclass
  have h2 : (M : ℤ) ∣ (((4 : ℤ) ^ p - k).natAbs : ℤ) :=
    Int.natCast_dvd_natCast.mpr hMdvdNat.1
  rw [Int.natCast_natAbs] at h2
  exact (dvd_abs _ _).mp h2
  exact hsharp

/-- Carmichael hits are sharp hits (Phase 36 filter ⊆ Phase 37 filter). -/
theorem compHitDivsFour_subset_sharpCompHitDivsFour (k : ℤ) (p : ℕ) :
    compHitDivsFour k p ⊆ sharpCompHitDivsFour k p := by
  intro M hM
  rw [compHitDivsFour, Finset.mem_filter] at hM
  obtain ⟨hMdvdNat, hM1, hModd, hsqf, hcop, hcarm, hclass⟩ := hM
  rw [sharpCompHitDivsFour, Finset.mem_filter]
  exact ⟨hMdvdNat, hM1, hModd, hcop,
    compositeSharp_of_squarefree_carmichael hModd hsqf hcarm, hclass⟩

/-- **Sharp composite supply hypothesis (base 4, even k).** -/
def SharpCompSupplyHypFour (k : ℤ) : Prop :=
  ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p ∈ admissibleFourPrimes k ∧
    (sharpCompHitDivsFour k p).Nonempty

/-- Carmichael supply ⟹ sharp supply (filter inclusion). -/
theorem sharpCompSupplyHypFour_of_compSupplyHypFour {k : ℤ}
    (h : CompSupplyHypFour k) :
    SharpCompSupplyHypFour k := by
  intro B
  obtain ⟨p, hpB, hpAdm, hne⟩ := h B
  obtain ⟨M, hM⟩ := hne
  exact ⟨p, hpB, hpAdm, ⟨M, compHitDivsFour_subset_sharpCompHitDivsFour k p hM⟩⟩

/-- **Sharp composite supply ⟹ infinite** (see T7 on the docstring). -/
theorem solutionSet_infinite_of_SharpCompSupplyHypFour {k : ℤ}
    (hk_even : Even k) (hk1 : k ≠ 1)
    (h : SharpCompSupplyHypFour k) :
    (solutionSet k).Infinite := by
  rw [solutionSet_eq_A hk1]
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨p, hpB, hpAdm, hne⟩ := h B
  obtain ⟨M, hM⟩ := hne
  refine ⟨2 * p * M, mem_A_of_sharpCompHit hk_even hpAdm hM, ?_⟩
  have hM1 : 1 < M := (Finset.mem_filter.mp hM).2.1
  nlinarith [hpB, hM1]
```

Axiom audit (scratch `#print axioms` + actual-def probe, all clean):
`mem_A_of_sharpCompHit`, `compHitDivsFour_subset_sharpCompHitDivsFour`,
`sharpCompSupplyHypFour_of_compSupplyHypFour` (actual name),
`solutionSet_infinite_of_SharpCompSupplyHypFour` each depend only on
`[propext, Classical.choice, Quot.sound]` (printer spells it `choice` in
scratch). No `sorryAx`, no custom axioms. The parallel
`axiom_audit_phase37.txt:858-865` records the same for the committed names.

Bonus compiled scratch declarations (not in the committed file; optional
additions for an integrator, §7-R4):

```lean
theorem mem_sharpCompHitDivsFour_iff {k : ℤ} {p M : ℕ} :
    M ∈ sharpCompHitDivsFour k p ↔
      M ∣ ((4 : ℤ) ^ p - k).natAbs ∧ ((4 : ℤ) ^ p - k).natAbs ≠ 0 ∧
      1 < M ∧ Odd M ∧ Nat.Coprime p M ∧ CompositeSharp p M ∧
      M ≡ discLogFour k p [MOD ordFour p] := by
  simp only [sharpCompHitDivsFour, Finset.mem_filter, Nat.mem_divisors]
  tauto

theorem solutionSet_infinite_of_SharpCompSupplyHypFour_no_hk1 {k : ℤ}
    (hk_even : Even k) (h : SharpCompSupplyHypFour k) :
    (solutionSet k).Infinite := by
  have hk1 : k ≠ 1 := by
    rintro rfl
    exact (by decide : ¬ Even (1 : ℤ)) hk_even
  exact solutionSet_infinite_of_SharpCompSupplyHypFour hk_even hk1 h
```

## 3. Decidability audit

Probed with `#synth` **without** `open Classical`:

| Predicate | Instance found |
|---|---|
| `fun M => 1 < M` | `Nat.decLt 1` ✓ |
| `fun M => Odd M` | `Nat.instDecidablePredOdd` ✓ |
| `fun M => Nat.Coprime 5 M` | `Nat.instDecidableCoprime 5` ✓ |
| `fun M => M ≡ 3 [MOD 7]` | `Nat.instDecidableModEq` ✓ |
| `fun M => CompositeSharp 5 M` | **fails** — `failed to synthesize DecidablePred …` |

Consequences, all verified by compilation probes:

1. The unbounded `∀ r e` in `CompositeSharp` (`Phase10ReciprocalNetworks.lean:298-299`)
   is the **only** non-decidable component. Without `open Classical` the
   whole `filter` fails (`Probe_noClassical_def.lean`:
   `synthInstanceFailed` for the full 5-conjunct predicate — one bad
   component poisons `instDecidableAnd`). With `open Classical` it
   synthesizes as `fun a => propDecidable (CompositeSharp 5 a)` (exit 0).
2. `open Classical` is **file-local**: it does not travel through
   `public import`. The no-Classical def probe imports `Phase36Comp`
   (which itself has `open Classical` at `Phase36Comp.lean:34`) and still
   fails — so the defining file must open it itself, before the def.
   Committed file does (`Phase37Sharp.lean:32` before `:35`). ✓
3. `noncomputable def` is mandatory and present (would be anyway:
   `discLogFour` is noncomputable, `Classical.choose`,
   `Phase15HDBridge.lean:52`).
4. Dropping `Squarefree` buys **no** decidability: `Squarefree` is decidable
   (`Nat.instDecidablePredSquarefree`, Phase 36 probe), and Phase 36's
   Korselt `∀r` conjunct already forced Classical there. Net: unchanged,
   Classical-only in both phases. Optional robustness (restrict `∀ r e` to
   prime powers dividing `M`) would make it decidable but buys nothing
   semantically since the def is noncomputable regardless. **Keep as is.**
5. Instance-mixing is harmless: `Finset.mem_filter` characterizes membership
   instance-free; `mem_sharpCompHitDivsFour_iff` (bonus above) is the clean
   interface for consumers.

## 4. Import audit — `Phase36Comp` alone suffices (Phase 37 improvement)

`Scratch_sharp.lean` and `Probe_actual_edges.lean` import **only**
`ProofGen.Erdos479.Phase36Comp` and everything elaborates:
`CompositeSharp`/`composite_spectrum_mem_A` (via Phase 13 → Phase 12 →
Phase 11 → Phase 10, `Phase11DivisorSpectrum.lean:5`),
`compositeSharp_of_squarefree_carmichael` (Phase 13, `:32`),
`discLogFour`/`ordFour`/`discLogFour_spec` (via Phase 35 top chain →
Phase 15), `compHitDivsFour`/`CompSupplyHypFour` (Phase 36 itself),
`solutionSet_eq_A`. The committed file's single import
(`Phase37Sharp.lean:3`) is therefore sufficient — unlike Phase 36, where
"Phase 13 alone" was a trap (Phase 36 S3 §4). No import defect.

## 5. Subset proof & the filter-order trap (lead item 3)

Phase 36 filter (`Phase36Comp.lean:38-41`), 6 conjuncts in order:
`1<M`, `Odd`, `Squarefree`, `Coprime`, `Korselt (∀r…)`, `class`.
Sharp filter, 5 conjuncts: `1<M`, `Odd`, `Coprime`, `CompositeSharp`, `class`.

`Finset.mem_filter.mp` gives `⟨dvdMem, ⟨h1, h2, h3, h4, h5, h6⟩⟩`
(right-nested `And`). Validated projection indices
(`Probe_extract.lean`, exit 0, projection-style proof):

```
comp : .2.1 = 1<M   .2.2.1 = Odd        .2.2.2.1 = Squarefree
       .2.2.2.2.1 = Coprime   .2.2.2.2.2.1 = Korselt   .2.2.2.2.2.2 = class
```

Positions shift by one after `Odd`: sharp conjunct 3 is `Coprime`
(comp conjunct 4), sharp conjunct 4 is `CompositeSharp` (**derived**, not
copied), sharp conjunct 5 is `class` (comp conjunct 6). A positionwise copy
fails. The flattened `obtain ⟨hMdvdNat, hM1, hModd, hsqf, hcop, hcarm, hclass⟩`
plus reconstruction `⟨hMdvdNat, hM1, hModd, hcop, hsharp, hclass⟩` (committed
`:62-65`) is correct; `hsqf`/`hcarm` are consumed only by
`compositeSharp_of_squarefree_carmichael hModd hsqf hcarm`
(`Phase13FactorizedTarget.lean:32-34`; `p` implicit, inferred from the
target tuple position). The subset is **unconditional** (no `hk_even`, no
admissibility) — a pure filter rewrite — signature `(k : ℤ) (p : ℕ)` explicit
in both committed and scratch versions. ✓

**Strictness (subset is proper in general — independently checked).**
Toy census (§6) finds sharp-only hits; smallest hand-verifiable exhibit:
`k=34, p=5, M=33`. `4^5−34 = 990 = 33·30`; `p=5` admissible
(`ord₅(4)=ord₅(34)=2`, `5∤34`), `a=1`, `d=2`, `33≡1 [MOD 2]`, `Odd`,
`Coprime 5 33`. `CompositeSharp 5 33`: prime-power divisors of 33 are
`3,11` (e=1 only); `ord₃(4)=1`, `ord₁₁(4)=5`, both divide `5·32=160`. ✓
But Korselt fails at `r=11`: `10 ∤ 32`, so `33 ∉ compHitDivsFour 34 5`.
(Honest label: Python census + hand arithmetic, not a Lean membership
proof.) This corroborates the novelty audit's "strict in general" claim.
At predicate level, non-squarefree allowance is also real:
`CompositeSharp 3 9` holds (`ord₃(4)=1`, `ord₉(4)=3 ∣ 3·8=24`) while
`Squarefree 9` fails — but S3's toy box found **no** non-squarefree
sharp-only hit (all 7 were squarefree non-Korselt), so "covers prime
powers" means *admits them iff the order condition holds*, not that such
hits occur in searched boxes (see T5).

## 6. Trap audit

**T1 — `M = 1`: `CompositeSharp p 1` vacuous, filter excludes. CLEARED.**
`r^e ∣ 1` with `r` prime, `e ≥ 1` is impossible (`r^e ≥ r ≥ 2`), so
`CompositeSharp p 1` is vacuously true. Compiled scratch proof
(`compositeSharp_one`): `Nat.le_of_dvd` gives `r^e ≤ 1`, contradicted by
`r^1 ≤ r^e` and `2 ≤ r`. But filter conjunct 1 (`1 < M`) excludes `M=1`:
actual-def probe `example : (1:ℕ) ∉ sharpCompHitDivsFour k p := by simp […]`
exit 0. The conjunct is load-bearing: `composite_spectrum_mem_A` requires
`1 < M`, and without it `M=1` (whenever `1 ≡ a [MOD d]`) would pollute the
set with a hit yielding no usable `2pM` step.

**T2 — `M = 0` bonus vacuity. CLEARED.** `CompositeSharp p 0` is also
vacuously true (every `r^e ∣ 0`, and `p·(0−1) = 0` in `ℕ`, `x ∣ 0`) —
compiled scratch example (`by intro …; simp`). Doubly excluded: `1 < 0`
false, and `0 ∉ n.divisors` for `n ≠ 0` (`Nat.mem_divisors` needs `0 < n`
for membership via `∣ ∧ ≠ 0`; `divisors 0 = ∅`).

**T3 — `4^p = k` (natAbs = 0) and subset extraction. CLEARED.**
`Nat.divisors_zero : Nat.divisors 0 = ∅`, so the sharp set is `∅`.
Actual-def probe: `example : sharpCompHitDivsFour 64 3 = ∅ := by simp […]`
exit 0 (inherited Phase 36 T4 context: `p=3` is admissible for `k=64` yet
`4^3−64=0`; harmless — supply quantifies `∃p>B` per bound, and
`mem_A_of_sharpCompHit` is vacuous there). Subset extraction indices
validated in §5 (projection probe exit 0).

**T4 — Prime `M` are NOT excluded (naming trap, inherited + amplified).**
Nothing requires `M` composite. Prime `M=q` (odd) satisfies
`CompositeSharp p q` for **every** `p`: only prime-power divisor is
`q^1=q`, and `orderOf (4:ZMod q) ∣ q−1 ∣ p(q−1)` (`q≠2` gives `4≠0` in
`ZMod q`). Compiled scratch lemma (`Probe_prime_sharp.lean`, exit 0,
axioms standard):

```lean
theorem compositeSharp_of_prime {p q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    CompositeSharp p q
```

(Proof pitfall encountered and fixed in probe: `subst hrq` with `hrq : r = q`
eliminates `q` itself — subsequent `unknownIdentifier q`. Use
`rw [hrq] at hdiv ⊢` instead. Only relevant if this optional lemma is
upstreamed.) Consequences: (i) prose calling hits/definition "composite"
overstates novelty exactly as Phase 36 T5 — prime hits (including `q ≤ p`,
outside `hitPrimeDivsFour` packaging) are included; (ii) `SharpCompSupplyHypFour`
is weaker the other way too — the Phase 36 prose argument that prime-hit
supply witnesses are hits transfers (`hitPrime ⊆ comp ⊆ sharp`, with the
first inclusion Phase 36 prose, the second compiled here; the prime lemma
above gives the sharp inclusion directly modulo filter bookkeeping, not
formalized as a subset lemma in scratch). Toy census corroborates: 52/59
sharp hits are prime (§6 census). **Recommendation:** keep the definition
(weaker hypothesis ⇒ stronger infinitude theorem), fix prose (§7-R2); if a
genuinely composite variant is wanted, define it separately — do not
strengthen this filter. Note the committed header (`:17-18`) does not warn
about prime inclusion; Phase 36's header did.

**T5 — Non-squarefree `M`: "sharpness covers prime powers" precision.**
`CompositeSharp` quantifies over **all** `r^e ∣ M`, including `e ≥ 2` and
`s = M` itself when `M` is a prime power — so non-squarefree `M` are
*admissible to the filter* exactly when
`orderOf (4:ZMod (r^e)) ∣ p·(M−1)` for every such `r^e`. That is the
correct reading of `Phase37Sharp.lean:18`; it is not a blanket guarantee.
S3 toy census: sharp-only hits found were 7, all squarefree
non-Korselt, 0 non-squarefree (box `p ≤ 13`). Whether non-squarefree
sharp divisor hits occur at larger sizes is a census question (parallel
S1), not settled here.

**T6 — Junk values off admissibility. CLEARED.** The def is total for all
`(k,p)` (junk `discLogFour`, `[MOD 0]` collapse at `p=0`, etc., inherited
Phase 36 T6). No leak: `mem_A_of_sharpCompHit` extracts
`p.Prime ∧ 2 < p` and `discLogFour_spec` from `hp`; infinitude only
quantifies admissible `p`. The subset lemma holds even in junk regimes —
correctly, since it is a filter-to-filter rewrite with no admissibility
hypothesis.

**T7 — `hk1`/`k≠0` bookkeeping. CLEARED with doc nit.** Committed theorem
(`:82-85`) assumes `(hk_even) (hk1 : k ≠ 1)`; docstring at `:81` says
"(even k≠0, k≠1)" although `k ≠ 0` is **not** a hypothesis (same nit as
Phase 36 R3, inherited verbatim). Scratch variant deriving `hk1` from
`hk_even` alone (`¬Even (1:ℤ)` by `decide`) compiles (§2 bonus), so
`k ≠ 1` is redundant and `k ≠ 0` is unnecessary for the implication
(`k≠0` matters only supply-side, via admissibility). Recommend deleting
"k≠0," from the docstring (§7-R1); statement mirroring Phase 36 is fine.

**T8 — `ordFour` vs `orderOf (4:ZMod p)` defeq. CLEARED, mild fragility.**
`ha_lt`/`hclass` cross by unfolding the plain def `ordFour`
(`Phase15HDBridge.lean:48`) — compiled in committed file and scratch.
If `ordFour` is ever made `irreducible`, `mem_A_of_sharpCompHit`'s
application sites break first (canary). Acceptable.

**T9 — `hMdvd` cast. CLEARED.** `Nat.mem_divisors` gives
`M ∣ natAbs ∧ natAbs ≠ 0`; only `.1` needed; route A compiled (§2).

**T10 — Witness bound `2pM > B`. CLEARED.** `B < p`, `1 < M` ⟹
`2·p·M ≥ 4p > p > B`; `nlinarith [hpB, hM1]` compiles (committed `:92-93`,
scratch). `(Finset.mem_filter.mp hM).2.1` for `hM1` is the correct first
projection in both filters (conjunct 1 in both). ✓

**T11 — Header `∀r^e‖M` notation (`Phase37Sharp.lean:12`).** The def is
`∀ r e, … → r^e ∣ M → …` (`Phase10ReciprocalNetworks.lean:298`). `‖`
(typically exact divisibility `∥`) misstates the quantifier range.
Prose nit only; the Lean def is authoritative.

## Census (Python, toy box only — independent S3 check)

`census_sharp.py` mirrors the Lean predicates exactly (multiplicative
orders mod `p` and mod `r^e`, existence-checked discrete log `a < d`,
divisor enumeration of `|4^p − k|`, all filter conjuncts) over even
`k ∈ [−40,80] ∖ {0}`, primes `p ≤ 13`, and **semantically verifies** every
sharp hit by `2^(2pM) ≡ k [MOD 2pM]`:

```
PMAX=13 sharp_hits=59 sharp_only(not comp)=7 comp_not_sharp=0 verified_in_A=59
sharp_only (k,p,d,a,M,comp,sqf,korselt):
  (4,11,5,1,1271) (4,13,6,1,85) (4,13,6,1,20485) (16,7,3,2,341)
  (16,11,5,2,1387) (34,5,2,1,33) (44,7,3,2,215)   — all sqf=True, korselt=False
sharp_only by kind: nonsquarefree=0, squarefree_but_nonKorselt=7
prime M among sharp hits: 52/59
k=64,p=3: disc_log=0, |4^3−64|=0, divisors=[]
```

Reading: in this box `comp ⊆ sharp` holds with 7 strict witnesses (all
composite, squarefree, 2–3 prime factors, Korselt failing because some
`ord_r(4)` is a proper divisor of `r−1` and/or the extra factor `p`
absorbs the quotient — cf. `M=33` in §5), zero reverse failures, all hits
genuinely in `A k`. No counterexample to any audited statement. This is
illustrative only; no equidistribution or infinitude claim is made.

## 7. Findings ledger & recommendations

**No blocking defects found in the committed `Phase37Sharp.lean`.**
Open recommendations (all prose/optional, none blocking):

- **R1 (docstring, T7):** delete "k≠0," from `Phase37Sharp.lean:81`
  (or adopt the compiled no-`hk1` variant). Statement unchanged either way.
- **R2 (terminology, T4/T5):** qualify "composite hits" (`:17-19,34`):
  state explicitly that prime `M` are included (compiled
  `compositeSharp_of_prime` above), that non-squarefree `M` are admitted
  iff the prime-power order conditions hold, and that
  `SharpCompSupplyHypFour` is weaker than both Carmichael supply
  (compiled bridge) and prime-hit supply. Novelty accounting must not
  count prime hits as new mechanism.
- **R3 (header notation, T11):** `:12` `∀r^e‖M` → `∀ r e, r^e ∣ M`.
- **R4 (optional upstreaming, compiled):** `mem_sharpCompHitDivsFour_iff`
  and `compositeSharp_of_prime` (scratch, exit 0) if future census work
  needs the interface / the prime-inclusion warning formalized. Integrator's
  choice; the infinitude chain does not need them.
- **R5 (no churn):** keep committed proof forms (`apply` + two goals;
  `obtain ⟨M,hM⟩` bridge). Scratch `refine`/`hne.mono` variants are
  equivalent; renaming the bridge to the scratch dot-name would break
  `AxiomAudit.lean:686` wiring for no benefit.
- **R6 (scope):** header claim `:13` (squarefree sharp = ord-Korselt) is
  S2 theory, not used by any proof in this file (mem needs only
  `CompositeSharp` assumption; subset needs only Carmichael⟹sharp).
  Flagged so reviewers do not mistake it for a file-level dependency.

## 8. Evidence index

| Check | Artifact | Result |
|---|---|---|
| Full replica importing only `Phase36Comp`: def, mem, subset, supply, bridge, infinitude, iff, no-`hk1` variant, `compositeSharp_one`, `CompositeSharp p 0`, `1∉`, `64/3=∅` | `Scratch_sharp.lean` | **exit 0**; axioms `[propext, choice, Quot.sound]` ×7 |
| Decidability components (no Classical) | `Probe_decid_ok.lean` | **exit 0**; `Nat.decLt`, `instDecidablePredOdd`, `instDecidableCoprime`, `instDecidableModEq` |
| `CompositeSharp` decidability (no Classical) | `Probe_decid_fail.lean` | **exit 1**; `failed to synthesize DecidablePred fun M => CompositeSharp 5 M` (expected) |
| Sharp def without `open Classical` | `Probe_noClassical_def.lean` | **exit 1**; `synthInstanceFailed` full predicate (expected; proves file-locality) |
| With `open Classical` | `Probe_classical_synth.lean` | **exit 0**; `fun a => propDecidable (CompositeSharp 5 a)` |
| Nested-And projection indices | `Probe_extract.lean` | **exit 0**; axioms standard |
| Prime ⟹ sharp lemma | `Probe_prime_sharp.lean` | **exit 0**; axioms `[propext, choice, Quot.sound]` |
| Actual committed def: `1∉`, `64/3=∅`, signatures, axioms | `Probe_actual_edges.lean` (imports `Phase37Sharp`) | **exit 0**; 4 theorems standard axioms |
| Committed file in place | `lake env lean ProofGen\Erdos479\Phase37Sharp.lean` | **exit 0**, no output |
| Semantic census + strictness exhibit `(34,5,33)` | `census_sharp.py` | 59 sharp hits, 7 sharp-only, 0 reverse, 59/59 verified ∈ `A k` |

**Sign-off.** The sharp formalization plan is sound as committed:
the definition elaborates (Classical load-bearing for exactly one
conjunct), `mem_A_of_sharpCompHit` matches Phase 11 exactly with no
weakened statement, Carmichael ⊆ sharp is proved unconditionally with the
filter-order trap correctly handled, and `SharpCompSupplyHypFour ⟹`
infinite is proved. Remaining actions are prose-level (R1–R3); the
hypothesis `SharpCompSupplyHypFour` itself remains open — nothing here
proves or disproves it.
