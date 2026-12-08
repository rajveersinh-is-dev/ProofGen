# Phase 39 — Density Derivation Red Team (S3)

**Scope.** Audit of the lead's planned derivation

> `DensityHypFour k ⟹ Tendsto (sumInvPrimeFour k) atTop atTop`

by geometric blocks, against
`ProofGen.Erdos479.Phase38DivEquid` (`admLeFour`, `mem_admLeFour_iff`,
`admLeFour_mono`, `admLeFour_filter_le` at `:81-89`,
`sumInvPrimeFour` at `Phase20AbcBridge.lean:166-167`):

- `DensityHypFour k := ∃ c > 0, ∃ X₀, ∀ X ≥ X₀,
  c * (Nat.primeCounting X : ℝ) ≤ ((admLeFour k X).card : ℝ)`;
- two-sided eventual π bounds from PNT;
- harmonic divergence;
- right-closed geometric blocks `(X_j, X_{j+1}]`, `X_j = R^j * Y` (or
  `Y * R^j`; the repo uses the latter — multiplication commutes, pick one
  convention and stay with it), block-card subtraction, disjoint
  `biUnion` summation.

**Method.** No repo Lean was edited by S3. All checks are scratch files in
`C:\Users\davea\AppData\Local\Temp\opencode\` compiled with
`lake env lean <file>` from the repo root
(`Phase39Scratch1–5.lean`, evolution in §8; `Phase39Axioms.lean`).
`Phase39Scratch5.lean` (336 lines, namespace `Scratch39`) is a *complete
independent re-derivation* importing only
`ProofGen.Erdos479.Phase38DivEquid`,
`Mathlib.NumberTheory.LSeries.WeakPNT`,
`Mathlib.Analysis.PSeries`, and it compiles clean (§8).

**Discovery (load-bearing for how to use this report).**
`ProofGen/Erdos479/Phase39Density.lean` already exists at HEAD
(`f574592`, "Phase 39: reciprocal divergence from positive density
formalized"), wired into `Main.lean:402-407` (item 49) and
`ProofGen.lean`. S3 audited it directly (§7) *and* re-derived the same
theorem independently in scratch (§§1–6). The two proofs agree on every
mathematical choice (right-closed blocks, `R > 16/c`, base `Y ≥ R`,
`K = c/(4L)` per-block constant) and differ only in factorization
(repo: `hπhalf` + `card_filter_add_card_filter_not`; scratch:
abstract `block_numeric` + `sdiff`). **Do not port scratch5 wholesale
into `ProofGen.Erdos479`** — its declaration names
(`DensityHypFour`, `primeCounting_bounds_eventually`,
`card_admLeFour_le_primeCounting`, …) collide with the repo module;
scratch5 is a cross-check, not a second copy. S3 did not run
`lake build` (integrator obligation; the committed verification report
claims exit 0, `research/phase39/PHASE39_VERIFICATION_REPORT.md:9-12` —
not re-run by S3). One cosmetic warning exists in the repo file (§7).

## Verdict summary

| Item | Verdict |
|---|---|
| `DensityHypFour` shape (`∃c>0`, `∀X≥X₀`, cast card) | **PASS** — compiles verbatim (repo `:33-35`, scratch §3). No `c ≤ 1` needed |
| π bounds from `Nat.isEquivalent_primeCounting` | **PASS** — exact name/statement in §1; nat form `∃X₀ ∀X≥X₀, X/(2 log X) ≤ πX ≤ 2X/logX` compiled both ways (scratch `lt_div_iff₀` route §1; repo `Metric.tendsto_nhds` route §7) |
| Harmonic divergence | **PASS, exact name found** — `Real.tendsto_sum_range_one_div_nat_succ_atTop` (§2). Prompt candidate `tendsto_sum_range_one_div_natCast_atTop` **does not exist**; `Real.not_summable_one_div_natCast` exists but is a detour |
| Ratio `R > 2/c` (lead sketch) | **REJECT as stated** with the `[1/2, 2]` π bounds: needs `R > 16/c` (§3). Any large nat `R` works (`exists_nat_gt`), so cost is nil |
| Base point `X₀` from DensityHyp alone | **REJECT** — must enlarge to `Y ≥ max X₀ Xπ 3 R`. Two reasons: `log ≤ 0` at small points, and `log X_{j+1} ≤ 2 log X_j` at `j=0` needs `log R ≤ log Y` (§3) |
| Left-closed blocks `[X_j, X_{j+1})` (lead sketch) | **REJECT / avoid** — endpoint `π(X−1)` friction. Right-closed `(X_j, X_{j+1}]` gives exact card subtraction (§4) |
| Block card `= A(X_{j+1}) − A(X_j)` | **PASS, two compiled routes** (§4): repo uses `Finset.card_filter_add_card_filter_not` + `admLeFour_filter_le`; scratch uses `sdiff` + `Finset.card_sdiff_of_subset` (note: plain `Finset.card_sdiff` has the wrong form `#(t\s) = #t − #(s∩t)`) |
| `A(X) ≤ π(X)` | **PASS** — needs a new lemma (not in Phase38); two compiled routes (§4) |
| Disjoint `biUnion` sum bound | **PASS** — `Finset.sum_biUnion` + `Finset.sum_le_sum_of_subset_of_nonneg`; pairwise disjointness by `omega` after pow monotonicity (§5) |
| Per-block numeric estimate | **PASS** — abstract real lemma `block_numeric` compiled (§6); repo route `hπhalf` also compiled (§7) |
| Final `Tendsto` assembly | **PASS** — choose `J` from harmonic at `b/K`, `filter_upwards [eventually_ge_atTop (R^J*Y)]` (§6) |
| `DensityHypFour k` itself | **OPEN — not proved here.** This audit validates only the implication. Density is GRH-Chebotarev strength (S1/S2 reports); no truth claim made |

**Bottom line.** The lead's architecture is correct, with three
corrections that are all forced by the coarse `[1/2,2]` π bounds and by
`j = 0`: take `R > 16/c` (not `2/c`), enlarge the base to
`Y ≥ max X₀ Xπ 3 R`, and use right-closed blocks. With those, every
step compiles in scratch5 and matches the already-integrated
`Phase39Density.lean`.

---

## 1. π bounds from PNT: exact Mathlib statement

`Mathlib/NumberTheory/LSeries/WeakPNT.lean:140-144` (namespace `Nat`):

```lean
theorem Nat.isEquivalent_primeCounting :
    (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop] fun x ↦ x / Real.log x
```

(`#check` output in scratch1:
`(fun x => ↑(π ⌊x⌋₊)) ~[atTop] fun x => x / Real.log x`, with `π` the
`scoped Nat.Prime` notation for `Nat.primeCounting`,
`Mathlib/NumberTheory/PrimeCounting.lean:56-62`. Prefer spelling
`Nat.primeCounting` in repo code.)

Derivation of the nat form (compiled verbatim in scratch5): turn the
equivalence into ratio `→ 1` via
`Asymptotics.isEquivalent_iff_tendsto_one` (needs eventual
`x / log x ≠ 0`, from `x > 2`), trap the ratio in `(1/2, 2)` eventually
(`Ioi_mem_nhds`/`Iio_mem_nhds`), take a real threshold, pick nat
`N ≥ Y`, `X₀ = max N 3`, specialize at `(X : ℝ)` using
`Nat.floor_natCast`, then `lt_div_iff₀`/`div_lt_iff₀` with
`0 < X / log X`:

```lean
theorem primeCounting_bounds_eventually :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (X : ℝ) / (2 * Real.log X) ≤ (Nat.primeCounting X : ℝ) ∧
        (Nat.primeCounting X : ℝ) ≤ 2 * (X : ℝ) / Real.log X := by
  have hz : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
    have hlog : 0 < Real.log x := Real.log_pos (by linarith)
    exact div_ne_zero (by linarith : x ≠ 0) hlog.ne'
  have hratio := (isEquivalent_iff_tendsto_one hz).mp Nat.isEquivalent_primeCounting
  have hlo : ∀ᶠ x : ℝ in atTop,
      (1 / 2 : ℝ) < (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x) := by
    have h := hratio.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
    filter_upwards [h] with x hx
    exact hx
  have hhi : ∀ᶠ x : ℝ in atTop,
      (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x) < 2 := by
    have h := hratio.eventually (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num))
    filter_upwards [h] with x hx
    exact hx
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (hz.and (hlo.and hhi))
  obtain ⟨N, hN⟩ := exists_nat_ge Y
  refine ⟨max N 3, fun X hX => ?_⟩
  have hNX : N ≤ X := le_trans (le_max_left N 3) hX
  have h3X : 3 ≤ X := le_trans (le_max_right N 3) hX
  have hYX : Y ≤ (X : ℝ) := le_trans hN (by exact_mod_cast hNX)
  obtain ⟨-, hloX, hhiX⟩ := hY (X : ℝ) hYX
  simp only [Nat.floor_natCast] at hloX hhiX
  have hlogpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hpos : 0 < (X : ℝ) / Real.log X := by
    apply div_pos _ hlogpos
    exact_mod_cast (by omega : 0 < X)
  have hlo2 : (1 / 2 : ℝ) * ((X : ℝ) / Real.log X) < (Nat.primeCounting X : ℝ) :=
    (lt_div_iff₀ hpos).mp hloX
  have hhi2 : (Nat.primeCounting X : ℝ) < 2 * ((X : ℝ) / Real.log X) :=
    (div_lt_iff₀ hpos).mp hhiX
  constructor
  · have heq : (X : ℝ) / (2 * Real.log X) = (1 / 2 : ℝ) * ((X : ℝ) / Real.log X) := by
      field_simp
    rw [heq]
    exact le_of_lt hlo2
  · have heq : (2 : ℝ) * ((X : ℝ) / Real.log X) = 2 * (X : ℝ) / Real.log X := by
      rw [mul_div_assoc]
    rw [← heq]
    exact le_of_lt hhi2
```

Notes:

- The floor is the only real→nat friction; `Nat.floor_natCast`
  (`⌊(X:ℝ)⌋₊ = X`) discharges it at nat points. There is no need to
  work with real `x` and `⌊x⌋₊` endpoints — keep all block endpoints
  nat (§3).
- `X₀ = max N 3` is essential: below `e`, `Real.log X ≤ 0` and every
  division inequality flips or is junk. The same `≥ 3` (indeed
  `≥ R`, §3) must be folded into the block base `Y`.
- The repo proof (`Phase39Density.lean:37-87`) instead traps the ratio
  by `dist < 1/2` (`Metric.tendsto_nhds`), giving ratio ∈ `(1/2, 3/2)`,
  then weakens the upper bound to `2`. Also compiled; scratch route
  above avoids `abs` case work. Either is fine — do not mix.

## 2. Harmonic divergence: exact name

`Mathlib/Analysis/PSeries.lean:359-360` (namespace `Real`):

```lean
theorem Real.tendsto_sum_range_one_div_nat_succ_atTop :
    Tendsto (fun n => ∑ i ∈ Finset.range n, (1 / (i + 1) : ℝ)) atTop atTop
```

`#check` prints the term as `1 / (↑i + 1)`. The prompt's candidate
`tendsto_sum_range_one_div_natCast_atTop` does not exist.
`Real.not_summable_one_div_natCast` (`PSeries.lean:355`) does exist
but routing through it (`not_summable_iff_tendsto_nat_atTop_of_nonneg`
+ `summable_nat_add_iff`) is exactly the proof of the lemma above —
use the lemma. The ℚ-valued `harmonic` (`NumberTheory/Harmonic/Defs`)
plus real casts is pure friction; avoid.

Wrapper to the `((j : ℝ) + 1)⁻¹` form used per-block (compiled;
`Tendsto.congr` + `one_div`, no `push_cast` needed because Mathlib's
term is already `1 / (↑i + 1)`):

```lean
theorem tendsto_sum_range_add_one_inv :
    Tendsto (fun J : ℕ => ∑ j ∈ Finset.range J, ((j : ℝ) + 1)⁻¹) atTop atTop := by
  have h := Real.tendsto_sum_range_one_div_nat_succ_atTop
  refine h.congr (fun J => ?_)
  apply Finset.sum_congr rfl
  intro j _
  rw [one_div]
```

Why harmonic (not the `J / log X` shortcut): per block the term is
`≈ c/(4 log X_{j+1}) ≈ c/(4((j+1) log R + log Y))`, whose sum over
`j < J` is `≈ (c/4 log R) * log J` with `J ≈ log_R (X/Y)` — i.e.
`loglog X` divergence. Any bound replacing `log X_{j+1}` by `log X_J`
loses exactly this and tends to `0`; the `1/(j+1)` comparison is
load-bearing.

## 3. Density hypothesis shape and parameter choices

Compiled definition (repo `:33-35` identical modulo notation):

```lean
def DensityHypFour (k : ℤ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    c * (Nat.primeCounting X : ℝ) ≤ ((admLeFour k X).card : ℝ)
```

Parameter choices (compiled fragment, scratch5):

```lean
  obtain ⟨c, hc, Xd, hXd⟩ := hDens
  obtain ⟨Xp, hXp⟩ := primeCounting_bounds_eventually
  obtain ⟨R, hRgt⟩ := exists_nat_gt (max (16 / c) 2)
  have hR16 : 16 / c < (R : ℝ) := lt_of_le_of_lt (le_max_left _ _) hRgt
  have hR2r : (2 : ℝ) < (R : ℝ) := lt_of_le_of_lt (le_max_right _ _) hRgt
  have hR2 : 2 < R := by exact_mod_cast hR2r
  have hRposR : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have h4R : 4 / (R : ℝ) ≤ c / 4 := by
    have hcR : 16 ≤ (R : ℝ) * c := by
      have h := (div_lt_iff₀ hc).mp hR16
      linarith [h]
    rw [div_le_iff₀ hRposR]
    linarith [hcR]
  obtain ⟨Y, hYXp, hYXd, hY3, hYR⟩ :
      ∃ Y : ℕ, Xp ≤ Y ∧ Xd ≤ Y ∧ 3 ≤ Y ∧ R ≤ Y :=
    ⟨max (max (max Xd Xp) 3) R, by omega, by omega, by omega, by omega⟩
```

### 3.1 Why `R > 16/c`, not `2/c`

With `π(t) ∈ [t/(2 log t), 2t/log t]` (factor-4 slop) and
`L_j = log X_j`, `L_{j+1} ≤ 2 L_j` (§6):

```
π_j / π_{j+1} ≤ (2 X_j / L_j) / (X_{j+1} / (2 L_{j+1}))
             = (4/R) * (L_{j+1}/L_j) ≤ 8/R.
```

Block count `≥ c·π_{j+1} − π_j ≥ π_{j+1}(c − 8/R)`; keeping half,
`8/R ≤ c/2 ⇔ R ≥ 16/c`. Equivalently in the divided form of §6,
`c/2 − 4/R ≥ c/4 ⇔ 4/R ≤ c/4 ⇔ R ≥ 16/c` (the `h4R` above).
The lead's `R > 2/c` would only suffice with π ratio bounds
`(1±ε)` with `ε` small *and* `log(R^{j+1}X₀)/log(R^j X₀) → 1`
uniformly — not available from the stated `[1/2,2]` bounds at `j=0`.
Since `R` is ours to choose (`exists_nat_gt`), `16/c` costs nothing.
No hypothesis `c ≤ 1` is needed: if `c > 1` the hypothesis is
eventually contradictory with `A(X) ≤ π(X)`, but the implication
proof never uses `c ≤ 1` (it derives the per-block bound directly).

### 3.2 Why enlarge the base to `Y ≥ R`

- `Y ≥ 3` (and `≥ Xπ`, `≥ Xd`): π bounds and DensityHyp must both
  apply at every endpoint `X_j, X_{j+1}`; `log` must be positive.
- `Y ≥ R`: then `log R ≤ log Y ≤ L_j` for all `j ≥ 0`, hence
  `L_{j+1} = L_j + log R ≤ 2 L_j` uniformly, including `j = 0`.
  With the un-enlarged `X₀`, the ratio `L_1/L_0 = 1 + log R/log X₀`
  is an uncontrolled constant (and `log X₀ ≤ 0` is possible).
  Discarding the finite initial segment `(0, Y]` does not affect
  `Tendsto … atTop`.

`R` nat (not real) is also load-bearing: endpoints `R^j * Y` are exact
nats, `log ((R^j * Y : ℕ) : ℝ) = j log R + log Y` is exact
(`Real.log_mul`, `Real.log_pow`, §6), and `X_{j+1} = R * X_j` exactly.
Real ratio + floors would reintroduce every off-by-one the nat choice
avoids.

## 4. Blocks: right-closed, exact card subtraction, `A(X) ≤ π(X)`

Define blocks over the *upper* endpoint's `admLeFour` (not over
`admLeFour k X` as in the lead sketch):

```
B_j := (admLeFour k X_{j+1}).filter (fun p => X_j < p)        -- (X_j, X_{j+1}]
```

Cardinals are then independent of the outer `X ≥ X_J` (subset via
`admLeFour_mono`, §5), and subtraction is exact. The lead's
left-closed `[X_j, X_{j+1})` over `admLeFour k X` needs
`A(X_{j+1} − 1) ≥ c·π(X_{j+1} − 1) ≥ c·π(X_{j+1}) − c` — true
(`π(X−1) ≥ π(X) − 1`) but an extra lemma plus two `admLeFour_filter_le`
rewrites; and DensityHyp at `X_{j+1}` counts the endpoint prime that
the left-closed block excludes. Right-closed avoids all of it.

**Route A (repo, `Phase39Density.lean:238-255`).**
`Finset.card_filter_add_card_filter_not` splits
`#(filter (· ≤ X_j)) + #(filter (¬ · ≤ X_j)) = #(admLeFour k X_{j+1})`;
`admLeFour_filter_le` (Phase38 `:81-89`:
`(admLeFour k X).filter (· ≤ B) = admLeFour k B` for `B ≤ X`) rewrites
the first term; `filter_congr` + `not_le` identifies the second with
`B_j`; cast by `congrArg (Nat.cast (R := ℝ))`, `push_cast`, `linarith`.

**Route B (scratch5, independent).** The set identity holds with no
`A ≤ B` hypothesis at all; the card version needs it only for
`Finset.card_sdiff_of_subset` (`Mathlib/Data/Finset/Card.lean:598`;
plain `Finset.card_sdiff` is `#(t\s) = #t − #(s∩t)` — wrong form here):

```lean
theorem admLeFour_filter_gt_eq_sdiff {k : ℤ} {A B : ℕ} :
    (admLeFour k B).filter (fun p => A < p) = admLeFour k B \ admLeFour k A := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_sdiff, mem_admLeFour_iff]
  constructor
  · rintro ⟨⟨hpB, hpAdm⟩, hpA⟩
    refine ⟨⟨hpB, hpAdm⟩, fun h => ?_⟩
    omega
  · rintro ⟨⟨hpB, hpAdm⟩, h⟩
    refine ⟨⟨hpB, hpAdm⟩, ?_⟩
    by_contra hpA
    push Not at hpA
    exact h ⟨hpA, hpAdm⟩

theorem card_admLeFour_filter_gt {k : ℤ} {A B : ℕ} (hAB : A ≤ B) :
    ((admLeFour k B).filter (fun p => A < p)).card =
      (admLeFour k B).card - (admLeFour k A).card := by
  rw [admLeFour_filter_gt_eq_sdiff, Finset.card_sdiff_of_subset (admLeFour_mono hAB)]
```

**`A(X) ≤ π(X)`** (new lemma, both routes compiled). Scratch5 via
`primesLE` (`Nat.primesLE_card_eq_primeCounting`,
`PrimeCounting.lean:261-262`):

```lean
theorem admLeFour_subset_primesLE (k : ℤ) (X : ℕ) :
    admLeFour k X ⊆ X.primesLE := by
  intro p hp
  rw [mem_admLeFour_iff] at hp
  rw [Nat.mem_primesLE]
  exact ⟨hp.1, hp.2.1⟩

theorem card_admLeFour_le_primeCounting (k : ℤ) (X : ℕ) :
    (admLeFour k X).card ≤ Nat.primeCounting X := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  exact Finset.card_le_card (admLeFour_subset_primesLE k X)
```

Repo route (`:90-101`) uses
`Nat.primeCounting_eq_primeCounting'_succ` +
`Nat.count_eq_card_filter_range` and membership in
`(range (X+1)).filter Nat.Prime` — equivalent. The prime component is
`hpAdm.1` from `admissibleFourPrimes` (`Phase9:40-41`).

**Per-block reciprocal bound** (both routes compiled): each
`p ∈ B_j` has `p ≤ X_{j+1}` and `0 < p` (admissible ⟹ prime `> 2`;
repo derives it even more cheaply from `0 ≤ X_j < p`), so
`(X_{j+1}:ℝ)⁻¹ ≤ (p:ℝ)⁻¹` by `inv_anti₀`; summing constants,
`#(B_j)/(X_{j+1}:ℝ) = ∑_{B_j} (X_{j+1})⁻¹ ≤ ∑_{B_j} p⁻¹`
(`Finset.sum_const`, `nsmul_eq_mul`, `div_eq_mul_inv`). Scratch form:

```lean
theorem sum_inv_block_ge {k : ℤ} {A B : ℕ} :
    (((admLeFour k B).filter (fun p => A < p)).card : ℝ) / (B : ℝ) ≤
      ∑ p ∈ (admLeFour k B).filter (fun p => A < p), ((p : ℝ))⁻¹ := by
  have hterm : ∀ p ∈ (admLeFour k B).filter (fun p => A < p),
      ((B : ℝ))⁻¹ ≤ ((p : ℝ))⁻¹ := by
    intro p hp
    have hpAdm : p ∈ admissibleFourPrimes k :=
      (mem_admLeFour_iff.mp (Finset.mem_filter.mp hp).1).2
    have hpB : p ≤ B := (mem_admLeFour_iff.mp (Finset.mem_filter.mp hp).1).1
    have hppos : (0 : ℝ) < (p : ℝ) := by
      obtain ⟨hprime, hp2, -, -⟩ := hpAdm
      exact_mod_cast (by omega : 0 < p)
    exact inv_anti₀ hppos (by exact_mod_cast hpB)
  calc (((admLeFour k B).filter (fun p => A < p)).card : ℝ) / (B : ℝ)
      = ∑ _p ∈ (admLeFour k B).filter (fun p => A < p), ((B : ℝ))⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ ∑ p ∈ (admLeFour k B).filter (fun p => A < p), ((p : ℝ))⁻¹ :=
        Finset.sum_le_sum hterm
```

## 5. Block partition: disjoint `biUnion` bound

Compiled in scratch5 (`sumInvPrimeFour_ge_sum_geo_blocks`) and,
inlined at `X_J` plus a monotonicity lemma, in the repo
(`hSJ`, `Phase39Density.lean:309-358`; that monotonicity lemma is
`sumInvPrimeFour_mono`, `:103-108`). Skeleton (scratch5):

```lean
  have hmono : ∀ {a b : ℕ}, a ≤ b → R ^ a * Y ≤ R ^ b * Y := by
    intro a b hab
    gcongr
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range J) : Set ℕ)
      (fun j => (admLeFour k (R ^ (j + 1) * Y)).filter (fun p => R ^ j * Y < p)) := by
    intro j _hj l _hl hjl
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpj hpl
    have hj1 : R ^ j * Y < p := (Finset.mem_filter.mp hpj).2
    have hj2 : p ≤ R ^ (j + 1) * Y :=
      (mem_admLeFour_iff.mp (Finset.mem_filter.mp hpj).1).1
    have hl1 : R ^ l * Y < p := (Finset.mem_filter.mp hpl).2
    have hl2 : p ≤ R ^ (l + 1) * Y :=
      (mem_admLeFour_iff.mp (Finset.mem_filter.mp hpl).1).1
    rcases lt_or_gt_of_ne hjl with h | h
    · have hle : R ^ (j + 1) * Y ≤ R ^ l * Y := hmono (by omega)
      omega
    · have hle : R ^ (l + 1) * Y ≤ R ^ j * Y := hmono (by omega)
      omega
  have hsub : (Finset.range J).biUnion
        (fun j => (admLeFour k (R ^ (j + 1) * Y)).filter (fun p => R ^ j * Y < p)) ⊆
      admLeFour k X := by
    intro p hp
    obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hp
    have hjJ : j < J := Finset.mem_range.mp hj
    have hpB : p ∈ admLeFour k (R ^ (j + 1) * Y) := (Finset.mem_filter.mp hpj).1
    exact admLeFour_mono (le_trans (hmono (by omega : j + 1 ≤ J)) hX) hpB
  calc (∑ j ∈ Finset.range J, ∑ p ∈ B_j, ((p : ℝ))⁻¹)
      = ∑ p ∈ (Finset.range J).biUnion B, ((p : ℝ))⁻¹ := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ p ∈ admLeFour k X, ((p : ℝ))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
    _ = sumInvPrimeFour k X := rfl
```

Friction notes: `Finset.sum_biUnion` wants
`Set.PairwiseDisjoint (↑s) t` — write it with an explicit
`Set.PairwiseDisjoint (↑(Finset.range J) : Set ℕ)` or the coercion is
ambiguous; `Function.onFun` must be unfolded before
`Finset.disjoint_left`; endpoint monotonicity is `gcongr`
(`1 ≤ R` in context).

## 6. Per-block numeric estimate and final assembly

Log facts (compiled fragments, scratch5). With
`L := log R + log Y > 0` (repo: `log Y + log R`, same):

```lean
    have hlog0eq : Real.log ((R ^ j * Y : ℕ) : ℝ) =
        (j : ℝ) * Real.log (R : ℝ) + Real.log (Y : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow,
        Real.log_mul (pow_ne_zero j (by exact_mod_cast (by omega : R ≠ 0)))
          (by exact_mod_cast (by omega : Y ≠ 0)), Real.log_pow]
    -- hlog1eq analogous with (j+1); then:
    have hL1le2 : Real.log ((R ^ (j + 1) * Y : ℕ) : ℝ) ≤
        2 * Real.log ((R ^ j * Y : ℕ) : ℝ) := by
      rw [hlog0eq, hlog1eq]
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      nlinarith [hlogRpos.le, hlogYpos.le, hlogRleY,
        mul_nonneg hj0 hlogRpos.le]
    have hL1leKbound : Real.log ((R ^ (j + 1) * Y : ℕ) : ℝ) ≤
        ((j : ℝ) + 1) * L := by
      -- difference is j * log Y ≥ 0; same nlinarith pattern
```

The whole real-number estimate, isolated as an abstract lemma
(compiled in scratch5; this is the cleanest factorization — inputs
are exactly: `4/R ≤ c/4`, `L₁ ≤ 2L₀`, `X₁ = R·X₀`, the two π bounds,
and `c·π₁ − π₀ ≤ card`):

```lean
theorem block_numeric {c Rr L0 L1 X0 X1 π0 π1 cardR : ℝ}
    (hc : 0 < c) (hRpos : 0 < Rr) (h4R : 4 / Rr ≤ c / 4)
    (hL0 : 0 < L0) (hL1 : 0 < L1) (hL1le : L1 ≤ 2 * L0)
    (hX0 : 0 < X0) (hX1eq : X1 = Rr * X0)
    (hπ1 : X1 / (2 * L1) ≤ π1) (hπ0 : π0 ≤ 2 * X0 / L0)
    (hcard : c * π1 - π0 ≤ cardR) :
    (c / 4) / L1 ≤ cardR / X1 := by
  have hX1 : 0 < X1 := by rw [hX1eq]; positivity
  have hB : 2 * X0 / (L0 * X1) ≤ (4 / Rr) / L1 := by
    rw [div_le_div_iff₀ (by positivity : (0:ℝ) < L0 * X1) hL1]
    have hX1' : (4 / Rr) * (L0 * X1) = 4 * L0 * X0 := by
      rw [hX1eq]
      field_simp
    rw [hX1']
    nlinarith [hL1le, hX0]
  have hterm1 : c / (2 * L1) ≤ c * π1 / X1 := by
    have h := mul_le_mul_of_nonneg_left hπ1 hc.le
    have heq : c * (X1 / (2 * L1)) / X1 = c / (2 * L1) := by
      field_simp
    have h2 : c * (X1 / (2 * L1)) / X1 ≤ c * π1 / X1 :=
      div_le_div_of_nonneg_right h hX1.le
    rwa [heq] at h2
  have hterm0 : π0 / X1 ≤ 2 * X0 / (L0 * X1) := by
    have h2 : π0 / X1 ≤ (2 * X0 / L0) / X1 :=
      div_le_div_of_nonneg_right hπ0 hX1.le
    have heq : (2 * X0 / L0) / X1 = 2 * X0 / (L0 * X1) := div_div _ _ _
    rwa [heq] at h2
  calc (c / 4) / L1 ≤ (c / 2 - 4 / Rr) / L1 := by
        apply div_le_div_of_nonneg_right _ hL1.le
        linarith [h4R]
    _ = c / (2 * L1) - (4 / Rr) / L1 := by
        rw [sub_div]
        congr 1
        rw [div_div]
    _ ≤ c / (2 * L1) - 2 * X0 / (L0 * X1) := sub_le_sub_left hB _
    _ ≤ c * π1 / X1 - π0 / X1 := sub_le_sub hterm1 hterm0
    _ = (c * π1 - π0) / X1 := by rw [sub_div, mul_div_assoc]
    _ ≤ cardR / X1 := div_le_div_of_nonneg_right hcard hX1.le
```

i.e. per block, with `K := c/(4L)` and `L₁ ≤ (j+1)·L`:

```
∑_{B_j} 1/p ≥ #(B_j)/X_{j+1} ≥ (c/4)/L_{j+1} ≥ c/(4(j+1)L) = K/(j+1).
```

(The middle step `(c/4)/((j+1)L) ≤ (c/4)/L₁` is
`div_le_div_iff_of_pos_left` — argument order: numerator positivity,
then positivity of the *larger* denominator `(j+1)*L`, then of `L₁`;
getting this backwards is the one real footgun in this step.)
Inputs at endpoints: `hπ1low`/`hπ0hi` from §1 at `X_{j+1}`/`X_j`;
`hcard : c·π_{j+1} − π_j ≤ #(B_j)` from §4
(`c·π_{j+1} ≤ A(X_{j+1})` by DensityHyp, `A(X_j) ≤ π_j` by §4,
`#(B_j) = A(X_{j+1}) − A(X_j)` in ℝ via `Nat.cast_sub`).

Final assembly (compiled):

```lean
  rw [Filter.tendsto_atTop]
  intro b
  obtain ⟨J, hJ⟩ := (tendsto_sum_range_add_one_inv.eventually_gt_atTop (b / K)).exists
  filter_upwards [eventually_ge_atTop (R ^ J * Y)] with X hX
  have hbKJ : b ≤ K * ∑ j ∈ Finset.range J, ((j : ℝ) + 1)⁻¹ := by
    have h := (div_lt_iff₀ hKpos).mp hJ
    linarith [h.le]
  calc b ≤ K * ∑ j ∈ Finset.range J, ((j : ℝ) + 1)⁻¹ := hbKJ
    _ = ∑ j ∈ Finset.range J, K * (((j : ℝ) + 1)⁻¹) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ j ∈ Finset.range J, ∑ p ∈ B_j, ((p : ℝ))⁻¹ :=
        Finset.sum_le_sum (fun j _ => hblock j)
    _ ≤ sumInvPrimeFour k X :=
        sumInvPrimeFour_ge_sum_geo_blocks (by omega : 1 ≤ R) hX
```

Repo variant (`:359-382`): proves the bound at `X_J = Y*R^J` first
(`hSJ`), chooses `J` from harmonic divergence at `(4L/c)*b`, then
transports by `sumInvPrimeFour_mono`. Equivalent.

## 7. Audit of the integrated `Phase39Density.lean` (HEAD `f574592`)

| Lines | Content | Verdict |
|---|---|---|
| 3 | `public import ProofGen.Erdos479.Phase38DivEquid` only — WeakPNT/PSeries lemmas arrive transitively (Phase19 chain) | PASS (compiles standalone, §8); explicit Mathlib imports (scratch5) remain acceptable |
| 33-35 | `DensityHypFour` | PASS (§3) |
| 37-87 | `primeCounting_bounds_eventually` via `dist < 1/2` | PASS (§1 note) |
| 90-101 | `card_admLeFour_le_primeCounting` via `count_eq_card_filter_range` | PASS (§4) |
| 103-108 | `sumInvPrimeFour_mono` | PASS (not needed in scratch route) |
| 113-382 | `tendsto_sumInvPrimeFour_of_DensityHyp` | PASS — `R > 16/c` (`:119`, `exists_nat_gt (max (16/c) 2)`), `Y ≥ R, ≥3` (`:128-133`), right-closed blocks `filter (Y*R^j < ·)` over `admLeFour k (Y*R^(j+1))`, `hπhalf` (`:184-232`, i.e. `π_j ≤ (c/2)π_{j+1}`, the §3.1 ratio bound), card via `card_filter_add_card_filter_not`+`admLeFour_filter_le` (`:238-255`), per-block `c/(4(j+1)L)` (`:266-308`), `biUnion` (`:314-350`), harmonic (`:362-382`) |
| 385-395 | Corollaries `tendsto_divMainFour_of_DensityHyp`, `exists_gt_of_DivEquid_of_DensityHyp` via Phase38 (`tendsto_divMainFour_of_tendsto_sumInvPrime`, `exists_gt_of_DivEquid`) | PASS — `Σ1/p` input only; no new strength claimed about hits |

Defects found: exactly one, cosmetic — unused `push_cast` at
`Phase39Density.lean:374` (in the harmonic cast congr;
`lake env lean` warning, exit 0). Recommend deleting that line at
next touch; it is not a soundness issue and no `sorry` warning.
No statement weakening: `DensityHypFour` is an assumption, the
theorem is the implication only, and `Main.lean:402-407` documents
DensityHyp as still open. Name note: the integrated theorem is
`tendsto_sumInvPrimeFour_of_DensityHyp` (no trailing `Four` on
`DensityHyp`) — cite it exactly.

## 8. Verification evidence (S3 scratch only)

Commands run from repo root (`lake env lean`, toolchain
`leanprover/lean4:v4.36.0` via `lean-toolchain`):

- `Phase39Scratch1.lean` — `#check`s (§1/§2 names:
  `Nat.isEquivalent_primeCounting`,
  `Real.tendsto_sum_range_one_div_nat_succ_atTop`,
  `Real.not_summable_one_div_natCast`,
  `Asymptotics.isEquivalent_iff_tendsto_one`,
  `Nat.primesLE_card_eq_primeCounting`, `Finset.sum_biUnion`,
  `Finset.sum_le_sum_of_subset_of_nonneg`) + harmonic wrapper → **exit 0**
  (one unused-`push_cast` linter warning in this early file only;
  superseded by scratch5).
- `Phase39Scratch2.lean` — §1 π bounds standalone → **exit 0, no output**.
- `Phase39Scratch3.lean` — §4/§5 block lemmas (sdiff route, disjoint
  biUnion) → **exit 0, no output**. (Development note: plain
  `Finset.card_sdiff` was the wrong lemma — `#(t\s)=#t−#(s∩t)`;
  `Finset.card_sdiff_of_subset` is the correct name.)
- `Phase39Scratch4.lean` — §6 `block_numeric` standalone → **exit 0**
  (note: `div_le_div_iff₀`, not `div_le_div_iff`).
- `Phase39Scratch5.lean` — merged complete proof:
  `tendsto_sumInvPrimeFour_of_DensityHypFour` from `DensityHypFour`
  plus all §1–§6 lemmas, imports only Phase38DivEquid + WeakPNT +
  PSeries → **exit 0, no output, no warnings** (final run:
  `lake env lean …\Phase39Scratch5.lean; echo EXIT:$LASTEXITCODE`
  → `EXIT:0`). Grep for `sorry|admit`: no matches.
- `Phase39Axioms.lean` (copy of scratch5 + `#print axioms`) →
  **exit 0**, output verbatim:

```text
'Scratch39.tendsto_sumInvPrimeFour_of_DensityHypFour' depends on axioms: [propext, Classical.choice, Quot.sound]
'Scratch39.primeCounting_bounds_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
'Scratch39.tendsto_sum_range_add_one_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Scratch39.block_numeric' depends on axioms: [propext, Classical.choice, Quot.sound]
'Scratch39.sumInvPrimeFour_ge_sum_geo_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Repo file directly:
  `lake env lean ProofGen\Erdos479\Phase39Density.lean` → **exit 0**,
  one warning: `374:6: unused tactic linter: push_cast does not
  change the goal` (§7).
- `Phase39RepoAxioms.lean` (verbatim copy of repo file +
  `#print axioms` for the four public declarations) → **exit 0**
  (same line-374 warning), all four on
  `[propext, Classical.choice, Quot.sound]` — standard axioms only,
  no `sorryAx`/custom axioms. Grep of the repo file for
  `sorry|admit|native_decide|axiom`: no matches.

Not run by S3: `lake build` (integrator obligation after any final
edit; per project rules no theorem is claimed repo-verified by S3
beyond the single-file compiles above — although the committed
`PHASE39_VERIFICATION_REPORT.md` records a full build exit 0).
No repo file was modified by S3; this report is the sole deliverable.
