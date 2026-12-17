module

public import ProofGen.Erdos479.Phase134AvgChebotarev
public import ProofGen.Erdos479.Phase128SplitChar
public import ProofGen.Erdos479.Phase129TailCount
public import ProofGen.Erdos479.Phase135BrunTitchmarsh
public import ProofGen.Erdos479.Phase133Hilbert
public import ProofGen.Erdos479.Phase166BV
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Erdős Problem 479: Phase 169 — Direct attack on `AveragedChebotarevHypFour`

## Exact target (quoted)

`AveragedChebotarevHypFour` (`Phase134AvgChebotarev.lean:67-75`):

```
def AveragedChebotarevHypFour (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ (Finset.Icc 3 X).filter (fun ℓ : ℕ => ℓ.Prime ∧
        (ℓ : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ)),
      (|((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
          (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))| +
       |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
          (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))|)) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
```

Phase 166 (`Phase166BV.lean:128-159`) proved BV for APs does **not**
imply this: the split density is not the AP density `1/φ(2ℓ)`, the
range is `ℓ ≤ √X·logX` (beyond BV's `Q ≤ √X/(logX)^{A+1}`), and the
count is `π`-type, not `ψ`-type.  This phase engages the Kummer
condition itself, via the Phase 128 characterization
(`Phase128SplitChar.lean:152` `mem_splitPrimesLe_M4_iff`, `:174`
`mem_splitPrimesLe_Mk_iff`): outside `E4' ℓ k` / `Ek' ℓ k`,
splitting is `2ℓ ∣ p - 1 ∧ a^((p-1)/(2ℓ)) = 1` in `ZMod p`
(`a = 4` resp. `a = k`).

## Gate outcome: Tier B (corrected) + Tier C components; Tier A blocked by a proved main-term mismatch

The character expansion (below) is unconditional, and it produces
**different main terms** from Phase 134's `X/(ℓ²·logX)`:

- `M4`: `j = 0` and `j = ℓ` are both principal (for `a = 4`,
  `z^ℓ = 1`), giving main term `X/(ℓ(ℓ-1)·logX)`.
- `Mk`: only `j = 0` is principal, giving
  `X/(2ℓ(ℓ-1)·logX)` (the `j = ℓ` term is the quadratic character
  sum over `p`, part of the remainder; if `k` is a rational square
  it becomes principal and the remainder hypothesis below fails —
  the usual 2-part dependence).

Both differ from `X/(ℓ²·logX)` by a per-level coefficient
`≍ 1/ℓ²`, i.e. `≍ X/logX` summed already at the fixed level
`ℓ = 3` (`1/6` vs `1/9` for `M4`).  Proved below
(`not_corrected_and_original169`): the corrected statement
(`CorrectedAveragedChebotarev169`, with the expansion mains) and
Phase 134's hypothesis **cannot both hold**.  So no character
remainder bound of the natural form can discharge
`AveragedChebotarevHypFour` as stated — Tier A is blocked by the
statement's main term, not only by analytic depth.  (This does not
by itself prove the Phase 134 hypothesis false: that would need a
lower bound / Chebotarev PNT for the fixed field at `ℓ = 3`.)

What is proved:

1. **Per-prime indicator identity** (`splitIndicator169`): with
   `z = powResidueVal169 p ℓ a` (value at `a` of an order-`2ℓ`
   character of the cyclic group `(ZMod p)ˣ`, constructed from a
   generator; `z^(2ℓ) = 1`, and `z = 1 ↔ a^((p-1)/(2ℓ)) = 1`, and
   `a = 4 ⟹ z^ℓ = 1`), the indicator of the Kummer condition is
   `(2ℓ)⁻¹∑_{j<2ℓ} z^j` (geometric sum).
2. **Summed expansion** (`elemCard_filter_cast169`,
   `elemSplit_M4_complex169`, `elemSplit_Mk_complex169`):
   nonexceptional split count `= ℓ⁻¹·(AP count) +
   (2ℓ)⁻¹∑_{j≠0,ℓ} S_j` (`M4`), resp.
   `= (2ℓ)⁻¹·(AP count) + (2ℓ)⁻¹∑_{j≠0} S_j` (`Mk`), where
   `S_j = kummerCharSum169 X ℓ a E j` is the `j`-th Kummer
   character sum over `p ≤ X`, `p ∉ E`, `2ℓ ∣ p - 1`.  The
   characters depend on `p` (discrete log in `(ZMod p)ˣ`); there
   is no fixed-modulus AP form.  Dualizing via reciprocity would
   need cubic/general `ℓ`-th power reciprocity in `ℚ(ζ_ℓ)`:
   Mathlib has quadratic reciprocity only
   (`NumberTheory/LegendreSymbol/QuadraticReciprocity.lean:107`
   `legendreSym.quadratic_reciprocity`, Jacobi variants in
   `JacobiSymbol.lean:404ff`); a targeted search for
   cubic/general power reciprocity in the vendored Mathlib
   returns no matches.
3. **Per-level deviation bounds** (`abs_splitM4_sub_main169`,
   `abs_splitMk_sub_main169`, via generic `abs_deviation_le169`):
   split count minus corrected main is bounded by the weighted
   AP deviation plus `(2ℓ)⁻¹∑‖S_j‖` plus exceptional primes.
4. **Tier B assembly**: the named remainder hypothesis
   `KMNCharRemainder169 k` (summed weighted AP deviations +
   character-sum norms `= O(X/(logX)²)` over
   `3 ≤ ℓ ≤ √X·logX`; BDH/GRH-strength, **not proved**) implies
   `CorrectedAveragedChebotarev169 k`
   (`corrected169_of_KMNCharRemainder169`, using
   `abs_split_pair_le169` and the negligible exception sum
   `sum_exc_le169`), which implies `UBAveragedHypFour k`
   (`UBAveragedHypFour_of_corrected169`, Phase 134 assembly with
   main-term coefficients `3/2 + 1 = 5/2` in place of `2`), hence
   `UBAveragedHypFour_of_KMNCharRemainder169`.  And the remainder
   hypothesis implies `¬AveragedChebotarevHypFour k`
   (`not_AveragedChebotarevHypFour_of_KMNCharRemainder169`).

## Blockers pinpointed

- **Main-term mismatch (proved incompatibility above):** Phase 134
  main `X/(ℓ²logX)` vs expansion mains `X/(ℓ(ℓ-1)logX)` resp.
  `X/(2ℓ(ℓ-1)logX)`; already `ℓ = 3` separates them by
  `X/(18·logX)`.  Phase 134's downstream implication
  (`UBAveragedHypFour_of_averagedChebotarev`) is unaffected as a
  conditional statement, but its hypothesis is incompatible with
  the corrected (expansion-natural) one.
- **Named remainder is open (BDH-strength):**
  `KMNCharRemainder169` asks for summed bounds on (i) AP deviations
  `#{p ≤ X : 2ℓ ∣ p - 1, p ∉ E'} − X/((ℓ-1)logX)` over
  `ℓ ≤ √X·logX` — BV-strength in range `Q = 2ℓ ≤ 2√X·logX`, beyond
  Phase 166's range and beyond Bounds in tree (Phase 135
  `sum_prim_psiChi_norm_sq_le:154` is a non-saving `ψ` mean;
  `psiAP_eq_sum_char:306` serves fixed modulus only); and (ii) the
  `p`-dependent Kummer sums `S_j`.  Phase 133's sharp large sieve
  (`largeSieve_prim_sharp`, `Phase133Hilbert.lean:3006`,
  `∑_{q≤Q}∑^*‖∑a_nχ(n)‖² ≤ 8(N+Q²)∑‖a_n‖²`) and Phase 131a's
  primitive orthogonality (`sum_primitive_char_mul_conj_eq`,
  `Phase131Parseval.lean:399`; conductor grouping `:339`) apply to
  fixed-modulus Dirichlet characters with one coefficient sequence;
  the `S_j` have `p`-dependent characters and coefficients
  depending on `(p, ℓ, a)` jointly (the Phase 168 Q2
  `(d,A,q)`-dependence analog), so they do not directly feed
  `largeSieve_prim_sharp`.  Without general power reciprocity
  (absent, see above) there is no dual fixed-modulus form.
- **π vs ψ and PNT rate:** the AP deviation in the remainder is a
  `π(X; 2ℓ, 1)` statement; Mathlib's PNT
  (`Nat.isEquivalent_primeCounting`, used in Phase 95
  `exists_forall_primeCounting_ge:1263`) gives no
  `O(X/(logX)²)` rate and no AP uniformity.  Phase 129's tail
  (`tailSum_splitPrimesLe_M4_le_eps:794`,
  `tailSum_splitPrimesLe_Mk_le_eps:832`,
  `tailSum_badFour_le_eps:870`) handles `ℓ > √X·logX` only and is
  not needed for the `ℓ ≤ √X·logX` range here.

`AveragedChebotarevHypFour` itself is **not** discharged, and no
infinitude is claimed.  Erdős 479 remains open.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-- **Existence of the `p`-dependent Kummer character value.** For a
prime `p`, `0 < ℓ` with `2ℓ ∣ p - 1`, and an integer `a` not divisible
by `p`, there is a complex number `z` (the value at `a` of a character
of `(ZMod p)ˣ` of order `2ℓ`, built from a generator of the cyclic
unit group) such that `z^(2ℓ) = 1`, `z = 1` iff
`a^((p-1)/(2ℓ)) = 1` in `ZMod p`, and if `a = 4` then `z^ℓ = 1`
(since `4` is a square).  Outside those hypotheses the implication is
vacuous and `z = 1` is returned. -/
theorem exists_powResidueVal169 (p ℓ : ℕ) (a : ℤ) :
    ∃ z : ℂ, (0 < ℓ → p.Prime → 2 * ℓ ∣ p - 1 → (a : ZMod p) ≠ 0 →
      z ^ (2 * ℓ) = 1 ∧ (z = 1 ↔ (a : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1) ∧
        (a = 4 → z ^ ℓ = 1)) := by
  classical
  by_cases hcond : 0 < ℓ ∧ p.Prime ∧ 2 * ℓ ∣ p - 1 ∧ (a : ZMod p) ≠ 0
  · obtain ⟨hℓpos, hp, hdvd, ha⟩ := hcond
    haveI : Fact p.Prime := ⟨hp⟩
    haveI : NeZero p := ⟨hp.pos.ne'⟩
    haveI : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp
      (inferInstance : IsCyclic (ZMod p)ˣ)
    have hordg : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_zpowers_eq_top hg, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient p, Nat.totient_prime hp]
    -- The unit of `a`, written as a natural power of the generator `g`.
    obtain ⟨u, hu⟩ := (isUnit_iff_ne_zero.mpr ha)
    have humem : u ∈ Subgroup.zpowers g := by rw [hg]; exact Subgroup.mem_top u
    obtain ⟨t, -, ht⟩ := Finset.mem_image.mp
      ((mem_zpowers_iff_mem_range_orderOf).mp humem)
    -- `ζ` a primitive `2ℓ`-th root of unity in `ℂ`.
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 * ℓ : ℕ)) with hζdef
    have hζ : IsPrimitiveRoot ζ (2 * ℓ) :=
      Complex.isPrimitiveRoot_exp _ (by omega)
    refine ⟨ζ ^ t, fun _ _ _ _ => ⟨?_, ?_, ?_⟩⟩
    · -- `(ζ^t)^(2ℓ) = (ζ^(2ℓ))^t = 1`
      rw [← pow_mul, mul_comm t (2 * ℓ), pow_mul, hζ.pow_eq_one, one_pow]
    · -- `ζ^t = 1 ↔ 2ℓ ∣ t ↔ a^m = 1`, where `m = (p-1)/(2ℓ)`.
      set m : ℕ := (p - 1) / (2 * ℓ) with hmdef
      have hmpos : 0 < m :=
        Nat.div_pos (Nat.le_of_dvd (by have := hp.two_le; omega) hdvd)
          (by omega)
      have hpm : 2 * ℓ * m = p - 1 := Nat.mul_div_cancel' hdvd
      have hiff1 : (ζ ^ t = 1) ↔ 2 * ℓ ∣ t := hζ.pow_eq_one_iff_dvd t
      have hiff2 : ((a : ZMod p) ^ m = 1) ↔ 2 * ℓ ∣ t := by
        have hpow_eq : (a : ZMod p) ^ m = ((g ^ (t * m) : (ZMod p)ˣ) : ZMod p) := by
          rw [← hu, ← ht]
          simp [Units.val_pow_eq_pow_val, pow_mul]
        rw [hpow_eq]
        constructor
        · intro h1
          have hgu : g ^ (t * m) = 1 := by
            apply Units.ext
            rw [Units.val_pow_eq_pow_val] at h1 ⊢
            exact h1
          have hdvd1 : orderOf g ∣ t * m :=
            (orderOf_dvd_iff_pow_eq_one).mpr hgu
          rw [hordg, ← hpm] at hdvd1
          exact (Nat.mul_dvd_mul_iff_right hmpos).mp hdvd1
        · intro h2t
          have hdvd1 : orderOf g ∣ t * m := by
            rw [hordg, ← hpm]
            obtain ⟨c, hc⟩ := h2t
            exact ⟨c, by rw [hc]; ring⟩
          have hgu : g ^ (t * m) = 1 :=
            (orderOf_dvd_iff_pow_eq_one).mp hdvd1
          have := congrArg (fun v : (ZMod p)ˣ => (v : ZMod p)) hgu
          simpa [Units.val_pow_eq_pow_val] using this
      exact hiff1.trans hiff2.symm
    · -- If `a = 4`, then `2 ∣ t` (a square in the cyclic unit group has
      -- even discrete log), hence `(ζ^t)^ℓ = ζ^(t*ℓ) = 1`.
      intro ha4
      have hp3 : 3 ≤ p := by
        have h2ℓle : 2 * ℓ ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) hdvd
        have := hp.two_le
        omega
      have h2ne : (2 : ZMod p) ≠ 0 := by
        have h2p : ((2 : ℕ) : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          intro hd
          have := Nat.le_of_dvd (by norm_num) hd
          omega
        exact_mod_cast h2p
      obtain ⟨w, hw⟩ := (isUnit_iff_ne_zero.mpr h2ne)
      have hwmem : w ∈ Subgroup.zpowers g := by rw [hg]; exact Subgroup.mem_top w
      obtain ⟨s, -, hs⟩ := Finset.mem_image.mp
        ((mem_zpowers_iff_mem_range_orderOf).mp hwmem)
      have huw : u = w ^ 2 := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, hw, hu]
        have hcast : ((a : ℤ) : ZMod p) = 4 := by rw [ha4]; norm_num
        rw [hcast]
        norm_num
      have hteq : g ^ t = g ^ (2 * s) := by
        calc g ^ t = u := ht
          _ = w ^ 2 := huw
          _ = (g ^ s) ^ 2 := by rw [hs]
          _ = g ^ (2 * s) := by rw [← pow_mul, mul_comm s 2]
      have hmodeq : t ≡ 2 * s [MOD orderOf g] :=
        (pow_eq_pow_iff_modEq).mp hteq
      have h2tZ : ((2 : ℕ) : ℤ) ∣ (t : ℤ) := by
        have hdvd := hmodeq.dvd
        have hord2 : (2 : ℤ) ∣ (orderOf g : ℤ) := by
          rw [hordg]
          have hev : Even (p - 1) := by
            obtain ⟨c, hc⟩ := hp.odd_of_ne_two (by omega)
            refine ⟨c, by omega⟩
          obtain ⟨c, hc⟩ := hev
          exact ⟨(c : ℤ), by omega⟩
        have h2sub : (2 : ℤ) ∣ ((2 * s : ℕ) : ℤ) - (t : ℤ) :=
          dvd_trans hord2 hdvd
        obtain ⟨c, hc⟩ := h2sub
        refine ⟨(s : ℤ) - c, ?_⟩
        push_cast at hc ⊢
        linarith [hc]
      have h2t : 2 ∣ t := Int.natCast_dvd_natCast.mp h2tZ
      have hζtℓ : ζ ^ (t * ℓ) = 1 := by
        rw [hζ.pow_eq_one_iff_dvd]
        obtain ⟨c, hc⟩ := h2t
        exact ⟨c, by rw [hc]; ring⟩
      calc (ζ ^ t) ^ ℓ = ζ ^ (t * ℓ) := (pow_mul ζ t ℓ).symm
        _ = 1 := hζtℓ
  · refine ⟨1, fun h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hcond⟩

/-- The chosen Kummer character value `powResidueVal169 p ℓ a ∈ ℂ`
(see `exists_powResidueVal169`). -/
noncomputable def powResidueVal169 (p ℓ : ℕ) (a : ℤ) : ℂ :=
  Classical.choose (exists_powResidueVal169 p ℓ a)

theorem powResidueVal169_spec (p ℓ : ℕ) (a : ℤ) (hℓ : 0 < ℓ) (hp : p.Prime)
    (hdvd : 2 * ℓ ∣ p - 1) (ha : (a : ZMod p) ≠ 0) :
    (powResidueVal169 p ℓ a) ^ (2 * ℓ) = 1 ∧
      ((powResidueVal169 p ℓ a) = 1 ↔ (a : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1) ∧
        (a = 4 → (powResidueVal169 p ℓ a) ^ ℓ = 1) :=
  Classical.choose_spec (exists_powResidueVal169 p ℓ a) hℓ hp hdvd ha

/-- **Split-indicator character identity (per prime).** For prime `p`
with `2ℓ ∣ p - 1` and `p ∤ a`, the indicator of
`a^((p-1)/(2ℓ)) = 1` in `ZMod p` is
`(2ℓ)⁻¹ ∑_{j<2ℓ} z^j` where `z = powResidueVal169 p ℓ a`: the sum is
`2ℓ` if `z = 1` and `0` otherwise (geometric sum, using `z^(2ℓ) = 1`). -/
theorem splitIndicator169 {p ℓ : ℕ} (hℓ : 0 < ℓ) (hp : p.Prime)
    (hdvd : 2 * ℓ ∣ p - 1) {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    (if (a : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1 then (1 : ℂ) else 0) =
      (2 * ℓ : ℂ)⁻¹ * ∑ j ∈ Finset.range (2 * ℓ), (powResidueVal169 p ℓ a) ^ j := by
  obtain ⟨hzpow, hziff, -⟩ := powResidueVal169_spec p ℓ a hℓ hp hdvd ha
  set z := powResidueVal169 p ℓ a with hzdef
  have hℓne : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  have h2ℓne : (2 * ℓ : ℂ) ≠ 0 := by
    have h2 : ((2 * ℓ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at h2 ⊢
    exact h2
  by_cases hcond : (a : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1
  · have hz1 : z = 1 := hziff.mpr hcond
    rw [ite_eq_left hcond, hz1]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast
    exact (inv_mul_cancel₀ h2ℓne).symm
  · have hz1 : z ≠ 1 := fun h => hcond (hziff.mp h)
    have hsum0 : ∑ j ∈ Finset.range (2 * ℓ), z ^ j = 0 := by
      have hmul := geom_sum_mul z (2 * ℓ)
      rw [hzpow] at hmul
      have h2 : (∑ j ∈ Finset.range (2 * ℓ), z ^ j) * (z - 1) = 0 := by
        rw [hmul]; simp
      exact (mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr hz1)
    rw [ite_eq_right hcond, hsum0, mul_zero]

/-! ## The AP finset, Kummer character sums, and the summed expansion -/

/-- Primes `p ≤ X` outside the exception finset `E` with `2ℓ ∣ p - 1`
(the cyclotomic/AP part of the Phase 128 split condition). -/
def apFinset169 (X ℓ : ℕ) (E : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 2 X).filter (fun p => p.Prime ∧ p ∉ E ∧ 2 * ℓ ∣ p - 1)

/-- The `j`-th Kummer character sum over the AP finset:
`∑_{p} (powResidueVal169 p ℓ a)^j`.  For `j = 0` this is the AP count;
for `a = 4` the term `j = ℓ` is again the AP count (see below). -/
noncomputable def kummerCharSum169 (X ℓ : ℕ) (a : ℤ) (E : Finset ℕ) (j : ℕ) : ℂ :=
  ∑ p ∈ apFinset169 X ℓ E, (powResidueVal169 p ℓ a) ^ j

theorem mem_apFinset169 {X ℓ : ℕ} {E : Finset ℕ} {p : ℕ} :
    p ∈ apFinset169 X ℓ E ↔ 2 ≤ p ∧ p ≤ X ∧ p.Prime ∧ p ∉ E ∧ 2 * ℓ ∣ p - 1 := by
  simp only [apFinset169, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- `(4 : ZMod p) ≠ 0` for a prime `p ∉ E4' ℓ k` (such `p` is not `2`,
hence `p ≥ 3`, hence `p ∤ 4`). -/
theorem four_intCast_ne_zero_of_not_mem_E4' {ℓ : ℕ} (hℓ : ℓ.Prime) (k : ℤ)
    {p : ℕ} (hp : p.Prime) (hpE : p ∉ E4' ℓ k) :
    (((4 : ℤ)) : ZMod p) ≠ 0 := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hpE (two_mem_E4prime hℓ k)
  have hpdvd : ¬ p ∣ 4 := by
    intro hd
    have hple : p ≤ 4 := Nat.le_of_dvd (by norm_num) hd
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    interval_cases p
    · norm_num at hd
    · norm_num at hp
  have hcast : (((4 : ℤ)) : ZMod p) = ((4 : ℕ) : ZMod p) := by norm_num
  rw [hcast, Ne, ZMod.natCast_eq_zero_iff]
  exact hpdvd

/-- A prime dividing `k.natAbs` lies in `Ek' ℓ k` (it divides the
exception integer, whose last factor is `|k|`, and that integer is
nonzero). -/
theorem mem_Ekprime_of_prime_dvd169 {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ k.natAbs) : p ∈ Ek' ℓ k := by
  rw [Ek', Nat.mem_primeFactors]
  exact ⟨hp, dvd_mul_of_dvd_right hd _, excIntk'_ne_zero hℓ.pos.ne' hk⟩

/-- Hence `p ∉ Ek' ℓ k` (prime `p`) implies `(k : ZMod p) ≠ 0`. -/
theorem k_intCast_ne_zero_of_not_mem_Ek' {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0)
    {p : ℕ} (hp : p.Prime) (hpE : p ∉ Ek' ℓ k) : (k : ZMod p) ≠ 0 := by
  intro h0
  have hdvdZ : ((p : ℕ) : ℤ) ∣ k :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp h0
  have hdvdN : p ∣ k.natAbs := by
    have h1 : ((p : ℕ) : ℤ) ∣ ((k.natAbs : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      exact (dvd_abs _ _).mpr hdvdZ
    exact Int.natCast_dvd_natCast.mp h1
  exact hpE (mem_Ekprime_of_prime_dvd169 hℓ hk hp hdvdN)

/-- **Summed expansion (elementary split count).** The complex cast of
the count of `p ∈ apFinset169 X ℓ E` with `a^((p-1)/(2ℓ)) = 1` equals
`(2ℓ)⁻¹ ∑_{j<2ℓ} (j-th Kummer character sum)`, by summing the
per-prime indicator identity `splitIndicator169`. -/
theorem elemCard_filter_cast169 {X ℓ : ℕ} (hℓ : 0 < ℓ) {a : ℤ} {E : Finset ℕ}
    (haE : ∀ p ∈ apFinset169 X ℓ E, (a : ZMod p) ≠ 0) :
    (((apFinset169 X ℓ E).filter
        (fun p => (a : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1)).card : ℂ) =
      (2 * ℓ : ℂ)⁻¹ * ∑ j ∈ Finset.range (2 * ℓ), kummerCharSum169 X ℓ a E j := by
  classical
  calc (((apFinset169 X ℓ E).filter
          (fun p => (a : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1)).card : ℂ)
      = ∑ p ∈ apFinset169 X ℓ E,
          (if (a : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1 then (1 : ℂ) else 0) :=
        (Finset.sum_boole _ _).symm
    _ = ∑ p ∈ apFinset169 X ℓ E,
          (2 * ℓ : ℂ)⁻¹ * ∑ j ∈ Finset.range (2 * ℓ), (powResidueVal169 p ℓ a) ^ j := by
        apply Finset.sum_congr rfl
        intro p hp
        obtain ⟨-, -, hpprime, -, hdvd⟩ := mem_apFinset169.mp hp
        exact splitIndicator169 hℓ hpprime hdvd (haE p hp)
    _ = (2 * ℓ : ℂ)⁻¹ * ∑ p ∈ apFinset169 X ℓ E,
          ∑ j ∈ Finset.range (2 * ℓ), (powResidueVal169 p ℓ a) ^ j := by
        rw [Finset.mul_sum]
    _ = (2 * ℓ : ℂ)⁻¹ * ∑ j ∈ Finset.range (2 * ℓ),
          ∑ p ∈ apFinset169 X ℓ E, (powResidueVal169 p ℓ a) ^ j := by
        rw [Finset.sum_comm]
    _ = (2 * ℓ : ℂ)⁻¹ * ∑ j ∈ Finset.range (2 * ℓ), kummerCharSum169 X ℓ a E j := rfl

/-- Splitting the `j`-sum at `j = 0` and `j = ℓ`. -/
theorem sum_range_two_mul_eq169 {ℓ : ℕ} (hℓ : 0 < ℓ) (S : ℕ → ℂ) :
    (∑ j ∈ Finset.range (2 * ℓ), S j) =
      S 0 + S ℓ + ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ, S j := by
  have h0 : (0 : ℕ) ∈ Finset.range (2 * ℓ) := Finset.mem_range.mpr (by omega)
  have hℓmem : ℓ ∈ (Finset.range (2 * ℓ)).erase 0 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  calc (∑ j ∈ Finset.range (2 * ℓ), S j)
      = S 0 + ∑ j ∈ (Finset.range (2 * ℓ)).erase 0, S j :=
        (Finset.add_sum_erase _ _ h0).symm
    _ = S 0 + (S ℓ + ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ, S j) := by
        rw [(Finset.add_sum_erase _ _ hℓmem).symm]
    _ = S 0 + S ℓ + ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ, S j := by
        rw [add_assoc]

/-- Splitting the `j`-sum at `j = 0` only. -/
theorem sum_range_two_mul_eq_zero169 {ℓ : ℕ} (hℓ : 0 < ℓ) (S : ℕ → ℂ) :
    (∑ j ∈ Finset.range (2 * ℓ), S j) =
      S 0 + ∑ j ∈ (Finset.range (2 * ℓ)).erase 0, S j := by
  have h0 : (0 : ℕ) ∈ Finset.range (2 * ℓ) := Finset.mem_range.mpr (by omega)
  exact (Finset.add_sum_erase _ _ h0).symm

/-- The `j = 0` Kummer character sum is the AP count. -/
theorem kummerCharSum169_zero (X ℓ : ℕ) (a : ℤ) (E : Finset ℕ) :
    kummerCharSum169 X ℓ a E 0 = ((apFinset169 X ℓ E).card : ℂ) := by
  simp [kummerCharSum169]

/-- The `j = ℓ` Kummer character sum for `a = 4` is again the AP count:
every value `(powResidueVal169 p ℓ 4)^ℓ` is `1`. -/
theorem kummerCharSum169_four_at_ℓ {X ℓ : ℕ} (hℓ : ℓ.Prime) (k : ℤ) :
    kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) ℓ =
      ((apFinset169 X ℓ (E4' ℓ k)).card : ℂ) := by
  unfold kummerCharSum169
  calc (∑ p ∈ apFinset169 X ℓ (E4' ℓ k), (powResidueVal169 p ℓ (4 : ℤ)) ^ ℓ)
      = ∑ _p ∈ apFinset169 X ℓ (E4' ℓ k), (1 : ℂ) := by
        apply Finset.sum_congr rfl
        intro p hp
        obtain ⟨-, -, hpprime, hpE, hdvd⟩ := mem_apFinset169.mp hp
        have ha := four_intCast_ne_zero_of_not_mem_E4' hℓ k hpprime hpE
        exact (powResidueVal169_spec p ℓ (4 : ℤ) hℓ.pos hpprime hdvd ha).2.2 rfl
    _ = ((apFinset169 X ℓ (E4' ℓ k)).card : ℂ) := by simp

/-- `splitPrimesLe (M4 ℓ k) X \ E4' ℓ k` is the AP finset filtered by
the Kummer condition for `a = 4` (Phase 128 membership form). -/
theorem splitPrimesLe_M4_sdiff_eq169 {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0)
    (X : ℕ) :
    splitPrimesLe (M4 ℓ k) X \ E4' ℓ k =
      (apFinset169 X ℓ (E4' ℓ k)).filter
        (fun p => (((4 : ℤ)) : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1) := by
  ext p
  have hcast4 : (((4 : ℤ)) : ZMod p) = (4 : ZMod p) := by norm_num
  simp only [Finset.mem_sdiff, Finset.mem_filter, mem_apFinset169]
  constructor
  · rintro ⟨hm, hpE⟩
    obtain ⟨hpprime, hpX, hdvd, hpow⟩ :=
      (mem_splitPrimesLe_M4_iff hℓ hk hpE).mp hm
    exact ⟨⟨hpprime.two_le, hpX, hpprime, hpE, hdvd⟩, by rwa [hcast4]⟩
  · rintro ⟨⟨-, hpX, hpprime, hpE, hdvd⟩, hpow⟩
    rw [hcast4] at hpow
    exact ⟨(mem_splitPrimesLe_M4_iff hℓ hk hpE).mpr ⟨hpprime, hpX, hdvd, hpow⟩,
      hpE⟩

/-- `splitPrimesLe (Mk ℓ k) X \ Ek' ℓ k` is the AP finset filtered by
the Kummer condition for `a = k` (Phase 128 membership form). -/
theorem splitPrimesLe_Mk_sdiff_eq169 {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0)
    (X : ℕ) :
    splitPrimesLe (Mk ℓ k) X \ Ek' ℓ k =
      (apFinset169 X ℓ (Ek' ℓ k)).filter
        (fun p => (k : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1) := by
  ext p
  simp only [Finset.mem_sdiff, Finset.mem_filter, mem_apFinset169]
  constructor
  · rintro ⟨hm, hpE⟩
    obtain ⟨hpprime, hpX, hdvd, hpow⟩ :=
      (mem_splitPrimesLe_Mk_iff hℓ hk hpE).mp hm
    exact ⟨⟨hpprime.two_le, hpX, hpprime, hpE, hdvd⟩, hpow⟩
  · rintro ⟨⟨-, hpX, hpprime, hpE, hdvd⟩, hpow⟩
    exact ⟨(mem_splitPrimesLe_Mk_iff hℓ hk hpE).mpr ⟨hpprime, hpX, hdvd, hpow⟩,
      hpE⟩

/-- **Complex expansion identity for `M4`.** The nonexceptional split
count of `M4 ℓ k` equals `(1/ℓ)·(AP count) + (2ℓ)⁻¹∑_{j≠0,ℓ} S_j`,
because the `j = 0` and `j = ℓ` character sums both equal the AP
count (the latter since `4` is a square). -/
theorem elemSplit_M4_complex169 {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0)
    (X : ℕ) :
    (((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ) : ℂ) =
      (((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) : ℂ) * (((ℓ : ℝ)⁻¹ : ℝ) : ℂ) +
        (2 * ℓ : ℂ)⁻¹ * ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
          kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j := by
  have haE : ∀ p ∈ apFinset169 X ℓ (E4' ℓ k), (((4 : ℤ)) : ZMod p) ≠ 0 := by
    intro p hp
    obtain ⟨-, -, hpprime, hpE, -⟩ := mem_apFinset169.mp hp
    exact four_intCast_ne_zero_of_not_mem_E4' hℓ k hpprime hpE
  have hexp := elemCard_filter_cast169 (a := (4 : ℤ)) (E := E4' ℓ k) hℓ.pos haE
  rw [splitPrimesLe_M4_sdiff_eq169 hℓ hk X]
  have hcast : (((apFinset169 X ℓ (E4' ℓ k)).filter
        (fun p => (((4 : ℤ)) : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1)).card : ℝ) =
      ((apFinset169 X ℓ (E4' ℓ k)).filter
        (fun p => (((4 : ℤ)) : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1)).card := rfl
  rw [hcast]
  simp only [Complex.ofReal_natCast]
  rw [hexp, sum_range_two_mul_eq169 hℓ.pos, kummerCharSum169_zero,
    kummerCharSum169_four_at_ℓ hℓ k]
  have hℓne : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.pos.ne'
  have hA : ∀ A : ℂ, (2 * ℓ : ℂ)⁻¹ * (A + A) = A * (ℓ : ℂ)⁻¹ := by
    intro A
    field_simp
    ring
  calc (2 * ℓ : ℂ)⁻¹ * (((apFinset169 X ℓ (E4' ℓ k)).card : ℂ) +
          ((apFinset169 X ℓ (E4' ℓ k)).card : ℂ) +
        ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
          kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j)
      = (2 * ℓ : ℂ)⁻¹ * (((apFinset169 X ℓ (E4' ℓ k)).card : ℂ) +
            ((apFinset169 X ℓ (E4' ℓ k)).card : ℂ)) +
          (2 * ℓ : ℂ)⁻¹ * ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
            kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j := by ring
    _ = ((apFinset169 X ℓ (E4' ℓ k)).card : ℂ) * (ℓ : ℂ)⁻¹ +
          (2 * ℓ : ℂ)⁻¹ * ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
            kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j := by rw [hA]
    _ = (((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) : ℂ) * (((ℓ : ℝ)⁻¹ : ℝ) : ℂ) +
          (2 * ℓ : ℂ)⁻¹ * ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
            kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j := by push_cast; ring

/-- **Complex expansion identity for `Mk`.** The nonexceptional split
count of `Mk ℓ k` equals `(2ℓ)⁻¹·(AP count) +
(2ℓ)⁻¹∑_{j≠0} S_j` (only `j = 0` is principal here). -/
theorem elemSplit_Mk_complex169 {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0)
    (X : ℕ) :
    (((splitPrimesLe (Mk ℓ k) X \ Ek' ℓ k).card : ℝ) : ℂ) =
      (((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) : ℂ) *
          ((((2 * (ℓ : ℝ)))⁻¹ : ℝ) : ℂ) +
        (2 * ℓ : ℂ)⁻¹ * ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
          kummerCharSum169 X ℓ k (Ek' ℓ k) j := by
  have haE : ∀ p ∈ apFinset169 X ℓ (Ek' ℓ k), (k : ZMod p) ≠ 0 := by
    intro p hp
    obtain ⟨-, -, hpprime, hpE, -⟩ := mem_apFinset169.mp hp
    exact k_intCast_ne_zero_of_not_mem_Ek' hℓ hk hpprime hpE
  have hexp := elemCard_filter_cast169 (a := k) (E := Ek' ℓ k) hℓ.pos haE
  rw [splitPrimesLe_Mk_sdiff_eq169 hℓ hk X]
  have hcast : (((apFinset169 X ℓ (Ek' ℓ k)).filter
        (fun p => (k : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1)).card : ℝ) =
      ((apFinset169 X ℓ (Ek' ℓ k)).filter
        (fun p => (k : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1)).card := rfl
  rw [hcast]
  push_cast
  rw [hexp, sum_range_two_mul_eq_zero169 hℓ.pos, kummerCharSum169_zero]
  ring

/-- **Generic deviation bound from a complex expansion identity.**
If `splitC = elemC + excC` with `0 ≤ excC`, the complex identity
`elemC = apC·c0 + (2ℓ)⁻¹∑_{j∈rest} S_j` holds, and
`main = APmain·c0` with `0 ≤ c0`, then
`|splitC - main| ≤ c0·|apC - APmain| + (2ℓ)⁻¹∑‖S_j‖ + excC`. -/
theorem abs_deviation_le169 {splitC elemC apC excC main APmain c0 : ℝ} {ℓ : ℕ}
    (hℓ : 0 < ℓ) {rest : Finset ℕ} {S : ℕ → ℂ} (hexcnn : 0 ≤ excC)
    (hsplit : splitC = elemC + excC)
    (hident : ((elemC : ℂ)) = ((apC : ℂ)) * ((c0 : ℂ)) +
      (2 * ℓ : ℂ)⁻¹ * ∑ j ∈ rest, S j)
    (hmain : main = APmain * c0) (hc0 : 0 ≤ c0) :
    |splitC - main| ≤ c0 * |apC - APmain| +
      (2 * (ℓ : ℝ))⁻¹ * (∑ j ∈ rest, ‖S j‖) + excC := by
  have hdev : (((splitC - main : ℝ)) : ℂ) =
      (((apC * c0 - APmain * c0 : ℝ)) : ℂ) +
        (2 * ℓ : ℂ)⁻¹ * (∑ j ∈ rest, S j) + ((excC : ℂ)) := by
    have e1 : (((splitC - main : ℝ)) : ℂ) =
        ((elemC : ℂ)) + ((excC : ℂ)) - ((main : ℂ)) := by
      rw [hsplit]; push_cast; ring
    have e2 : ((apC : ℂ)) * ((c0 : ℂ)) = (((apC * c0 : ℝ)) : ℂ) := by
      push_cast; ring
    have e3 : ((main : ℂ)) = (((APmain * c0 : ℝ)) : ℂ) := by
      rw [hmain]
    rw [e1, hident, e2, e3]
    push_cast
    ring
  have hterm1 : ‖(((apC * c0 - APmain * c0 : ℝ)) : ℂ)‖ = c0 * |apC - APmain| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have heq : apC * c0 - APmain * c0 = (apC - APmain) * c0 := by ring
    rw [heq, abs_mul, abs_of_nonneg hc0, mul_comm]
  have hterm2 : ‖(2 * ℓ : ℂ)⁻¹ * (∑ j ∈ rest, S j)‖ ≤
      (2 * (ℓ : ℝ))⁻¹ * (∑ j ∈ rest, ‖S j‖) := by
    rw [norm_mul, norm_inv]
    have hnorm2ℓ : ‖(2 * ℓ : ℂ)‖ = 2 * (ℓ : ℝ) := by
      rw [show (2 * ℓ : ℂ) = ((2 * ℓ : ℕ) : ℂ) by push_cast; ring]
      simp
    rw [hnorm2ℓ]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _)
      (by positivity)
  have hterm3 : ‖((excC : ℂ))‖ = excC := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hexcnn]
  calc |splitC - main| = ‖(((splitC - main : ℝ)) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖(((apC * c0 - APmain * c0 : ℝ)) : ℂ)‖ +
          ‖(2 * ℓ : ℂ)⁻¹ * (∑ j ∈ rest, S j)‖ + ‖((excC : ℂ))‖ := by
        rw [hdev]
        exact (norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)
    _ = c0 * |apC - APmain| + ‖(2 * ℓ : ℂ)⁻¹ * (∑ j ∈ rest, S j)‖ + excC := by
        rw [hterm1, hterm3]
    _ ≤ c0 * |apC - APmain| + (2 * (ℓ : ℝ))⁻¹ * (∑ j ∈ rest, ‖S j‖) + excC :=
        add_le_add (add_le_add le_rfl hterm2) le_rfl

/-- Field identity: `X/(ℓ(ℓ-1)·logX) = (X/((ℓ-1)·logX))·ℓ⁻¹`. -/
theorem main4_eq169 {X ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ)) =
      ((X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))) * (ℓ : ℝ)⁻¹ := by
  have hℓR : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hℓne : ((ℓ : ℝ) - 1) ≠ 0 := ne_of_gt (by linarith)
  have hℓ0 : (ℓ : ℝ) ≠ 0 := ne_of_gt (by linarith)
  by_cases hlog : Real.log (X : ℝ) = 0
  · simp [hlog]
  · field_simp [hℓne, hℓ0, hlog]

/-- Field identity: `X/(2ℓ(ℓ-1)·logX) = (X/((ℓ-1)·logX))·(2ℓ)⁻¹`. -/
theorem maink_eq169 {X ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ)) =
      ((X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))) * (2 * (ℓ : ℝ))⁻¹ := by
  have hℓR : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hℓne : ((ℓ : ℝ) - 1) ≠ 0 := ne_of_gt (by linarith)
  have hℓ0 : (ℓ : ℝ) ≠ 0 := ne_of_gt (by linarith)
  by_cases hlog : Real.log (X : ℝ) = 0
  · simp [hlog]
  · field_simp [hℓne, hℓ0, hlog]

/-- **Per-level deviation bound for `M4`** (unconditional): the split
count deviates from the corrected main term `X/(ℓ(ℓ-1)·logX)` by at
most `ℓ⁻¹` times the AP-count deviation, plus `(2ℓ)⁻¹` times the sum
of norms of the nonprincipal Kummer character sums, plus the
exceptional split primes. -/
theorem abs_splitM4_sub_main169 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ}
    (hk : k ≠ 0) (X : ℕ) :
    |(((splitPrimesLe (M4 ℓ k) X).card : ℝ)) -
        (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| ≤
      (ℓ : ℝ)⁻¹ * |(((apFinset169 X ℓ (E4' ℓ k)).card : ℝ)) -
          (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
        (2 * (ℓ : ℝ))⁻¹ * (∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
          ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖) +
        (((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ)) := by
  apply abs_deviation_le169 hℓ.pos (Nat.cast_nonneg _)
  · have h := Finset.card_sdiff_add_card_inter
      (splitPrimesLe (M4 ℓ k) X) (E4' ℓ k)
    have hR : (((splitPrimesLe (M4 ℓ k) X).card : ℝ)) =
        (((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ)) +
          (((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ)) := by
      exact_mod_cast h.symm
    exact hR
  · exact elemSplit_M4_complex169 hℓ hk X
  · exact main4_eq169 h3
  · positivity

/-- **Per-level deviation bound for `Mk`** (unconditional): the split
count deviates from the corrected main term `X/(2ℓ(ℓ-1)·logX)` by at
most `(2ℓ)⁻¹` times the AP-count deviation, plus `(2ℓ)⁻¹` times the
sum of norms of the nonprincipal Kummer character sums (including
`j = ℓ`), plus the exceptional split primes. -/
theorem abs_splitMk_sub_main169 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ}
    (hk : k ≠ 0) (X : ℕ) :
    |(((splitPrimesLe (Mk ℓ k) X).card : ℝ)) -
        (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| ≤
      (2 * (ℓ : ℝ))⁻¹ * |(((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ)) -
          (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
        (2 * (ℓ : ℝ))⁻¹ * (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
          ‖kummerCharSum169 X ℓ k (Ek' ℓ k) j‖) +
        (((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ)) := by
  apply abs_deviation_le169 hℓ.pos (Nat.cast_nonneg _)
  · have h := Finset.card_sdiff_add_card_inter
      (splitPrimesLe (Mk ℓ k) X) (Ek' ℓ k)
    have hR : (((splitPrimesLe (Mk ℓ k) X).card : ℝ)) =
        (((splitPrimesLe (Mk ℓ k) X \ Ek' ℓ k).card : ℝ)) +
          (((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ)) := by
      exact_mod_cast h.symm
    exact hR
  · exact elemSplit_Mk_complex169 hℓ hk X
  · exact maink_eq169 h3
  · positivity

/-! ## Corrected averaged Chebotarev and the named Kummer remainder -/

/-- Prime levels `3 ≤ ℓ ≤ X` with `ℓ ≤ √X·logX` — exactly the
filtered `Icc` in `AveragedChebotarevHypFour` (Phase 134). -/
noncomputable def levelRange169 (X : ℕ) : Finset ℕ :=
  (Finset.Icc 3 X).filter (fun ℓ : ℕ => ℓ.Prime ∧
    (ℓ : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ))

theorem mem_levelRange169 {X ℓ : ℕ} :
    ℓ ∈ levelRange169 X ↔ 3 ≤ ℓ ∧ ℓ ≤ X ∧ ℓ.Prime ∧
      (ℓ : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  simp only [levelRange169, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- **Corrected averaged Chebotarev (Phase 169):** the summed absolute
deviations of the split counts from the *expansion* main terms
`X/(ℓ(ℓ-1)·logX)` (for `M4`, where the `j = ℓ` character sum is
principal) and `X/(2ℓ(ℓ-1)·logX)` (for `Mk`, where only `j = 0` is
principal), over prime levels `3 ≤ ℓ ≤ √X·logX`, are
`O(X/(logX)²)`.  This differs from `AveragedChebotarevHypFour`
(Phase 134), whose main term is `X/(ℓ²·logX)` for both fields; see
`not_corrected_and_original169` below. -/
def CorrectedAveragedChebotarev169 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X,
      (|((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
          (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
       |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
          (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))|)) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- **Named Kummer character remainder (Phase 169; open,
BDH/GRH-strength, not proved):** summed over prime levels
`3 ≤ ℓ ≤ √X·logX`, the `ℓ⁻¹`-weighted AP-count deviations for moduli
`2ℓ` (with exception finsets `E4'` resp. `Ek'`) and the
`(2ℓ)⁻¹`-weighted sums of norms of the nonprincipal Kummer character
sums `kummerCharSum169` (`j ≠ 0, ℓ` for `a = 4`; `j ≠ 0` for `a = k`)
are `O(X/(logX)²)`.  This is exactly the remainder produced by the
unconditional expansion identities `elemSplit_M4_complex169` /
`elemSplit_Mk_complex169` and the deviation bounds
`abs_splitM4_sub_main169` / `abs_splitMk_sub_main169`. -/
def KMNCharRemainder169 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X,
      ((ℓ : ℝ)⁻¹ * |(((apFinset169 X ℓ (E4' ℓ k)).card : ℝ)) -
            (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
        (2 * (ℓ : ℝ))⁻¹ * (∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
          ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖) +
        (2 * (ℓ : ℝ))⁻¹ * |(((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ)) -
            (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
        (2 * (ℓ : ℝ))⁻¹ * (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
          ‖kummerCharSum169 X ℓ k (Ek' ℓ k) j‖))) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- **Combined per-level bound:** the corrected pair deviation at
level `ℓ` is at most the corresponding `KMNCharRemainder169`
summand plus the two exceptional split counts.  Unconditional. -/
theorem abs_split_pair_le169 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ}
    (hk : k ≠ 0) (X : ℕ) :
    (|(((splitPrimesLe (M4 ℓ k) X).card : ℝ)) -
        (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
     |(((splitPrimesLe (Mk ℓ k) X).card : ℝ)) -
        (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))|) ≤
      ((ℓ : ℝ)⁻¹ * |(((apFinset169 X ℓ (E4' ℓ k)).card : ℝ)) -
            (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
        (2 * (ℓ : ℝ))⁻¹ * (∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
          ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖) +
        (2 * (ℓ : ℝ))⁻¹ * |(((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ)) -
            (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
        (2 * (ℓ : ℝ))⁻¹ * (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
          ‖kummerCharSum169 X ℓ k (Ek' ℓ k) j‖)) +
        (((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ)) +
        (((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ)) := by
  have h1 := abs_splitM4_sub_main169 hℓ h3 hk X
  have h2 := abs_splitMk_sub_main169 hℓ h3 hk X
  linarith [h1, h2]

/-- Cardinality of the level range: `#(levelRange169 X) ≤
2√X·logX` for `X ≥ 16` (Phase 134 `hScard` pattern). -/
theorem card_levelRange169_le (X : ℕ) (hX16 : 16 ≤ X) :
    ((levelRange169 X).card : ℝ) ≤ 2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := by
  have hlogX : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hsqrtlog2 : (2 : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
    sqrt_mul_log_ge_two hX16
  have hsub : levelRange169 X ⊆
      Finset.range (⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ + 1) := by
    intro ℓ hℓ
    rw [mem_levelRange169] at hℓ
    rw [Finset.mem_range]
    have hle : ℓ ≤ ⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ := by
      have h1 : (ℓ : ℝ) ≤ (⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ : ℝ) :=
        le_trans hℓ.2.2.2 (Nat.le_ceil _)
      exact_mod_cast h1
    omega
  have hcard1 : (levelRange169 X).card ≤
      ⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ + 1 := by
    calc (levelRange169 X).card ≤
          (Finset.range (⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ + 1)).card :=
          Finset.card_le_card hsub
      _ = ⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ + 1 := Finset.card_range _
  have hceil : ((⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ : ℕ) : ℝ) ≤
      Real.sqrt (X : ℝ) * Real.log (X : ℝ) + 1 := by
    have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤
      Real.sqrt (X : ℝ) * Real.log (X : ℝ) from
      mul_nonneg (Real.sqrt_nonneg _) hlogX.le)
    linarith [h.le]
  have hcard1R : ((levelRange169 X).card : ℝ) ≤
      Real.sqrt (X : ℝ) * Real.log (X : ℝ) + 2 := by
    have h1 : ((levelRange169 X).card : ℝ) ≤
        ((⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcard1
    push_cast at h1
    linarith [h1, hceil]
  linarith [hcard1R, hsqrtlog2]

/-- **Exceptional sum is negligible:** summed over the level range,
the exceptional split counts (`≤ |E4'| + |Ek'| ≤ 4 + ω(k)` per level)
total at most `X/(logX)²` eventually. -/
theorem sum_exc_le169 {k : ℤ} (hk : k ≠ 0) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (∑ ℓ ∈ levelRange169 X,
        ((((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ)) +
          (((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ)))) ≤
        (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  classical
  set CE : ℝ := ((4 + k.natAbs.primeFactors.card : ℕ) : ℝ) with hCEdef
  have hCEpos : (0 : ℝ) < CE := by
    rw [hCEdef]
    exact_mod_cast (by omega : 0 < 4 + k.natAbs.primeFactors.card)
  obtain ⟨X₂, hX₂⟩ := eventually_log_cube_le
    (show (0 : ℝ) < 1 / (2 * CE) from by positivity)
  refine ⟨max X₂ 16, fun X hX => ?_⟩
  have hX2' : X₂ ≤ X := le_trans (le_max_left _ _) hX
  have hX16 : 16 ≤ X := le_trans (le_max_right _ _) hX
  obtain ⟨hlog1, hlogcube⟩ := hX₂ X hX2'
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hper : ∀ ℓ ∈ levelRange169 X,
      ((((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ)) +
        (((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ))) ≤ CE := by
    intro ℓ hℓ
    have hℓprime : ℓ.Prime := (mem_levelRange169.mp hℓ).2.2.1
    have h1 : (splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card ≤ (E4' ℓ k).card :=
      Finset.card_le_card Finset.inter_subset_right
    have h2 : (splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card ≤ (Ek' ℓ k).card :=
      Finset.card_le_card Finset.inter_subset_right
    have h3 : (E4' ℓ k).card + (Ek' ℓ k).card ≤ 4 + k.natAbs.primeFactors.card :=
      card_E4'_add_card_Ek'_le hℓprime hk
    rw [hCEdef]
    have hR : ((((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ)) +
        (((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ))) =
        (((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card +
          (splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℕ) : ℝ) := by
      push_cast; ring
    rw [hR]
    exact_mod_cast (le_trans (Nat.add_le_add h1 h2) h3)
  have hsumle : (∑ ℓ ∈ levelRange169 X,
        ((((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ)) +
          (((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ)))) ≤
      ((levelRange169 X).card : ℝ) * CE := by
    calc (∑ ℓ ∈ levelRange169 X,
          ((((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ)) +
            (((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ))))
        ≤ ∑ _ℓ ∈ levelRange169 X, CE := Finset.sum_le_sum hper
      _ = ((levelRange169 X).card : ℝ) * CE := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcardle := card_levelRange169_le X hX16
  have hkey : 2 * CE * (Real.log (X : ℝ)) ^ 3 ≤ Real.sqrt (X : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hlogcube
      (show (0 : ℝ) ≤ 2 * CE by positivity)
    have heq : (2 * CE) * (1 / (2 * CE) * Real.sqrt (X : ℝ)) =
        Real.sqrt (X : ℝ) := by
      field_simp [hCEpos.ne']
    rw [heq] at hmul
    exact hmul
  refine le_trans hsumle ?_
  refine le_trans (mul_le_mul_of_nonneg_right hcardle hCEpos.le) ?_
  rw [le_div_iff₀ (pow_pos hlogpos 2)]
  have hXeq : (X : ℝ) = Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
    (Real.mul_self_sqrt (Nat.cast_nonneg X)).symm
  calc (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) * CE *
        (Real.log (X : ℝ)) ^ 2
      = (2 * CE * (Real.log (X : ℝ)) ^ 3) * Real.sqrt (X : ℝ) := by ring
    _ ≤ Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
        mul_le_mul_of_nonneg_right hkey (Real.sqrt_nonneg _)
    _ = (X : ℝ) := hXeq.symm

/-- **Tier B assembly (expansion ⟹ corrected):**
`KMNCharRemainder169 k` implies `CorrectedAveragedChebotarev169 k`,
by the unconditional per-level deviation bounds
`abs_split_pair_le169` and the negligible exception sum
`sum_exc_le169`.  The named remainder hypothesis remains open. -/
theorem corrected169_of_KMNCharRemainder169 {k : ℤ} (hk : k ≠ 0)
    (h : KMNCharRemainder169 k) : CorrectedAveragedChebotarev169 k := by
  classical
  obtain ⟨C, hC, X₀, hbound⟩ := h
  obtain ⟨Xe, hXe⟩ := sum_exc_le169 hk
  refine ⟨C + 1, by linarith, max X₀ Xe, fun X hX => ?_⟩
  have hX0 : X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hXeX : Xe ≤ X := le_trans (le_max_right _ _) hX
  calc (∑ ℓ ∈ levelRange169 X,
        (|(((splitPrimesLe (M4 ℓ k) X).card : ℝ)) -
            (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
         |(((splitPrimesLe (Mk ℓ k) X).card : ℝ)) -
            (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))|))
      ≤ ∑ ℓ ∈ levelRange169 X,
          (((ℓ : ℝ)⁻¹ * |(((apFinset169 X ℓ (E4' ℓ k)).card : ℝ)) -
                (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
            (2 * (ℓ : ℝ))⁻¹ * (∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
              ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖) +
            (2 * (ℓ : ℝ))⁻¹ * |(((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ)) -
                (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
            (2 * (ℓ : ℝ))⁻¹ * (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
              ‖kummerCharSum169 X ℓ k (Ek' ℓ k) j‖)) +
            ((((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ)) +
              (((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ)))) := by
        apply Finset.sum_le_sum
        intro ℓ hℓ
        obtain ⟨h3, -, hℓprime, -⟩ := mem_levelRange169.mp hℓ
        have hstep := abs_split_pair_le169 hℓprime h3 hk X
        refine hstep.trans_eq ?_
        ring
    _ = (∑ ℓ ∈ levelRange169 X,
          ((ℓ : ℝ)⁻¹ * |(((apFinset169 X ℓ (E4' ℓ k)).card : ℝ)) -
                (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
            (2 * (ℓ : ℝ))⁻¹ * (∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
              ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖) +
            (2 * (ℓ : ℝ))⁻¹ * |(((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ)) -
                (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
            (2 * (ℓ : ℝ))⁻¹ * (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
              ‖kummerCharSum169 X ℓ k (Ek' ℓ k) j‖))) +
          (∑ ℓ ∈ levelRange169 X,
            ((((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ)) +
              (((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ)))) :=
        Finset.sum_add_distrib
    _ ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
          (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
        add_le_add (hbound X hX0) (hXe X hXeX)
    _ = (C + 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Corrected averaged Chebotarev ⟹ averaged UB (Phase 169):**
adaptation of Phase 134's
`UBAveragedHypFour_of_averagedChebotarev`.  The corrected main terms
are at most `(3/2)·X/(ℓ²logX)` (for `M4`, since
`ℓ/(ℓ-1) ≤ 3/2` for `ℓ ≥ 3`) and `1·X/(ℓ²logX)` (for `Mk`), so the
total main-term coefficient is `5/2` in place of Phase 134's `2`;
the cutoff `y₀` is chosen with `1/y₀ ≤ ε/20` to compensate.  The
rest of the assembly (exception bound `CE`, error sum, log-cube
exception term) is Phase 134's, verbatim in structure. -/
theorem UBAveragedHypFour_of_corrected169 {k : ℤ}
    (hk : k ≠ 0) (_hk1 : k ≠ 1) (_hkm1 : k ≠ -1)
    (hH : CorrectedAveragedChebotarev169 k) :
    UBAveragedHypFour k := by
  classical
  obtain ⟨C, hC, X₀u, hH⟩ := hH
  intro ε hε
  set CE : ℝ := ((4 + k.natAbs.primeFactors.card : ℕ) : ℝ) with hCEdef
  have hCEpos : (0 : ℝ) < CE := by
    rw [hCEdef]
    exact_mod_cast (by omega : 0 < 4 + k.natAbs.primeFactors.card)
  set y₀ : ℕ := max 3 (⌈20 / ε⌉₊ + 1) with hy₀def
  have hy₀3 : 3 ≤ y₀ := le_max_left _ _
  have hy₀1 : 1 ≤ y₀ := by omega
  have hy₀pos : (0 : ℝ) < (y₀ : ℝ) := by exact_mod_cast (by omega : 0 < y₀)
  have hInvy₀ : (1 : ℝ) / (y₀ : ℝ) ≤ ε / 20 := by
    have hgt : (20 : ℝ) / ε < (y₀ : ℝ) := by
      have h1 : (20 : ℝ) / ε ≤ (⌈20 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈20 / ε⌉₊ + 1 : ℕ) : ℝ) ≤ (y₀ : ℝ) := by
        rw [hy₀def]
        exact_mod_cast le_max_right _ _
      have h3 : (20 : ℝ) / ε < ((⌈20 / ε⌉₊ + 1 : ℕ) : ℝ) := by
        push_cast
        linarith [h1]
      linarith [h2, h3]
    have h4 : (20 : ℝ) < (y₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hgt
    have hlt : (1 : ℝ) / (y₀ : ℝ) < ε / 20 := by
      rw [div_lt_iff₀ hy₀pos]
      nlinarith [h4]
    exact hlt.le
  obtain ⟨X₁, hX₁⟩ := exists_forall_primeCounting_ge
  obtain ⟨X₂, hX₂⟩ := eventually_log_cube_le
    (show (0 : ℝ) < ε / (8 * CE) from div_pos hε (mul_pos (by norm_num) hCEpos))
  obtain ⟨X₃, hX₃⟩ := exists_forall_log_ge (8 * C / ε)
  refine ⟨y₀, max X₀u (max X₁ (max X₂ X₃)), hy₀1, fun X hX => ?_⟩
  have hXu : X₀u ≤ X := le_trans (le_max_left _ _) hX
  have hX1' : X₁ ≤ X := le_trans (le_max_left X₁ _)
    (le_trans (le_max_right X₀u _) hX)
  have hX2' : X₂ ≤ X := le_trans (le_max_left X₂ X₃)
    (le_trans (le_max_right X₁ _)
      (le_trans (le_max_right X₀u _) hX))
  have hX3' : X₃ ≤ X := le_trans (le_max_right X₂ X₃)
    (le_trans (le_max_right X₁ _)
      (le_trans (le_max_right X₀u _) hX))
  obtain ⟨hX16, hπX⟩ := hX₁ X hX1'
  obtain ⟨hlog1, hlogcube⟩ := hX₂ X hX2'
  have hlogB : 8 * C / ε ≤ Real.log (X : ℝ) := hX₃ X hX3'
  have hlogX : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hsqrtlog2 : (2 : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
    sqrt_mul_log_ge_two hX16
  have hπnn : (0 : ℝ) ≤ (Nat.primeCounting X : ℝ) := Nat.cast_nonneg _
  have hXlog_le : (X : ℝ) / Real.log (X : ℝ) ≤ 2 * (Nat.primeCounting X : ℝ) := by
    have heq : (X : ℝ) / (2 * Real.log (X : ℝ)) =
        (1 / 2) * ((X : ℝ) / Real.log (X : ℝ)) := by
      field_simp
    rw [heq] at hπX
    linarith
  set S := (Finset.Icc (y₀ + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
    (ℓ : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ)) with hSdef
  have hXlognn : (0 : ℝ) ≤ (X : ℝ) / Real.log (X : ℝ) :=
    div_nonneg (by exact_mod_cast Nat.zero_le X) hlogX.le
  have hsubset : S ⊆ levelRange169 X := by
    intro ℓ hℓ
    rw [hSdef, Finset.mem_filter, Finset.mem_Icc] at hℓ
    obtain ⟨⟨hℓge, hℓX⟩, hℓprime, hℓZ⟩ := hℓ
    exact mem_levelRange169.mpr ⟨by omega, hℓX, hℓprime, hℓZ⟩
  have hper : ∀ ℓ ∈ S, (badFour k X ℓ : ℝ) ≤
      ((5 / 2) * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2) +
        (|((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
            (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
         |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
            (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))|) + CE := by
    intro ℓ hℓS
    rw [hSdef, Finset.mem_filter, Finset.mem_Icc] at hℓS
    obtain ⟨⟨hℓge, hℓX⟩, hℓprime, hℓZ⟩ := hℓS
    have hℓ3 : 3 ≤ ℓ := by omega
    have hℓ3R : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
    have hℓposR : (0 : ℝ) < (ℓ : ℝ) := by linarith
    have hℓ1ne : ((ℓ : ℝ) - 1) ≠ 0 := ne_of_gt (by linarith)
    have hℓne : (ℓ : ℝ) ≠ 0 := ne_of_gt hℓposR
    have hAnn : (0 : ℝ) ≤ (X : ℝ) / Real.log (X : ℝ) := hXlognn
    have heqmain : (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) =
        ((X : ℝ) / Real.log (X : ℝ)) * (1 / (ℓ : ℝ) ^ 2) := by
      have hℓ2 : ((ℓ : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 hℓne
      field_simp [hℓ2, hlogX.ne']
    have hmain4le : (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ)) ≤
        (3 / 2) * ((X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))) := by
      have e4 : (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ)) =
          ((X : ℝ) / Real.log (X : ℝ)) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) := by
        field_simp [hℓne, hℓ1ne, hlogX.ne']
      have eN : (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) =
          ((X : ℝ) / Real.log (X : ℝ)) / ((ℓ : ℝ) ^ 2) := by
        field_simp [hℓne, hlogX.ne']
      have hden : (2 / 3 : ℝ) * (ℓ : ℝ) ^ 2 ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by
        have hnn : (0 : ℝ) ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 3) :=
          mul_nonneg hℓposR.le (by linarith)
        nlinarith [hnn]
      calc (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))
          = ((X : ℝ) / Real.log (X : ℝ)) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) := e4
        _ ≤ ((X : ℝ) / Real.log (X : ℝ)) / ((2 / 3 : ℝ) * (ℓ : ℝ) ^ 2) :=
            div_le_div_of_nonneg_left hAnn (by positivity) hden
        _ = (3 / 2) * ((X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))) := by
            rw [eN]
            field_simp [hℓne]
    have hmainkle : (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ)) ≤
        (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) := by
      have ek : (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ)) =
          ((X : ℝ) / Real.log (X : ℝ)) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1)) := by
        field_simp [hℓne, hℓ1ne, hlogX.ne']
      have eN : (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) =
          ((X : ℝ) / Real.log (X : ℝ)) / ((ℓ : ℝ) ^ 2) := by
        field_simp [hℓne, hlogX.ne']
      have hden : (ℓ : ℝ) ^ 2 ≤ 2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by
        have hnn : (0 : ℝ) ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 2) :=
          mul_nonneg hℓposR.le (by linarith)
        nlinarith [hnn]
      rw [ek, eN]
      exact div_le_div_of_nonneg_left hAnn (by positivity) hden
    have hsplit4le : ((splitPrimesLe (M4 ℓ k) X).card : ℝ) ≤
        (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ)) +
          |((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
            (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| := by
      have h := le_abs_self (((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
        (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ)))
      linarith
    have hsplitkle : ((splitPrimesLe (Mk ℓ k) X).card : ℝ) ≤
        (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ)) +
          |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
            (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| := by
      have h := le_abs_self (((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
        (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ)))
      linarith
    have e1 : ((bad4SetFour k X ℓ).card : ℝ) ≤
        (3 / 2) * ((X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))) +
          |((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
            (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
          ((E4' ℓ k).card : ℝ) := by
      have h1R : ((bad4SetFour k X ℓ).card : ℝ) ≤
          ((splitPrimesLe (M4 ℓ k) X).card : ℝ) + ((E4' ℓ k).card : ℝ) := by
        exact_mod_cast card_bad4SetFour'_le hℓprime hk X
      linarith [hsplit4le, h1R, hmain4le]
    have e2 : ((badkSetFour k X ℓ).card : ℝ) ≤
        ((X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))) +
          |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
            (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
          ((Ek' ℓ k).card : ℝ) := by
      have h1R : ((badkSetFour k X ℓ).card : ℝ) ≤
          ((splitPrimesLe (Mk ℓ k) X).card : ℝ) + ((Ek' ℓ k).card : ℝ) := by
        exact_mod_cast card_badkSetFour'_le hℓprime hk X
      linarith [hsplitkle, h1R, hmainkle]
    have e3 : ((E4' ℓ k).card : ℝ) + ((Ek' ℓ k).card : ℝ) ≤ CE := by
      rw [hCEdef]
      exact_mod_cast card_E4'_add_card_Ek'_le hℓprime hk
    rw [badFour]
    push_cast
    have h2A : (3 / 2) * ((X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))) +
          ((X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))) =
        ((5 / 2) * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2) := by
      rw [heqmain]
      ring
    linarith [e1, e2, e3, h2A]
  have hsum1 : (∑ ℓ ∈ S, (badFour k X ℓ : ℝ)) ≤
      (∑ ℓ ∈ S, ((5 / 2) * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2)) +
        (∑ ℓ ∈ S,
          (|((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
              (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
           |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
              (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))|)) +
        ∑ _ℓ ∈ S, CE := by
    calc (∑ ℓ ∈ S, (badFour k X ℓ : ℝ))
        ≤ ∑ ℓ ∈ S, (((5 / 2) * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2) +
            (|((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
                (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
             |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
                (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))|) + CE) :=
          Finset.sum_le_sum hper
      _ = (∑ ℓ ∈ S, ((5 / 2) * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2)) +
            (∑ ℓ ∈ S,
              (|((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
                  (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
               |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
                  (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))|)) +
            ∑ _ℓ ∈ S, CE := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hinv : (∑ ℓ ∈ S, (1 : ℝ) / (ℓ : ℝ) ^ 2) ≤ 1 / (y₀ : ℝ) := by
    rw [hSdef]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun ℓ _ _ => by positivity)) ?_
    exact sum_inv_sq_le hy₀1
  have hfirst : (∑ ℓ ∈ S, ((5 / 2) * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2)) ≤
      (ε / 4) * (Nat.primeCounting X : ℝ) := by
    have hcoefnn : (0 : ℝ) ≤ (5 / 2) * ((X : ℝ) / Real.log (X : ℝ)) :=
      mul_nonneg (by norm_num) hXlognn
    calc (∑ ℓ ∈ S, ((5 / 2) * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2))
        = ((5 / 2) * ((X : ℝ) / Real.log (X : ℝ))) * (∑ ℓ ∈ S, (1 : ℝ) / (ℓ : ℝ) ^ 2) := by
          rw [Finset.mul_sum]
      _ ≤ ((5 / 2) * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (y₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv hcoefnn
      _ = (5 / 2) * (1 / (y₀ : ℝ)) * ((X : ℝ) / Real.log (X : ℝ)) := by ring
      _ ≤ (5 / 2) * (1 / (y₀ : ℝ)) * (2 * (Nat.primeCounting X : ℝ)) :=
          mul_le_mul_of_nonneg_left hXlog_le
            (mul_nonneg (by norm_num) (by positivity))
      _ = 5 * (1 / (y₀ : ℝ)) * (Nat.primeCounting X : ℝ) := by ring
      _ ≤ 5 * (ε / 20) * (Nat.primeCounting X : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hInvy₀ (by norm_num)) hπnn
      _ = (ε / 4) * (Nat.primeCounting X : ℝ) := by ring
  have herr_bound : C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 ≤
      (ε / 4) * (Nat.primeCounting X : ℝ) := by
    have hCdiv : C / Real.log (X : ℝ) ≤ ε / 8 := by
      rw [div_le_iff₀ hlogX]
      have hmul := mul_le_mul_of_nonneg_left hlogB
        (show (0 : ℝ) ≤ ε / 8 by linarith [hε.le])
      have heq : (ε / 8) * (8 * C / ε) = C := by
        field_simp
      rw [heq] at hmul
      exact hmul
    have heqL : C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 =
        (C / Real.log (X : ℝ)) * ((X : ℝ) / Real.log (X : ℝ)) := by
      field_simp [hlogX.ne']
    have heqR : (ε / 4) * ((X : ℝ) / (2 * Real.log (X : ℝ))) =
        (ε / 8) * ((X : ℝ) / Real.log (X : ℝ)) := by
      field_simp [hlogX.ne']
      ring
    calc C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
        = (C / Real.log (X : ℝ)) * ((X : ℝ) / Real.log (X : ℝ)) := heqL
      _ ≤ (ε / 8) * ((X : ℝ) / Real.log (X : ℝ)) :=
          mul_le_mul_of_nonneg_right hCdiv hXlognn
      _ = (ε / 4) * ((X : ℝ) / (2 * Real.log (X : ℝ))) := heqR.symm
      _ ≤ (ε / 4) * (Nat.primeCounting X : ℝ) :=
          mul_le_mul_of_nonneg_left hπX (by linarith [hε.le])
  have herr_final :
      (∑ ℓ ∈ S,
        (|((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
            (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
         |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
            (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))|)) ≤
        (ε / 4) * (Nat.primeCounting X : ℝ) := by
    refine le_trans ?_ herr_bound
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun ℓ _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))) ?_
    exact hH X hXu
  have hScard : (S.card : ℝ) ≤ 2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := by
    have hsub : S ⊆ Finset.range (⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ + 1) := by
      intro ℓ hℓ
      rw [hSdef, Finset.mem_filter] at hℓ
      obtain ⟨-, -, hℓZ⟩ := hℓ
      rw [Finset.mem_range]
      have hle : ℓ ≤ ⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ := by
        have h1 : (ℓ : ℝ) ≤ (⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ : ℝ) :=
          le_trans hℓZ (Nat.le_ceil _)
        exact_mod_cast h1
      omega
    have hcard1 : S.card ≤ ⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ + 1 := by
      calc S.card ≤ (Finset.range (⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ + 1)).card :=
            Finset.card_le_card hsub
        _ = ⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ + 1 := Finset.card_range _
    have hceil : ((⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ : ℕ) : ℝ) ≤
        Real.sqrt (X : ℝ) * Real.log (X : ℝ) + 1 := by
      have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤
        Real.sqrt (X : ℝ) * Real.log (X : ℝ) from
        mul_nonneg (Real.sqrt_nonneg _) hlogX.le)
      linarith [h.le]
    have hcard1R : (S.card : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) + 2 := by
      have h1 : (S.card : ℝ) ≤
          ((⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ + 1 : ℕ) : ℝ) := by
        exact_mod_cast hcard1
      push_cast at h1
      linarith [h1, hceil]
    linarith [hcard1R, hsqrtlog2]
  have hexc_final : (∑ _ℓ ∈ S, CE) ≤ (ε / 2) * (Nat.primeCounting X : ℝ) := by
    have hconst : (∑ _ℓ ∈ S, CE) = (S.card : ℝ) * CE := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hstep1 : (S.card : ℝ) * CE ≤
        (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) * CE :=
      mul_le_mul_of_nonneg_right hScard hCEpos.le
    refine le_trans hstep1 ?_
    have hkey : (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) * CE ≤
        (ε / 2) * ((X : ℝ) / (2 * Real.log (X : ℝ))) := by
      have heq2 : (ε / 2) * ((X : ℝ) / (2 * Real.log (X : ℝ))) =
          ((ε / 2) * (X : ℝ)) / (2 * Real.log (X : ℝ)) := by ring
      rw [heq2, le_div_iff₀ (by linarith [hlogX] : (0 : ℝ) < 2 * Real.log (X : ℝ))]
      have hlog23 : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X : ℝ)) ^ 3 := by
        calc (Real.log (X : ℝ)) ^ 2 = (Real.log (X : ℝ)) ^ 2 * 1 := by ring
          _ ≤ (Real.log (X : ℝ)) ^ 2 * Real.log (X : ℝ) :=
              mul_le_mul_of_nonneg_left hlog1 (pow_nonneg hlogX.le 2)
          _ = (Real.log (X : ℝ)) ^ 3 := by ring
      have hsnn : (0 : ℝ) ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
      have hs2 : (Real.sqrt (X : ℝ)) ^ 2 = (X : ℝ) :=
        Real.sq_sqrt (by exact_mod_cast Nat.zero_le X)
      have hcoef : 4 * CE * (ε / (8 * CE)) = ε / 2 := by
        field_simp
        ring
      calc (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) * CE *
              (2 * Real.log (X : ℝ))
          = 4 * CE * (Real.log (X : ℝ)) ^ 2 * Real.sqrt (X : ℝ) := by ring
        _ ≤ 4 * CE * (Real.log (X : ℝ)) ^ 3 * Real.sqrt (X : ℝ) := by
            have h1 : 4 * CE * (Real.log (X : ℝ)) ^ 2 * Real.sqrt (X : ℝ) ≤
                4 * CE * (Real.log (X : ℝ)) ^ 3 * Real.sqrt (X : ℝ) := by
              apply mul_le_mul_of_nonneg_right _ hsnn
              exact mul_le_mul_of_nonneg_left hlog23 (by positivity)
            exact h1
        _ ≤ 4 * CE * ((ε / (8 * CE)) * Real.sqrt (X : ℝ)) * Real.sqrt (X : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlogcube (by positivity)) hsnn
        _ = (ε / 2) * (X : ℝ) := by
            have heq3 : 4 * CE * ((ε / (8 * CE)) * Real.sqrt (X : ℝ)) *
                  Real.sqrt (X : ℝ) =
                (4 * CE * (ε / (8 * CE))) * (Real.sqrt (X : ℝ)) ^ 2 := by ring
            rw [heq3, hcoef, hs2]
    exact le_trans hkey (mul_le_mul_of_nonneg_left hπX (by linarith [hε.le]))
  calc (∑ ℓ ∈ S, (badFour k X ℓ : ℝ))
      ≤ (∑ ℓ ∈ S, ((5 / 2) * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2)) +
          (∑ ℓ ∈ S,
            (|((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
                (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
             |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
                (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))|)) +
          ∑ _ℓ ∈ S, CE := hsum1
    _ ≤ (ε / 4) * (Nat.primeCounting X : ℝ) +
          (ε / 4) * (Nat.primeCounting X : ℝ) +
          (ε / 2) * (Nat.primeCounting X : ℝ) :=
        add_le_add (add_le_add hfirst herr_final) hexc_final
    _ = ε * (Nat.primeCounting X : ℝ) := by ring

/-- **Incompatibility of the two main terms at `ℓ = 3` (proved):**
`CorrectedAveragedChebotarev169 k` and
`AveragedChebotarevHypFour k` (Phase 134, main term
`X/(ℓ²·logX)`) cannot both hold, for any `k`.  Indeed at `ℓ = 3`
the corrected `M4` main term is `X/(6·logX)` while the Phase 134
main term is `X/(9·logX)`; if both summed bounds held, the single
`ℓ = 3` terms would give
`X/(18·logX) ≤ (C₁+C₂)·X/(logX)²` for arbitrarily large `X`,
contradicting `logX > 18(C₁+C₂)`.  Hence the character-expansion
remainder bound (which yields the corrected mains) cannot yield
the Phase 134 hypothesis as stated: its main term is off by a
factor `ℓ/(ℓ-1)` (for `M4`) resp. `2(ℓ-1)/ℓ` (for `Mk`), a
discrepancy of order `X/logX` already at the fixed level `ℓ = 3`.
This is unconditional as an incompatibility of the two named
statements; it does not by itself prove either one false. -/
theorem not_corrected_and_original169 (k : ℤ) :
    ¬(CorrectedAveragedChebotarev169 k ∧ AveragedChebotarevHypFour k) := by
  rintro ⟨hcorr, horig⟩
  obtain ⟨C2, hC2, X2, h2⟩ := hcorr
  obtain ⟨C1, hC1, X1, h1⟩ := horig
  obtain ⟨Xlog, hlog⟩ := exists_forall_log_ge (18 * (C1 + C2) + 1)
  set X : ℕ := max (max X1 X2) (max Xlog 16) with hXdef
  have hX1 : X1 ≤ X := le_trans (le_max_left X1 X2) (le_max_left _ _)
  have hX2 : X2 ≤ X := le_trans (le_max_right X1 X2) (le_max_left _ _)
  have hXlog : Xlog ≤ X := le_trans (le_max_left Xlog 16) (le_max_right _ _)
  have hX16 : 16 ≤ X := le_trans (le_max_right Xlog 16) (le_max_right _ _)
  have hlogX : 18 * (C1 + C2) + 1 ≤ Real.log (X : ℝ) := hlog X hXlog
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX3 : 3 ≤ X := by omega
  have hsqrt4 : (4 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    have h16 : (4 : ℝ) = Real.sqrt 16 := by
      rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h16]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hX16)
  have h3mem_log : (3 : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
    have h1le : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith
    calc (3 : ℝ) ≤ 4 * 1 := by norm_num
      _ ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
          mul_le_mul hsqrt4 h1le (by norm_num) (Real.sqrt_nonneg _)
  have h3mem_range : 3 ∈ levelRange169 X :=
    mem_levelRange169.mpr ⟨le_refl 3, hX3, by norm_num, h3mem_log⟩
  have h3mem_AC : 3 ∈ (Finset.Icc 3 X).filter (fun ℓ : ℕ => ℓ.Prime ∧
      (ℓ : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl 3, hX3⟩,
      by norm_num, h3mem_log⟩
  set sc : ℝ := ((splitPrimesLe (M4 3 k) X).card : ℝ) with hscdef
  have hterm1 : |sc - (X : ℝ) / ((3 : ℝ) ^ 2 * Real.log (X : ℝ))| ≤
      C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    have hle := Finset.single_le_sum
      (f := fun ℓ => |(((splitPrimesLe (M4 ℓ k) X).card : ℝ)) -
          (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))| +
        |(((splitPrimesLe (Mk ℓ k) X).card : ℝ)) -
          (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))|)
      (fun ℓ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) h3mem_AC
    refine le_trans ?_ (le_trans hle (h1 X hX1))
    push_cast
    exact le_add_of_nonneg_right (abs_nonneg _)
  have hterm2 : |sc - (X : ℝ) / ((3 : ℝ) * ((3 : ℝ) - 1) * Real.log (X : ℝ))| ≤
      C2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    have hle := Finset.single_le_sum
      (f := fun ℓ => |(((splitPrimesLe (M4 ℓ k) X).card : ℝ)) -
          (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
        |(((splitPrimesLe (Mk ℓ k) X).card : ℝ)) -
          (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))|)
      (fun ℓ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) h3mem_range
    refine le_trans ?_ (le_trans hle (h2 X hX2))
    push_cast
    exact le_add_of_nonneg_right (abs_nonneg _)
  have heq : (X : ℝ) / ((3 : ℝ) * ((3 : ℝ) - 1) * Real.log (X : ℝ)) -
        (X : ℝ) / ((3 : ℝ) ^ 2 * Real.log (X : ℝ)) =
      (X : ℝ) / (18 * Real.log (X : ℝ)) := by
    field_simp [hlogpos.ne']
    ring
  have htriangle : |(X : ℝ) / ((3 : ℝ) * ((3 : ℝ) - 1) * Real.log (X : ℝ)) -
        (X : ℝ) / ((3 : ℝ) ^ 2 * Real.log (X : ℝ))| ≤
      |sc - (X : ℝ) / ((3 : ℝ) * ((3 : ℝ) - 1) * Real.log (X : ℝ))| +
        |sc - (X : ℝ) / ((3 : ℝ) ^ 2 * Real.log (X : ℝ))| := by
    have h := abs_sub_le
      ((X : ℝ) / ((3 : ℝ) * ((3 : ℝ) - 1) * Real.log (X : ℝ))) sc
      ((X : ℝ) / ((3 : ℝ) ^ 2 * Real.log (X : ℝ)))
    calc |(X : ℝ) / ((3 : ℝ) * ((3 : ℝ) - 1) * Real.log (X : ℝ)) -
            (X : ℝ) / ((3 : ℝ) ^ 2 * Real.log (X : ℝ))|
        ≤ |(X : ℝ) / ((3 : ℝ) * ((3 : ℝ) - 1) * Real.log (X : ℝ)) - sc| +
            |sc - (X : ℝ) / ((3 : ℝ) ^ 2 * Real.log (X : ℝ))| := h
      _ = |sc - (X : ℝ) / ((3 : ℝ) * ((3 : ℝ) - 1) * Real.log (X : ℝ))| +
            |sc - (X : ℝ) / ((3 : ℝ) ^ 2 * Real.log (X : ℝ))| := by
          rw [abs_sub_comm]
  have hdiff : (X : ℝ) / (18 * Real.log (X : ℝ)) ≤
      (C1 + C2) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    have hnn : (0 : ℝ) ≤ (X : ℝ) / ((3 : ℝ) * ((3 : ℝ) - 1) * Real.log (X : ℝ)) -
        (X : ℝ) / ((3 : ℝ) ^ 2 * Real.log (X : ℝ)) := by
      rw [heq]
      exact div_nonneg hXpos.le (mul_nonneg (by norm_num) hlogpos.le)
    rw [← heq, ← abs_of_nonneg hnn]
    refine le_trans htriangle ?_
    rw [show (C1 + C2) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 =
        C2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
          C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 by ring]
    exact add_le_add hterm2 hterm1
  have hkey : (C1 + C2) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 <
      (X : ℝ) / (18 * Real.log (X : ℝ)) := by
    have hfrac : (C1 + C2) / Real.log (X : ℝ) < 1 / 18 := by
      rw [div_lt_iff₀ hlogpos]
      linarith
    have heq1 : (C1 + C2) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 =
        ((C1 + C2) / Real.log (X : ℝ)) * ((X : ℝ) / Real.log (X : ℝ)) := by
      field_simp [hlogpos.ne']
    have heq2 : (X : ℝ) / (18 * Real.log (X : ℝ)) =
        (1 / 18) * ((X : ℝ) / Real.log (X : ℝ)) := by
      field_simp [hlogpos.ne']
    rw [heq1, heq2]
    exact mul_lt_mul_of_pos_right hfrac (div_pos hXpos hlogpos)
  linarith [hdiff, hkey]

/-- **Downstream headline (conditional):** under the named remainder
hypothesis `KMNCharRemainder169 k` (open), `UBAveragedHypFour k`
holds — via `CorrectedAveragedChebotarev169` (Phase 169), replacing
Phase 134's `AveragedChebotarevHypFour` upstream in the Phase 124
weak master.  No implication to `AveragedChebotarevHypFour` is
claimed (see `not_corrected_and_original169`). -/
theorem UBAveragedHypFour_of_KMNCharRemainder169 {k : ℤ}
    (hk : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    (h : KMNCharRemainder169 k) :
    UBAveragedHypFour k :=
  UBAveragedHypFour_of_corrected169 hk hk1 hkm1
    (corrected169_of_KMNCharRemainder169 hk h)

/-- **Pinpoint:** the named remainder hypothesis implies the
*negation* of the Phase 134 hypothesis
`AveragedChebotarevHypFour k` (correct mains cannot also satisfy
the `X/(ℓ²logX)` main at `ℓ = 3`). -/
theorem not_AveragedChebotarevHypFour_of_KMNCharRemainder169 {k : ℤ}
    (hk : k ≠ 0) (h : KMNCharRemainder169 k) :
    ¬ AveragedChebotarevHypFour k :=
  fun hAC => not_corrected_and_original169 k
    ⟨corrected169_of_KMNCharRemainder169 hk h, hAC⟩


end ProofGen.Erdos479
