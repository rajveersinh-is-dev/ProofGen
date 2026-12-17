module

public import ProofGen.Erdos479.Phase168TerminalRepair
public import ProofGen.Erdos479.Phase237SignedEquid
public import ProofGen.Erdos479.Phase237SignedEquid2
public import ProofGen.Erdos479.Phase22SignedEquid
public import ProofGen.Erdos479.Phase26LSQ

/-!
# Erdős Problem 479: Phase 240 — Signed equidistribution at base 2

## Scope

The base-2 tower (`research/wave6/ODD_TOWER_DESIGN.md` §4.2, item 28) needs the
base-2 signed equidistribution input, the mirror of the base-4 wall
`SignedEquidHypFour` (Phase 22) / `WeakSignedEquidFour168` (Phase 168).  This file
builds the formal base-2 analogue on top of the base-2 spine
(`Phase16HDBridgeTwo.lean`) and its second-moment layer (`Phase26LSQ.lean`).

## Naming note (statement integrity)

The brief asks for `def SignedEquidHypTwo (k : ℤ) (c : ℝ) : Prop`.  That name is
already taken at base 2: `SignedEquidHypTwo (k : ℤ)` is defined in
`Phase22SignedEquid.lean:101` as the fixed-constant form
`∃ X₀, ∀ X ≥ X₀, (1/2) * mainTwo k X ≤ nuSumTwo k X`.  Lean forbids a second
declaration with the same name, so the parametric form is introduced here as
`WeakSignedEquidTwo240` (the exact mirror of `WeakSignedEquidFour168`) and proved
equivalent to the existing name at `c = 1/2`
(`signedEquidHypTwo_iff_weakHalf240`).  Nothing is weakened or renamed away: all
statements are about the same objects, and the existing `SignedEquidHypTwo` is
reused, not duplicated.

## What is proved here (standard axioms only)

1. **The parametric input (§0).**  `WeakSignedEquidTwo240 k c`, its bridge to the
   existing `SignedEquidHypTwo`, monotonicity in `c`, the trivial `c ≤ 0` form,
   and the one-sided normal form `(c−1)·main ≤ νSum − main`.
2. **The consumer (§1).**  `NuSumDivergesTwo k` (defined here) from
   `MainDivergesTwo k` + `WeakSignedEquidTwo240 k c` for `c > 0`, and the Phase 22
   chain to `(solutionSet k).Infinite` for `k ≠ 1`.  `MainDivergesTwo` is the
   missing base-2 analytic input: `PPowHypTwo` does not exist in the tree
   (`ODD_TOWER_DESIGN.md` §4.2 item 27, "MISSING"), so main-term divergence stays
   a named hypothesis (never an axiom).
3. **Exact residue-count structure (§2).**  At base 2 (`resCountTwo240`): the
   class counts sum to `ω_p`, the collision count is their second moment,
   `ν_p = N_{a_p}` as natural numbers, and `ω_p/φ_p` is the average class count.
4. **The wall as an exact count inequality (§3).**  The base-2 mirror of
   `Phase237SignedEquid2`: `weakSignedEquidTwo240_iff_count`,
   `weakSignedEquidTwo240_iff_sum_dev`,
   `signedEquidPositiveTwo240_iff_count`, and the `1/(n+1)` constant form.
5. **The base-2 Cauchy–Schwarz consumer (§4).**
   `weakSignedTwo240_of_normSq_le` and its `PairsSumTwo` form
   `weakSignedTwo240_of_card_mul_pairs_le` (using
   `norm_AvgCharSumTwo_sq_le`).
6. **Instances (§5).**  For `k ∈ {0, 1, −1}` the admissible set is finite
   (empty, empty, `{3}`) and `mainTwo = nuSumTwo = 0`, so the wall holds for
   **every** constant `c`; in particular `SignedEquidHypTwo` and
   `SignedEquidPositiveTwo240` hold at those `k`.

## What remains open (named, not axioms)

`SignedEquidHypTwo k` for general `k`, `MainDivergesTwo k` (the base-2
`PPowHypTwo` gap), and `PPowHypTwo` itself are NOT proved here.  `Erdős 479` is
OPEN; nothing in this file proves infinitude of any solution set unconditionally.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 0. The parametric signed-equidistribution input at base 2 -/

/-- **Weak (constant-factor) signed equidistribution at base 2**: eventually
`c · mainTwo ≤ nuSumTwo`.  Exact base-2 mirror of `WeakSignedEquidFour168`
(Phase 168, `Phase168TerminalRepair.lean:145`). -/
def WeakSignedEquidTwo240 (k : ℤ) (c : ℝ) : Prop :=
  ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → c * mainTwo k X ≤ nuSumTwo k X

/-- The existing base-2 hypothesis `SignedEquidHypTwo` (Phase 22,
`Phase22SignedEquid.lean:101`) is exactly the `c = 1/2` case of the weak form. -/
theorem signedEquidHypTwo_iff_weakHalf240 (k : ℤ) :
    SignedEquidHypTwo k ↔ WeakSignedEquidTwo240 k (1 / 2) := by
  unfold SignedEquidHypTwo WeakSignedEquidTwo240
  constructor <;> intro h <;> obtain ⟨X₀, hX₀⟩ := h <;> exact ⟨X₀, hX₀⟩

/-- The wall is monotone in the constant: a larger constant is stronger. -/
theorem weakSignedTwo240_mono {k : ℤ} {c c' : ℝ} (hcc' : c' ≤ c)
    (h : WeakSignedEquidTwo240 k c) : WeakSignedEquidTwo240 k c' := by
  obtain ⟨X₀, hX₀⟩ := h
  exact ⟨X₀, fun X hX =>
    le_trans (mul_le_mul_of_nonneg_right hcc' (mainTwo_nonneg (k := k) (X := X)))
      (hX₀ X hX)⟩

/-- The trivial weak form holds for `c ≤ 0` (`nuSumTwo ≥ 0 ≥ c·mainTwo`);
useless downstream, recorded for completeness of the constant range. -/
theorem weakSignedTwo240_of_nonpos {k : ℤ} {c : ℝ} (hc : c ≤ 0) :
    WeakSignedEquidTwo240 k c := by
  refine ⟨0, fun X _ => ?_⟩
  have hmain : 0 ≤ mainTwo k X := mainTwo_nonneg
  have hnu : 0 ≤ nuSumTwo k X := by
    unfold nuSumTwo
    exact Finset.sum_nonneg (fun p _ => by positivity)
  have h1 : c * mainTwo k X ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hmain
  linarith

/-- The sharp half form gives the weak form with any `c ≤ 1/2`. -/
theorem signedEquidHypTwo_of_weakSignedTwo240 {k : ℤ} {c : ℝ} (hc : 1 / 2 ≤ c)
    (h : WeakSignedEquidTwo240 k c) : SignedEquidHypTwo k :=
  (signedEquidHypTwo_iff_weakHalf240 k).mpr
    (weakSignedTwo240_mono (c' := 1 / 2) hc h)

/-- One-sided normal form: `c·main ≤ νSum` iff `(c−1)·main ≤ νSum − main`
(no constraint on `c` is needed for the equivalence). -/
theorem weakSignedTwo240_iff_sub {k : ℤ} (c : ℝ) :
    WeakSignedEquidTwo240 k c ↔
      ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (c - 1) * mainTwo k X ≤ nuSumTwo k X - mainTwo k X := by
  unfold WeakSignedEquidTwo240
  constructor
  · rintro ⟨X₀, h⟩
    exact ⟨X₀, fun X hX => by linarith [h X hX]⟩
  · rintro ⟨X₀, h⟩
    exact ⟨X₀, fun X hX => by linarith [h X hX]⟩

/-- **Divergence of the base-2 main term** (the missing analytic input):
`mainTwo k → ∞`.  This is the base-2 analogue of the main-term divergence
consumed by the base-4 signed chain; the memo `ODD_TOWER_DESIGN.md` §4.2 item 27
records that its supply hypothesis `PPowHypTwo` is missing from the tree. -/
def MainDivergesTwo (k : ℤ) : Prop :=
  Filter.Tendsto (mainTwo k) Filter.atTop Filter.atTop

/-- **Divergence of the base-2 hit sum**: `nuSumTwo k → ∞`.  This is the exact
sufficient condition for `(solutionSet k).Infinite` at `k ≠ 1`
(`solutionSet_infinite_of_tendsto_nuSumTwo`, Phase 22). -/
def NuSumDivergesTwo (k : ℤ) : Prop :=
  Filter.Tendsto (nuSumTwo k) Filter.atTop Filter.atTop

/-! ## 1. The consumer: from the wall to hit-sum divergence -/

/-- **Base-2 analogue of the Phase 168 consumer**: main-term divergence plus the
wall with a positive constant forces `nuSumTwo → ∞`. -/
theorem tendsto_nuSumTwo_of_tendsto_mainTwo_of_weakSigned240 {k : ℤ} {c : ℝ}
    (hc : 0 < c) (hm : MainDivergesTwo k) (hs : WeakSignedEquidTwo240 k c) :
    NuSumDivergesTwo k := by
  unfold MainDivergesTwo at hm
  unfold NuSumDivergesTwo
  rw [Filter.tendsto_atTop] at hm ⊢
  intro b
  obtain ⟨X₀, hX₀⟩ := hs
  filter_upwards [hm (b / c), Filter.eventually_ge_atTop X₀] with X hXmain hXX₀
  have h1 := hX₀ X hXX₀
  have h2 : b ≤ c * mainTwo k X := by
    have hmul := mul_le_mul_of_nonneg_left hXmain hc.le
    have heq : c * (b / c) = b := by field_simp
    rwa [heq] at hmul
  linarith

/-- The Phase 22 signed chain restated in `NuSumDivergesTwo` form (the
`c = 1/2` consumer). -/
theorem tendsto_nuSumTwo_of_tendsto_mainTwo_of_signedEquidHypTwo240 {k : ℤ}
    (hm : MainDivergesTwo k) (hs : SignedEquidHypTwo k) : NuSumDivergesTwo k :=
  tendsto_nuSumTwo_of_tendsto_mainTwo_of_weakSigned240 (by norm_num) hm
    ((signedEquidHypTwo_iff_weakHalf240 k).mp hs)

/-- `NuSumDivergesTwo k` implies `(solutionSet k).Infinite` for `k ≠ 1`
(Phase 22 `solutionSet_infinite_of_tendsto_nuSumTwo`). -/
theorem solutionSet_infinite_of_nuSumDivergesTwo {k : ℤ} (hk1 : k ≠ 1)
    (h : NuSumDivergesTwo k) : (solutionSet k).Infinite :=
  solutionSet_infinite_of_tendsto_nuSumTwo hk1 h

/-- **Full base-2 chain**: main divergence + the wall with `c > 0` imply
`(solutionSet k).Infinite` for `k ≠ 1`.  Both inputs are open in general. -/
theorem solutionSet_infinite_of_weakSigned240 {k : ℤ} (hk1 : k ≠ 1) {c : ℝ}
    (hc : 0 < c) (hm : MainDivergesTwo k) (hs : WeakSignedEquidTwo240 k c) :
    (solutionSet k).Infinite :=
  solutionSet_infinite_of_nuSumDivergesTwo hk1
    (tendsto_nuSumTwo_of_tendsto_mainTwo_of_weakSigned240 hc hm hs)

/-! ## 2. Exact residue-count structure at base 2 -/

/-- Count of retained prime divisors `q ∈ bigPrimeDivsTwo k p` in the residue
class `v` modulo `ordTwo p`.  (`bigPrimeDivsTwo k p` consists of primes `q > p`
not dividing `ordTwo p`, hence units mod `ordTwo p`.) -/
noncomputable def resCountTwo240 (k : ℤ) (p : ℕ) (v : ZMod (ordTwo p)) : ℕ :=
  ((bigPrimeDivsTwo k p).filter (fun q : ℕ => (q : ZMod (ordTwo p)) = v)).card

/-- Non-unit classes carry no retained prime divisor. -/
theorem resCountTwo240_eq_zero_of_not_isUnit {k : ℤ} {p : ℕ} {v : ZMod (ordTwo p)}
    (hv : ¬ IsUnit v) : resCountTwo240 k p v = 0 := by
  unfold resCountTwo240
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro q hq
  obtain ⟨hqbig, hqv⟩ := Finset.mem_filter.mp hq
  exact hv (hqv ▸ isUnit_cast_of_mem_bigPrimeDivsTwo hqbig)

/-- The class counts sum to the reduced divisor count. -/
theorem sum_resCountTwo240 {k : ℤ} {p : ℕ} [NeZero (ordTwo p)] :
    (∑ v : ZMod (ordTwo p), resCountTwo240 k p v) = omegaTwo k p := by
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun q : ℕ => (q : ZMod (ordTwo p)))
    (s := bigPrimeDivsTwo k p) (t := Finset.univ)
    (fun q _ => Finset.mem_univ _)
  simpa only [resCountTwo240, omegaTwo] using h.symm

/-- The class counts over the units sum to the reduced divisor count. -/
theorem sum_resCountTwo240_units {k : ℤ} {p : ℕ} [NeZero (ordTwo p)] :
    (∑ v ∈ Finset.univ.filter (fun v : ZMod (ordTwo p) => IsUnit v),
      resCountTwo240 k p v) = omegaTwo k p := by
  rw [← sum_resCountTwo240]
  exact Finset.sum_subset (Finset.filter_subset _ _)
    (fun v _ hv => resCountTwo240_eq_zero_of_not_isUnit (by simpa using hv))

/-- **Collision count = second moment of the class counts:**
`pairsCardTwo k p = ∑_v N_v²`. -/
theorem pairsCardTwo_eq_sum_resCountTwo240_sq (k : ℤ) (p : ℕ) [NeZero (ordTwo p)] :
    pairsCardTwo k p = ∑ v : ZMod (ordTwo p), (resCountTwo240 k p v) ^ 2 := by
  have hfib : ∀ v : ZMod (ordTwo p),
      (((bigPrimeDivsTwo k p ×ˢ bigPrimeDivsTwo k p).filter
          (fun qq : ℕ × ℕ => (qq.1 : ZMod (ordTwo p)) = qq.2)).filter
          (fun qq : ℕ × ℕ => (qq.1 : ZMod (ordTwo p)) = v)) =
        (bigPrimeDivsTwo k p).filter (fun q : ℕ => (q : ZMod (ordTwo p)) = v) ×ˢ
          (bigPrimeDivsTwo k p).filter (fun q : ℕ => (q : ZMod (ordTwo p)) = v) := by
    intro v
    ext qq
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, hab⟩, hav⟩
      exact ⟨⟨ha, hav⟩, ⟨hb, hab ▸ hav⟩⟩
    · rintro ⟨⟨ha, hav⟩, ⟨hb, hbv⟩⟩
      exact ⟨⟨⟨ha, hb⟩, by rw [hav, hbv]⟩, hav⟩
  calc pairsCardTwo k p
      = ((bigPrimeDivsTwo k p ×ˢ bigPrimeDivsTwo k p).filter
          (fun qq : ℕ × ℕ => (qq.1 : ZMod (ordTwo p)) = qq.2)).card := rfl
    _ = ∑ v : ZMod (ordTwo p),
          (((bigPrimeDivsTwo k p ×ˢ bigPrimeDivsTwo k p).filter
            (fun qq : ℕ × ℕ => (qq.1 : ZMod (ordTwo p)) = qq.2)).filter
            (fun qq : ℕ × ℕ => (qq.1 : ZMod (ordTwo p)) = v)).card :=
        Finset.card_eq_sum_card_fiberwise (fun qq _ => Finset.mem_univ _)
    _ = ∑ v : ZMod (ordTwo p),
          ((bigPrimeDivsTwo k p).filter (fun q : ℕ => (q : ZMod (ordTwo p)) = v) ×ˢ
            (bigPrimeDivsTwo k p).filter
              (fun q : ℕ => (q : ZMod (ordTwo p)) = v)).card := by
        exact Finset.sum_congr rfl (fun v _ => by rw [hfib v])
    _ = ∑ v : ZMod (ordTwo p), (resCountTwo240 k p v) ^ 2 := by
        exact Finset.sum_congr rfl (fun v _ => by
          rw [Finset.card_product, sq]
          rfl)

/-- The hit divisors are exactly the class-`a_p` fibre of the retained divisors
under reduction modulo `ordTwo p` (no admissibility needed). -/
theorem hitPrimeDivsTwo_eq_filter240 (k : ℤ) (p : ℕ) :
    hitPrimeDivsTwo k p =
      (bigPrimeDivsTwo k p).filter
        (fun q : ℕ => (q : ZMod (ordTwo p)) = ((discLogTwo k p : ℕ) : ZMod (ordTwo p))) := by
  unfold hitPrimeDivsTwo
  exact Finset.filter_congr
    (fun q _ => (ZMod.natCast_eq_natCast_iff q (discLogTwo k p) (ordTwo p)).symm)

/-- **Exact count identity:** the hit count is the residue count in the class of
the discrete logarithm, `ν_p = N_{a_p}` (as natural numbers). -/
theorem nuTwo_eq_resCountTwo240 (k : ℤ) (p : ℕ) :
    nuTwo k p = resCountTwo240 k p ((discLogTwo k p : ℕ) : ZMod (ordTwo p)) := by
  unfold nuTwo resCountTwo240
  rw [hitPrimeDivsTwo_eq_filter240]

/-- The main term is the average class count over the unit classes:
`ω_p/φ_p = (∑_{v unit} N_v)/φ_p`. -/
theorem mainTermTwo_eq_sum_resCountTwo240_div {k : ℤ} {p : ℕ} [NeZero (ordTwo p)] :
    mainTermTwo k p =
      (∑ v ∈ Finset.univ.filter (fun v : ZMod (ordTwo p) => IsUnit v),
        (resCountTwo240 k p v : ℝ)) / (Nat.totient (ordTwo p) : ℝ) := by
  unfold mainTermTwo
  rw [← sum_resCountTwo240_units (k := k) (p := p), Nat.cast_sum]

/-- **Exact zero main term:** the class counts are centred at `ω_p/φ_p`,
`∑_{v unit} (N_v − ω_p/φ_p) = 0`. -/
theorem sum_centered_resCountTwo240 {k : ℤ} {p : ℕ} (hp : p ∈ admissibleTwoPrimes k)
    [NeZero (ordTwo p)] :
    (∑ v ∈ Finset.univ.filter (fun v : ZMod (ordTwo p) => IsUnit v),
      ((resCountTwo240 k p v : ℝ) -
        (omegaTwo k p : ℝ) / (Nat.totient (ordTwo p) : ℝ))) = 0 := by
  have hdpos : 0 < ordTwo p := ordTwo_pos_of_mem_admFour hp
  have hφpos : (0 : ℝ) < (Nat.totient (ordTwo p) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hdpos
  have hcard : ((Finset.univ.filter (fun v : ZMod (ordTwo p) => IsUnit v)).card : ℝ) =
      (Nat.totient (ordTwo p) : ℝ) := by
    exact_mod_cast card_filter_isUnit_zmod237 (n := ordTwo p)
  have hsum : (∑ v ∈ Finset.univ.filter (fun v : ZMod (ordTwo p) => IsUnit v),
      (resCountTwo240 k p v : ℝ)) = (omegaTwo k p : ℝ) := by
    exact_mod_cast sum_resCountTwo240_units (p := p)
  rw [Finset.sum_sub_distrib (f := fun v => (resCountTwo240 k p v : ℝ))
    (g := fun _ => (omegaTwo k p : ℝ) / (Nat.totient (ordTwo p) : ℝ))]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, hcard]
  field_simp
  ring

/-- **The signed deviation is one coordinate of the centred vector:**
`ν_p − ω_p/φ_p = N_{a_p} − ω_p/φ_p` where `a_p = discLogTwo k p`. -/
theorem nuTwo_sub_mainTermTwo_eq_resCount240 {k : ℤ} {p : ℕ}
    (_hp : p ∈ admissibleTwoPrimes k) :
    (nuTwo k p : ℝ) - mainTermTwo k p =
      (resCountTwo240 k p ((discLogTwo k p : ℕ) : ZMod (ordTwo p)) : ℝ) -
        (omegaTwo k p : ℝ) / (Nat.totient (ordTwo p) : ℝ) := by
  have hhit : hitPrimeDivsTwo k p =
      (bigPrimeDivsTwo k p).filter
        (fun q : ℕ => (q : ZMod (ordTwo p)) = ((discLogTwo k p : ℕ) : ZMod (ordTwo p))) :=
    hitPrimeDivsTwo_eq_filter240 k p
  unfold nuTwo mainTermTwo resCountTwo240
  rw [hhit]

/-! ## 3. The wall as an exact count inequality -/

/-- The signed hit sum expressed through residue counts:
`∑_{p ≤ X} N_{a_p}` (equal to `nuSumTwo k X`). -/
noncomputable def countSumTwo240 (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeTwo k X, (resCountTwo240 k p ((discLogTwo k p : ℕ) : ZMod (ordTwo p)) : ℝ)

/-- `countSumTwo240` is `nuSumTwo`, termwise by `nuTwo_eq_resCountTwo240`. -/
theorem nuSumTwo_eq_countSumTwo240 (k : ℤ) (X : ℕ) :
    nuSumTwo k X = countSumTwo240 k X := by
  unfold nuSumTwo countSumTwo240
  exact Finset.sum_congr rfl (fun p _ => by rw [nuTwo_eq_resCountTwo240])

/-- **The wall in exact count form:**
`WeakSignedEquidTwo240 k c` iff eventually `c·mainTwo ≤ ∑ N_{a_p}`. -/
theorem weakSignedEquidTwo240_iff_count (k : ℤ) (c : ℝ) :
    WeakSignedEquidTwo240 k c ↔
      ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → c * mainTwo k X ≤ countSumTwo240 k X := by
  unfold WeakSignedEquidTwo240
  constructor
  · rintro ⟨X₀, h⟩
    exact ⟨X₀, fun X hX => by rw [← nuSumTwo_eq_countSumTwo240]; exact h X hX⟩
  · rintro ⟨X₀, h⟩
    exact ⟨X₀, fun X hX => by rw [nuSumTwo_eq_countSumTwo240]; exact h X hX⟩

/-- **The positive-constant wall at base 2**, mirroring `SignedEquidPositive237`. -/
def SignedEquidPositiveTwo240 (k : ℤ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ WeakSignedEquidTwo240 k c

/-- Constructor form of `SignedEquidPositiveTwo240`. -/
theorem signedEquidPositiveTwo240_of_weak {k : ℤ} {c : ℝ} (hc : 0 < c)
    (h : WeakSignedEquidTwo240 k c) : SignedEquidPositiveTwo240 k :=
  ⟨c, hc, h⟩

/-- The sharp half form implies the positive-constant form. -/
theorem signedEquidPositiveTwo240_of_signedEquidHypTwo {k : ℤ}
    (h : SignedEquidHypTwo k) : SignedEquidPositiveTwo240 k :=
  ⟨1 / 2, by norm_num, (signedEquidHypTwo_iff_weakHalf240 k).mp h⟩

/-- **The positive-constant wall in exact count form:** some `c > 0` makes
`c·mainTwo ≤ ∑ N_{a_p}` eventually (`Phase237SignedEquid2` mirror). -/
theorem signedEquidPositiveTwo240_iff_count (k : ℤ) :
    SignedEquidPositiveTwo240 k ↔
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        c * mainTwo k X ≤ countSumTwo240 k X := by
  unfold SignedEquidPositiveTwo240
  exact exists_congr
    (fun c => and_congr_right (fun _ => weakSignedEquidTwo240_iff_count k c))

/-- The centred signed sum as a sum of per-prime count deviations. -/
theorem countSumTwo240_sub_mainTwo_eq_sum_dev240 (k : ℤ) (X : ℕ) :
    countSumTwo240 k X - mainTwo k X =
      ∑ p ∈ admLeTwo k X,
        ((resCountTwo240 k p ((discLogTwo k p : ℕ) : ZMod (ordTwo p)) : ℝ) -
          (omegaTwo k p : ℝ) / (Nat.totient (ordTwo p) : ℝ)) := by
  rw [← nuSumTwo_eq_countSumTwo240]
  unfold nuSumTwo mainTwo
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl
    (fun p hp => nuTwo_sub_mainTermTwo_eq_resCount240 (mem_admLeTwo_iff.mp hp).2)

/-- **The wall in deviation-sum form:** `c·main ≤ νSum` iff
`(c−1)·main ≤ ∑_p (N_{a_p} − ω_p/φ_p)`. -/
theorem weakSignedEquidTwo240_iff_sum_dev (k : ℤ) (c : ℝ) :
    WeakSignedEquidTwo240 k c ↔
      ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (c - 1) * mainTwo k X ≤
          ∑ p ∈ admLeTwo k X,
            ((resCountTwo240 k p ((discLogTwo k p : ℕ) : ZMod (ordTwo p)) : ℝ) -
              (omegaTwo k p : ℝ) / (Nat.totient (ordTwo p) : ℝ)) := by
  rw [weakSignedEquidTwo240_iff_count]
  constructor
  · rintro ⟨X₀, h⟩
    exact ⟨X₀, fun X hX => by
      rw [← countSumTwo240_sub_mainTwo_eq_sum_dev240]
      linarith [h X hX]⟩
  · rintro ⟨X₀, h⟩
    exact ⟨X₀, fun X hX => by
      have h' := h X hX
      rw [← countSumTwo240_sub_mainTwo_eq_sum_dev240] at h'
      linarith⟩

/-- The existential constant in `SignedEquidPositiveTwo240` may be taken of the
form `1/(n+1)` (the wall is monotone in the constant). -/
theorem signedEquidPositiveTwo240_iff_exists_inv_nat_succ240 (k : ℤ) :
    SignedEquidPositiveTwo240 k ↔ ∃ n : ℕ, WeakSignedEquidTwo240 k (1 / (n + 1)) := by
  constructor
  · rintro ⟨c, hc, hw⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / c)
    have h1c : (0 : ℝ) < 1 / c := one_div_pos.mpr hc
    have hnpos : 0 < n := by
      have hnr : (0 : ℝ) < (n : ℝ) := lt_trans h1c hn
      exact_mod_cast hnr
    have hnc : 1 / (n : ℝ) < c :=
      (one_div_lt (by exact_mod_cast hnpos) hc).mpr hn
    have hle' : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / (n : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast hnpos) (by linarith)
    have hle : (1 : ℝ) / (n + 1) ≤ 1 / (n : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hle'
    exact ⟨n, weakSignedTwo240_mono (le_trans hle hnc.le) hw⟩
  · rintro ⟨n, hw⟩
    exact ⟨1 / (n + 1), by positivity, hw⟩

/-! ## 4. The base-2 Cauchy–Schwarz consumer -/

/-- **Generalized CS consumption at base 2:** if
`‖AvgCharSumTwo‖² ≤ N_X · B X` for all `X` and eventually
`N_X · B X ≤ (δ·mainTwo)²` with `δ ≥ 0`, then the wall holds with constant
`1 − δ`.  Exact base-2 mirror of `weakSigned168_of_normSq_le`. -/
theorem weakSignedTwo240_of_normSq_le {k : ℤ} {B : ℕ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hB : ∀ X : ℕ, ‖AvgCharSumTwo k X‖ ^ 2 ≤
      ((admLeTwo k X).card : ℝ) * B X)
    (hkey : ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ((admLeTwo k X).card : ℝ) * B X ≤ (δ * mainTwo k X) ^ 2) :
    WeakSignedEquidTwo240 k (1 - δ) := by
  obtain ⟨X₀, hX₀⟩ := hkey
  refine ⟨X₀, fun X hX => ?_⟩
  have hsq : ‖AvgCharSumTwo k X‖ ^ 2 ≤ (δ * mainTwo k X) ^ 2 :=
    le_trans (hB X) (hX₀ X hX)
  have hnorm : ‖AvgCharSumTwo k X‖ ≤ δ * mainTwo k X := by
    calc ‖AvgCharSumTwo k X‖ = Real.sqrt (‖AvgCharSumTwo k X‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((δ * mainTwo k X) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = δ * mainTwo k X :=
          Real.sqrt_sq (mul_nonneg hδ (mainTwo_nonneg (k := k) (X := X)))
  rw [← cast_nuSumTwo_sub_mainTwo_eq, Complex.norm_real, Real.norm_eq_abs] at hnorm
  have hge : -(δ * mainTwo k X) ≤ nuSumTwo k X - mainTwo k X :=
    le_trans (neg_le_neg hnorm) (neg_abs_le _)
  have heq : (1 - δ) * mainTwo k X = mainTwo k X - δ * mainTwo k X := by ring
  rw [heq]
  linarith

/-- The CS consumer fed with the base-2 collision sum
(`norm_AvgCharSumTwo_sq_le`): the budget
`N_X·PairsSumTwo ≤ (δ·mainTwo)²` gives the wall with constant `1 − δ`. -/
theorem weakSignedTwo240_of_card_mul_pairs_le {k : ℤ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hkey : ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ((admLeTwo k X).card : ℝ) * PairsSumTwo k X ≤ (δ * mainTwo k X) ^ 2) :
    WeakSignedEquidTwo240 k (1 - δ) :=
  weakSignedTwo240_of_normSq_le hδ (fun X => norm_AvgCharSumTwo_sq_le k X) hkey

/-! ## 5. Instances: `k = 0`, `k = 1`, `k = −1` -/

/-- At `k = 0` there are no admissible primes (`p ∣ 0` for every `p`). -/
theorem admLeTwo_zero240 (X : ℕ) : admLeTwo 0 X = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  exact (mem_admLeTwo_iff.mp hp).2.2.2.1 (dvd_zero (p : ℤ))

/-- At `k = 0` the main term vanishes identically. -/
theorem mainTwo_zero240 (X : ℕ) : mainTwo 0 X = 0 := by
  unfold mainTwo
  rw [admLeTwo_zero240, Finset.sum_empty]

/-- At `k = 0` the hit sum vanishes identically. -/
theorem nuSumTwo_zero240 (X : ℕ) : nuSumTwo 0 X = 0 := by
  unfold nuSumTwo
  rw [admLeTwo_zero240, Finset.sum_empty]

/-- **Instance `k = 0`:** the wall holds for every constant (both sides are `0`). -/
theorem weakSignedTwo240_zero (c : ℝ) : WeakSignedEquidTwo240 0 c := by
  refine ⟨0, fun X _ => ?_⟩
  rw [mainTwo_zero240, nuSumTwo_zero240, mul_zero]

/-- **Instance `k = 0`** of the sharp half form. -/
theorem signedEquidHypTwo_zero240 : SignedEquidHypTwo 0 :=
  (signedEquidHypTwo_iff_weakHalf240 0).mpr (weakSignedTwo240_zero (1 / 2))

/-- **Instance `k = 0`** of the positive-constant form. -/
theorem signedEquidPositiveTwo240_zero : SignedEquidPositiveTwo240 0 :=
  ⟨1, one_pos, weakSignedTwo240_zero 1⟩

/-- At `k = 1` there are no admissible primes: `orderOf (1 : ZMod p) = 1`
forces `orderOf (2 : ZMod p) = 1`, i.e. `p ∣ 1`. -/
theorem admLeTwo_one240 (X : ℕ) : admLeTwo 1 X = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨-, hprime, -, -, hord⟩ := mem_admLeTwo_iff.mp hp
  have hone : orderOf ((1 : ℤ) : ZMod p) = 1 := by
    rw [Int.cast_one]
    exact orderOf_one
  have hord' : orderOf (2 : ZMod p) = 1 := by
    rw [hone] at hord
    exact hord.symm
  have h2eq : (2 : ZMod p) = 1 := orderOf_eq_one_iff.mp hord'
  have hzero : (1 : ZMod p) = 0 := by
    have h : (2 : ZMod p) - 1 = 0 := by rw [h2eq]; ring
    rwa [show (2 : ZMod p) - 1 = 1 by ring] at h
  have hpdvd : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp (by simpa using hzero)
  exact hprime.ne_one (Nat.dvd_one.mp hpdvd)

/-- At `k = 1` the main term vanishes identically. -/
theorem mainTwo_one240 (X : ℕ) : mainTwo 1 X = 0 := by
  unfold mainTwo
  rw [admLeTwo_one240, Finset.sum_empty]

/-- At `k = 1` the hit sum vanishes identically. -/
theorem nuSumTwo_one240 (X : ℕ) : nuSumTwo 1 X = 0 := by
  unfold nuSumTwo
  rw [admLeTwo_one240, Finset.sum_empty]

/-- **Instance `k = 1`:** the wall holds for every constant (both sides are `0`). -/
theorem weakSignedTwo240_one (c : ℝ) : WeakSignedEquidTwo240 1 c := by
  refine ⟨0, fun X _ => ?_⟩
  rw [mainTwo_one240, nuSumTwo_one240, mul_zero]

/-- **Instance `k = 1`** of the sharp half form. -/
theorem signedEquidHypTwo_one240 : SignedEquidHypTwo 1 :=
  (signedEquidHypTwo_iff_weakHalf240 1).mpr (weakSignedTwo240_one (1 / 2))

/-- **Instance `k = 1`** of the positive-constant form. -/
theorem signedEquidPositiveTwo240_one : SignedEquidPositiveTwo240 1 :=
  ⟨1, one_pos, weakSignedTwo240_one 1⟩

/-! ### 5.1 The instance `k = −1`: the admissible set is `{3}` -/

/-- `ordTwo 3 = 2` (`2` has order `2` modulo `3`). -/
theorem ordTwo_three240 : ordTwo 3 = 2 :=
  orderOf_eq_prime (by decide) (by decide)

/-- `3 ∈ admissibleTwoPrimes (−1)`. -/
theorem mem_admThree240 : 3 ∈ admissibleTwoPrimes (-1 : ℤ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  change orderOf ((-1 : ℤ) : ZMod 3) = orderOf (2 : ZMod 3)
  have hneg : orderOf ((-1 : ℤ) : ZMod 3) = 2 := by
    rw [Int.cast_neg, Int.cast_one]
    exact orderOf_eq_prime (by ring) (by decide)
  rw [hneg]
  exact ordTwo_three240.symm

/-- For `k = −1` the admissible set is `{3}` (as soon as `3 ≤ X`). -/
theorem admLeTwo_negOne240 (X : ℕ) : admLeTwo (-1) X = if 3 ≤ X then {3} else ∅ := by
  ext p
  rw [mem_admLeTwo_iff]
  constructor
  · rintro ⟨hpX, hpprime, hp2, -, hord⟩
    have hp3 : p = 3 := by
      have hneg2 : orderOf ((-1 : ℤ) : ZMod p) = 2 := by
        rw [Int.cast_neg, Int.cast_one]
        exact orderOf_eq_prime (by ring) (by
          intro h
          have h2 : (2 : ZMod p) = 0 := by
            have h' : (-1 : ZMod p) + 1 = 0 := neg_add_cancel 1
            rw [h] at h'
            rw [show (2 : ZMod p) = 1 + 1 by ring]
            exact h'
          have hpdvd : p ∣ 2 :=
            (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
          have hp2' : p = 2 :=
            (Nat.prime_dvd_prime_iff_eq hpprime Nat.prime_two).mp hpdvd
          omega)
      rw [hneg2] at hord
      have hord2 : orderOf (2 : ZMod p) = 2 := hord.symm
      have h4 : ((4 : ℕ) : ZMod p) = 1 := by
        have hpow : (2 : ZMod p) ^ 2 = 1 :=
          (orderOf_dvd_iff_pow_eq_one (x := (2 : ZMod p)) (n := 2)).mp (by rw [hord2])
        rw [show ((4 : ℕ) : ZMod p) = (2 : ZMod p) ^ 2 by push_cast; ring]
        exact hpow
      have h3 : ((3 : ℕ) : ZMod p) = 0 := by
        have h : ((4 : ℕ) : ZMod p) = 3 + 1 := by push_cast; ring
        rw [h] at h4
        linear_combination h4
      have hpdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3
      exact (Nat.prime_dvd_prime_iff_eq hpprime (by norm_num)).mp hpdvd
    subst hp3
    rw [ite_eq_left (by omega), Finset.mem_singleton]
  · intro hp
    by_cases h3X : 3 ≤ X
    · rw [ite_eq_left h3X, Finset.mem_singleton] at hp
      subst hp
      exact ⟨h3X, mem_admThree240⟩
    · rw [ite_eq_right h3X] at hp
      exact absurd hp (Finset.notMem_empty p)

/-- `2^3 − (−1) = 9 = 3²`, so there are no retained prime divisors at `p = 3`,
`k = −1` (the only prime divisor `3` is not `> 3`). -/
theorem bigPrimeDivsTwo_negOne_three240 : bigPrimeDivsTwo (-1 : ℤ) 3 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro q hq
  rw [mem_bigPrimeDivsTwo_iff (by norm_num : (2 : ℤ) ^ 3 - (-1) ≠ 0)] at hq
  obtain ⟨hqprime, hq3, -, hqdvd⟩ := hq
  have hq9 : q ∣ 9 := by
    have h : (q : ℤ) ∣ (9 : ℤ) := by
      rw [show (2 : ℤ) ^ 3 - (-1) = (9 : ℤ) by norm_num] at hqdvd
      exact hqdvd
    exact_mod_cast h
  have hq3dvd : q ∣ 3 :=
    hqprime.dvd_of_dvd_pow (by rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact hq9)
  have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqprime (by norm_num)).mp hq3dvd
  omega

/-- `ω(3) = 0` at `k = −1`. -/
theorem omegaTwo_negOne_three240 : omegaTwo (-1 : ℤ) 3 = 0 := by
  unfold omegaTwo
  rw [bigPrimeDivsTwo_negOne_three240]
  norm_num

/-- `mainTermTwo (−1) 3 = 0`. -/
theorem mainTermTwo_negOne_three240 : mainTermTwo (-1 : ℤ) 3 = 0 := by
  unfold mainTermTwo
  rw [omegaTwo_negOne_three240, ordTwo_three240]
  norm_num

/-- `ν(3) = 0` at `k = −1`. -/
theorem nuTwo_negOne_three240 : nuTwo (-1 : ℤ) 3 = 0 := by
  unfold nuTwo hitPrimeDivsTwo
  rw [bigPrimeDivsTwo_negOne_three240]
  simp

/-- `mainTwo (−1) X = 0` for `X ≥ 3`. -/
theorem mainTwo_negOne240 {X : ℕ} (hX : 3 ≤ X) : mainTwo (-1) X = 0 := by
  unfold mainTwo
  rw [admLeTwo_negOne240, ite_eq_left hX, Finset.sum_singleton,
    mainTermTwo_negOne_three240]

/-- `nuSumTwo (−1) X = 0` for `X ≥ 3`. -/
theorem nuSumTwo_negOne240 {X : ℕ} (hX : 3 ≤ X) : nuSumTwo (-1) X = 0 := by
  unfold nuSumTwo
  rw [admLeTwo_negOne240, ite_eq_left hX, Finset.sum_singleton,
    nuTwo_negOne_three240]
  norm_num

/-- **Instance `k = −1`:** the wall holds for every constant (both sides are `0`). -/
theorem weakSignedTwo240_negOne (c : ℝ) : WeakSignedEquidTwo240 (-1) c := by
  refine ⟨3, fun X hX => ?_⟩
  rw [mainTwo_negOne240 hX, nuSumTwo_negOne240 hX, mul_zero]

/-- **Instance `k = −1`** of the sharp half form. -/
theorem signedEquidHypTwo_negOne240 : SignedEquidHypTwo (-1) :=
  (signedEquidHypTwo_iff_weakHalf240 (-1)).mpr (weakSignedTwo240_negOne (1 / 2))

/-- **Instance `k = −1`** of the positive-constant form. -/
theorem signedEquidPositiveTwo240_negOne : SignedEquidPositiveTwo240 (-1) :=
  ⟨1, one_pos, weakSignedTwo240_negOne 1⟩

end ProofGen.Erdos479

