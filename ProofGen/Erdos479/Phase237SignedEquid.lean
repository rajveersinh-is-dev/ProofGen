module

public import ProofGen.Erdos479.Phase168TerminalRepair
public import ProofGen.Erdos479.Phase138SignedMoment
public import ProofGen.Erdos479.Phase133Hilbert
public import ProofGen.Erdos479.Phase131Parseval
public import ProofGen.Erdos479.Phase225SignedAssembly

/-!
# Erdős Problem 479: Phase 237 — Signed equidistribution: residue-count structure

## Scope

Mine the signed sum

`nuSumFour k X − mainFour k X = ∑_{p ∈ admLeFour k X} (ν_p − ω_p/φ_p)`

for exact structure, for the wall `WeakSignedEquidFour168 k c`
(Phase 168, `Phase168TerminalRepair.lean:145`), which the shortest-path
discovery memo (`research/wave3/DISC_F_shortest_path.md`, item 6) records
as having *no reduction*: "the Cauchy–Schwarz route is dead (`PHASE168`)".

## What is proved here (all with standard axioms only)

1. **Normal forms** (§1): monotonicity of `mainFour`/`nuSumFour` in `X`,
   monotonicity of the wall in `c`, the exact one-sided form
   `c·main ≤ νSum ↔ (c−1)·main ≤ νSum − main`, and the two-sided
   (norm) sufficient form.

2. **Exact residue-count decomposition** (§2): for each admissible `p`
   define `N_v = #{q ∈ bigPrimeDivsFour k p : q ≡ v (mod ord_p 4)}`.
   Then, exactly:
   - `∑_v N_v = ω_p` and `∑_{v unit} N_v = ω_p`;
   - `∑_v N_v² = pairsCardFour k p` (the collision count is the
     second moment of the class counts);
   - `∑_{v unit} (N_v − ω_p/φ_p) = 0` (exact zero main term: the class
     counts are centred);
   - `∑_{v unit} (N_v − ω_p/φ_p)² = φ_p · (per-prime χ² defect)`
     (exact diagonal value of the defect);
   - `ν_p − ω_p/φ_p = N_{a_p} − ω_p/φ_p`: the signed deviation is a
     *single coordinate* of that centred vector.

   Consequence (§2.7): `(ν_p − ω_p/φ_p)² ≤ (φ_p − 1) · defect_p`.

3. **Decidable instances of the wall** (§3): `admLeFour` is empty at
   `k = 0` (the wall holds for every `c`), and is the singleton `{3}`
   (resp. `{5}`) at `k = 1` (resp. `k = −1`), where `ν_p = main_p`
   exactly; hence `WeakSignedEquidFour168 k c` holds for
   `k ∈ {1, −1}`, every `c ≤ 1`.

4. **A refuted sub-route** (§4): the "coordinate positivity" route
   `∀ p, mainTermFour k p ≤ nuFour k p` (which would give the wall with
   `c = 1`) is FALSE, with the explicit small witness `k = 2, p = 7`.

5. **The remaining wall, named** (§5): `SignedEquidPositive237 k`
   (`∃ c > 0, WeakSignedEquidFour168 k c`) is the exact positive-constant
   form consumed by every terminal master; it is proved at
   `k ∈ {0, 1, −1}` and open in general.  Erdős 479 remains open.

## Honest assessment

No new unconditional `c > 0` is obtained for any `k` with `A k` the
interesting (infinite) case, and the Cauchy–Schwarz obstruction of
Phase 168 is untouched: the exact identities above are structural
(they hold identically), not a new second-moment bound.  What they add
is the precise finite-dimensional picture of the signed deviation
(one coordinate of a centred vector whose norm is the defect) and the
first formally decided instances of the wall.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. Normal forms of the wall -/

/-- `mainFour` is monotone in `X` (the admissible set grows, terms are nonneg). -/
theorem mainFour_mono237 {k : ℤ} {X Y : ℕ} (hXY : X ≤ Y) :
    mainFour k X ≤ mainFour k Y := by
  unfold mainFour
  refine Finset.sum_le_sum_of_subset_of_nonneg (admLeFour_mono hXY) ?_
  intro p _ _
  unfold mainTermFour
  positivity

/-- `nuSumFour` is monotone in `X`. -/
theorem nuSumFour_mono237 {k : ℤ} {X Y : ℕ} (hXY : X ≤ Y) :
    nuSumFour k X ≤ nuSumFour k Y := by
  unfold nuSumFour
  exact Finset.sum_le_sum_of_subset_of_nonneg (admLeFour_mono hXY)
    (fun p _ _ => by positivity)

/-- The wall is monotone in the constant: a larger constant is stronger. -/
theorem weakSignedFour168_mono237 {k : ℤ} {c c' : ℝ} (hcc' : c' ≤ c)
    (h : WeakSignedEquidFour168 k c) : WeakSignedEquidFour168 k c' := by
  obtain ⟨X₀, hX₀⟩ := h
  exact ⟨X₀, fun X hX =>
    le_trans (mul_le_mul_of_nonneg_right hcc' (mainFour_nonneg138 k X)) (hX₀ X hX)⟩

/-- Exact one-sided normal form: `c·main ≤ νSum` iff `(c−1)·main ≤ νSum − main`
(no constraint on `c`; `main ≥ 0` is not even needed for the equivalence). -/
theorem weakSignedFour168_iff_sub237 {k : ℤ} (c : ℝ) :
    WeakSignedEquidFour168 k c ↔
      ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (c - 1) * mainFour k X ≤ nuSumFour k X - mainFour k X := by
  unfold WeakSignedEquidFour168
  constructor
  · rintro ⟨X₀, h⟩
    exact ⟨X₀, fun X hX => by linarith [h X hX]⟩
  · rintro ⟨X₀, h⟩
    exact ⟨X₀, fun X hX => by linarith [h X hX]⟩

/-- Two-sided (norm) form: eventual `|νSum − main| ≤ (1−c)·main` implies the wall.
This is the form consumed by every Cauchy–Schwarz argument; the wall itself is
strictly weaker (one-sided). -/
theorem weakSignedFour168_of_abs_sub_le237 {k : ℤ} {c : ℝ}
    (h : ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      |nuSumFour k X - mainFour k X| ≤ (1 - c) * mainFour k X) :
    WeakSignedEquidFour168 k c := by
  obtain ⟨X₀, hX₀⟩ := h
  refine ⟨X₀, fun X hX => ?_⟩
  have h1 : -(nuSumFour k X - mainFour k X) ≤ (1 - c) * mainFour k X := by
    have h2 := neg_abs_le (nuSumFour k X - mainFour k X)
    linarith [hX₀ X hX, h2]
  nlinarith

/-- Conversely the wall gives the one-sided norm bound
`−(1−c)·main ≤ νSum − main`. -/
theorem neg_one_sub_mul_le_of_weakSigned237 {k : ℤ} {c : ℝ}
    (h : WeakSignedEquidFour168 k c) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      -(1 - c) * mainFour k X ≤ nuSumFour k X - mainFour k X := by
  obtain ⟨X₀, hX₀⟩ := h
  exact ⟨X₀, fun X hX => by linarith [hX₀ X hX]⟩

/-! ## 2. Exact residue-count decomposition of the signed deviation -/

/-- Count of retained prime divisors `q ∈ bigPrimeDivsFour k p` in the
residue class `v` modulo `ordFour p`.  (`bigPrimeDivsFour k p` consists of
primes `q > p` not dividing `ordFour p`, hence units mod `ordFour p`.) -/
noncomputable def resCount237 (k : ℤ) (p : ℕ) (v : ZMod (ordFour p)) : ℕ :=
  ((bigPrimeDivsFour k p).filter (fun q : ℕ => (q : ZMod (ordFour p)) = v)).card

/-- Non-unit classes carry no retained prime divisor. -/
theorem resCount237_eq_zero_of_not_isUnit {k : ℤ} {p : ℕ} {v : ZMod (ordFour p)}
    (hv : ¬ IsUnit v) : resCount237 k p v = 0 := by
  unfold resCount237
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro q hq
  obtain ⟨hqbig, hqv⟩ := Finset.mem_filter.mp hq
  exact hv (hqv ▸ isUnit_cast_of_mem_bigPrimeDivsFour hqbig)

/-- The class counts sum to the reduced divisor count. -/
theorem sum_resCount237 {k : ℤ} {p : ℕ} [NeZero (ordFour p)] :
    (∑ v : ZMod (ordFour p), resCount237 k p v) = omegaFour k p := by
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun q : ℕ => (q : ZMod (ordFour p)))
    (s := bigPrimeDivsFour k p) (t := Finset.univ)
    (fun q _ => Finset.mem_univ _)
  simpa only [resCount237, omegaFour] using h.symm

/-- The class counts over the units sum to the reduced divisor count. -/
theorem sum_resCount237_units {k : ℤ} {p : ℕ} [NeZero (ordFour p)] :
    (∑ v ∈ Finset.univ.filter (fun v : ZMod (ordFour p) => IsUnit v),
      resCount237 k p v) = omegaFour k p := by
  rw [← sum_resCount237]
  exact Finset.sum_subset (Finset.filter_subset _ _)
    (fun v _ hv => resCount237_eq_zero_of_not_isUnit (by simpa using hv))

/-- **Collision count = second moment of the class counts:**
`pairsCardFour k p = ∑_v N_v²`. -/
theorem pairsCardFour_eq_sum_resCount237_sq (k : ℤ) (p : ℕ) [NeZero (ordFour p)] :
    pairsCardFour k p = ∑ v : ZMod (ordFour p), (resCount237 k p v) ^ 2 := by
  have hfib : ∀ v : ZMod (ordFour p),
      (((bigPrimeDivsFour k p ×ˢ bigPrimeDivsFour k p).filter
          (fun qq : ℕ × ℕ => (qq.1 : ZMod (ordFour p)) = qq.2)).filter
          (fun qq : ℕ × ℕ => (qq.1 : ZMod (ordFour p)) = v)) =
        (bigPrimeDivsFour k p).filter (fun q : ℕ => (q : ZMod (ordFour p)) = v) ×ˢ
          (bigPrimeDivsFour k p).filter (fun q : ℕ => (q : ZMod (ordFour p)) = v) := by
    intro v
    ext qq
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, hab⟩, hav⟩
      exact ⟨⟨ha, hav⟩, ⟨hb, hab ▸ hav⟩⟩
    · rintro ⟨⟨ha, hav⟩, ⟨hb, hbv⟩⟩
      exact ⟨⟨⟨ha, hb⟩, by rw [hav, hbv]⟩, hav⟩
  calc pairsCardFour k p
      = ((bigPrimeDivsFour k p ×ˢ bigPrimeDivsFour k p).filter
          (fun qq : ℕ × ℕ => (qq.1 : ZMod (ordFour p)) = qq.2)).card := rfl
    _ = ∑ v : ZMod (ordFour p),
          (((bigPrimeDivsFour k p ×ˢ bigPrimeDivsFour k p).filter
            (fun qq : ℕ × ℕ => (qq.1 : ZMod (ordFour p)) = qq.2)).filter
            (fun qq : ℕ × ℕ => (qq.1 : ZMod (ordFour p)) = v)).card :=
        Finset.card_eq_sum_card_fiberwise (fun qq _ => Finset.mem_univ _)
    _ = ∑ v : ZMod (ordFour p),
          ((bigPrimeDivsFour k p).filter (fun q : ℕ => (q : ZMod (ordFour p)) = v) ×ˢ
            (bigPrimeDivsFour k p).filter
              (fun q : ℕ => (q : ZMod (ordFour p)) = v)).card := by
        exact Finset.sum_congr rfl (fun v _ => by rw [hfib v])
    _ = ∑ v : ZMod (ordFour p), (resCount237 k p v) ^ 2 := by
        exact Finset.sum_congr rfl (fun v _ => by
          rw [Finset.card_product, sq]
          rfl)

/-- Cardinality of the unit classes mod `n` is `φ(n)`. -/
theorem card_filter_isUnit_zmod237 {n : ℕ} [NeZero n] :
    (Finset.univ.filter (fun v : ZMod n => IsUnit v)).card = Nat.totient n := by
  have h1 : (Finset.univ.filter (fun v : ZMod n => IsUnit v)).card =
      Fintype.card { x : ZMod n // IsUnit x } :=
    (Fintype.card_subtype (fun v : ZMod n => IsUnit v)).symm
  have h2 : Fintype.card { x : ZMod n // IsUnit x } = Fintype.card (ZMod n)ˣ :=
    Fintype.card_congr
      { toFun := fun x => x.2.unit
        invFun := fun u => ⟨u, u.isUnit⟩
        left_inv := fun x => Subtype.ext (IsUnit.unit_spec x.2)
        right_inv := fun u => Units.ext (IsUnit.unit_spec u.isUnit) }
  rw [h1, h2, ZMod.card_units_eq_totient]

/-- **Exact zero main term:** the class counts are centred at `ω_p/φ_p`,
`∑_{v unit} (N_v − ω_p/φ_p) = 0`. -/
theorem sum_centered_resCount237 {k : ℤ} {p : ℕ} (hp : p ∈ admissibleFourPrimes k)
    [NeZero (ordFour p)] :
    (∑ v ∈ Finset.univ.filter (fun v : ZMod (ordFour p) => IsUnit v),
      ((resCount237 k p v : ℝ) -
        (omegaFour k p : ℝ) / (Nat.totient (ordFour p) : ℝ))) = 0 := by
  have hdpos : 0 < ordFour p := ordFour_pos_of_mem_admFour hp
  have hφpos : (0 : ℝ) < (Nat.totient (ordFour p) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hdpos
  have hcard : ((Finset.univ.filter (fun v : ZMod (ordFour p) => IsUnit v)).card : ℝ) =
      (Nat.totient (ordFour p) : ℝ) := by
    exact_mod_cast card_filter_isUnit_zmod237 (n := ordFour p)
  have hsum : (∑ v ∈ Finset.univ.filter (fun v : ZMod (ordFour p) => IsUnit v),
      (resCount237 k p v : ℝ)) = (omegaFour k p : ℝ) := by
    exact_mod_cast sum_resCount237_units (p := p)
  rw [Finset.sum_sub_distrib (f := fun v => (resCount237 k p v : ℝ))
    (g := fun _ => (omegaFour k p : ℝ) / (Nat.totient (ordFour p) : ℝ))]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, hcard]
  field_simp
  ring

/-- **Exact diagonal value of the defect:** the centred mass of the class
counts is `φ_p` times the per-prime `χ²` defect. -/
theorem sum_sq_centered_resCount237 {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k) [NeZero (ordFour p)] :
    (∑ v ∈ Finset.univ.filter (fun v : ZMod (ordFour p) => IsUnit v),
      ((resCount237 k p v : ℝ) -
        (omegaFour k p : ℝ) / (Nat.totient (ordFour p) : ℝ)) ^ 2) =
      (Nat.totient (ordFour p) : ℝ) * charSecondMomentTermFour k p := by
  have hdpos : 0 < ordFour p := ordFour_pos_of_mem_admFour hp
  have hφpos : (0 : ℝ) < (Nat.totient (ordFour p) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hdpos
  have hcard : ((Finset.univ.filter (fun v : ZMod (ordFour p) => IsUnit v)).card : ℝ) =
      (Nat.totient (ordFour p) : ℝ) := by
    exact_mod_cast card_filter_isUnit_zmod237 (n := ordFour p)
  have hsum : (∑ v ∈ Finset.univ.filter (fun v : ZMod (ordFour p) => IsUnit v),
      (resCount237 k p v : ℝ)) = (omegaFour k p : ℝ) := by
    exact_mod_cast sum_resCount237_units (p := p)
  have hsq : (∑ v ∈ Finset.univ.filter (fun v : ZMod (ordFour p) => IsUnit v),
      (resCount237 k p v : ℝ) ^ 2) = (pairsCardFour k p : ℝ) := by
    rw [Finset.sum_subset
      (s₁ := Finset.univ.filter (fun v : ZMod (ordFour p) => IsUnit v))
      (s₂ := Finset.univ) (f := fun v => (resCount237 k p v : ℝ) ^ 2)
      (Finset.filter_subset _ _) (fun v _ hv => by
        rw [resCount237_eq_zero_of_not_isUnit (by simpa using hv)]
        simp)]
    exact_mod_cast (pairsCardFour_eq_sum_resCount237_sq k p).symm
  have hexp : ∀ v : ZMod (ordFour p),
      ((resCount237 k p v : ℝ) -
          (omegaFour k p : ℝ) / (Nat.totient (ordFour p) : ℝ)) ^ 2 =
        (resCount237 k p v : ℝ) ^ 2 -
          2 * ((omegaFour k p : ℝ) / (Nat.totient (ordFour p) : ℝ)) *
            (resCount237 k p v : ℝ) +
          ((omegaFour k p : ℝ) / (Nat.totient (ordFour p) : ℝ)) ^ 2 :=
    fun v => by ring
  have h2 : (∑ v ∈ Finset.univ.filter (fun v : ZMod (ordFour p) => IsUnit v),
      ((resCount237 k p v : ℝ) -
        (omegaFour k p : ℝ) / (Nat.totient (ordFour p) : ℝ)) ^ 2) =
      (∑ v ∈ Finset.univ.filter (fun v : ZMod (ordFour p) => IsUnit v),
        (resCount237 k p v : ℝ) ^ 2) -
      2 * ((omegaFour k p : ℝ) / (Nat.totient (ordFour p) : ℝ)) *
        (∑ v ∈ Finset.univ.filter (fun v : ZMod (ordFour p) => IsUnit v),
          (resCount237 k p v : ℝ)) +
      (∑ v ∈ Finset.univ.filter (fun v : ZMod (ordFour p) => IsUnit v),
        ((omegaFour k p : ℝ) / (Nat.totient (ordFour p) : ℝ)) ^ 2) := by
    rw [Finset.sum_congr rfl (fun v _ => hexp v), Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h2, hsum, hsq, Finset.sum_const, nsmul_eq_mul, hcard,
    charSecondMomentTermFour_eq hp]
  unfold mainTermFour
  field_simp
  ring

/-- **The signed deviation is one coordinate of the centred vector:**
`ν_p − ω_p/φ_p = N_{a_p} − ω_p/φ_p` where `a_p = discLogFour k p`. -/
theorem nuFour_sub_mainTermFour_eq_resCount237 {k : ℤ} {p : ℕ}
    (_hp : p ∈ admissibleFourPrimes k) :
    (nuFour k p : ℝ) - mainTermFour k p =
      (resCount237 k p ((discLogFour k p : ℕ) : ZMod (ordFour p)) : ℝ) -
        (omegaFour k p : ℝ) / (Nat.totient (ordFour p) : ℝ) := by
  have hhit : hitPrimeDivsFour k p =
      (bigPrimeDivsFour k p).filter
        (fun q : ℕ => (q : ZMod (ordFour p)) = ((discLogFour k p : ℕ) : ZMod (ordFour p))) := by
    unfold hitPrimeDivsFour
    exact Finset.filter_congr
      (fun q _ => (ZMod.natCast_eq_natCast_iff q (discLogFour k p) (ordFour p)).symm)
  unfold nuFour mainTermFour resCount237
  rw [hhit]

/-- Coordinate form of the Phase 138 per-prime defect bound. -/
theorem signed_coord_sq_le_defect237 {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k) :
    ((nuFour k p : ℝ) - mainTermFour k p) ^ 2 ≤
      ((Nat.totient (ordFour p) : ℝ) - 1) * charSecondMomentTermFour k p := by
  have h := norm_err_sq_le_weightedTermFour hp
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  exact h

/-! ## 3. Decidable instances of the wall -/

/-- At `k = 0` there are no admissible primes (`p ∣ 0` for every `p`). -/
theorem admLeFour_zero237 (X : ℕ) : admLeFour 0 X = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  exact (mem_admLeFour_iff.mp hp).2.2.2.1 (dvd_zero (p : ℤ))

/-- At `k = 0` the main term vanishes identically. -/
theorem mainFour_zero237 (X : ℕ) : mainFour 0 X = 0 := by
  unfold mainFour
  rw [admLeFour_zero237, Finset.sum_empty]

/-- At `k = 0` the hit sum vanishes identically. -/
theorem nuSumFour_zero237 (X : ℕ) : nuSumFour 0 X = 0 := by
  unfold nuSumFour
  rw [admLeFour_zero237, Finset.sum_empty]

/-- **Instance `k = 0`:** the wall holds for every constant (both sides are `0`). -/
theorem weakSigned168_zero237 (c : ℝ) : WeakSignedEquidFour168 0 c := by
  refine ⟨0, fun X _ => ?_⟩
  rw [mainFour_zero237, nuSumFour_zero237, mul_zero]

/-! ### 3.1 Order values used by the singleton instances -/

/-- `orderOf (4 : ZMod 3) = 1` (`4 ≡ 1 mod 3`). -/
theorem orderOf_four_three237 : orderOf (4 : ZMod 3) = 1 := by
  have h4 : (4 : ZMod 3) = 1 := by decide
  rw [h4, orderOf_one]

/-- `orderOf (4 : ZMod 5) = 2` (`4 ≡ −1 mod 5`). -/
theorem orderOf_four_five237 : orderOf (4 : ZMod 5) = 2 :=
  orderOf_eq_prime (by decide) (by decide)

/-- `ordFour 3 = 1`. -/
theorem ordFour_three237 : ordFour 3 = 1 := orderOf_four_three237

/-- `ordFour 5 = 2`. -/
theorem ordFour_five237 : ordFour 5 = 2 := orderOf_four_five237

/-! ### 3.2 The instance `k = 1`: the admissible set is `{3}` -/

/-- `3 ∈ admissibleFourPrimes 1`. -/
theorem mem_admThree237 : 3 ∈ admissibleFourPrimes (1 : ℤ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  show orderOf ((1 : ℤ) : ZMod 3) = orderOf (4 : ZMod 3)
  rw [Int.cast_one, orderOf_one, orderOf_four_three237]

/-- For `k = 1` the admissible set is `{3}` (as soon as `3 ≤ X`). -/
theorem admLeFour_one237 (X : ℕ) : admLeFour 1 X = if 3 ≤ X then {3} else ∅ := by
  ext p
  rw [mem_admLeFour_iff]
  constructor
  · rintro ⟨hpX, hpprime, hp2, -, hord⟩
    have hp3 : p = 3 := by
      have h1 : orderOf ((1 : ℤ) : ZMod p) = 1 := by
        rw [Int.cast_one]
        exact orderOf_one
      rw [h1] at hord
      have h4 : (4 : ZMod p) = 1 := orderOf_eq_one_iff.mp hord.symm
      have h3 : (3 : ZMod p) = 0 := by
        have h : (4 : ZMod p) - 1 = 0 := by rw [h4]; ring
        rwa [show (4 : ZMod p) - 1 = 3 by ring] at h
      have hpdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3
      exact (Nat.prime_dvd_prime_iff_eq hpprime (by norm_num)).mp hpdvd
    subst hp3
    rw [ite_eq_left (by omega), Finset.mem_singleton]
  · intro hp
    by_cases h3X : 3 ≤ X
    · rw [ite_eq_left h3X, Finset.mem_singleton] at hp
      subst hp
      exact ⟨h3X, mem_admThree237⟩
    · rw [ite_eq_right h3X] at hp
      exact absurd hp (Finset.notMem_empty p)

/-- `4^3 − 1 = 63 = 3²·7`, so the retained prime divisors at `p = 3` are `{7}`. -/
theorem bigPrimeDivsFour_one_three237 : bigPrimeDivsFour (1 : ℤ) 3 = {7} := by
  ext q
  rw [mem_bigPrimeDivsFour_iff (by norm_num : (4 : ℤ) ^ 3 - 1 ≠ 0)]
  simp only [Finset.mem_singleton]
  constructor
  · rintro ⟨hqprime, hq3, -, hqdvd⟩
    have hq63 : q ∣ 63 := by
      have h : (q : ℤ) ∣ (63 : ℤ) := by simpa using hqdvd
      exact_mod_cast h
    have h : q ∣ 7 * 9 := by simpa using hq63
    rcases hqprime.dvd_mul.mp h with h7 | h9
    · exact (Nat.prime_dvd_prime_iff_eq hqprime (by norm_num)).mp h7
    · have h9' : q ∣ 3 ^ 2 := by
        rw [show (3 : ℕ) ^ 2 = 9 by norm_num]
        exact h9
      have h3 : q ∣ 3 := hqprime.dvd_of_dvd_pow h9'
      have : q = 3 := (Nat.prime_dvd_prime_iff_eq hqprime (by norm_num)).mp h3
      omega
  · rintro rfl
    exact ⟨by norm_num, by norm_num, by rw [ordFour_three237]; norm_num, by norm_num⟩

/-- `ω(3) = 1` at `k = 1`. -/
theorem omegaFour_one_three237 : omegaFour (1 : ℤ) 3 = 1 := by
  unfold omegaFour
  rw [bigPrimeDivsFour_one_three237]
  norm_num

/-- `mainTermFour 1 3 = 1`. -/
theorem mainTermFour_one_three237 : mainTermFour (1 : ℤ) 3 = 1 := by
  unfold mainTermFour
  rw [omegaFour_one_three237, ordFour_three237]
  norm_num

/-- `discLogFour 1 3 = 0` (the only element of `⟨4⟩ = {1}` mod `3`). -/
theorem discLogFour_one_three237 : discLogFour (1 : ℤ) 3 = 0 := by
  obtain ⟨hlt, -⟩ := discLogFour_spec mem_admThree237
  rw [ordFour_three237] at hlt
  omega

/-- `ν(3) = 1` at `k = 1`. -/
theorem nuFour_one_three237 : nuFour (1 : ℤ) 3 = 1 := by
  unfold nuFour hitPrimeDivsFour
  rw [bigPrimeDivsFour_one_three237, discLogFour_one_three237, ordFour_three237]
  decide

/-- `mainFour 1 X = 1` for `X ≥ 3`. -/
theorem mainFour_one237 {X : ℕ} (hX : 3 ≤ X) : mainFour 1 X = 1 := by
  unfold mainFour
  rw [admLeFour_one237, ite_eq_left hX, Finset.sum_singleton]
  exact mainTermFour_one_three237

/-- `nuSumFour 1 X = 1` for `X ≥ 3`. -/
theorem nuSumFour_one237 {X : ℕ} (hX : 3 ≤ X) : nuSumFour 1 X = 1 := by
  unfold nuSumFour
  rw [admLeFour_one237, ite_eq_left hX, Finset.sum_singleton, nuFour_one_three237]
  norm_num

/-- **Instance `k = 1`:** the wall holds for every `c ≤ 1` (`νSum = main = 1`). -/
theorem weakSigned168_one237 {c : ℝ} (hc : c ≤ 1) : WeakSignedEquidFour168 1 c := by
  refine ⟨3, fun X hX => ?_⟩
  rw [mainFour_one237 hX, nuSumFour_one237 hX]
  linarith

/-! ### 3.3 The instance `k = −1`: the admissible set is `{5}` -/

/-- `5 ∈ admissibleFourPrimes (−1)`. -/
theorem mem_admFive237 : 5 ∈ admissibleFourPrimes (-1 : ℤ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  show orderOf ((-1 : ℤ) : ZMod 5) = orderOf (4 : ZMod 5)
  have hneg : orderOf ((-1 : ℤ) : ZMod 5) = 2 := by
    rw [Int.cast_neg, Int.cast_one]
    exact orderOf_eq_prime (by decide) (by decide)
  rw [hneg, orderOf_four_five237]

/-- For `k = −1` the admissible set is `{5}` (as soon as `5 ≤ X`). -/
theorem admLeFour_negOne237 (X : ℕ) : admLeFour (-1) X = if 5 ≤ X then {5} else ∅ := by
  ext p
  rw [mem_admLeFour_iff]
  constructor
  · rintro ⟨hpX, hpprime, hp2, -, hord⟩
    have hp5 : p = 5 := by
      haveI : Fact p.Prime := ⟨hpprime⟩
      have hneg2 : orderOf ((-1 : ℤ) : ZMod p) = 2 := by
        rw [Int.cast_neg, Int.cast_one]
        exact orderOf_eq_prime (by ring) (by
          intro h
          rw [neg_one_eq_one_iff, ZMod.ringChar_zmod_n] at h
          omega)
      rw [hneg2] at hord
      have hord2 : orderOf (4 : ZMod p) = 2 := hord.symm
      have h16 : ((16 : ℕ) : ZMod p) = 1 := by
        have hpow : (4 : ZMod p) ^ 2 = 1 :=
          (orderOf_dvd_iff_pow_eq_one (x := (4 : ZMod p)) (n := 2)).mp (by rw [hord2])
        have h16 : ((16 : ℕ) : ZMod p) = 1 := by
          rw [show ((16 : ℕ) : ZMod p) = (4 : ZMod p) ^ 2 by push_cast; ring]
          exact hpow
        exact h16
      have h15 : ((15 : ℕ) : ZMod p) = 0 := by
        have h : ((16 : ℕ) : ZMod p) = 15 + 1 := by push_cast; ring
        rw [h] at h16
        linear_combination h16
      have hpdvd : p ∣ 15 := (ZMod.natCast_eq_zero_iff 15 p).mp h15
      have h : p ∣ 5 * 3 := by simpa using hpdvd
      rcases hpprime.dvd_mul.mp h with h5 | h3
      · exact (Nat.prime_dvd_prime_iff_eq hpprime (by norm_num)).mp h5
      · have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hpprime (by norm_num)).mp h3
        subst hp3
        rw [orderOf_four_three237] at hord2
        omega
    subst hp5
    rw [ite_eq_left (by omega), Finset.mem_singleton]
  · intro hp
    by_cases h5X : 5 ≤ X
    · rw [ite_eq_left h5X, Finset.mem_singleton] at hp
      subst hp
      exact ⟨h5X, mem_admFive237⟩
    · rw [ite_eq_right h5X] at hp
      exact absurd hp (Finset.notMem_empty p)

/-- `4^5 − (−1) = 1025 = 41·5²`, so the retained prime divisors at `p = 5`
are `{41}`. -/
theorem bigPrimeDivsFour_negOne_five237 : bigPrimeDivsFour (-1 : ℤ) 5 = {41} := by
  ext q
  rw [mem_bigPrimeDivsFour_iff (by norm_num : (4 : ℤ) ^ 5 - (-1) ≠ 0)]
  simp only [Finset.mem_singleton]
  constructor
  · rintro ⟨hqprime, hq5, -, hqdvd⟩
    have hq1025 : q ∣ 1025 := by
      have h : (q : ℤ) ∣ (1025 : ℤ) := by simpa using hqdvd
      exact_mod_cast h
    have h : q ∣ 41 * 25 := by simpa using hq1025
    rcases hqprime.dvd_mul.mp h with h41 | h25
    · exact (Nat.prime_dvd_prime_iff_eq hqprime (by norm_num)).mp h41
    · have h25' : q ∣ 5 ^ 2 := by
        rw [show (5 : ℕ) ^ 2 = 25 by norm_num]
        exact h25
      have h5 : q ∣ 5 := hqprime.dvd_of_dvd_pow h25'
      have : q = 5 := (Nat.prime_dvd_prime_iff_eq hqprime (by norm_num)).mp h5
      omega
  · rintro rfl
    exact ⟨by norm_num, by norm_num, by rw [ordFour_five237]; norm_num, by norm_num⟩

/-- `ω(5) = 1` at `k = −1`. -/
theorem omegaFour_negOne_five237 : omegaFour (-1 : ℤ) 5 = 1 := by
  unfold omegaFour
  rw [bigPrimeDivsFour_negOne_five237]
  norm_num

/-- `mainTermFour (−1) 5 = 1`. -/
theorem mainTermFour_negOne_five237 : mainTermFour (-1 : ℤ) 5 = 1 := by
  unfold mainTermFour
  rw [omegaFour_negOne_five237, ordFour_five237]
  norm_num

/-- `discLogFour (−1) 5 = 1` (`4 ≡ −1 mod 5`). -/
theorem discLogFour_negOne_five237 : discLogFour (-1 : ℤ) 5 = 1 := by
  obtain ⟨hlt, heq⟩ := discLogFour_spec mem_admFive237
  rw [ordFour_five237] at hlt
  rw [Int.cast_neg, Int.cast_one] at heq
  have h0 : discLogFour (-1 : ℤ) 5 ≠ 0 := by
    intro h
    rw [h, pow_zero] at heq
    exact absurd heq (by decide)
  omega

/-- `ν(5) = 1` at `k = −1`. -/
theorem nuFour_negOne_five237 : nuFour (-1 : ℤ) 5 = 1 := by
  unfold nuFour hitPrimeDivsFour
  rw [bigPrimeDivsFour_negOne_five237, discLogFour_negOne_five237, ordFour_five237]
  decide

/-- `mainFour (−1) X = 1` for `X ≥ 5`. -/
theorem mainFour_negOne237 {X : ℕ} (hX : 5 ≤ X) : mainFour (-1) X = 1 := by
  unfold mainFour
  rw [admLeFour_negOne237, ite_eq_left hX, Finset.sum_singleton]
  exact mainTermFour_negOne_five237

/-- `nuSumFour (−1) X = 1` for `X ≥ 5`. -/
theorem nuSumFour_negOne237 {X : ℕ} (hX : 5 ≤ X) : nuSumFour (-1) X = 1 := by
  unfold nuSumFour
  rw [admLeFour_negOne237, ite_eq_left hX, Finset.sum_singleton, nuFour_negOne_five237]
  norm_num

/-- **Instance `k = −1`:** the wall holds for every `c ≤ 1` (`νSum = main = 1`). -/
theorem weakSigned168_negOne237 {c : ℝ} (hc : c ≤ 1) : WeakSignedEquidFour168 (-1) c := by
  refine ⟨5, fun X hX => ?_⟩
  rw [mainFour_negOne237 hX, nuSumFour_negOne237 hX]
  linarith

/-! ## 4. The coordinate-positivity sub-route is refuted -/

/-- **Coordinate positivity** of the signed deviation: every per-prime deviation
`ν_p − ω_p/φ_p` is nonnegative.  Summing this termwise would give the wall with
`c = 1` (no cancellation), see `weakSigned168_of_coordPositive237`. -/
def CoordPositive237 (k : ℤ) : Prop :=
  ∀ p ∈ admissibleFourPrimes k, mainTermFour k p ≤ (nuFour k p : ℝ)

/-- Coordinate positivity gives the wall with constant `c = 1`. -/
theorem weakSigned168_of_coordPositive237 {k : ℤ} (h : CoordPositive237 k) :
    WeakSignedEquidFour168 k 1 := by
  refine ⟨0, fun X _ => ?_⟩
  have hsum : mainFour k X ≤ nuSumFour k X := by
    unfold mainFour nuSumFour
    exact Finset.sum_le_sum (fun p hp => h p (mem_admLeFour_iff.mp hp).2)
  rw [one_mul]
  exact hsum

/-- `7 ∈ admissibleFourPrimes 2` (`2` and `4` both have order `3` mod `7`). -/
theorem mem_admSeven237 : 7 ∈ admissibleFourPrimes (2 : ℤ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  change orderOf ((2 : ℤ) : ZMod 7) = orderOf (4 : ZMod 7)
  have h2 : orderOf (2 : ZMod 7) = 3 := orderOf_eq_prime (by decide) (by decide)
  have h4 : orderOf (4 : ZMod 7) = 3 := orderOf_eq_prime (by decide) (by decide)
  push_cast
  rw [h2, h4]

/-- `ordFour 7 = 3` (`4` has order `3` mod `7`: `4, 2, 1`). -/
theorem ordFour_seven237 : ordFour 7 = 3 :=
  orderOf_eq_prime (by decide) (by decide)

/-- `4^7 − 2 = 16382 = 2·8191`, so the retained prime divisors at `p = 7`,
`k = 2` are `{8191}` (`8191` is prime, `> 7`, and `8191 ≡ 1 mod 3`). -/
theorem bigPrimeDivsFour_two_seven237 : bigPrimeDivsFour (2 : ℤ) 7 = {8191} := by
  ext q
  rw [mem_bigPrimeDivsFour_iff (by norm_num : (4 : ℤ) ^ 7 - 2 ≠ 0)]
  simp only [Finset.mem_singleton]
  constructor
  · rintro ⟨hqprime, hq7, -, hqdvd⟩
    have hq16382 : q ∣ 16382 := by
      have h : (q : ℤ) ∣ (16382 : ℤ) := by
        rw [show (4 : ℤ) ^ 7 - 2 = (16382 : ℤ) by norm_num] at hqdvd
        exact hqdvd
      exact_mod_cast h
    have h : q ∣ 8191 * 2 := by
      rw [show 8191 * 2 = 16382 by norm_num]
      exact hq16382
    rcases hqprime.dvd_mul.mp h with h8191 | h2
    · exact (Nat.prime_dvd_prime_iff_eq hqprime (by norm_num)).mp h8191
    · have : q = 2 := (Nat.prime_dvd_prime_iff_eq hqprime Nat.prime_two).mp h2
      omega
  · rintro rfl
    refine ⟨by norm_num, by norm_num, ?_, by norm_num⟩
    rw [ordFour_seven237]
    norm_num

/-- `ω(7) = 1` at `k = 2`. -/
theorem omegaFour_two_seven237 : omegaFour (2 : ℤ) 7 = 1 := by
  unfold omegaFour
  rw [bigPrimeDivsFour_two_seven237]
  norm_num

/-- `mainTermFour 2 7 = 1/2` (`ω/φ = 1/φ(3) = 1/2`). -/
theorem mainTermFour_two_seven237 : mainTermFour (2 : ℤ) 7 = 1 / 2 := by
  unfold mainTermFour
  rw [omegaFour_two_seven237, ordFour_seven237,
    Nat.totient_prime (by norm_num : Nat.Prime 3)]
  norm_num

/-- `discLogFour 2 7 = 2` (`4² = 16 ≡ 2 mod 7`). -/
theorem discLogFour_two_seven237 : discLogFour (2 : ℤ) 7 = 2 := by
  obtain ⟨hlt, heq⟩ := discLogFour_spec mem_admSeven237
  rw [ordFour_seven237] at hlt
  have h0 : discLogFour (2 : ℤ) 7 ≠ 0 := by
    intro h
    rw [h, pow_zero] at heq
    exact absurd heq (by decide)
  have h1 : discLogFour (2 : ℤ) 7 ≠ 1 := by
    intro h
    rw [h] at heq
    exact absurd heq (by decide)
  omega

/-- `ν(7) = 0` at `k = 2`: the only retained divisor is `8191 ≡ 1 (mod 3)`,
while `discLogFour 2 7 = 2`. -/
theorem nuFour_two_seven237 : nuFour (2 : ℤ) 7 = 0 := by
  unfold nuFour hitPrimeDivsFour
  rw [bigPrimeDivsFour_two_seven237, discLogFour_two_seven237, ordFour_seven237]
  decide

/-- **The coordinate-positivity sub-route is refuted**: at `k = 2`, `p = 7`,
`ν_7 = 0 < 1/2 = main_7`, so `CoordPositive237 2` fails (and a fortiori the
wall at `c = 1` cannot be obtained this way). -/
theorem not_coordPositive_two237 : ¬ CoordPositive237 2 := by
  intro h
  have hle := h 7 mem_admSeven237
  rw [mainTermFour_two_seven237, nuFour_two_seven237] at hle
  norm_num at hle

/-! ## 5. The positive-constant wall, named -/

/-- **The positive-constant signed equidistribution wall**: `SignedEquidHypFour`
with the fixed constant `1/2` relaxed to any `c > 0`.  This is the exact
positive-constant form consumed by the terminal masters; it is proved at
`k ∈ {0, 1, −1}` below and open in general (Erdős 479 remains open). -/
def SignedEquidPositive237 (k : ℤ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ WeakSignedEquidFour168 k c

/-- Constructor form of `SignedEquidPositive237`. -/
theorem signedEquidPositive237_of_weak {k : ℤ} {c : ℝ} (hc : 0 < c)
    (h : WeakSignedEquidFour168 k c) : SignedEquidPositive237 k :=
  ⟨c, hc, h⟩

/-- The sharp `c = 1/2` form implies the positive-constant form. -/
theorem signedEquidPositive237_of_signedEquidHypFour {k : ℤ}
    (h : SignedEquidHypFour k) : SignedEquidPositive237 k :=
  ⟨1 / 2, by norm_num, (signedEquidHypFour_iff_weakHalf168 k).mp h⟩

/-- Instance `k = 0`: any `c` works, in particular `c = 1`. -/
theorem signedEquidPositive237_zero : SignedEquidPositive237 0 :=
  ⟨1, by norm_num, weakSigned168_zero237 1⟩

/-- Instance `k = 1` (`c = 1`; `νSum = main = 1`). -/
theorem signedEquidPositive237_one : SignedEquidPositive237 1 :=
  ⟨1, by norm_num, weakSigned168_one237 le_rfl⟩

/-- Instance `k = −1` (`c = 1`; `νSum = main = 1`). -/
theorem signedEquidPositive237_negOne : SignedEquidPositive237 (-1) :=
  ⟨1, by norm_num, weakSigned168_negOne237 le_rfl⟩

end ProofGen.Erdos479

