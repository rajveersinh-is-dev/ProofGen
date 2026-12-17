module

public import ProofGen.Erdos479.Phase83TwoPartGeneral

/-!
# Erdős Problem 479: Phase 84 — Closing `powThreeNegSq83`

Phase 83 (`exists_pow_eight_rat_iff_powThreeArith83`) reduced
eighth powers of rationals in `Fcyc = ℚ(ζ_{2l})` at `s₂ = 3` to
Phase 73's fourth-power criterion, except for the named residual
`powThreeNegSq83 m n k B`: `|sqfRat B| ∈ {1, 2}` and
`x⁸ = -B²` solvable in `Fcyc`. The remaining question is whether
that case can occur when `v₂(2l) = 3` exactly
(`8 ∣ 2l`, `16 ∤ 2l`).

**Answer proved here: it cannot.** Write `N = 8m` with `m` odd
and suppose `x⁸ = -B²` in `ℚ(ζ_N) ⊆ ℂ`, `|sqfRat B| ∈ {1,2}`.

* Conjugation `σ` in `Gal(ℚ(ζ_N)/ℚ)` gives `ρ' = σ(x)/x`, a
  primitive 8th root with `ρ'² = ±ι`, `ι = x⁴/B`. With
  `ρ₁² = ι`, `ρ₁ ∈ ℚ⟮ρ'⟯`, one gets `v₁ = x²/ρ₁`, `v₁² = B`, and
  `v₁ ∈ ℚ⟮ρ'⟯ = ℚ(ζ₈)` because `|sqfRat B| ∈ {1,2}`. Hence
  `Y := x² = ρ₁v₁ ∈ ℚ(ζ₈)`, and over `ℚ(i)`:
  `Y = y₀ + y₁ρ₀` (`ρ₀ = ζ^m` a primitive 8th root) forces
  `y₀y₁ = 0` with `y₀² + y₁²ρ₀² = ιB`.
* If `|sqfRat B| = 1`: `y₁ ≠ 0` (else `Y ∈ ℚ(i)` squares to
  `±B·i` with `|B|` a rational square, forcing `2` to be a
  rational square), so `y₀ = 0`.
* If `|sqfRat B| = 2`: `y₀ ≠ 0` (else `Y = y₁ρ₀` gives a square
  in `ℚ(i)` of a rational of absolute value `2t²`), so `y₁ = 0`
  and `Y ∈ ℚ(i)` with `N_{ℚ(i)/ℚ}(Y) = 2tB²`.
* Descent to `E = ℚ(ζ_{4m})`: `x = A + βρ₀` with `A, β ∈ E`
  (as `ζ = (ζ²)^a (ζ^m)^b` by Bézout, `gcd(2,m)=1`), and
  `ρ₀ ∉ E` by (T-sq) (`√2 ∈ E` would give `8 ∣ 4m`).
  Comparing coefficients of `x² = Y` over `E`:
  - `|sqfRat B| = 1`: `A² + β²ρ₀² = 0`, `2Aβ = y₁`, whence
    `(2β²/y₁)² = ρ₀²`, so `ρ₀ ∈ E`, contradiction.
  - `|sqfRat B| = 2`: `2Aβ = 0`, so `A = 0` or `β = 0`; either
    way some `w ∈ E` squares to an element `Y' ∈ ℚ(i)` with
    `(Y')² = ±B·i`. Writing `E = ℚ(ζ_m)(θ)`, `θ = ζ^{2m}`,
    `θ ∉ ℚ(ζ_m)` by (T-sq) (`4 ∤ m`), and `w = a + bθ`,
    coefficient comparison gives `(a²+b²)² = N(Y') = 2tB²`
    with `a² + b² ∈ ℚ(ζ_m)`, i.e. `√2 ∈ ℚ(ζ_m)`, contradicting
    (T-sq) (`8 ∤ m`).

Hence `powThreeNegSq83 m n k B ↔ False` at `s₂ = 3`. The
upgraded complete eighth-power criterion
(`exists_pow_eight_rat_iff_powThreeArith84`), the arithmetic
relative test `powThreeCond84`, and the headline
`finrank_KMN_eq_arithComplete_general_s2three` (the `s₂ = 3`
branch of `d2arithGeneral` with no residual) follow.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open scoped NumberField Topology

/-! ## (T-sq) wrappers in `cycloAdj` -/

/-- Necessity direction of (T-sq) in `ℚ(ζ_N) ⊆ ℂ` (Phase 71,
D4 discharged): a square root of a squarefree integer `d` in
`ℚ⟮ζ⟯` forces `|disc d| ∣ N`. -/
theorem quadDisc_dvd_of_sq_mem_cycloAdj84 {N : ℕ} (hN : N ≠ 0) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ N) {d : ℤ} (hd : Squarefree d) (hd0 : d ≠ 0)
    {w : ℂ} (hw : w ∈ cycloAdj ζ) (hw2 : w ^ 2 = (d : ℂ)) :
    (quadDisc d).natAbs ∣ N :=
  (exists_sq_mem_cycloAdj_iff twoPartSqNecessity_proved hN hζ hd hd0).mp
    ⟨w, hw, hw2⟩

/-- `√2 ∉ ℚ(ζ_N)` when `8 ∤ N` (T-sq at `d = 2`, `disc = 8`). -/
theorem not_sq_eq_two_mem_cycloAdj84 {N : ℕ} (hN : N ≠ 0) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ N) (h8 : ¬ 8 ∣ N) {w : ℂ} (hw : w ∈ cycloAdj ζ) :
    w ^ 2 ≠ 2 := by
  intro hw2
  have hw2' : w ^ 2 = ((2 : ℤ) : ℂ) := by rw [hw2]; simp
  have h := quadDisc_dvd_of_sq_mem_cycloAdj84 hN hζ squarefree_two_int
    (by norm_num) hw hw2'
  rw [quadDisc_two] at h
  exact h8 (by simpa using h)

/-- `i ∉ ℚ(ζ_N)` when `4 ∤ N` (T-sq at `d = -1`, `disc = -4`). -/
theorem not_sq_eq_neg_one_mem_cycloAdj84 {N : ℕ} (hN : N ≠ 0) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ N) (h4 : ¬ 4 ∣ N) {w : ℂ} (hw : w ∈ cycloAdj ζ) :
    w ^ 2 ≠ -1 := by
  intro hw2
  have hw2' : w ^ 2 = ((-1 : ℤ) : ℂ) := by rw [hw2]; simp
  have h := quadDisc_dvd_of_sq_mem_cycloAdj84 hN hζ squarefree_neg_one_int
    (by norm_num) hw hw2'
  rw [quadDisc_neg_one] at h
  exact h4 (by simpa using h)

/-! ## Descent from `ℚ(ζ_{4m})` to `ℚ(ζ_m)` -/

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Descent lemma.** Let `m` be odd, `ζ` a primitive `8m`-th
root. There is no `w ∈ ℚ(ζ_{4m})` squaring to an element
`Y ∈ ℚ(i)` with `Y² = c·i`, `|c| = 2t²` (`t ≠ 0` rational):
writing `w = a + bθ` over `ℚ(ζ_m)` (`θ = ζ^{2m}`, `θ ∉ ℚ(ζ_m)`
by (T-sq)) forces `(a²+b²)² = N_{ℚ(i)/ℚ}(Y) = 2t²` in
`ℚ(ζ_m)`, i.e. `√2 ∈ ℚ(ζ_m)`, contradicting (T-sq). -/
theorem false_of_sq_eq_mem_cycloAdj_sq_two {m : ℕ} (hm0 : m ≠ 0)
    (hmodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (8 * m)) {t : ℚ}
    (ht : t ≠ 0) {w Y : ℂ} (hw : w ∈ cycloAdj (ζ ^ 2)) (hY : Y ∈ quadI)
    (hw2 : w ^ 2 = Y) {c : ℚ} (_hc : c ≠ 0)
    (hY2 : Y ^ 2 = (c : ℂ) * Complex.I) (hcabs : |c| = 2 * t ^ 2) :
    False := by
  classical
  have h8mpos : 0 < 8 * m := by omega
  have h2ndvd : ¬ 2 ∣ m := by
    obtain ⟨r, hr⟩ := hmodd
    intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    omega
  have h4ndvd : ¬ 4 ∣ m := fun hdvd => h2ndvd (dvd_trans (by norm_num) hdvd)
  have h8ndvd : ¬ 8 ∣ m := fun hdvd => h2ndvd (dvd_trans (by norm_num) hdvd)
  set θ : ℂ := ζ ^ (2 * m) with hθdef
  have hζ2prim : IsPrimitiveRoot (ζ ^ 2) (4 * m) :=
    hζ.pow h8mpos (by ring)
  have hθprim : IsPrimitiveRoot θ 4 := by
    have h := hζ2prim.pow (by omega : 0 < 4 * m) (show 4 * m = m * 4 by ring)
    rw [hθdef, pow_mul]
    exact h
  have hθ2 : θ ^ 2 = -1 := prim_four_sq_eq_neg_one hθprim
  have hθcases : θ = Complex.I ∨ θ = -Complex.I := by
    have hIsq : (Complex.I) ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hθ2, hIsq])
  set Mfld : IntermediateField ℚ ℂ := cycloAdj (ζ ^ 8) with hMdef
  have hζ8prim : IsPrimitiveRoot (ζ ^ 8) m := hζ.pow h8mpos (by ring)
  have hθnot : θ ∉ Mfld := by
    intro hθmem
    exact not_sq_eq_neg_one_mem_cycloAdj84 hm0 hζ8prim h4ndvd hθmem hθ2
  -- `w ∈ ℚ(ζ_m)⟮θ⟯`: `ζ² = (ζ⁸)ᵃ θᵇ` by Bézout `4a + mb = 1`.
  have hwAdj : w ∈ IntermediateField.adjoin Mfld {θ} := by
    obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, 4 * a + (m : ℤ) * b = 1 := by
      have hcop : Nat.Coprime 4 m := by
        have h2 : Nat.Coprime 2 m :=
          (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2ndvd
        simpa using h2.pow_left 2
      refine ⟨Nat.gcdA 4 m, Nat.gcdB 4 m, ?_⟩
      have h := Nat.gcd_eq_gcd_ab 4 m
      rw [hcop] at h
      simpa using h.symm
    have hζne : ζ ≠ 0 := by
      intro h0
      have h1 := hζ.pow_eq_one
      rw [h0, zero_pow (by omega : 8 * m ≠ 0)] at h1
      exact zero_ne_one h1
    have e1 : (ζ ^ (8 : ℕ)) ^ a = ζ ^ ((8 : ℤ) * a) := by
      rw [← zpow_natCast ζ (8 : ℕ), ← zpow_mul]
      congr 1
    have e2 : θ ^ b = ζ ^ (((2 * m : ℕ) : ℤ) * b) := by
      rw [hθdef, ← zpow_natCast ζ (2 * m), ← zpow_mul]
    have hζ2expr : ζ ^ 2 = (ζ ^ 8) ^ a * θ ^ b := by
      have h2ab : (8 : ℤ) * a + ((2 * m : ℕ) : ℤ) * b = 2 := by
        push_cast
        linear_combination 2 * hab
      calc ζ ^ 2 = ζ ^ ((8 : ℤ) * a + ((2 * m : ℕ) : ℤ) * b) := by
            rw [h2ab]; simp
        _ = ζ ^ ((8 : ℤ) * a) * ζ ^ (((2 * m : ℕ) : ℤ) * b) :=
            zpow_add₀ hζne _ _
        _ = (ζ ^ 8) ^ a * θ ^ b := by rw [← e1, ← e2]
    have hζ8memAdj : (ζ ^ 8) ^ a ∈ IntermediateField.adjoin Mfld {θ} := by
      have h8mem : ζ ^ 8 ∈ Mfld :=
        IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
      have h := IntermediateField.algebraMap_mem
        (IntermediateField.adjoin Mfld {θ}) (⟨ζ ^ 8, h8mem⟩ : ↥Mfld)
      have h' : ζ ^ 8 ∈ IntermediateField.adjoin Mfld {θ} := by simpa using h
      exact zpow_mem h' a
    have hζ2mem : ζ ^ 2 ∈ IntermediateField.adjoin Mfld {θ} := by
      rw [hζ2expr]
      exact mul_mem hζ8memAdj
        (zpow_mem (IntermediateField.subset_adjoin Mfld _
          (Set.mem_singleton θ)) b)
    have key : ∀ x ∈ IntermediateField.adjoin ℚ ({ζ ^ 2} : Set ℂ),
        x ∈ IntermediateField.adjoin Mfld {θ} := by
      intro x hx
      induction hx using IntermediateField.adjoin_induction with
      | mem x hx =>
          rw [Set.mem_singleton_iff] at hx
          subst hx
          exact hζ2mem
      | algebraMap r =>
          have hmem : ((r : ℚ) : ℂ) ∈ Mfld := by
            simpa using IntermediateField.algebraMap_mem Mfld r
          have h := IntermediateField.algebraMap_mem
            (IntermediateField.adjoin Mfld {θ}) (⟨_, hmem⟩ : ↥Mfld)
          simpa using h
      | add x y _ _ ihx ihy => exact add_mem ihx ihy
      | inv x _ ihx => exact inv_mem ihx
      | mul x y _ _ ihx ihy => exact mul_mem ihx ihy
    exact key w hw
  obtain ⟨a, b, ha, hb, hwrep⟩ :=
    exists_add_mul_of_mem_adjoin_of_sq_mem (F0 := Mfld) (c := (-1 : ℂ))
      (neg_mem (one_mem _)) hθ2 hwAdj
  -- Coefficients of `Y` over `ℚ(i)` and the norm `p² + q² = 2t²`.
  obtain ⟨p, q, hYrep⟩ := exists_rat_add_rat_mul_I_of_mem_quadI hY
  have hsqY : ((p : ℂ) + (q : ℂ) * Complex.I) ^ 2 =
      (((p ^ 2 - q ^ 2 : ℚ)) : ℂ) + (((2 * p * q : ℚ)) : ℂ) * Complex.I := by
    push_cast
    have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination ((q : ℂ) ^ 2) * hII
  have hcoeff : p ^ 2 - q ^ 2 = 0 ∧ 2 * p * q = c := by
    have h0 : (((p ^ 2 - q ^ 2 : ℚ)) : ℂ) +
        (((2 * p * q - c : ℚ)) : ℂ) * Complex.I = 0 := by
      have h1 : (((p ^ 2 - q ^ 2 : ℚ)) : ℂ) +
          (((2 * p * q : ℚ)) : ℂ) * Complex.I = (c : ℂ) * Complex.I := by
        rw [← hsqY, ← hYrep]
        exact hY2
      push_cast at h1 ⊢
      linear_combination h1
    obtain ⟨h1, h2⟩ := rat_eq_zero_of_add_mul_I_eq_zero h0
    exact ⟨by linarith, by linarith⟩
  have hnormY : p ^ 2 + q ^ 2 = 2 * t ^ 2 := by
    have hsq2 : (p ^ 2 + q ^ 2) ^ 2 = c ^ 2 := by
      have e : (p ^ 2 + q ^ 2) ^ 2 = (p ^ 2 - q ^ 2) ^ 2 + (2 * p * q) ^ 2 := by
        ring
      rw [e, hcoeff.1, hcoeff.2]
      simp
    have hc2 : (2 * t ^ 2) ^ 2 = c ^ 2 := by
      rw [← hcabs]
      exact sq_abs c
    have hsq2' : (p ^ 2 + q ^ 2) ^ 2 = (2 * t ^ 2) ^ 2 := hsq2.trans hc2.symm
    have hge1 : (0 : ℚ) ≤ p ^ 2 + q ^ 2 := by positivity
    have ht2pos : (0 : ℚ) < 2 * t ^ 2 := by
      have hpos : (0 : ℚ) < t ^ 2 := sq_pos_of_ne_zero ht
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq2' with h | h
    · exact h
    · linarith
  -- Rewrite `Y` over `θ`.
  obtain ⟨y0, y1, hyrepY, hy01⟩ : ∃ y0 y1 : ℚ,
      Y = (y0 : ℂ) + (y1 : ℂ) * θ ∧ y0 ^ 2 + y1 ^ 2 = 2 * t ^ 2 := by
    rcases hθcases with h | h
    · exact ⟨p, q, by rw [h]; exact hYrep, hnormY⟩
    · refine ⟨p, -q, ?_, ?_⟩
      · rw [h]
        push_cast
        linear_combination hYrep
      · simpa using hnormY
  have hexpw : w ^ 2 = (a ^ 2 - b ^ 2) + (2 * a * b) * θ := by
    have h1 : (a + b * θ) ^ 2 =
        (a ^ 2 + b ^ 2 * θ ^ 2) + (2 * a * b) * θ := by ring
    rw [hθ2] at h1
    rw [hwrep]
    linear_combination h1
  have h2mem : (2 : ℂ) ∈ Mfld := by
    have h : ((2 : ℤ) : ℂ) ∈ Mfld := IntermediateField.intCast_mem _ _
    simpa using h
  have hy0mem : (y0 : ℂ) ∈ Mfld := by
    simpa using IntermediateField.algebraMap_mem Mfld y0
  have hy1mem : (y1 : ℂ) ∈ Mfld := by
    simpa using IntermediateField.algebraMap_mem Mfld y1
  have hAmem : (a ^ 2 - b ^ 2 - (y0 : ℂ)) ∈ Mfld :=
    sub_mem (sub_mem (pow_mem ha 2) (pow_mem hb 2)) hy0mem
  have hBmem : (2 * a * b - (y1 : ℂ)) ∈ Mfld :=
    sub_mem (mul_mem (mul_mem h2mem ha) hb) hy1mem
  have hsum : (a ^ 2 - b ^ 2 - (y0 : ℂ)) + (2 * a * b - (y1 : ℂ)) * θ = 0 := by
    linear_combination -hexpw + hw2 + hyrepY
  obtain ⟨hB0, hA0⟩ := eq_zero_of_add_mul_eq_zero_of_not_mem hθnot hAmem hBmem hsum
  have hab1 : a ^ 2 - b ^ 2 = (y0 : ℂ) := sub_eq_zero.mp hA0
  have hab2 : 2 * a * b = (y1 : ℂ) := sub_eq_zero.mp hB0
  have humem : (a ^ 2 + b ^ 2) ∈ Mfld := add_mem (pow_mem ha 2) (pow_mem hb 2)
  have hu2 : (a ^ 2 + b ^ 2) ^ 2 = (((2 * t ^ 2 : ℚ)) : ℂ) := by
    have e : (a ^ 2 + b ^ 2) ^ 2 = (a ^ 2 - b ^ 2) ^ 2 + (2 * a * b) ^ 2 := by ring
    rw [e, hab1, hab2]
    have e2 : (y0 : ℂ) ^ 2 + (y1 : ℂ) ^ 2 =
        (((y0 ^ 2 + y1 ^ 2 : ℚ)) : ℂ) := by push_cast; ring
    rw [e2, hy01]
  have htC : ((t : ℚ) : ℂ) ≠ 0 := by exact_mod_cast ht
  have hvmem : (a ^ 2 + b ^ 2) / ((t : ℚ) : ℂ) ∈ Mfld :=
    div_mem humem (by simpa using IntermediateField.algebraMap_mem Mfld t)
  have hv2 : ((a ^ 2 + b ^ 2) / ((t : ℚ) : ℂ)) ^ 2 = 2 := by
    rw [div_pow, hu2]
    push_cast
    field_simp
  exact not_sq_eq_two_mem_cycloAdj84 hm0 hζ8prim h8ndvd hvmem hv2

/-! ## Main impossibility in `cycloAdj` (to be filled) -/

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Impossibility of `x⁸ = -B²` in `ℚ(ζ_{8m})`, `m` odd,
`|sqfRat B| ∈ {1, 2}`.** See the file header for the argument. -/
theorem false_of_pow_eight_neg_sq_mem_cycloAdj {m : ℕ} (hm0 : m ≠ 0)
    (hmodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (8 * m))
    {B : ℚ} (hB : B ≠ 0)
    (hd : (sqfRat B).natAbs = 1 ∨ (sqfRat B).natAbs = 2)
    {x : ℂ} (hx : x ∈ cycloAdj ζ) (hx8 : x ^ 8 = -((B : ℂ)) ^ 2) :
    False := by
  classical
  have h8mpos : 0 < 8 * m := by omega
  have hN0 : 8 * m ≠ 0 := by omega
  have h2ndvd : ¬ 2 ∣ m := by
    obtain ⟨r, hr⟩ := hmodd
    intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    omega
  have h2cop : Nat.Coprime 2 m :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2ndvd
  have hBC : ((B : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hB
  have hx0 : x ≠ 0 := by
    intro hx0
    rw [hx0] at hx8
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hx8
    have h1 : ((B : ℚ) : ℂ) ^ 2 = 0 := by linear_combination hx8
    exact pow_ne_zero 2 hBC h1
  have hζne : ζ ≠ 0 := by
    intro h0
    have h1 := hζ.pow_eq_one
    rw [h0, zero_pow hN0] at h1
    exact zero_ne_one h1
  -- `ι = x⁴/B`, `ι² = -1`.
  set ι : ℂ := x ^ 4 / ((B : ℚ) : ℂ) with hιdef
  have hBmemC : ((B : ℚ) : ℂ) ∈ cycloAdj ζ := by
    simpa using IntermediateField.algebraMap_mem (cycloAdj ζ) B
  have hιmem : ι ∈ cycloAdj ζ := div_mem (pow_mem hx 4) hBmemC
  have hx4 : x ^ 4 = ι * ((B : ℚ) : ℂ) := by
    rw [hιdef, div_mul_cancel₀ _ hBC]
  have hι2 : ι ^ 2 = -1 := by
    rw [hιdef, div_pow]
    have e : (x ^ 4) ^ 2 = x ^ 8 := by rw [← pow_mul]
    rw [e, hx8, neg_div, div_self (pow_ne_zero 2 hBC)]
  have hι0 : ι ≠ 0 := by
    intro h0
    rw [h0] at hι2
    simp at hι2
  have hιcases : ι = Complex.I ∨ ι = -Complex.I := by
    have hIsq : (Complex.I) ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hι2, hIsq])
  have hxx : (x ^ 2) ^ 2 = ι * ((B : ℚ) : ℂ) := by
    have e : (x ^ 2) ^ 2 = x ^ 4 := by rw [← pow_mul]
    rw [e, hx4]
  -- Conjugation `σ` negating `ι`; `ρ' = σ(x)/x` is a primitive 8th root.
  haveI : NeZero (8 * m) := ⟨hN0⟩
  haveI : IsCyclotomicExtension {8 * m} ℚ ↥(cycloAdj ζ) :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin
      (8 * m) ℚ ℂ (cycloAdj ζ) hζ).mpr rfl
  haveI : IsAbelianGalois ℚ ↥(cycloAdj ζ) :=
    IsCyclotomicExtension.isAbelianGalois {8 * m} ℚ _
  obtain ⟨σ, hσ⟩ := exists_gal_neg_of_sq_eq_mem_cycloAdj hN0 hζ
    squarefree_neg_one_int (by norm_num) hιmem (by simp [hι2])
  set KFC := IntermediateField.adjoin ℚ ({⟨x, hx⟩} : Set ↥(cycloAdj ζ)) with hKFCdef
  have hmapσ : KFC.map (σ : ↥(cycloAdj ζ) →ₐ[ℚ] ↥(cycloAdj ζ)) = KFC :=
    (IntermediateField.normal_iff_forall_map_eq'.mp inferInstance) σ
  have hzFCmem : σ ⟨x, hx⟩ ∈ KFC := by
    rw [← hmapσ, IntermediateField.mem_map]
    exact ⟨⟨x, hx⟩, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _), rfl⟩
  have hσxC : ((σ ⟨x, hx⟩ : ↥(cycloAdj ζ)) : ℂ) ∈
      IntermediateField.adjoin ℚ {x} :=
    coe_mem_adjoin_of_mem_adjoin_cycloAdj hx hzFCmem
  set ρ' : ℂ := ((σ ⟨x, hx⟩ : ↥(cycloAdj ζ)) : ℂ) / x with hρ'def
  have hρ'memX : ρ' ∈ IntermediateField.adjoin ℚ {x} :=
    div_mem hσxC (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
  have hσx2 : ((σ ⟨x, hx⟩ : ↥(cycloAdj ζ)) : ℂ) ^ 2 =
      ((σ ⟨x ^ 2, pow_mem hx 2⟩ : ↥(cycloAdj ζ)) : ℂ) := by
    have hwsub : (⟨x, hx⟩ : ↥(cycloAdj ζ)) ^ 2 = ⟨x ^ 2, pow_mem hx 2⟩ := by
      apply Subtype.ext
      simp
    have h := congrArg (fun w : ↥(cycloAdj ζ) => ((w : ℂ)))
      (map_pow σ (⟨x, hx⟩ : ↥(cycloAdj ζ)) 2)
    rw [hwsub] at h
    simpa using h.symm
  have hσw2 : ((σ ⟨x ^ 2, pow_mem hx 2⟩ : ↥(cycloAdj ζ)) : ℂ) ^ 2 =
      -ι * ((B : ℚ) : ℂ) := by
    have hw4sub : (⟨x ^ 2, pow_mem hx 2⟩ : ↥(cycloAdj ζ)) ^ 2 =
        ⟨ι, hιmem⟩ * algebraMap ℚ ↥(cycloAdj ζ) B := by
      apply Subtype.ext
      simp only [IntermediateField.coe_pow, IntermediateField.coe_mul,
        IntermediateField.coe_algebraMap_apply]
      have e : (x ^ 2) ^ 2 = x ^ 4 := by rw [← pow_mul]
      rw [e, hx4]
      simp
    have hsub : (σ ⟨x ^ 2, pow_mem hx 2⟩) ^ 2 =
        -⟨ι, hιmem⟩ * algebraMap ℚ ↥(cycloAdj ζ) B := by
      calc (σ ⟨x ^ 2, pow_mem hx 2⟩) ^ 2 =
            σ ((⟨x ^ 2, pow_mem hx 2⟩ : ↥(cycloAdj ζ)) ^ 2) := (map_pow σ _ 2).symm
        _ = σ (⟨ι, hιmem⟩ * algebraMap ℚ ↥(cycloAdj ζ) B) := by rw [hw4sub]
        _ = σ ⟨ι, hιmem⟩ * algebraMap ℚ ↥(cycloAdj ζ) B := by
            rw [map_mul, AlgEquiv.commutes]
        _ = -⟨ι, hιmem⟩ * algebraMap ℚ ↥(cycloAdj ζ) B := by rw [hσ]
    have h2 := congrArg (fun w : ↥(cycloAdj ζ) => ((w : ℂ))) hsub
    simpa using h2
  have hρ'2sq : (ρ' ^ 2) ^ 2 = -1 := by
    have e1 : ρ' ^ 2 = ((σ ⟨x, hx⟩ : ↥(cycloAdj ζ)) : ℂ) ^ 2 / x ^ 2 := by
      rw [hρ'def, div_pow]
    rw [e1, div_pow, hσx2, hσw2, hxx, neg_mul, neg_div,
      div_self (mul_ne_zero hι0 hBC)]
  have hρ'2cases : ρ' ^ 2 = ι ∨ ρ' ^ 2 = -ι :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hρ'2sq, hι2])
  have hρ'ne : ρ' ≠ 0 := by
    intro h0
    apply hι0
    rcases hρ'2cases with h | h <;> rw [h0] at h <;> simpa using h.symm
  have hρ'8 : ρ' ^ 8 = 1 := by
    have e : ρ' ^ 8 = ((ρ' ^ 2) ^ 2) ^ 2 := by rw [← pow_mul, ← pow_mul]
    rw [e, hρ'2sq]
    norm_num
  have hρ'2I : ρ' ^ 2 = Complex.I ∨ ρ' ^ 2 = -Complex.I := by
    rcases hρ'2cases with h | h <;> rcases hιcases with hιe | hιe
    · exact Or.inl (by rw [h, hιe])
    · exact Or.inr (by rw [h, hιe])
    · exact Or.inr (by rw [h, hιe])
    · refine Or.inl ?_
      rw [h, hιe]
      simp
  have hρ'prim : IsPrimitiveRoot ρ' 8 := isPrimitiveRoot_of_sq_eq_pm_I hρ'2I
  have hρ'4 : ρ' ^ 4 = -1 := by
    have e : ρ' ^ 4 = (ρ' ^ 2) ^ 2 := by rw [← pow_mul]
    rw [e, hρ'2sq]
  -- `ρ₁` with `ρ₁² = ι`, in `ℚ⟮ρ'⟯`.
  obtain ⟨ρ1, hρ1sq, hρ1mem8, hρ1ne⟩ :
      ∃ ρ1 : ℂ, ρ1 ^ 2 = ι ∧ ρ1 ∈ IntermediateField.adjoin ℚ {ρ'} ∧ ρ1 ≠ 0 := by
    have hιinv : ι⁻¹ = -ι := by
      apply inv_eq_of_mul_eq_one_left
      linear_combination -hι2
    rcases hρ'2cases with h | h
    · exact ⟨ρ', h,
        IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _), hρ'ne⟩
    · have hρ1sq : (ρ'⁻¹) ^ 2 = ι := by
        rw [inv_pow, h, inv_neg, hιinv, neg_neg]
      have hinv7 : ρ'⁻¹ = ρ' ^ 7 := by
        apply inv_eq_of_mul_eq_one_left
        have e : ρ' ^ 7 * ρ' = ρ' ^ 8 := by rw [← pow_succ]
        rw [e, hρ'8]
      refine ⟨ρ'⁻¹, hρ1sq, inv_mem ?_, inv_ne_zero hρ'ne⟩
      exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
  -- `√B ∈ ℚ⟮ρ'⟯`, hence `x² = ρ₁v₁ ∈ ℚ⟮ρ'⟯`.
  obtain ⟨tB, htB0, hBdecomp⟩ := exists_sqfRat_decomp hB
  have htBC : ((tB : ℚ) : ℂ) ≠ 0 := by exact_mod_cast htB0
  have hBCeq : ((B : ℚ) : ℂ) = ((sqfRat B : ℤ) : ℂ) * (((tB : ℚ) : ℂ)) ^ 2 := by
    have h := hBdecomp
    apply_fun (fun q : ℚ => ((q : ℚ) : ℂ)) at h
    push_cast at h
    exact h
  have hdcase : sqfRat B = 1 ∨ sqfRat B = -1 ∨ sqfRat B = 2 ∨ sqfRat B = -2 := by
    have hsq : (sqfRat B) ^ 2 = (((sqfRat B).natAbs : ℤ)) ^ 2 := by
      rw [Int.natCast_natAbs, sq_abs]
    rcases hd with h | h
    · have hsq' : (sqfRat B) ^ 2 = (1 : ℤ) ^ 2 := by rw [hsq, h]; norm_num
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
    · have hsq' : (sqfRat B) ^ 2 = (2 : ℤ) ^ 2 := by rw [hsq, h]; norm_num
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with h1 | h1
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr h1))
  have hs2sq8 : (ρ' + ρ'⁻¹) ^ 2 = (2 : ℂ) := by
    have h1 : ρ' * ρ'⁻¹ = 1 := mul_inv_cancel₀ hρ'ne
    have h2 : (ρ'⁻¹) ^ 2 = -(ρ' ^ 2) := by
      rw [inv_pow]
      apply inv_eq_of_mul_eq_one_left
      linear_combination -hρ'4
    linear_combination 2 * h1 + h2
  obtain ⟨w0, hw0mem, hw0sq⟩ :
      ∃ w0 ∈ IntermediateField.adjoin ℚ {ρ'}, w0 ^ 2 = ((sqfRat B : ℤ) : ℂ) := by
    have hρ'mem8 : ρ' ∈ IntermediateField.adjoin ℚ {ρ'} :=
      IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
    have hρ'2mem8 : ρ' ^ 2 ∈ IntermediateField.adjoin ℚ {ρ'} := pow_mem hρ'mem8 2
    rcases hdcase with h | h | h | h
    · exact ⟨1, one_mem _, by rw [h]; simp⟩
    · refine ⟨ρ' ^ 2, hρ'2mem8, ?_⟩
      have e : (ρ' ^ 2) ^ 2 = ρ' ^ 4 := by rw [← pow_mul]
      rw [e, hρ'4, h]
      simp
    · refine ⟨ρ' + ρ'⁻¹, add_mem hρ'mem8 (inv_mem hρ'mem8), ?_⟩
      rw [hs2sq8, h]
      simp
    · refine ⟨ρ' ^ 2 * (ρ' + ρ'⁻¹), mul_mem hρ'2mem8
        (add_mem hρ'mem8 (inv_mem hρ'mem8)), ?_⟩
      have e : (ρ' ^ 2) ^ 2 = ρ' ^ 4 := by rw [← pow_mul]
      rw [mul_pow, e, hρ'4, hs2sq8, h]
      simp
  set v1 : ℂ := x ^ 2 / ρ1 with hv1def
  have hv1sq : v1 ^ 2 = ((B : ℚ) : ℂ) := by
    rw [hv1def, div_pow, hρ1sq]
    have e : (x ^ 2) ^ 2 = x ^ 4 := by rw [← pow_mul]
    rw [e, hx4]
    field_simp
  have htBmem8 : ((tB : ℚ) : ℂ) ∈ IntermediateField.adjoin ℚ {ρ'} := by
    simpa using IntermediateField.algebraMap_mem
      (IntermediateField.adjoin ℚ {ρ'}) tB
  have hu_sq : (((tB : ℚ) : ℂ) * w0) ^ 2 = ((B : ℚ) : ℂ) := by
    rw [mul_pow, hw0sq, hBCeq]
    ring
  have hv1mem : v1 ∈ IntermediateField.adjoin ℚ {ρ'} := by
    have hsqeq : v1 ^ 2 = (((tB : ℚ) : ℂ) * w0) ^ 2 := by rw [hv1sq, hu_sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqeq with h | h
    · rw [h]
      exact mul_mem htBmem8 hw0mem
    · have heq : v1 = -(((tB : ℚ) : ℂ) * w0) := by linear_combination h
      rw [heq]
      exact neg_mem (mul_mem htBmem8 hw0mem)
  have hYmem8 : x ^ 2 ∈ IntermediateField.adjoin ℚ {ρ'} := by
    have hρ1v1 : ρ1 * v1 = x ^ 2 := by rw [hv1def, mul_div_cancel₀ _ hρ1ne]
    rw [← hρ1v1]
    exact mul_mem hρ1mem8 hv1mem
  -- `Y = x²` over `ℚ(i)` with coefficients in the `ρ₀`-adic expansion.
  set ρ0 : ℂ := ζ ^ m with hρ0def
  have hρ0prim : IsPrimitiveRoot ρ0 8 := hζ.pow h8mpos (by ring)
  have hρ0ne : ρ0 ≠ 0 := by
    intro h0
    have h1 := hρ0prim.pow_eq_one
    rw [h0, zero_pow (by norm_num : (8 : ℕ) ≠ 0)] at h1
    exact zero_ne_one h1
  set θ : ℂ := ρ0 ^ 2 with hθdef
  have hθ2 : θ ^ 2 = -1 := by
    have h4p : IsPrimitiveRoot (ρ0 ^ 2) 4 :=
      hρ0prim.pow_of_dvd (by norm_num) (by norm_num)
    rw [hθdef]
    exact prim_four_sq_eq_neg_one h4p
  have hθne : θ ≠ 0 := by
    intro h0
    rw [h0] at hθ2
    simp at hθ2
  have hθcases : θ = Complex.I ∨ θ = -Complex.I := by
    have hIsq : (Complex.I) ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hθ2, hIsq])
  have hYmemρ0 : x ^ 2 ∈ IntermediateField.adjoin ℚ {ρ0} := by
    rw [adjoin_prim8_eq hρ'prim] at hYmem8
    rw [← adjoin_prim8_eq hρ0prim] at hYmem8
    exact hYmem8
  have hρ0notI : ρ0 ∉ quadI := by
    intro hmem
    apply false_of_sq_eq_pm_I_of_mem_quadI hmem
    rw [← hθdef]
    exact hθcases
  have hθmemI : θ ∈ quadI := by
    rcases hθcases with h | h
    · rw [h]
      exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
    · rw [h]
      exact neg_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
  have hιmemI : ι ∈ quadI := by
    rcases hιcases with h | h
    · rw [h]
      exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
    · rw [h]
      exact neg_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
  have hYAdjI : x ^ 2 ∈ IntermediateField.adjoin quadI {ρ0} := by
    have hle : IntermediateField.adjoin ℚ {ρ0} ≤
        (IntermediateField.adjoin quadI {ρ0}).restrictScalars ℚ := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      exact (IntermediateField.mem_restrictScalars ℚ).mpr
        (IntermediateField.subset_adjoin quadI _ (Set.mem_singleton _))
    exact (IntermediateField.mem_restrictScalars ℚ).mp (hle hYmemρ0)
  obtain ⟨y0, y1, hy0, hy1, hYrep⟩ :=
    exists_add_mul_of_mem_adjoin_of_sq_mem (F0 := quadI) (c := θ) hθmemI
      hθdef.symm hYAdjI
  have hBmemI : ((B : ℚ) : ℂ) ∈ quadI := by
    simpa using IntermediateField.algebraMap_mem quadI B
  have h2memI : (2 : ℂ) ∈ quadI := by
    have h : ((2 : ℤ) : ℂ) ∈ quadI := IntermediateField.intCast_mem _ _
    simpa using h
  have hexpY : (x ^ 2) ^ 2 = (y0 ^ 2 + y1 ^ 2 * θ) + (2 * y0 * y1) * ρ0 := by
    have hss : ρ0 * ρ0 = θ := by rw [← pow_two, hθdef]
    have h1 : (y0 + y1 * ρ0) ^ 2 =
        (y0 ^ 2 + y1 ^ 2 * θ) + (2 * y0 * y1) * ρ0 := by
      linear_combination (y1 * y1) * hss
    rw [hYrep]
    exact h1
  have hAmemI : (y0 ^ 2 + y1 ^ 2 * θ - ι * ((B : ℚ) : ℂ)) ∈ quadI :=
    sub_mem (add_mem (pow_mem hy0 2) (mul_mem (pow_mem hy1 2) hθmemI))
      (mul_mem hιmemI hBmemI)
  have hBmemI2 : (2 * y0 * y1) ∈ quadI := mul_mem (mul_mem h2memI hy0) hy1
  have hsumI : (y0 ^ 2 + y1 ^ 2 * θ - ι * ((B : ℚ) : ℂ)) +
      (2 * y0 * y1) * ρ0 = 0 := by
    linear_combination hxx - hexpY
  obtain ⟨h2y0y1, hAeqI⟩ :=
    eq_zero_of_add_mul_eq_zero_of_not_mem hρ0notI hAmemI hBmemI2 hsumI
  -- Representation of `x` over `E = ℚ(ζ_{4m})`.
  set E : IntermediateField ℚ ℂ := cycloAdj (ζ ^ 2) with hEdef
  have hζ2prim : IsPrimitiveRoot (ζ ^ 2) (4 * m) := hζ.pow h8mpos (by ring)
  have hθE : θ ∈ E := by
    have h1 : (ζ ^ 2) ^ m ∈ E :=
      pow_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)) m
    have h2 : (ζ ^ 2) ^ m = θ := by
      rw [hθdef, hρ0def, ← pow_mul, ← pow_mul, mul_comm m 2]
    rwa [h2] at h1
  have hIEmem : Complex.I ∈ E := by
    rcases hθcases with h | h
    · rw [← h]
      exact hθE
    · have hIeq : Complex.I = -θ := by rw [h]; simp
      rw [hIeq]
      exact neg_mem hθE
  have hquadleE : quadI ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy]
    exact hIEmem
  have hρ0notE : ρ0 ∉ E := by
    intro hmem
    have hs : ρ0 + ρ0⁻¹ ∈ E := add_mem hmem (inv_mem hmem)
    have hs2 : (ρ0 + ρ0⁻¹) ^ 2 = (2 : ℂ) := by
      have h1 : ρ0 * ρ0⁻¹ = 1 := mul_inv_cancel₀ hρ0ne
      have h2 : (ρ0⁻¹) ^ 2 = -θ := by
        rw [inv_pow, ← hθdef]
        apply inv_eq_of_mul_eq_one_left
        linear_combination -hθ2
      linear_combination 2 * h1 + h2 + hθdef.symm
    have h8ndvd : ¬ 8 ∣ 4 * m := by
      intro hdvd
      obtain ⟨k, hk⟩ := hdvd
      exact h2ndvd (⟨k, by omega⟩ : 2 ∣ m)
    exact not_sq_eq_two_mem_cycloAdj84 (by omega) hζ2prim h8ndvd hs hs2
  have hXAdjE : x ∈ IntermediateField.adjoin E {ρ0} := by
    have hF0le : ∀ w ∈ E, w ∈ IntermediateField.adjoin E {ρ0} := by
      intro w hw
      have h := IntermediateField.algebraMap_mem
        (IntermediateField.adjoin E {ρ0}) (⟨w, hw⟩ : ↥E)
      simpa using h
    obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, 2 * a + (m : ℤ) * b = 1 := by
      refine ⟨Nat.gcdA 2 m, Nat.gcdB 2 m, ?_⟩
      have h := Nat.gcd_eq_gcd_ab 2 m
      rw [h2cop] at h
      simpa using h.symm
    have e1 : (ζ ^ (2 : ℕ)) ^ a = ζ ^ ((2 : ℤ) * a) := by
      rw [← zpow_natCast ζ (2 : ℕ), ← zpow_mul]
      congr 1
    have e2 : ρ0 ^ b = ζ ^ (((m : ℕ) : ℤ) * b) := by
      rw [hρ0def, ← zpow_natCast ζ m, ← zpow_mul]
    have hζexpr : ζ = (ζ ^ 2) ^ a * ρ0 ^ b := by
      calc ζ = ζ ^ ((2 : ℤ) * a + (m : ℤ) * b) := by rw [hab]; simp
        _ = ζ ^ ((2 : ℤ) * a) * ζ ^ (((m : ℕ) : ℤ) * b) :=
            zpow_add₀ hζne _ _
        _ = (ζ ^ 2) ^ a * ρ0 ^ b := by rw [← e1, ← e2]
    have hζmemAdj : ζ ∈ IntermediateField.adjoin E {ρ0} := by
      rw [hζexpr]
      exact mul_mem
        (zpow_mem (hF0le _ (IntermediateField.subset_adjoin ℚ _
          (Set.mem_singleton _))) a)
        (zpow_mem (IntermediateField.subset_adjoin E _
          (Set.mem_singleton _)) b)
    have key : ∀ y ∈ IntermediateField.adjoin ℚ ({ζ} : Set ℂ),
        y ∈ IntermediateField.adjoin E {ρ0} := by
      intro y hy
      induction hy using IntermediateField.adjoin_induction with
      | mem y hy =>
          rw [Set.mem_singleton_iff] at hy
          subst hy
          exact hζmemAdj
      | algebraMap r =>
          apply hF0le
          simpa using IntermediateField.algebraMap_mem E r
      | add y z _ _ ihy ihz => exact add_mem ihy ihz
      | inv y _ ihy => exact inv_mem ihy
      | mul y z _ _ ihy ihz => exact mul_mem ihy ihz
    exact key x hx
  obtain ⟨A, β, hA, hβ, hXrep⟩ :=
    exists_add_mul_of_mem_adjoin_of_sq_mem (F0 := E) (c := θ) hθE
      hθdef.symm hXAdjE
  have h2memE : (2 : ℂ) ∈ E := by
    have h : ((2 : ℤ) : ℂ) ∈ E := IntermediateField.intCast_mem _ _
    simpa using h
  have hexpX : x ^ 2 = (A ^ 2 + β ^ 2 * θ) + (2 * A * β) * ρ0 := by
    have hss : ρ0 * ρ0 = θ := by rw [← pow_two, hθdef]
    have h1 : (A + β * ρ0) ^ 2 =
        (A ^ 2 + β ^ 2 * θ) + (2 * A * β) * ρ0 := by
      linear_combination (β * β) * hss
    rw [hXrep]
    exact h1
  have hAmemE : (A ^ 2 + β ^ 2 * θ - y0) ∈ E :=
    sub_mem (add_mem (pow_mem hA 2) (mul_mem (pow_mem hβ 2) hθE))
      (hquadleE hy0)
  have hBmemE : (2 * A * β - y1) ∈ E :=
    sub_mem (mul_mem (mul_mem h2memE hA) hβ) (hquadleE hy1)
  have hsumE : (A ^ 2 + β ^ 2 * θ - y0) + (2 * A * β - y1) * ρ0 = 0 := by
    linear_combination hYrep - hexpX
  obtain ⟨h2Aβ, hAeqE⟩ :=
    eq_zero_of_add_mul_eq_zero_of_not_mem hρ0notE hAmemE hBmemE hsumE
  have hcontra2 : ∀ {u : ℚ}, u ^ 2 = 2 * tB ^ 2 → False := by
    intro u hu2
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0] at hu2
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hu2
      have hpos : (0 : ℚ) < tB ^ 2 := sq_pos_of_ne_zero htB0
      linarith
    have hsq2 : (u / tB) ^ 2 = 2 := by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 htB0)]
      exact hu2
    exact not_isSquare_two_rat83 ⟨u / tB, by rw [← pow_two]; exact hsq2.symm⟩
  -- Case split on `|sqfRat B|`.
  rcases hd with hd1 | hd2
  · -- `|sqfRat B| = 1`: `y₀ = 0`, `y₁ ≠ 0`, then `ρ₀ ∈ E`, contradiction.
    have hBabs : |B| = tB ^ 2 := by
      rcases hdcase with h | h | h | h
      · rw [hBdecomp, h]
        norm_num [abs_mul, abs_pow]
      · rw [hBdecomp, h]
        norm_num [abs_mul, abs_pow]
      · exfalso
        rw [h] at hd1
        norm_num at hd1
      · exfalso
        rw [h] at hd1
        norm_num at hd1
    have hy1ne : y1 ≠ 0 := by
      intro hy1z
      obtain ⟨c, hc, hY2c, hcabs⟩ : ∃ c : ℚ, c ≠ 0 ∧
          (x ^ 2) ^ 2 = (c : ℂ) * Complex.I ∧ |c| = tB ^ 2 := by
        rcases hιcases with h | h
        · exact ⟨B, hB, by rw [hxx, h]; ring, hBabs⟩
        · exact ⟨-B, neg_ne_zero.mpr hB, by
            rw [hxx, h]; push_cast; ring, by rw [abs_neg]; exact hBabs⟩
      have hY0 : x ^ 2 = y0 := by rw [hYrep, hy1z]; simp
      obtain ⟨a, ha0, h2a⟩ :=
        exists_two_mul_sq_eq_abs_of_sq_eq_rat_mul_I hy0 hc
          (by rw [← hY0]; exact hY2c)
      rw [hcabs] at h2a
      have hsq2 : (tB / a) ^ 2 = 2 := by
        rw [div_pow, div_eq_iff (pow_ne_zero 2 ha0)]
        linear_combination -h2a
      exact not_isSquare_two_rat83 ⟨tB / a, by rw [← pow_two]; exact hsq2.symm⟩
    have hy0z : y0 = 0 := by
      rcases mul_eq_zero.mp h2y0y1 with h | h
      · rcases mul_eq_zero.mp h with h2 | h0
        · simp at h2
        · exact h0
      · exact absurd h hy1ne
    have hAeq : A ^ 2 + β ^ 2 * θ = 0 := by
      have h := sub_eq_zero.mp hAeqE
      rw [hy0z] at h
      simpa using h
    have h2Aβ' : 2 * A * β = y1 := sub_eq_zero.mp h2Aβ
    have hy1Cne : y1 ≠ 0 := hy1ne
    have key : (-4 * θ) * β ^ 4 = (y1 : ℂ) ^ 2 := by
      have h1 : (2 * A * β) ^ 2 = (y1 : ℂ) ^ 2 := by rw [h2Aβ']
      linear_combination h1 - 4 * β ^ 2 * hAeq
    have hsq : (2 * β ^ 2 / (y1 : ℂ)) ^ 2 = θ := by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hy1Cne)]
      linear_combination θ * key + (4 * β ^ 4) * hθ2
    have hmemE : 2 * β ^ 2 / (y1 : ℂ) ∈ E :=
      div_mem (mul_mem h2memE (pow_mem hβ 2)) (hquadleE hy1)
    rw [hθdef] at hsq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact hρ0notE (by rw [← h]; exact hmemE)
    · have heq : ρ0 = -(2 * β ^ 2 / (y1 : ℂ)) := by linear_combination h
      exact hρ0notE (by rw [heq]; exact neg_mem hmemE)
  · -- `|sqfRat B| = 2`: `y₁ = 0`, `Y ∈ ℚ(i)`, `N(Y) = 2tB²`; descent.
    have hBabs : |B| = 2 * tB ^ 2 := by
      rcases hdcase with h | h | h | h
      · exfalso
        rw [h] at hd2
        norm_num at hd2
      · exfalso
        rw [h] at hd2
        norm_num at hd2
      · rw [hBdecomp, h]
        norm_num [abs_mul, abs_pow]
      · rw [hBdecomp, h]
        norm_num [abs_mul, abs_pow]
    have hy0ne : y0 ≠ 0 := by
      intro hy0z
      have hAeq : y1 ^ 2 * θ = ι * ((B : ℚ) : ℂ) := by
        have h := sub_eq_zero.mp hAeqI
        rw [hy0z] at h
        simpa using h
      obtain ⟨p, q, hpre⟩ := exists_rat_add_rat_mul_I_of_mem_quadI hy1
      have hsq1 : y1 ^ 2 =
          (((p ^ 2 - q ^ 2 : ℚ)) : ℂ) + (((2 * p * q : ℚ)) : ℂ) * Complex.I := by
        rw [hpre]
        push_cast
        have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination ((q : ℂ) ^ 2) * hII
      have hfin : ∀ {s : ℚ}, (p ^ 2 - q ^ 2 = s * B) → |s| = 1 →
          p * q = 0 → False := by
        intro s hs hsabs hpq
        rcases mul_eq_zero.mp hpq with hp0 | hq0
        · apply hcontra2 (u := q)
          have h2 : -(q ^ 2) = s * B := by
            rw [hp0] at hs
            simpa using hs
          have h3 : q ^ 2 = |s * B| := by
            rw [← h2, abs_neg, abs_of_nonneg (sq_nonneg q)]
          rw [h3, abs_mul, hsabs, one_mul, hBabs]
        · apply hcontra2 (u := p)
          have h2 : p ^ 2 = s * B := by
            rw [hq0] at hs
            simpa using hs
          have h3 : p ^ 2 = |s * B| := by
            rw [h2, abs_of_nonneg (by rw [← h2]; exact sq_nonneg p)]
          rw [h3, abs_mul, hsabs, one_mul, hBabs]
      rcases hθcases with hθ | hθ <;> rcases hιcases with hι | hι
      · have h0 : (((-2 * p * q : ℚ)) : ℂ) +
            (((p ^ 2 - q ^ 2 - B : ℚ)) : ℂ) * Complex.I = 0 := by
          rw [hsq1, hθ, hι] at hAeq
          push_cast at hAeq ⊢
          linear_combination hAeq - ((2 * (p : ℂ) * (q : ℂ))) * Complex.I_mul_I
        obtain ⟨h1, h2⟩ := rat_eq_zero_of_add_mul_I_eq_zero h0
        have hpq : p * q = 0 := by linarith
        have hdiff : p ^ 2 - q ^ 2 = B := by linarith
        exact hfin (s := 1) (by rw [hdiff]; ring) (by norm_num) hpq
      · have h0 : (((-2 * p * q : ℚ)) : ℂ) +
            (((p ^ 2 - q ^ 2 + B : ℚ)) : ℂ) * Complex.I = 0 := by
          rw [hsq1, hθ, hι] at hAeq
          push_cast at hAeq ⊢
          linear_combination hAeq - ((2 * (p : ℂ) * (q : ℂ))) * Complex.I_mul_I
        obtain ⟨h1, h2⟩ := rat_eq_zero_of_add_mul_I_eq_zero h0
        have hpq : p * q = 0 := by linarith
        have hdiff : p ^ 2 - q ^ 2 = -B := by linarith
        exact hfin (s := -1) (by rw [hdiff]; ring) (by norm_num) hpq
      · have h0 : (((2 * p * q : ℚ)) : ℂ) +
            (((-(p ^ 2 - q ^ 2) - B : ℚ)) : ℂ) * Complex.I = 0 := by
          rw [hsq1, hθ, hι] at hAeq
          push_cast at hAeq ⊢
          linear_combination hAeq + ((2 * (p : ℂ) * (q : ℂ))) * Complex.I_mul_I
        obtain ⟨h1, h2⟩ := rat_eq_zero_of_add_mul_I_eq_zero h0
        have hpq : p * q = 0 := by linarith
        have hdiff : p ^ 2 - q ^ 2 = -B := by linarith
        exact hfin (s := -1) (by rw [hdiff]; ring) (by norm_num) hpq
      · have h0 : (((2 * p * q : ℚ)) : ℂ) +
            (((-(p ^ 2 - q ^ 2) + B : ℚ)) : ℂ) * Complex.I = 0 := by
          rw [hsq1, hθ, hι] at hAeq
          push_cast at hAeq ⊢
          linear_combination hAeq + ((2 * (p : ℂ) * (q : ℂ))) * Complex.I_mul_I
        obtain ⟨h1, h2⟩ := rat_eq_zero_of_add_mul_I_eq_zero h0
        have hpq : p * q = 0 := by linarith
        have hdiff : p ^ 2 - q ^ 2 = B := by linarith
        exact hfin (s := 1) (by rw [hdiff]; ring) (by norm_num) hpq
    have hy1z : y1 = 0 := by
      rcases mul_eq_zero.mp h2y0y1 with h | h
      · rcases mul_eq_zero.mp h with h2 | h0
        · simp at h2
        · exact absurd h0 hy0ne
      · exact h
    obtain ⟨c, hc, hc2, hcabs⟩ : ∃ c : ℚ, c ≠ 0 ∧
        (x ^ 2) ^ 2 = (c : ℂ) * Complex.I ∧ |c| = 2 * tB ^ 2 := by
      rcases hιcases with h | h
      · exact ⟨B, hB, by rw [hxx, h]; ring, hBabs⟩
      · exact ⟨-B, neg_ne_zero.mpr hB, by
          rw [hxx, h]; push_cast; ring, by rw [abs_neg]; exact hBabs⟩
    have hYeq : x ^ 2 = (y0 : ℂ) := by rw [hYrep, hy1z]; simp
    have h2Aβ' : 2 * A * β = 0 := by
      have h := sub_eq_zero.mp h2Aβ
      rw [hy1z] at h
      simpa using h
    have hAeq : A ^ 2 + β ^ 2 * θ = (y0 : ℂ) := sub_eq_zero.mp hAeqE
    have hy0sq : (y0 : ℂ) ^ 2 = (c : ℂ) * Complex.I := by
      rw [← hYeq]
      exact hc2
    rcases mul_eq_zero.mp h2Aβ' with hA0 | hβ0
    · have hA0' : A = 0 := by
        rcases mul_eq_zero.mp hA0 with h2 | hA0'
        · simp at h2
        · exact hA0'
      have hβsq : β ^ 2 = (y0 : ℂ) / θ := by
        rw [hA0'] at hAeq
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_add] at hAeq
        rw [eq_div_iff hθne]
        exact hAeq
      exact false_of_sq_eq_mem_cycloAdj_sq_two hm0 hmodd hζ htB0 hβ
        (div_mem hy0 hθmemI) hβsq (neg_ne_zero.mpr hc)
        (by rw [div_pow, hθ2, hy0sq]; push_cast; ring)
        (by rw [abs_neg]; exact hcabs)
    · have hAsq : A ^ 2 = (y0 : ℂ) := by
        rw [hβ0] at hAeq
        simpa using hAeq
      exact false_of_sq_eq_mem_cycloAdj_sq_two hm0 hmodd hζ htB0 hA hy0
        hAsq hc hy0sq hcabs

/-! ## Transport to `Fcyc` and the upgraded criteria (to be filled) -/

theorem not_exists_pow_eight_neg_sq_fcyc84 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k : ℤ} (h8 : 8 ∣ 2 * Nat.lcm m n) (h16 : ¬ 16 ∣ 2 * Nat.lcm m n)
    {B : ℚ} (hB : B ≠ 0)
    (hd : (sqfRat B).natAbs = 1 ∨ (sqfRat B).natAbs = 2) :
    ¬ ∃ x : Fcyc m n k, x ^ 8 = -algebraMap ℚ (Fcyc m n k) (B ^ 2) := by
  rintro ⟨x, hx⟩
  have hl_ne : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  set L := Nat.lcm m n with hLdef
  set mo := (2 * L) / 8 with hmodef
  have hN8 : 2 * L = 8 * mo := (Nat.mul_div_cancel' h8).symm
  have hmodd : Odd mo := by
    rcases Nat.even_or_odd mo with hev | hod
    · exfalso
      apply h16
      obtain ⟨r, hr⟩ := hev
      exact ⟨r, by rw [hN8, hr]; ring⟩
    · exact hod
  have hm0 : mo ≠ 0 := by
    intro h0
    rw [h0] at hN8
    simp at hN8
    exact hl_ne hN8
  have hx' : ∃ x : Fcyc m n k,
      x ^ 8 = algebraMap ℚ (Fcyc m n k) (-(B ^ 2)) :=
    ⟨x, by rw [map_neg]; exact hx⟩
  obtain ⟨y, hymem, hy8⟩ := exists_pow_mem_cycloAdj_of_fcyc hx'
  have hy8' : y ^ 8 = -((B : ℂ)) ^ 2 := by
    push_cast at hy8
    linear_combination hy8
  have hζprim : IsPrimitiveRoot (zetaC L) (8 * mo) := by
    rw [← hN8]
    exact zetaC_prim hl_ne
  exact false_of_pow_eight_neg_sq_mem_cycloAdj hm0 hmodd hζprim hB hd hymem hy8'

/-- Junk value: `sqfRat 0 = 1` (empty product in `sqfNat 0`). -/
theorem sqfRat_zero84 : sqfRat (0 : ℚ) = 1 := by
  simp [sqfRat, sqfInt, sqfNat]

/-- `8 ∣ 2l` and `16 ∤ 2l` at `s₂ = 3`. -/
theorem dvd_eight_and_not_dvd_sixteen_of_factorization_two_eq_three84
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hs3 : (2 * Nat.lcm m n).factorization 2 = 3) :
    8 ∣ 2 * Nat.lcm m n ∧ ¬ 16 ∣ 2 * Nat.lcm m n := by
  have hl_ne : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have hne : 2 * Nat.lcm m n ≠ 0 := mul_ne_zero (by norm_num) hl_ne
  constructor
  · exact (Nat.Prime.pow_dvd_iff_le_factorization (k := 3) Nat.prime_two
      hne).mpr (by omega)
  · have h := (Nat.Prime.pow_dvd_iff_le_factorization (k := 4) Nat.prime_two
      hne)
    rw [hs3] at h
    intro hdvd
    have hdvd' : (2 ^ 4 : ℕ) ∣ 2 * Nat.lcm m n := hdvd
    have hle := h.mp hdvd'
    omega

/-- **The Phase 83 residual is false at `s₂ = 3`**
(for `B ≠ 0`; at `B = 0` the predicate is vacuous junk):
`powThreeNegSq83 m n k B ↔ False`. -/
theorem powThreeNegSq83_iff_false84 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k : ℤ} (hs3 : (2 * Nat.lcm m n).factorization 2 = 3) {B : ℚ}
    (hB : B ≠ 0) :
    powThreeNegSq83 m n k B ↔ False := by
  have h8 := (dvd_eight_and_not_dvd_sixteen_of_factorization_two_eq_three84
    hm hn hs3).1
  have h16 := (dvd_eight_and_not_dvd_sixteen_of_factorization_two_eq_three84
    hm hn hs3).2
  constructor
  · rintro ⟨hd, x, hx⟩
    exact not_exists_pow_eight_neg_sq_fcyc84 hm hn h8 h16 hB hd ⟨x, hx⟩
  · intro h
    exact h.elim

/-- **Arithmetic eighth-power predicate at `s₂ = 3`, complete:**
the `d = -1` branch of Phase 83's `powThreeArith83` never
occurs (the residual is false), so only the square branch
remains. -/
def powThreeArith84 (m n : ℕ) (_k : ℤ) (a : ℚ) : Prop :=
  ∃ b : ℚ, a = b ^ 2 ∧ (pow2Arith83 m n b ∨ pow2Arith83 m n (-b))

theorem powThreeArith84_iff_powThreeArith83 {m n : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) {k : ℤ} (h8 : 8 ∣ 2 * Nat.lcm m n)
    (h16 : ¬ 16 ∣ 2 * Nat.lcm m n) {a : ℚ} :
    powThreeArith84 m n k a ↔ powThreeArith83 m n k a := by
  constructor
  · rintro ⟨b, hb, hcase⟩
    exact Or.inl ⟨b, hb, hcase⟩
  · rintro (⟨b, hb, hcase⟩ | ⟨B, hB, hneg⟩)
    · exact ⟨b, hb, hcase⟩
    · rcases eq_or_ne B 0 with hB0 | hB0
      · -- Junk case `B = 0`, `a = 0`: witness `b = 0` in `powThreeArith84`.
        have ha0 : a = 0 := by rw [hB, hB0]; simp
        refine ⟨0, by rw [ha0]; simp, Or.inl ?_⟩
        refine ⟨0, by simp [sqfRat_zero84],
          Or.inl ⟨sqfRat_zero84, Or.inl ?_⟩⟩
        rw [ttest83, sqfRat_zero84, quadDisc_one]
        simp
      · exfalso
        obtain ⟨hd, x, hx⟩ := hneg
        exact not_exists_pow_eight_neg_sq_fcyc84 hm hn h8 h16 hB0 hd ⟨x, hx⟩

/-- **Eighth powers of rationals at `s₂ = 3`, complete:**
`a ≠ 0` is an eighth power in `Fcyc` iff the purely arithmetic
`powThreeArith84` (no residual). -/
theorem exists_pow_eight_rat_iff_powThreeArith84 {m n : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) {k : ℤ} (h8 : 8 ∣ 2 * Nat.lcm m n)
    (h16 : ¬ 16 ∣ 2 * Nat.lcm m n) {a : ℚ} (ha : a ≠ 0) :
    (∃ x : Fcyc m n k, x ^ 8 = algebraMap ℚ (Fcyc m n k) a) ↔
      powThreeArith84 m n k a :=
  (exists_pow_eight_rat_iff_powThreeArith83 hm hn h8 ha).trans
    (powThreeArith84_iff_powThreeArith83 hm hn h8 h16).symm

/-- The relative-order test at `s₂ = 3`, complete arithmetic
form (Phase 83's `powThreeCond83` with `powThreeArith84`). -/
def powThreeCond84 (m n : ℕ) (k : ℤ) (t : ℕ) : Prop :=
  ∃ i : ℕ, i < 8 ∧ powThreeArith84 m n k
    ((((k : ℤ) : ℚ) ^ (Nat.lcm m n / n)) ^ t / ((4 : ℚ) ^ (Nat.lcm m n / m)) ^ i)

theorem powThreeCond84_iff_powThreeCond83 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k : ℤ} (h8 : 8 ∣ 2 * Nat.lcm m n) (h16 : ¬ 16 ∣ 2 * Nat.lcm m n)
    (t : ℕ) :
    powThreeCond84 m n k t ↔ powThreeCond83 m n k t := by
  unfold powThreeCond84 powThreeCond83
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, (powThreeArith84_iff_powThreeArith83 hm hn h8 h16).mp h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, (powThreeArith84_iff_powThreeArith83 hm hn h8 h16).mpr h⟩

/-- Equivalence of `powThreeCond84` with the `Fcyc` relative
test `a₂ᵗ = c⁸·a₁ⁱ`. -/
theorem powThreeCond84_iff {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k0 : ℤ}
    (hk : k0 ≠ 0) (hs3 : (2 * Nat.lcm m n).factorization 2 = 3) (t : ℕ) :
    powThreeCond84 m n k0 t ↔
      ∃ i : ℕ, i < 8 ∧ ∃ c : Fcyc m n k0,
        (algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n))) ^ t =
          c ^ 8 * (algebraMap ℚ (Fcyc m n k0) ((4 : ℚ) ^ (Nat.lcm m n / m))) ^ i :=
  (powThreeCond84_iff_powThreeCond83 hm hn
    (dvd_eight_and_not_dvd_sixteen_of_factorization_two_eq_three84
      hm hn hs3).1
    (dvd_eight_and_not_dvd_sixteen_of_factorization_two_eq_three84
      hm hn hs3).2 t).trans
    (powThreeCond83_iff hm hn hk hs3 t)

/-- **`ord₂rel` at `s₂ = 3`, complete arithmetic form:** the
least `t ∈ {1,2,4,8}` passing `powThreeCond84`. -/
theorem sInf_ord_two_rel_eq_of_factorization_two_eq_three84 {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) {k0 : ℤ} (hk : k0 ≠ 0)
    (hs3 : (2 * Nat.lcm m n).factorization 2 = 3) :
    sInf {t : ℕ | 0 < t ∧ ∃ i : ℕ,
        i < 2 ^ ((2 * Nat.lcm m n).factorization 2) ∧ ∃ c : Fcyc m n k0,
          (algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n))) ^ t =
            c ^ (2 ^ ((2 * Nat.lcm m n).factorization 2)) *
              (algebraMap ℚ (Fcyc m n k0) ((4 : ℚ) ^ (Nat.lcm m n / m))) ^ i} =
      (if powThreeCond84 m n k0 1 then 1
       else if powThreeCond84 m n k0 2 then 2
       else if powThreeCond84 m n k0 4 then 4
       else 8) := by
  have h8 := (dvd_eight_and_not_dvd_sixteen_of_factorization_two_eq_three84
    hm hn hs3).1
  have h16 := (dvd_eight_and_not_dvd_sixteen_of_factorization_two_eq_three84
    hm hn hs3).2
  have hEq : ∀ t : ℕ, powThreeCond83 m n k0 t ↔ powThreeCond84 m n k0 t :=
    fun t => (powThreeCond84_iff_powThreeCond83 hm hn h8 h16 t).symm
  rw [sInf_ord_two_rel_eq_of_factorization_two_eq_three hm hn hk hs3]
  by_cases h1 : powThreeCond84 m n k0 1 <;>
    by_cases h2 : powThreeCond84 m n k0 2 <;>
    by_cases h4 : powThreeCond84 m n k0 4 <;>
    simp [h1, h2, h4, hEq 1, hEq 2, hEq 4]

/-- **The `s₂ = 3` 2-part, complete:** `2^max(0, v₂(m)-1)` times
the relative test in `{1,2,4,8}` read off `powThreeCond84`
(Phase 83's `d2arithGeneral` `s₂ = 3` branch with the residual
removed). -/
noncomputable def d2arithThree84 (m n : ℕ) (k : ℤ) : ℕ :=
  2 ^ max 0 (m.factorization 2 - 1) *
    (if powThreeCond84 m n k 1 then 1
     else if powThreeCond84 m n k 2 then 2
     else if powThreeCond84 m n k 4 then 4
     else 8)

/-- At `s₂ = 3`, Phase 83's `d2arithGeneral` equals the complete
`d2arithThree84`. -/
theorem d2arithGeneral_eq_d2arithThree84_of_factorization_two_eq_three
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ}
    (hs3 : (2 * Nat.lcm m n).factorization 2 = 3) :
    d2arithGeneral m n k = d2arithThree84 m n k := by
  have h8 := (dvd_eight_and_not_dvd_sixteen_of_factorization_two_eq_three84
    hm hn hs3).1
  have h16 := (dvd_eight_and_not_dvd_sixteen_of_factorization_two_eq_three84
    hm hn hs3).2
  have hEq : ∀ t : ℕ, powThreeCond83 m n k t ↔ powThreeCond84 m n k t :=
    fun t => (powThreeCond84_iff_powThreeCond83 hm hn h8 h16 t).symm
  unfold d2arithGeneral d2arithThree84
  rw [ite_eq_right (by rw [hs3]; norm_num),
    ite_eq_right (by rw [hs3]; norm_num), ite_eq_left hs3]
  by_cases h1 : powThreeCond84 m n k 1 <;>
    by_cases h2 : powThreeCond84 m n k 2 <;>
    by_cases h4 : powThreeCond84 m n k 4 <;>
    simp [h1, h2, h4, hEq 1, hEq 2, hEq 4]

/-- **Headline at `s₂ = 3`, complete:** `[K_{m,n} : ℚ] =
φ(2l) · oddPart(m) · oddPart(n) · d2arithThree84`, with no
named residual in the 2-part. -/
theorem finrank_KMN_eq_arithComplete_general_s2three {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc m n k)] [NumberField (KMN m n k)]
    (hs3 : (2 * Nat.lcm m n).factorization 2 = 3)
    (hr : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ Nat.lcm m n →
      ∃ r₀ : ℕ, r₀.Prime ∧ r₀ ≠ 2 ∧ ¬ (q : ℤ) ∣ padicValRat r₀ (k : ℚ)) :
    Module.finrank ℚ (KMN m n k) =
      (2 * Nat.lcm m n).totient * oddPart m * oddPart n *
        d2arithThree84 m n k := by
  rw [finrank_KMN_eq_arithComplete_general hm hn hk hr,
    d2arithGeneral_eq_d2arithThree84_of_factorization_two_eq_three hm hn hs3]

end ProofGen.Erdos479

