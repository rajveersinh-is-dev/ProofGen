module

public import ProofGen.Erdos479.Phase220SignedMaster
public import ProofGen.Erdos479.Phase220Canonical
public import ProofGen.Erdos479.Phase220Quadratic

/-!
# Erdős Problem 479: Phase 221 — the signed collapse for `a = 4`, general `ℓ`

## Scope and a correction to the sketched identity

Phase 220 (`Phase220SignedMaster`, `Phase220Canonical`, `Phase220Cubic`)
proved the collapse at `ℓ = 3`, `a = 4`:
`S_{j+3} = S_j`, `S_2 = conj S_1`, `∑_{j∈{1,2,4,5}} S_j = 4·Re S_1`, and
the canonical signed deviations
`(2ℓ)⁻¹∑_{j≠0,ℓ} S_j^{(4)} = N₁ - N/ℓ`,
`(2ℓ)⁻¹∑_{j≠0} S_j^{(k)} = N_k - N/(2ℓ)`.
This phase refines the `a = 4` collapse to **general prime `ℓ`** and
splits the per-level signed deviation into an `a = 4` piece (a single
real sum over `1 ≤ j ≤ ℓ-1`) and an `a = k` piece.  No analytic bound is
proved; `KummerSignedRemainder…` hypotheses remain open and Erdős 479
remains open.

**Correction (statement integrity).**  The sketched identity
"`∑_{j≠0} S_j = ∑_{j=1}^{ℓ-1}(S_j+S_{j+ℓ})`" omits the `j = ℓ` term.
For `a = 4`, `S_ℓ = N` (the AP count), so the exact identities are

```
∑_{j≠0,ℓ} S_j^{(4)} = 2·∑_{j=1}^{ℓ-1} S_j^{(4)},
∑_{j≠0}   S_j^{(4)} = N + 2·∑_{j=1}^{ℓ-1} S_j^{(4)},
```

and correspondingly `(2ℓ)⁻¹∑_{j≠0,ℓ} = N₁ - N/ℓ` collapses to
`ℓ⁻¹∑_{j=1}^{ℓ-1} S_j^{(4)} = N₁ - N/ℓ`, while
`(2ℓ)⁻¹∑_{j≠0} = N₁ - N/(2ℓ)` keeps the extra `N/(2ℓ)`.  Both forms are
proved below (`sum_erase_zero_erase_ell...221SC`,
`sum_erase_zero_four...221SC`, `signedSumFour_collapsed221SC`); the
`≠0,ℓ` form is the one consumed by `kummerSignedDev220SM`/`220`.

## What is proved

1. **General `a`, general `ℓ` (`ℓ > 0`):** `∑_{j<2ℓ} S_j = 2ℓ·N₁` where
   `N₁` is the residue count `#{p ∈ AP : a^((p-1)/(2ℓ)) = 1}` (equivalently
   `z_p = 1`), `S_0 = N`, hence `∑_{j≠0} S_j = 2ℓ·N₁ - N` and the real
   identity `N₁ - N/(2ℓ) = (2ℓ)⁻¹·Re∑_{j≠0} S_j`.  Specialisations to the
   `M4`/`Mk` split counts are given.

2. **`a = 4`, general prime `ℓ`:** `z_p^ℓ = 1` pointwise (spec clause 3),
   so `S_{j+ℓ} = S_j`, and `conj S_j = S_{ℓ-j}` for `j ≤ ℓ` (conjugate
   pairing `conj S_j = S_{2ℓ-j}` plus periodicity).  The signed sum over
   `j ≠ 0, ℓ` is twice the sum over `1 ≤ j ≤ ℓ-1`, that sum is the real
   number `ℓ·N₁ - N`, and `N₁ - N/ℓ = ℓ⁻¹·Re∑_{j=1}^{ℓ-1} S_j`.  At
   `ℓ = 3` this recovers `∑_{1,2,4,5} S_j = 4·Re S_1`.

3. **General `a`: the per-prime sign `ε_p = z_p^ℓ`.**  `ε_p² = 1`, so
   `ε_p ∈ {1,-1}` per prime, and
   `S_{j+ℓ} = ∑_{ε=1} z^j - ∑_{ε=-1} z^j` (proved for the old value
   `powResidueVal169` and for the canonical value `powResidueValC220`).
   **Honest limitation for the old value:** the Phase 169 spec proves
   only `ε_p² = 1` and `a^((p-1)/(2ℓ)) = 1 → ε_p = 1`; it does **not**
   prove `ε_p = (a/p)` (Phase 220 Quadratic's countermodel: both a
   primitive `2ℓ`-th root and a primitive `ℓ`-th root `≠ 1` satisfy the
   three clauses when `a` is a non-residue).  The identification
   `ε_p = (a/p)` holds for the *canonical* value `powResidueValC220` by
   construction (`pow_l_eq_quadratic220`), and for `a = 4` both values
   have `ε_p = 1` since `4` is a square.  For general `a = k` no
   Legendre-symbol identification for `powResidueVal169` is claimed.

4. **Remainder split (Goal 3).**  The per-level signed deviation is the
   sum of an `a = 4` piece `‖ℓ⁻¹∑_{j=1}^{ℓ-1} S_j^{(4)}‖` — a single real
   sum, equal to `|N₁ - N/ℓ| = ℓ⁻¹|Re∑_{j=1}^{ℓ-1} S_j^{(4)}|` — and the
   `a = k` piece `‖(2ℓ)⁻¹∑_{j≠0} S_j^{(k)}‖`.  Their sum equals both
   Phase 220 per-level deviations (`kummerSignedDev220` canonical and
   `kummerSignedDev220SM`), and `KummerSignedRemainder221SC` is
   equivalent (for `k ≠ 0`) to `KummerSignedRemainder220`, to
   `KummerSignedRemainder220SM`, and to the conjunction of the two
   separate piece remainders.  All remainders remain **open hypotheses**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-! ## 1. The full geometric sum for general `a` and general `ℓ` -/

/-- The residue count `N₁` for a general `a` over the AP finset:
`#{p ∈ apFinset169 X ℓ E : a^((p-1)/(2ℓ)) = 1}` (the primes with
`powResidueVal169 p ℓ a = 1`, by the spec).  Distinct from Phase 221
DyadicCS's `residueCount221` (class counts over all roots of unity). -/
noncomputable def residueCount221SC (X ℓ : ℕ) (a : ℤ) (E : Finset ℕ) : ℕ :=
  ((apFinset169 X ℓ E).filter
    (fun p => (a : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1)).card

/-- **Full sum identity (general `a`, `ℓ > 0`):**
`∑_{j<2ℓ} S_j = 2ℓ·N₁`, because each prime contributes `2ℓ` if
`z_p = 1` and `0` otherwise (geometric sum, Phase 169's
`elemCard_filter_cast169` multiplied through). -/
theorem sum_range_kummerCharSum169_eq221SC {X ℓ : ℕ} (hℓ : 0 < ℓ) {a : ℤ}
    {E : Finset ℕ} (haE : ∀ p ∈ apFinset169 X ℓ E, (a : ZMod p) ≠ 0) :
    (∑ j ∈ Finset.range (2 * ℓ), kummerCharSum169 X ℓ a E j) =
      (2 * ℓ : ℂ) * ((residueCount221SC X ℓ a E : ℕ) : ℂ) := by
  have hne : (2 * ℓ : ℂ) ≠ 0 := by
    have h2 : ((2 * ℓ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at h2 ⊢
    exact h2
  have hexp := elemCard_filter_cast169 hℓ haE
  unfold residueCount221SC
  rw [hexp, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- **`∑_{j≠0} S_j = 2ℓ·N₁ - N` (general `a`):** subtract `S_0 = N`. -/
theorem sum_erase_zero_kummerCharSum169_eq221SC {X ℓ : ℕ} (hℓ : 0 < ℓ)
    {a : ℤ} {E : Finset ℕ}
    (haE : ∀ p ∈ apFinset169 X ℓ E, (a : ZMod p) ≠ 0) :
    (∑ j ∈ (Finset.range (2 * ℓ)).erase 0, kummerCharSum169 X ℓ a E j) =
      (2 * ℓ : ℂ) * ((residueCount221SC X ℓ a E : ℕ) : ℂ) -
        ((apFinset169 X ℓ E).card : ℂ) := by
  have hsum := sum_range_kummerCharSum169_eq221SC hℓ haE
  rw [sum_range_two_mul_eq_zero169 hℓ, kummerCharSum169_zero] at hsum
  linear_combination hsum

/-- **Real identity (general `a`):**
`N₁ - N/(2ℓ) = (2ℓ)⁻¹·Re∑_{j≠0} S_j` (real form). -/
theorem residueCount_sub_div_eq_re221SC {X ℓ : ℕ} (hℓ : 0 < ℓ) {a : ℤ}
    {E : Finset ℕ} (haE : ∀ p ∈ apFinset169 X ℓ E, (a : ZMod p) ≠ 0) :
    ((residueCount221SC X ℓ a E : ℝ)) -
        ((apFinset169 X ℓ E).card : ℝ) / (2 * (ℓ : ℝ)) =
      (2 * (ℓ : ℝ))⁻¹ *
        (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
          kummerCharSum169 X ℓ a E j).re := by
  have hsum := sum_erase_zero_kummerCharSum169_eq221SC hℓ haE
  have hre : (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        kummerCharSum169 X ℓ a E j).re =
      2 * (ℓ : ℝ) * ((residueCount221SC X ℓ a E : ℕ) : ℝ) -
        ((apFinset169 X ℓ E).card : ℝ) := by
    have h := congrArg Complex.re hsum
    simpa using h
  have hℓne : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne'
  rw [hre]
  field_simp

/-- **Complex form (general `a`):**
`((N₁ - N/(2ℓ) : ℝ) : ℂ) = (2ℓ)⁻¹∑_{j≠0} S_j`. -/
theorem residueCount_sub_div_eq221SC {X ℓ : ℕ} (hℓ : 0 < ℓ) {a : ℤ}
    {E : Finset ℕ} (haE : ∀ p ∈ apFinset169 X ℓ E, (a : ZMod p) ≠ 0) :
    (((residueCount221SC X ℓ a E : ℝ) -
        ((apFinset169 X ℓ E).card : ℝ) / (2 * (ℓ : ℝ)) : ℝ) : ℂ) =
      (2 * ℓ : ℂ)⁻¹ * ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        kummerCharSum169 X ℓ a E j := by
  have hℓne : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  have h2ℓne : (2 * ℓ : ℂ) ≠ 0 := by
    have h2 : ((2 * ℓ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at h2 ⊢
    exact h2
  rw [sum_erase_zero_kummerCharSum169_eq221SC hℓ haE]
  push_cast
  field_simp

/-- For `a = 4` over `E4' ℓ k`, the residue count `N₁` is the
nonexceptional split count of `M4 ℓ k`. -/
theorem residueCount221SC_four_eq {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0)
    (X : ℕ) :
    residueCount221SC X ℓ (4 : ℤ) (E4' ℓ k) =
      (splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card := by
  unfold residueCount221SC
  rw [splitPrimesLe_M4_sdiff_eq169 hℓ hk X]

/-- For `a = k` over `Ek' ℓ k`, the residue count is the
nonexceptional split count of `Mk ℓ k`. -/
theorem residueCount221SC_k_eq {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0)
    (X : ℕ) :
    residueCount221SC X ℓ k (Ek' ℓ k) =
      (splitPrimesLe (Mk ℓ k) X \ Ek' ℓ k).card := by
  unfold residueCount221SC
  rw [splitPrimesLe_Mk_sdiff_eq169 hℓ hk X]

/-- **`M4` form of the `∑_{j≠0}` identity (including `j = ℓ`):**
`N₁ - N/(2ℓ) = (2ℓ)⁻¹∑_{j≠0} S_j^{(4)}` with `N₁` the `M4` split count.
(This is *not* the signed-deviation set `j ≠ 0, ℓ`; see §2.) -/
theorem four_sum_erase_zero_eq221SC {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ}
    (hk : k ≠ 0) (X : ℕ) :
    ((((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ) -
        ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ)) : ℝ) : ℂ) =
      (2 * ℓ : ℂ)⁻¹ * ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j := by
  have haE : ∀ p ∈ apFinset169 X ℓ (E4' ℓ k), (((4 : ℤ)) : ZMod p) ≠ 0 := by
    intro p hp
    obtain ⟨-, -, hpprime, hpE, -⟩ := mem_apFinset169.mp hp
    exact four_intCast_ne_zero_of_not_mem_E4' hℓ k hpprime hpE
  have h := residueCount_sub_div_eq221SC hℓ.pos haE
  rwa [residueCount221SC_four_eq hℓ hk X] at h

/-! ## 2. The `a = 4` collapse for general prime `ℓ` -/

/-- **Conjugate pairing for `a = 4`:** `conj S_j = S_{ℓ-j}` for `j ≤ ℓ`.
Indeed `conj S_j = S_{2ℓ-j}` (general pairing,
`kummerCharSum169_conj220`) and `S_{2ℓ-j} = S_{(ℓ-j)+ℓ} = S_{ℓ-j}` by
`a = 4` periodicity (`kummerCharSum169_four_add_ell220`). -/
theorem conj_kummerCharSum169_four_eq221SC {ℓ : ℕ} (hℓ : ℓ.Prime) (k : ℤ)
    (X : ℕ) {j : ℕ} (hj : j ≤ ℓ) :
    (starRingEnd ℂ) (kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j) =
      kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) (ℓ - j) := by
  have haE : ∀ p ∈ apFinset169 X ℓ (E4' ℓ k), (((4 : ℤ)) : ZMod p) ≠ 0 := by
    intro p hp
    obtain ⟨-, -, hpprime, hpE, -⟩ := mem_apFinset169.mp hp
    exact four_intCast_ne_zero_of_not_mem_E4' hℓ k hpprime hpE
  have hconj := kummerCharSum169_conj220 hℓ.pos haE (j := j) (by omega)
  rw [hconj]
  have hidx : 2 * ℓ - j = (ℓ - j) + ℓ := by omega
  rw [hidx]
  exact kummerCharSum169_four_add_ell220 hℓ k X (ℓ - j)

/-- **Periodicity doubling:** for `a = 4`,
`∑_{j<2ℓ} S_j = 2·∑_{j<ℓ} S_j`, by splitting `range (ℓ+ℓ)` with
`Finset.sum_range_add` and using `S_{ℓ+j} = S_j` termwise. -/
theorem sum_range_two_mul_four_eq221SC {ℓ : ℕ} (hℓ : ℓ.Prime) (k : ℤ)
    (X : ℕ) :
    (∑ j ∈ Finset.range (2 * ℓ),
        kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j) =
      2 * ∑ j ∈ Finset.range ℓ, kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j := by
  have h2ℓ : 2 * ℓ = ℓ + ℓ := by ring
  rw [h2ℓ, Finset.sum_range_add]
  have hper : (∑ j ∈ Finset.range ℓ,
        kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) (ℓ + j)) =
      ∑ j ∈ Finset.range ℓ, kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j := by
    apply Finset.sum_congr rfl
    intro j _
    rw [add_comm ℓ j]
    exact kummerCharSum169_four_add_ell220 hℓ k X j
  rw [hper]
  ring

/-- **The collapse (signed-deviation set):** for `a = 4`,
`∑_{j≠0,ℓ} S_j = 2·∑_{j=1}^{ℓ-1} S_j`.  Proof: the full sum is
`S_0 + S_ℓ + ∑_{≠0,ℓ}` (Phase 169) and also `2·∑_{j<ℓ} = 2·(S_0 + ∑_{≠0})`
by doubling, with `S_ℓ = S_0 = N`. -/
theorem sum_erase_zero_erase_ell_four_eq221SC {ℓ : ℕ} (hℓ : ℓ.Prime)
    (k : ℤ) (X : ℕ) :
    (∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
        kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j) =
      2 * ∑ j ∈ (Finset.range ℓ).erase 0,
        kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j := by
  have h0ℓ : (0 : ℕ) ∈ Finset.range ℓ :=
    Finset.mem_range.mpr hℓ.pos
  have hT := sum_range_two_mul_eq169 hℓ.pos
    (kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k))
  have hT2 := sum_range_two_mul_four_eq221SC hℓ k X
  have hR1 : (∑ j ∈ Finset.range ℓ,
        kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j) =
      kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) 0 +
        ∑ j ∈ (Finset.range ℓ).erase 0,
          kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j :=
    (Finset.add_sum_erase _ _ h0ℓ).symm
  have hℓeq : kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) ℓ =
      kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) 0 := by
    rw [kummerCharSum169_four_at_ℓ hℓ k, kummerCharSum169_zero]
  have key : kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) 0 +
        kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) ℓ +
        (∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
          kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j) =
      2 * (kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) 0 +
        ∑ j ∈ (Finset.range ℓ).erase 0,
          kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j) := by
    rw [← hT, hT2, hR1]
  rw [hℓeq] at key
  linear_combination key

/-- **The collapse including `j = ℓ`:** for `a = 4`,
`∑_{j≠0} S_j = N + 2·∑_{j=1}^{ℓ-1} S_j` (the `j = ℓ` term is `S_ℓ = N`;
this corrects the sketched identity that omitted it). -/
theorem sum_erase_zero_four_eq221SC {ℓ : ℕ} (hℓ : ℓ.Prime) (k : ℤ)
    (X : ℕ) :
    (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j) =
      ((apFinset169 X ℓ (E4' ℓ k)).card : ℂ) +
        2 * ∑ j ∈ (Finset.range ℓ).erase 0,
          kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j := by
  have hℓpos : 0 < ℓ := hℓ.pos
  have hℓmem : ℓ ∈ (Finset.range (2 * ℓ)).erase 0 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  have hsplit := (Finset.add_sum_erase ((Finset.range (2 * ℓ)).erase 0)
    (kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k)) hℓmem).symm
  rw [hsplit, kummerCharSum169_four_at_ℓ hℓ k,
    sum_erase_zero_erase_ell_four_eq221SC hℓ k X]

/-- **Collapsed canonical `a = 4` identity (general prime `ℓ ≥ 3`):**
`N₁ - N/ℓ = ℓ⁻¹·∑_{j=1}^{ℓ-1} S_j^{(4)}` (complex cast of the real
deviation).  This is Phase 220 Canonical's `signedSumFour_eq220`
rewritten with `sum_erase_zero_erase_ell_four_eq221SC`: the factor `2`
from `(2ℓ)⁻¹·(2·∑_{j<ℓ, j≠0})` cancels `(2ℓ)⁻¹` to `ℓ⁻¹`. -/
theorem signedSumFour_collapsed221SC {ℓ : ℕ} (hℓp : ℓ.Prime) (hℓ3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    ((((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ) -
        ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ) : ℝ) : ℂ) =
      (ℓ : ℂ)⁻¹ * ∑ j ∈ (Finset.range ℓ).erase 0,
        kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j := by
  have hcanon := signedSumFour_eq220 admissible220_powResidueVal169
    hℓp hℓ3 hk X
  simp only [kummerCharSumZ220_powResidueVal169] at hcanon
  rw [sum_erase_zero_erase_ell_four_eq221SC hℓp k X] at hcanon
  have hℓne : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓp.pos.ne'
  have heq : (2 * ℓ : ℂ)⁻¹ *
        (2 * ∑ j ∈ (Finset.range ℓ).erase 0,
          kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j) =
      (ℓ : ℂ)⁻¹ * ∑ j ∈ (Finset.range ℓ).erase 0,
        kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j := by
    field_simp
  rw [← hcanon, heq]

/-- **Real part of the collapsed sum:** `Re∑_{j=1}^{ℓ-1} S_j^{(4)} =
ℓ·N₁ - N`. -/
theorem sum_erase_zero_range_four_re221SC {ℓ : ℕ} (hℓp : ℓ.Prime)
    (hℓ3 : 3 ≤ ℓ) {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    (∑ j ∈ (Finset.range ℓ).erase 0,
        kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j).re =
      (ℓ : ℝ) * ((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ) -
        ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) := by
  have h := signedSumFour_collapsed221SC hℓp hℓ3 hk X
  have hre := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.inv_re,
    Complex.inv_im, Complex.natCast_re, Complex.natCast_im] at hre
  simp at hre
  have hℓne : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓp.pos.ne'
  field_simp at hre ⊢
  have hsumre : (∑ j ∈ (Finset.range ℓ).erase 0,
        kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j).re =
      ∑ j ∈ (Finset.range ℓ).erase 0,
        (kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j).re := by simp
  rw [hsumre]
  linarith [hre]

/-- **Real collapsed identity:** `N₁ - N/ℓ = ℓ⁻¹·Re∑_{j=1}^{ℓ-1} S_j^{(4)}`
(the `a = 4` analogue of `residueCount_sub_div_eq_re221SC`, with the
sum over `1 ≤ j ≤ ℓ-1` only). -/
theorem four_deviation_eq_re221SC {ℓ : ℕ} (hℓp : ℓ.Prime) (hℓ3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    ((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ) -
        ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ) =
      (ℓ : ℝ)⁻¹ * (∑ j ∈ (Finset.range ℓ).erase 0,
        kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j).re := by
  rw [sum_erase_zero_range_four_re221SC hℓp hℓ3 hk X]
  have hℓne : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓp.pos.ne'
  field_simp

/-! ## 3. The two explicit pieces of the signed deviation -/

/-- The `a = 4` piece of the per-level signed deviation, collapsed to
the single sum over `1 ≤ j ≤ ℓ-1`: `‖ℓ⁻¹∑_{j=1}^{ℓ-1} S_j^{(4)}‖`. -/
noncomputable def fourSignedPiece221SC (X ℓ : ℕ) (k : ℤ) : ℝ :=
  ‖(ℓ : ℂ)⁻¹ * ∑ j ∈ (Finset.range ℓ).erase 0,
    kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖

/-- The `a = k` piece of the per-level signed deviation (unchanged
from Phase 220): `‖(2ℓ)⁻¹∑_{j≠0} S_j^{(k)}‖`. -/
noncomputable def kSignedPiece221SC (X ℓ : ℕ) (k : ℤ) : ℝ :=
  ‖(2 * ℓ : ℂ)⁻¹ * ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
    kummerCharSum169 X ℓ k (Ek' ℓ k) j‖

/-- The per-level signed deviation as the sum of its two explicit
pieces (Phase 221 refinement of `kummerSignedDev220`/
`kummerSignedDev220SM`). -/
noncomputable def signedDev221SC (X ℓ : ℕ) (k : ℤ) : ℝ :=
  fourSignedPiece221SC X ℓ k + kSignedPiece221SC X ℓ k

/-- **The `a = 4` piece is the canonical deviation:** it equals
`|N₁ - N/ℓ|`. -/
theorem fourSignedPiece221SC_eq_abs {ℓ : ℕ} (hℓp : ℓ.Prime) (hℓ3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    fourSignedPiece221SC X ℓ k =
      |(((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ)) -
        ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)| := by
  unfold fourSignedPiece221SC
  rw [← signedSumFour_collapsed221SC hℓp hℓ3 hk X, Complex.norm_real,
    Real.norm_eq_abs]

/-- **The `a = 4` piece as a single real sum:**
`‖ℓ⁻¹∑_{j=1}^{ℓ-1} S_j^{(4)}‖ = ℓ⁻¹·|Re∑_{j=1}^{ℓ-1} S_j^{(4)}|`.
This is the form usable for future bounds: only the real part of the
single collapsed sum enters. -/
theorem fourSignedPiece221SC_eq_re {ℓ : ℕ} (hℓp : ℓ.Prime) (hℓ3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    fourSignedPiece221SC X ℓ k =
      (ℓ : ℝ)⁻¹ * |(∑ j ∈ (Finset.range ℓ).erase 0,
        kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j).re| := by
  rw [fourSignedPiece221SC_eq_abs hℓp hℓ3 hk X,
    four_deviation_eq_re221SC hℓp hℓ3 hk X, abs_mul, abs_inv,
    abs_of_pos (show (0 : ℝ) < (ℓ : ℝ) by exact_mod_cast hℓp.pos)]

/-- **The `a = 4` piece equals the Phase 220 SM term**
`‖(2ℓ)⁻¹∑_{j≠0,ℓ} S_j^{(4)}‖` (prime `ℓ` only; no `k ≠ 0` needed):
the two scalar multiples agree by the collapse
`∑_{≠0,ℓ} = 2∑_{1≤j<ℓ}`. -/
theorem fourSignedPiece221SC_eq_smTerm {ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ)
    (X : ℕ) :
    fourSignedPiece221SC X ℓ k =
      ‖(2 * ℓ : ℂ)⁻¹ * ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
        kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ := by
  unfold fourSignedPiece221SC
  congr 1
  rw [sum_erase_zero_erase_ell_four_eq221SC hℓp k X]
  have hℓne : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓp.pos.ne'
  field_simp

/-- **The `a = k` piece is the canonical `Mk` deviation**
`|N_k - N/(2ℓ)|` (Phase 220 Canonical's `signedSumMk_eq220`). -/
theorem kSignedPiece221SC_eq_abs {ℓ : ℕ} (hℓp : ℓ.Prime) (hℓ3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    kSignedPiece221SC X ℓ k =
      |(((splitPrimesLe (Mk ℓ k) X \ Ek' ℓ k).card : ℝ)) -
        ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))| := by
  have h := signedSumMk_eq220 admissible220_powResidueVal169 hℓp hℓ3 hk X
  simp only [kummerCharSumZ220_powResidueVal169] at h
  unfold kSignedPiece221SC
  rw [h, Complex.norm_real, Real.norm_eq_abs]

/-- **`signedDev221SC` equals the canonical Phase 220 deviation**
`kummerSignedDev220` (choice-free split-count form). -/
theorem signedDev221SC_eq_kummerSignedDev220 {ℓ : ℕ} (hℓp : ℓ.Prime)
    (hℓ3 : 3 ≤ ℓ) {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    signedDev221SC X ℓ k = kummerSignedDev220 X ℓ k := by
  unfold signedDev221SC kummerSignedDev220
  rw [fourSignedPiece221SC_eq_abs hℓp hℓ3 hk X,
    kSignedPiece221SC_eq_abs hℓp hℓ3 hk X]

/-- **`signedDev221SC` equals the SignedMaster Phase 220 deviation**
`kummerSignedDev220SM` (prime `ℓ` only). -/
theorem signedDev221SC_eq_kummerSignedDev220SM {ℓ : ℕ} (hℓp : ℓ.Prime)
    (k : ℤ) (X : ℕ) :
    signedDev221SC X ℓ k = kummerSignedDev220SM X ℓ k := by
  unfold signedDev221SC kummerSignedDev220SM
  rw [fourSignedPiece221SC_eq_smTerm hℓp k X]
  rfl

/-! ## 4. The per-prime sign `ε_p = z_p^ℓ` for general `a` -/

/-- **Abstract sign split:** if `eps p ∈ {1,-1}` on `s`, then
`∑ eps_p·z_p^j = ∑_{eps=1} z^j - ∑_{eps=-1} z^j`. -/
theorem sum_eps_mul_eq_sub221SC {s : Finset ℕ} {z eps : ℕ → ℂ}
    (hpm : ∀ p ∈ s, eps p = 1 ∨ eps p = -1) (j : ℕ) :
    (∑ p ∈ s, eps p * (z p) ^ j) =
      (∑ p ∈ s.filter (fun p => eps p = 1), (z p) ^ j) -
        (∑ p ∈ s.filter (fun p => eps p = -1), (z p) ^ j) := by
  classical
  have hfilter : s.filter (fun p => ¬ eps p = 1) =
      s.filter (fun p => eps p = -1) := by
    apply Finset.filter_congr
    intro p hp
    have h1m : (1 : ℂ) ≠ -1 := by
      intro hh
      have hre := congrArg Complex.re hh
      simp at hre
      norm_num at hre
    have hm1 : (-1 : ℂ) ≠ 1 := fun hh => h1m hh.symm
    rcases hpm p hp with h | h <;> simp [h, h1m, hm1]
  have hpart := Finset.sum_filter_add_sum_filter_not s
    (fun p => eps p = 1) (fun p => eps p * (z p) ^ j)
  rw [← hpart, hfilter]
  have h1 : (∑ p ∈ s.filter (fun p => eps p = 1), eps p * (z p) ^ j) =
      ∑ p ∈ s.filter (fun p => eps p = 1), (z p) ^ j := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [(Finset.mem_filter.mp hp).2, one_mul]
  have h2 : (∑ p ∈ s.filter (fun p => eps p = -1), eps p * (z p) ^ j) =
      -∑ p ∈ s.filter (fun p => eps p = -1), (z p) ^ j := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    rw [(Finset.mem_filter.mp hp).2, neg_one_mul]
  rw [h1, h2, sub_eq_add_neg]

/-- The per-prime sign of the old value:
`ε_p = (powResidueVal169 p ℓ a)^ℓ`. -/
noncomputable def epsVal221SC (p ℓ : ℕ) (a : ℤ) : ℂ :=
  (powResidueVal169 p ℓ a) ^ ℓ

/-- `ε_p² = 1` for the old value (from `z^(2ℓ) = 1`; Phase 220
Quadratic's `powResidueVal169_pow_l_sq220`). -/
theorem epsVal221SC_sq {p ℓ : ℕ} (hℓ : 0 < ℓ) (hp : p.Prime)
    (hdvd : 2 * ℓ ∣ p - 1) {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    (epsVal221SC p ℓ a) ^ 2 = 1 := by
  unfold epsVal221SC
  exact powResidueVal169_pow_l_sq220 hℓ hp hdvd ha

/-- `ε_p ∈ {1, -1}` per prime for the old value.  The sign depends on
`p` (and `a`); there is no constant sign in general. -/
theorem epsVal221SC_eq_pm_one {p ℓ : ℕ} (hℓ : 0 < ℓ) (hp : p.Prime)
    (hdvd : 2 * ℓ ∣ p - 1) {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    epsVal221SC p ℓ a = 1 ∨ epsVal221SC p ℓ a = -1 :=
  sq_eq_one_iff.mp (epsVal221SC_sq hℓ hp hdvd ha)

/-- **One direction for the old value:** if `a^((p-1)/(2ℓ)) = 1` (so
`z_p = 1`), then `ε_p = 1`.  This is all the Phase 169 spec gives:
it does **not** identify `ε_p` with the Legendre symbol `(a/p)`
(see the file header and Phase 220 Quadratic's countermodel). -/
theorem epsVal221SC_eq_one_of_residue {p ℓ : ℕ} (hℓ : 0 < ℓ) (hp : p.Prime)
    (hdvd : 2 * ℓ ∣ p - 1) {a : ℤ} (ha : (a : ZMod p) ≠ 0)
    (h1 : (a : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1) :
    epsVal221SC p ℓ a = 1 := by
  unfold epsVal221SC
  exact powResidueVal169_pow_l_eq_one_of_pow_eq_one220 hℓ hp hdvd ha h1

/-- For `a = 4`, `ε_p = 1` for the old value (spec clause 3) —
consistent with `4` being a square, i.e. `(4/p) = 1`. -/
theorem epsVal221SC_four {p ℓ : ℕ} (hℓ : 0 < ℓ) (hp : p.Prime)
    (hdvd : 2 * ℓ ∣ p - 1) (ha : (((4 : ℤ)) : ZMod p) ≠ 0) :
    epsVal221SC p ℓ 4 = 1 := by
  unfold epsVal221SC
  exact (powResidueVal169_spec p ℓ (4 : ℤ) hℓ hp hdvd ha).2.2 rfl

/-- **Shift by `ℓ` is the sign twist (old value, general `a`):**
`S_{j+ℓ} = ∑_p ε_p·z_p^j`. -/
theorem kummerCharSum169_add_ell_eq_eps221SC {X ℓ : ℕ} {a : ℤ}
    {E : Finset ℕ} (j : ℕ) :
    kummerCharSum169 X ℓ a E (j + ℓ) =
      ∑ p ∈ apFinset169 X ℓ E,
        epsVal221SC p ℓ a * (powResidueVal169 p ℓ a) ^ j := by
  unfold kummerCharSum169 epsVal221SC
  apply Finset.sum_congr rfl
  intro p _
  rw [pow_add, mul_comm]

/-- **Split form (old value, general `a`):**
`S_{j+ℓ} = ∑_{ε_p=1} z_p^j - ∑_{ε_p=-1} z_p^j`, the two sums over the
`ε_p = ±1` sub-finsets of the AP finset. -/
theorem kummerCharSum169_add_ell_split221SC {X ℓ : ℕ} (hℓ : 0 < ℓ) {a : ℤ}
    {E : Finset ℕ} (haE : ∀ p ∈ apFinset169 X ℓ E, (a : ZMod p) ≠ 0)
    (j : ℕ) :
    kummerCharSum169 X ℓ a E (j + ℓ) =
      (∑ p ∈ (apFinset169 X ℓ E).filter
          (fun p => epsVal221SC p ℓ a = 1), (powResidueVal169 p ℓ a) ^ j) -
        (∑ p ∈ (apFinset169 X ℓ E).filter
          (fun p => epsVal221SC p ℓ a = -1), (powResidueVal169 p ℓ a) ^ j) := by
  rw [kummerCharSum169_add_ell_eq_eps221SC j]
  apply sum_eps_mul_eq_sub221SC
  intro p hp
  obtain ⟨-, -, hpprime, -, hdvd⟩ := mem_apFinset169.mp hp
  exact epsVal221SC_eq_pm_one hℓ hpprime hdvd (haE p hp)

/-- If `ε_p = 1` on the whole AP finset, the twist is trivial:
`S_{j+ℓ} = S_j` (the `a = 4` case is `epsVal221SC_four`). -/
theorem kummerCharSum169_add_ell_eq_of_eps_eq_one221SC {X ℓ : ℕ} {a : ℤ}
    {E : Finset ℕ}
    (heps : ∀ p ∈ apFinset169 X ℓ E, epsVal221SC p ℓ a = 1) (j : ℕ) :
    kummerCharSum169 X ℓ a E (j + ℓ) = kummerCharSum169 X ℓ a E j := by
  rw [kummerCharSum169_add_ell_eq_eps221SC j]
  unfold kummerCharSum169
  apply Finset.sum_congr rfl
  intro p hp
  rw [heps p hp, one_mul]

/-- For the **canonical** value `powResidueValC220`, `ε_p ∈ {1,-1}`
too — via its defining quadratic clause. -/
theorem powResidueValC220_pow_eq_pm_one221SC {p ℓ : ℕ} (hℓ : 0 < ℓ)
    (hp : p.Prime) (hdvd : 2 * ℓ ∣ p - 1) {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    (powResidueValC220 p ℓ a) ^ ℓ = 1 ∨
      (powResidueValC220 p ℓ a) ^ ℓ = -1 := by
  rw [pow_l_eq_quadratic220 hℓ hp hdvd ha]
  by_cases hsq : IsSquare (a : ZMod p)
  · left
    rw [(quadVal220_eq_one_iff ha).mpr hsq]
    norm_num
  · right
    rw [(quadVal220_eq_neg_one_iff ha).mpr hsq]
    norm_num

/-- **Canonical sign = quadratic character:** for
`powResidueValC220`, `ε_p = ((quadVal220 p a : ℤ) : ℂ)`, i.e.
`ε_p = 1 ↔ IsSquare (a : ZMod p)` and `ε_p = -1 ↔ ¬IsSquare` — only
for this strengthened value, not for `powResidueVal169`. -/
theorem powResidueValC220_pow_eq_one_iff_square221SC {p ℓ : ℕ}
    (hℓ : 0 < ℓ) (hp : p.Prime) (hdvd : 2 * ℓ ∣ p - 1) {a : ℤ}
    (ha : (a : ZMod p) ≠ 0) :
    (powResidueValC220 p ℓ a) ^ ℓ = 1 ↔ IsSquare (a : ZMod p) :=
  pow_l_eq_one_iff220 hℓ hp hdvd ha

/-- `(4/p) = 1` as a `quadVal220` value: `4` is a square in `ZMod p`
whenever it is nonzero there. -/
theorem quadVal220_four_eq_one221SC {p : ℕ}
    (ha : (((4 : ℤ)) : ZMod p) ≠ 0) :
    quadVal220 p 4 = 1 :=
  (quadVal220_eq_one_iff ha).mpr ⟨2, by norm_num⟩

/-- For the canonical value at `a = 4`, `ε_p = 1` — the consistency
check with the old value's `epsVal221SC_four`. -/
theorem powResidueValC220_four_pow_eq_one221SC {p ℓ : ℕ} (hℓ : 0 < ℓ)
    (hp : p.Prime) (hdvd : 2 * ℓ ∣ p - 1)
    (ha : (((4 : ℤ)) : ZMod p) ≠ 0) :
    (powResidueValC220 p ℓ 4) ^ ℓ = 1 := by
  rw [pow_l_eq_quadratic220 hℓ hp hdvd ha, quadVal220_four_eq_one221SC ha]
  norm_num

/-- **Split form (canonical value, general `a`):**
`S^C_{j+ℓ} = ∑_{ε=1} z_C^j - ∑_{ε=-1} z_C^j`, where here
`ε_p = (a/p)` genuinely (canonical clause). -/
theorem kummerCharSumC220_add_ell_split221SC {X ℓ : ℕ} (hℓ : 0 < ℓ) {a : ℤ}
    {E : Finset ℕ} (haE : ∀ p ∈ apFinset169 X ℓ E, (a : ZMod p) ≠ 0)
    (j : ℕ) :
    kummerCharSumC220 X ℓ a E (j + ℓ) =
      (∑ p ∈ (apFinset169 X ℓ E).filter
          (fun p => (powResidueValC220 p ℓ a) ^ ℓ = 1),
        (powResidueValC220 p ℓ a) ^ j) -
        (∑ p ∈ (apFinset169 X ℓ E).filter
          (fun p => (powResidueValC220 p ℓ a) ^ ℓ = -1),
          (powResidueValC220 p ℓ a) ^ j) := by
  have hshift : kummerCharSumC220 X ℓ a E (j + ℓ) =
      ∑ p ∈ apFinset169 X ℓ E,
        ((powResidueValC220 p ℓ a) ^ ℓ) * (powResidueValC220 p ℓ a) ^ j := by
    unfold kummerCharSumC220
    apply Finset.sum_congr rfl
    intro p _
    rw [pow_add, mul_comm]
  rw [hshift]
  apply sum_eps_mul_eq_sub221SC
  intro p hp
  obtain ⟨-, -, hpprime, -, hdvd⟩ := mem_apFinset169.mp hp
  exact powResidueValC220_pow_eq_pm_one221SC hℓ hpprime hdvd (haE p hp)

/-! ## 5. Remainder split into the two explicit pieces -/

/-- The `a = 4` piece remainder (open): the summed collapsed pieces
`fourSignedPiece221SC` over `levelRange169 X` are `O(X/(logX)²)`. -/
def FourSignedRemainder221SC (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X, fourSignedPiece221SC X ℓ k) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- The `a = k` piece remainder (open): the summed `Mk` pieces are
`O(X/(logX)²)`. -/
def KSignedRemainder221SC (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X, kSignedPiece221SC X ℓ k) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- **Signed remainder in split form (Phase 221; open):** the summed
`signedDev221SC` (the sum of the two explicit pieces) over
`levelRange169 X` is `O(X/(logX)²)`. -/
def KummerSignedRemainder221SC (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X, signedDev221SC X ℓ k) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- The summed split deviation splits as the sum of the two piece
sums (`Finset.sum_add_distrib`). -/
theorem sum_signedDev221SC_split (X : ℕ) (k : ℤ) :
    (∑ ℓ ∈ levelRange169 X, signedDev221SC X ℓ k) =
      (∑ ℓ ∈ levelRange169 X, fourSignedPiece221SC X ℓ k) +
        (∑ ℓ ∈ levelRange169 X, kSignedPiece221SC X ℓ k) := by
  simp only [signedDev221SC, Finset.sum_add_distrib]

/-- **Remainder split equivalence:** `KummerSignedRemainder221SC k`
holds iff both piece remainders hold (forward: each piece is
nonnegative, hence bounded by the sum; backward: add the constants).
Both directions are formal consequences of the per-level split
`signedDev221SC = fourSignedPiece + kSignedPiece`. -/
theorem KummerSignedRemainder221SC_iff_split {k : ℤ} :
    KummerSignedRemainder221SC k ↔
      FourSignedRemainder221SC k ∧ KSignedRemainder221SC k := by
  have hfour_nn : ∀ X ℓ : ℕ, 0 ≤ fourSignedPiece221SC X ℓ k := by
    intro X ℓ
    unfold fourSignedPiece221SC
    exact norm_nonneg _
  have hk_nn : ∀ X ℓ : ℕ, 0 ≤ kSignedPiece221SC X ℓ k := by
    intro X ℓ
    unfold kSignedPiece221SC
    exact norm_nonneg _
  constructor
  · intro h
    obtain ⟨C, hC, X₀, hb⟩ := h
    have hfour_le : ∀ X : ℕ,
        (∑ ℓ ∈ levelRange169 X, fourSignedPiece221SC X ℓ k) ≤
          ∑ ℓ ∈ levelRange169 X, signedDev221SC X ℓ k := by
      intro X
      apply Finset.sum_le_sum
      intro ℓ _
      unfold signedDev221SC
      have := hk_nn X ℓ
      linarith
    have hk_le : ∀ X : ℕ,
        (∑ ℓ ∈ levelRange169 X, kSignedPiece221SC X ℓ k) ≤
          ∑ ℓ ∈ levelRange169 X, signedDev221SC X ℓ k := by
      intro X
      apply Finset.sum_le_sum
      intro ℓ _
      unfold signedDev221SC
      have := hfour_nn X ℓ
      linarith
    exact ⟨⟨C, hC, X₀, fun X hX => le_trans (hfour_le X) (hb X hX)⟩,
      ⟨C, hC, X₀, fun X hX => le_trans (hk_le X) (hb X hX)⟩⟩
  · rintro ⟨⟨C₁, hC₁, X₁, hb₁⟩, ⟨C₂, hC₂, X₂, hb₂⟩⟩
    refine ⟨C₁ + C₂, by linarith, max X₁ X₂, fun X hX => ?_⟩
    have hX₁ : X₁ ≤ X := le_trans (le_max_left _ _) hX
    have hX₂ : X₂ ≤ X := le_trans (le_max_right _ _) hX
    rw [sum_signedDev221SC_split X k]
    calc (∑ ℓ ∈ levelRange169 X, fourSignedPiece221SC X ℓ k) +
            (∑ ℓ ∈ levelRange169 X, kSignedPiece221SC X ℓ k)
        ≤ C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
            C₂ * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
          add_le_add (hb₁ X hX₁) (hb₂ X hX₂)
      _ = (C₁ + C₂) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring

/-- **Split remainder ⟺ Phase 220 canonical remainder** (`k ≠ 0`):
per level `signedDev221SC = kummerSignedDev220` over
`levelRange169 X` (prime levels `≥ 3`). -/
theorem KummerSignedRemainder221SC_iff220 {k : ℤ} (hk : k ≠ 0) :
    KummerSignedRemainder221SC k ↔ KummerSignedRemainder220 k := by
  have hsum : ∀ X : ℕ,
      (∑ ℓ ∈ levelRange169 X, signedDev221SC X ℓ k) =
        ∑ ℓ ∈ levelRange169 X, kummerSignedDev220 X ℓ k := by
    intro X
    apply Finset.sum_congr rfl
    intro ℓ hℓmem
    obtain ⟨h3, -, hℓp, -⟩ := mem_levelRange169.mp hℓmem
    exact signedDev221SC_eq_kummerSignedDev220 hℓp h3 hk X
  constructor
  · intro h
    obtain ⟨C, hC, X₀, hb⟩ := h
    refine ⟨C, hC, X₀, fun X hX => ?_⟩
    rw [← hsum X]
    exact hb X hX
  · intro h
    obtain ⟨C, hC, X₀, hb⟩ := h
    refine ⟨C, hC, X₀, fun X hX => ?_⟩
    rw [hsum X]
    exact hb X hX

/-- **Split remainder ⟺ SignedMaster Phase 220 remainder**
(no `k ≠ 0` needed: the per-level equality needs only prime `ℓ`). -/
theorem KummerSignedRemainder221SC_iff220SM {k : ℤ} :
    KummerSignedRemainder221SC k ↔ KummerSignedRemainder220SM k := by
  have hsum : ∀ X : ℕ,
      (∑ ℓ ∈ levelRange169 X, signedDev221SC X ℓ k) =
        ∑ ℓ ∈ levelRange169 X, kummerSignedDev220SM X ℓ k := by
    intro X
    apply Finset.sum_congr rfl
    intro ℓ hℓmem
    obtain ⟨-, -, hℓp, -⟩ := mem_levelRange169.mp hℓmem
    exact signedDev221SC_eq_kummerSignedDev220SM hℓp k X
  constructor
  · intro h
    obtain ⟨C, hC, X₀, hb⟩ := h
    refine ⟨C, hC, X₀, fun X hX => ?_⟩
    rw [← hsum X]
    exact hb X hX
  · intro h
    obtain ⟨C, hC, X₀, hb⟩ := h
    refine ⟨C, hC, X₀, fun X hX => ?_⟩
    rw [hsum X]
    exact hb X hX

/-- **Downstream (Phase 221 split form):** `APDevSmallHyp172 k` plus
the split signed remainder implies `CorrectedAveragedChebotarev169 k`,
via the equivalence with Phase 220 Canonical's
`KummerSignedRemainder220`. -/
theorem corrected169_of_APDevSmall_signed221SC {k : ℤ} (hk : k ≠ 0)
    (hAP : APDevSmallHyp172 k) (hS : KummerSignedRemainder221SC k) :
    CorrectedAveragedChebotarev169 k :=
  corrected169_of_APDevSmall_signed220 hk hAP
    ((KummerSignedRemainder221SC_iff220 hk).mp hS)

end ProofGen.Erdos479
