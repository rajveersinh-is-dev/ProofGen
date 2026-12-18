module

public import ProofGen.Erdos479.Phase221SignedCollapse

/-!
# Erdős Problem 479: Phase 310 -- halving the `a = 4` Kummer index set

Interface lemma only.  For an odd prime `ℓ` the conjugate pairing
`conj S_j = S_{ℓ-j}` (`conj_kummerCharSum169_four_eq221SC`) identifies the
two halves of `1 ≤ j ≤ ℓ - 1`, so the signed-deviation sum over
`j ≠ 0, ℓ` collapses to a real sum over `1 ≤ j ≤ (ℓ - 1) / 2`.

## Statement correction

The sketched target `... = 2 * ((∑_{j=1}^{(ℓ-1)/2} S_j).re : ℂ)` is off by a
factor two.  Phase 221's `sum_erase_zero_erase_ell_four_eq221SC` already gives
`∑_{j≠0,ℓ} S_j = 2 · ∑_{j=1}^{ℓ-1} S_j`, and the pairing gives
`∑_{j=1}^{ℓ-1} S_j = 2 · Re ∑_{j=1}^{(ℓ-1)/2} S_j`; hence the true identity
carries the factor `4`.  (At `ℓ = 3`, `S_1 + S_2 = 2 Re S_1`, so the factor-2
form would force `Re S_1 = 0`, which is false in general.)  At `ℓ = 2` the
pairing has the fixed point `j = 1` and even the factor-4 form fails, so
`3 ≤ ℓ` is required.

This bounds nothing and proves no infinitude.  Erdős 479 remains OPEN.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- **Halved `a = 4` Kummer sum (odd prime `ℓ`).**  The sum over
`j ≠ 0, ℓ` of the Kummer character sums is `4` times the real part of the
sum over the lower half `1 ≤ j ≤ (ℓ-1)/2`.

Proof: `∑_{j≠0,ℓ} S_j = 2·∑_{j=1}^{ℓ-1} S_j` (Phase 221).  Writing
`ℓ = 2c + 1` and `T = ∑_{j=1}^{c} S_j`, the reflection `j ↦ ℓ - j` of
`Ico 1 ℓ` together with `conj S_j = S_{ℓ-j}` gives
`∑_{j=1}^{ℓ-1} S_j = T + conj T = 2·Re T`, hence the factor `2·2 = 4`. -/
theorem sum_erase_four_eq_four_re_half {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ3 : 3 ≤ ℓ)
    (k : ℤ) (X : ℕ) :
    ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
        kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j
      = 4 * ((∑ j ∈ Finset.Icc 1 ((ℓ - 1) / 2),
          kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j).re : ℂ) := by
  -- `ℓ = 2c + 1` since `ℓ` is an odd prime.
  obtain ⟨c, hc⟩ := hℓ.odd_of_ne_two (by omega)
  have hhalf : (ℓ - 1) / 2 = c := by omega
  -- `(range ℓ).erase 0 = Ico 1 ℓ`.
  have hIco : (Finset.range ℓ).erase 0 = Finset.Ico 1 ℓ := by
    rw [Finset.range_eq_Ico, ← Nat.Ico_succ_left_eq_erase_Ico]
  rw [sum_erase_zero_erase_ell_four_eq221SC hℓ k X, hIco]
  -- Main halving identity: `∑_{j=1}^{ℓ-1} S_j = 2·Re(∑_{j=1}^{c} S_j)`.
  have hmain : (∑ j ∈ Finset.Ico 1 ℓ,
        kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j) =
      2 * ((∑ j ∈ Finset.Icc 1 c,
        kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j).re : ℂ) := by
    -- Split `Ico 1 ℓ = Ico 1 (c+1) ⊔ Ico (c+1) ℓ`.
    have hsplit : (∑ j ∈ Finset.Ico 1 ℓ,
          kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j) =
        (∑ j ∈ Finset.Ico 1 (c + 1),
          kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j) +
        ∑ j ∈ Finset.Ico (c + 1) ℓ,
          kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j :=
      (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
    -- Reflection `j ↦ ℓ - j` maps `Ico (c+1) ℓ` onto `Ico 1 (c+1)`.
    have href := Finset.sum_Ico_reflect
      (fun j => kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j) (c + 1)
      (m := ℓ) (n := ℓ) (by omega)
    rw [show ℓ + 1 - ℓ = 1 by omega,
      show ℓ + 1 - (c + 1) = c + 1 by omega] at href
    -- On `Ico (c+1) ℓ`, the reflected term is the conjugate.
    have hpoint : ∀ j ∈ Finset.Ico (c + 1) ℓ,
        kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) (ℓ - j) =
          (starRingEnd ℂ) (kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j) := by
      intro j hj
      have hjℓ : j ≤ ℓ := by
        have := (Finset.mem_Ico.mp hj).2
        omega
      exact (conj_kummerCharSum169_four_eq221SC hℓ k X hjℓ).symm
    have hB : (∑ j ∈ Finset.Ico (c + 1) ℓ,
          kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) (ℓ - j)) =
        (starRingEnd ℂ) (∑ j ∈ Finset.Ico (c + 1) ℓ,
          kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j) := by
      rw [map_sum]
      exact Finset.sum_congr rfl hpoint
    -- The upper-half sum is the conjugate of the lower-half sum.
    have hconjB : (starRingEnd ℂ) (∑ j ∈ Finset.Ico (c + 1) ℓ,
          kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j) =
        ∑ j ∈ Finset.Ico 1 (c + 1),
          kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j := by
      rw [← hB, href]
    have hA : (∑ j ∈ Finset.Ico (c + 1) ℓ,
          kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j) =
        (starRingEnd ℂ) (∑ j ∈ Finset.Ico 1 (c + 1),
          kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j) := by
      rw [← hconjB]
      simp
    calc (∑ j ∈ Finset.Ico 1 ℓ,
            kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j)
        = (∑ j ∈ Finset.Ico 1 (c + 1),
            kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j) +
          ∑ j ∈ Finset.Ico (c + 1) ℓ,
            kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j := hsplit
      _ = (∑ j ∈ Finset.Ico 1 (c + 1),
            kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j) +
          (starRingEnd ℂ) (∑ j ∈ Finset.Ico 1 (c + 1),
            kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j) := by rw [hA]
      _ = ((2 * (∑ j ∈ Finset.Ico 1 (c + 1),
            kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j).re : ℝ) : ℂ) :=
          Complex.add_conj _
      _ = 2 * ((∑ j ∈ Finset.Icc 1 c,
            kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j).re : ℂ) := by
          rw [Finset.Ico_add_one_right_eq_Icc]
          push_cast
          ring
  rw [hmain, hhalf]
  ring

end ProofGen.Erdos479
