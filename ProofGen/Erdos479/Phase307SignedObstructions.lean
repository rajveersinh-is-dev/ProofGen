module

public import ProofGen.Erdos479.Phase252SignedThreshold
public import ProofGen.Erdos479.Phase138SignedMoment

/-!
# Erdős Problem 479: Phase 307 — signed obstructions at the `k = 4` wall

Two small obstructions for the signed `k = 4` wall (`SignedEquidPositive237 4`).

1. **No `φ > c·p` lower-bound route.**  For prime `p ≠ 2`,
   `Nat.totient (ordFour p) ≤ ordFour p ≤ (p − 1) / 2`
   (`totient_ordFour_le_half`).  The totient of the order modulus can never
   be a positive fraction of `p`: any route needing `φ_p ≥ c·p` with
   `c > 0` is permanently dead.

2. **Exact `χ²` balance is not general.**  At `p = 13` the per-prime defect
   vanishes exactly (`charSecondMomentTermFour_four_thirteen237`, Phase 237),
   but at `p = 7` it equals `1/4 ≠ 0`
   (`charSecondMomentTermFour_four_seven_ne_zero`): the retained divisors of
   `4^7 − 4` are `{13}`, `ord_7(4) = 3`, so `Pairs = 1`, `φ = 2`, `m = 1/2` and
   `SM = Pairs/φ − m² = 1/2 − 1/4 = 1/4`.  Thus exact equidistribution of the
   class counts cannot be assumed prime-by-prime; only an averaged/signed
   statement can be true.

No infinitude is proved.  Erdős 479 remains **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- **Totient-order obstruction:** for prime `p ≠ 2`,
`φ(ord_p(4)) ≤ (p − 1) / 2`.  Since `φ(n) ≤ n` and `ord_p(4) ≤ (p−1)/2`
(`ordFour_le168`), no positive constant `c` can satisfy `c·p ≤ φ(ord_p(4))`
eventually. -/
theorem totient_ordFour_le_half {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.totient (ordFour p) ≤ (p - 1) / 2 :=
  (Nat.totient_le (ordFour p)).trans (ordFour_le168 hp hp2)

/-- The retained divisors of `4^7 − 4` are exactly `{13}`
(`4^7 − 4 = 16380 = 1260 · 13`, all prime factors of `1260` being `≤ 7`, and
`13 ∤ ord_7(4) = 3`). -/
theorem bigPrimeDivsFour_four_seven : bigPrimeDivsFour (4 : ℤ) 7 = {13} := by
  have hp : (7 : ℕ) ∈ admissibleFourPrimes (4 : ℤ) :=
    mem_admissibleFourPrimes_four237.mpr ⟨by norm_num, by norm_num⟩
  refine bigPrimeDivsFour_eq252 hp (hN := by norm_num) (c := 1260)
    (s := {13}) (hc := ?_) (hs := ?_) (hgt := ?_) (hnd := ?_)
  · intro r hr hrd
    have h2 : r ∣ ∏ a ∈ ({2, 3, 5, 7} : Finset ℕ), a :=
      hr.dvd_of_dvd_pow (n := 3) (hrd.trans (by norm_num :
        (1260 : ℕ) ∣ (∏ a ∈ ({2, 3, 5, 7} : Finset ℕ), a) ^ 3))
    exact le_of_prime_dvd_prod252 (p := 7) hr
      (fun a ha => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> norm_num)
      (fun a ha => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> omega)
      h2
  · intro a ha
    simp only [Finset.mem_singleton] at ha
    rcases ha with rfl
    norm_num
  · intro a ha
    simp only [Finset.mem_singleton] at ha
    omega
  · intro a ha hd
    rw [ordFour_seven237] at hd
    have hgt' : 7 < a := by
      simp only [Finset.mem_singleton] at ha
      omega
    have hale : a ≤ 3 := Nat.le_of_dvd (by norm_num) hd
    omega

/-- Collision count at `k = 4`, `p = 7`: with a single retained divisor
`{13}` and `ord_7(4) = 3`, there is exactly one collision pair. -/
theorem pairsCardFour_four_seven : pairsCardFour (4 : ℤ) 7 = 1 := by
  unfold pairsCardFour
  rw [bigPrimeDivsFour_four_seven, ordFour_seven237]
  decide

/-- The per-prime `χ²` defect at `k = 4`, `p = 7` is exactly `1/4`:
`Pairs/φ − m² = 1/2 − (1/2)²`. -/
theorem charSecondMomentTermFour_four_seven :
    charSecondMomentTermFour (4 : ℤ) 7 = 1 / 4 := by
  have hp : (7 : ℕ) ∈ admissibleFourPrimes (4 : ℤ) :=
    mem_admissibleFourPrimes_four237.mpr ⟨by norm_num, by norm_num⟩
  rw [charSecondMomentTermFour_eq hp, pairsCardFour_four_seven,
    mainTermFour_four_seven252]
  have hφ : Nat.totient (ordFour 7) = 2 := by
    rw [ordFour_seven237]
    decide
  rw [hφ]
  norm_num

/-- **Exact balance is not general:** at `p = 13` the defect vanishes
(`charSecondMomentTermFour_four_thirteen237`), but at `p = 7` it is `1/4`. -/
theorem charSecondMomentTermFour_four_seven_ne_zero :
    charSecondMomentTermFour (4 : ℤ) 7 ≠ 0 := by
  rw [charSecondMomentTermFour_four_seven]
  norm_num

end ProofGen.Erdos479
