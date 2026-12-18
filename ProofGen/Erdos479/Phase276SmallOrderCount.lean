module

public import ProofGen.Erdos479.Phase15HDBridge
public import ProofGen.Erdos479.Phase129TailCount
public import ProofGen.Erdos479.Phase139AbcBypass

/-!
# Erdős Problem 479: Phase 276 — the small-order count (M3.1)

Formalises M3.1 of `research/wave21/SIGNED_BUDGET_NEXT.md` §M3: the number of
admissible primes `p ≤ X` whose order `d = ord_p(4)` satisfies `φ(d) ≤ Y` is at
most `6 Y³`.

Proof outline (the Phase-129 × Phase-139 multiplication):

* on the filtered set, `d = ordFour p > 0` and `φ(d) ≤ Y`, hence
  `d ≤ 2 φ(d)² ≤ 2 Y²` (`le_two_mul_totient_sq`, Phase 139);
* split the set by the value of `d ∈ [1, 2 Y²]` with `φ(d) ≤ Y` (a union of
  exact-order fibres), each fibre having at most `3 φ(d)` elements
  (`card_filter_orderOf_eq_four_le`, Phase 129);
* there are at most `2 Y²` such values of `d`, each contributing at most `3 Y`,
  so the total is `≤ 3 Y · 2 Y² = 6 Y³`.

Erdős 479 remains **OPEN**: nothing here claims an infinitude.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- **M3.1**: the small-order count. Among admissible primes `p ≤ X`, at most
`6 Y³` have `φ(ord_p(4)) ≤ Y`. -/
theorem card_filter_totient_ordFour_le254 (X Y : ℕ) :
    ((admLeFour (4 : ℤ) X).filter (fun p => Nat.totient (ordFour p) ≤ Y)).card ≤
      6 * Y ^ 3 := by
  classical
  -- The set of possible order values: `d ∈ [1, 2 Y²]` with `φ(d) ≤ Y`.
  set D : Finset ℕ := (Finset.Icc 1 (2 * Y ^ 2)).filter (fun d => Nat.totient d ≤ Y) with hD
  -- The exact-order fibre `F d = {p ≤ X : p prime, ord_p(4) = d}`.
  set F : ℕ → Finset ℕ := fun d =>
    (Finset.Icc 2 X).filter (fun p => p.Prime ∧ orderOf ((4 : ℤ) : ZMod p) = d) with hF
  have hsub : ((admLeFour (4 : ℤ) X).filter (fun p => Nat.totient (ordFour p) ≤ Y))
      ⊆ D.biUnion F := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpX, hpadm⟩ := mem_admLeFour_iff.mp hp1
    obtain ⟨hpprime, hp2lt, hpnotdvd, -⟩ := hpadm
    have : Fact p.Prime := ⟨hpprime⟩
    set d : ℕ := ordFour p with hd
    have h4ne : (4 : ZMod p) ≠ 0 := by
      have hp4 : ¬ p ∣ 4 := fun h => hpnotdvd (by exact_mod_cast h)
      intro h
      exact hp4 ((CharP.cast_eq_zero_iff (ZMod p) p 4).mp h)
    have hdvd : orderOf (4 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h4ne
    have hdpos : 0 < d := by
      rw [hd, ordFour]
      exact Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hdtot : Nat.totient d ≤ Y := hp2
    have hdle : d ≤ 2 * Y ^ 2 := by
      calc d ≤ 2 * (Nat.totient d) ^ 2 := le_two_mul_totient_sq hdpos
        _ ≤ 2 * Y ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hdtot 2)
    have hdmem : d ∈ D := by
      rw [hD, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hdpos, hdle⟩, hdtot⟩
    refine Finset.mem_biUnion.mpr ⟨d, hdmem, ?_⟩
    rw [hF, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hpprime.two_le, hpX⟩, hpprime, ?_⟩
    rw [hd, ordFour]
    norm_num
  calc ((admLeFour (4 : ℤ) X).filter (fun p => Nat.totient (ordFour p) ≤ Y)).card
      ≤ (D.biUnion F).card := Finset.card_le_card hsub
    _ ≤ ∑ d ∈ D, (F d).card := Finset.card_biUnion_le
    _ ≤ ∑ d ∈ D, 3 * Nat.totient d := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        exact card_filter_orderOf_eq_four_le X d hd1
    _ ≤ ∑ _d ∈ D, 3 * Y := by
        refine Finset.sum_le_sum fun d hd => ?_
        exact Nat.mul_le_mul_left 3 (Finset.mem_filter.mp hd).2
    _ = D.card * (3 * Y) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (2 * Y ^ 2) * (3 * Y) := by
        refine Nat.mul_le_mul_right _ ?_
        have hcard : D.card ≤ (Finset.Icc 1 (2 * Y ^ 2)).card := Finset.card_filter_le _ _
        rw [Nat.card_Icc] at hcard
        simpa using hcard
    _ = 6 * Y ^ 3 := by ring

end ProofGen.Erdos479
