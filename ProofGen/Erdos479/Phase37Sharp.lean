module

public import ProofGen.Erdos479.Phase36Comp

/-!
# Erdős Problem 479: Phase 37 — Sharp (Relaxed) Composite Supply

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Phase 36 S2 correction: the exact supply criterion is sharpness
(`CompositeSharp p M`: ∀r^e‖M, `orderOf(4:ZMod(r^e)) ∣ p·(M−1)`), and for
squarefree `M ∣ 4^p−k` this is ord-Korselt (`ord_r(k) ∣ M−1` ∀r∣M) —
strictly weaker than Carmichael (`r−1∣M−1`). This module relaxes the
Phase 36 filter accordingly:

- `sharpCompHitDivsFour`: divisors M>1, odd, coprime to p, CompositeSharp,
  in class a_p — no Squarefree requirement (sharpness covers prime powers).
- `compHitDivsFour_subset_sharpCompHitDivsFour`: Carmichael hits ⊆ sharp hits
  (via `compositeSharp_of_squarefree_carmichael`).
- `mem_A_of_sharpCompHit`: via `composite_spectrum_mem_A` (Phase 11).
- `SharpCompSupplyHypFour` + infinitude theorem.

Sharp supply remains **open** (Phase 37 census: sharp-composite hits in
searched boxes; equidistribution strength per audits).
-/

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

/-- **Sharp composite supply ⟹ infinite (even k≠0, k≠1).** -/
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

end ProofGen.Erdos479
