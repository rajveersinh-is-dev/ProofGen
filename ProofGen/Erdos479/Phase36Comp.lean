module

public import ProofGen.Erdos479.Phase35TopT1
public import ProofGen.Erdos479.Phase13FactorizedTarget

/-!
# Erdős Problem 479: Phase 36 — Composite Carmichael-Divisor Supply

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

A supply mechanism outside prime-hit HD′: composite divisors.

- `compHitDivsFour k p`: odd squarefree Carmichael divisors `M > 1` of
  `4^p − k`, coprime to `p`, in the discrete-log class `a_p (mod d_p)`.
  NOTE (Phase 36 S3 audit): prime M also satisfy the filter (Korselt
  vacuous for primes), so `CompSupplyHypFour` is *weaker* than prime-hit
  supply — "composite mechanism" overstates novelty; the genuinely new
  content is M with ≥3 prime factors (2-prime impossible by Korselt).
- `mem_A_of_compHit`: each such M gives `2·p·M ∈ A k` (even k) via
  `carmichael_divisor_mem_A` (Phase 13).
- `CompSupplyHypFour k`: arbitrarily large admissible primes carry a
  composite hit.
- `solutionSet_infinite_of_CompSupplyHypFour`: CompSupplyHyp ⟹ infinite.

`CompSupplyHypFour` remains **open** (Phase 36 audits: divisor-class
equidistribution strength; census in searched boxes). No infinitude claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- Composite Carmichael-divisor hits at p (base 4, even k context). -/
noncomputable def compHitDivsFour (k : ℤ) (p : ℕ) : Finset ℕ :=
  (((4 : ℤ) ^ p - k).natAbs.divisors).filter (fun M =>
    1 < M ∧ Odd M ∧ Squarefree M ∧ Nat.Coprime p M ∧
    (∀ r : ℕ, r.Prime → r ∣ M → r - 1 ∣ M - 1) ∧
    M ≡ discLogFour k p [MOD ordFour p])

/-- A composite hit at an admissible prime gives an element of A k. -/
theorem mem_A_of_compHit {k : ℤ} (hk_even : Even k) {p M : ℕ}
    (hp : p ∈ admissibleFourPrimes k) (hM : M ∈ compHitDivsFour k p) :
    2 * p * M ∈ A k := by
  have hspec := discLogFour_spec hp
  obtain ⟨hprime, hp2, -, -⟩ := hp
  rw [compHitDivsFour, Finset.mem_filter] at hM
  obtain ⟨hMdvdNat, hM1, hModd, hsqf, hcop, hcarm, hclass⟩ := hM
  rw [Nat.mem_divisors] at hMdvdNat
  obtain ⟨ha_lt, ha_eq⟩ := hspec
  apply carmichael_divisor_mem_A hk_even hprime hp2 hM1 hModd hcop hsqf hcarm
    ha_lt ha_eq hclass
  have h2 : (M : ℤ) ∣ (((4 : ℤ) ^ p - k).natAbs : ℤ) :=
    Int.natCast_dvd_natCast.mpr hMdvdNat.1
  rw [Int.natCast_natAbs] at h2
  exact (dvd_abs _ _).mp h2

/-- **Composite supply hypothesis (base 4, even k).** Arbitrarily large
admissible primes carry a composite Carmichael-divisor hit. -/
def CompSupplyHypFour (k : ℤ) : Prop :=
  ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p ∈ admissibleFourPrimes k ∧
    (compHitDivsFour k p).Nonempty

/-- **Composite supply ⟹ infinite (even k≠0, k≠1).** -/
theorem solutionSet_infinite_of_CompSupplyHypFour {k : ℤ}
    (hk_even : Even k) (hk1 : k ≠ 1)
    (h : CompSupplyHypFour k) :
    (solutionSet k).Infinite := by
  rw [solutionSet_eq_A hk1]
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨p, hpB, hpAdm, hne⟩ := h B
  obtain ⟨M, hM⟩ := hne
  refine ⟨2 * p * M, mem_A_of_compHit hk_even hpAdm hM, ?_⟩
  have hM1 : 1 < M := (Finset.mem_filter.mp hM).2.1
  nlinarith [hpB, hM1]

end ProofGen.Erdos479
