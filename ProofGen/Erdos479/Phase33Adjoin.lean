module

public import ProofGen.Erdos479.Phase32TopBlock
public import ProofGen.Erdos479.PrimeAdjoining

/-!
# Erdős Problem 479: Phase 33 — Adjoin-Iteration Supply Mechanism (Outside HD′)

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

A genuinely different supply mechanism outside the HD′ analytic
framework: **adjoin iteration**. If from every element `n ∈ A k` (above
some bound) one can adjoin a prime `p ∣ 2^n − k` with `k^p ≡ k (mod n)`
(then `n·p ∈ A k` by `adjoin_prime_of_dvd`), iteration from a single
seed produces arbitrarily large elements — infinitude with no analytic
input beyond the adjoinability hypothesis itself.

- `AdjoinableHyp k`: ∀ n∈A k, 1≤n, ∃ adjoins prime.
- `AdjoinableAboveHyp k B`: eventual form (necessary: at n=5,k=27,
  2^5−27=5 has only prime factor 5∣n, so global form fails there).
- `solutionSet_infinite_of_adjoinableAbove`: seed + eventual adjoinability
  ⟹ `(solutionSet k).Infinite`.
- k=27 conditional corollary from the certified seed 5.

Both hypotheses remain **open** (Phase 33 S1/S2: chain computations +
obstruction analysis). No infinitude is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- **Adjoinability hypothesis (global form).** WARNING (Phase 33 S2 audit):
false for k=36 (n=2), k=6 (n=2), k=−3 (n=5), k=27 (n=5) by explicit
complete-factorisation witnesses; use the eventual form below. -/
def AdjoinableHyp (k : ℤ) : Prop :=
  ∀ n ∈ A k, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ ¬ p ∣ n ∧
    (p : ℤ) ∣ (2 : ℤ) ^ n - k ∧ k ^ p ≡ k [ZMOD (n : ℤ)]

/-- **Adjoinability hypothesis (eventual form, bound B).** -/
def AdjoinableAboveHyp (k : ℤ) (B : ℕ) : Prop :=
  ∀ n ∈ A k, B ≤ n → ∃ p : ℕ, p.Prime ∧ ¬ p ∣ n ∧
    (p : ℤ) ∣ (2 : ℤ) ^ n - k ∧ k ^ p ≡ k [ZMOD (n : ℤ)]

/-- Iteration step: adjoinable prime grows the element (global form). -/
theorem exists_gt_mem_A_of_adjoinableHyp {k : ℤ} (h : AdjoinableHyp k)
    {n : ℕ} (hn : n ∈ A k) (hn1 : 1 ≤ n) :
    ∃ m ∈ A k, n < m := by
  obtain ⟨p, hp, hpndvd, hpdvd, hkpow⟩ := h n hn hn1
  refine ⟨n * p, adjoin_prime_of_dvd hn hp hpndvd hpdvd hkpow, ?_⟩
  have hp2 : 2 ≤ p := hp.two_le
  have h2 : 2 * n ≤ n * p := by
    calc 2 * n = n * 2 := by ring
      _ ≤ n * p := Nat.mul_le_mul_left n hp2
  omega

/-- Iteration step (eventual form). -/
theorem exists_gt_mem_A_of_adjoinableAboveHyp {k : ℤ} {B n : ℕ}
    (h : AdjoinableAboveHyp k B) (hn : n ∈ A k) (hn1 : 1 ≤ n) (hnB : B ≤ n) :
    ∃ m ∈ A k, n < m ∧ B ≤ m := by
  obtain ⟨p, hp, hpndvd, hpdvd, hkpow⟩ := h n hn hnB
  refine ⟨n * p, adjoin_prime_of_dvd hn hp hpndvd hpdvd hkpow, ?_, ?_⟩
  · have hp2 : 2 ≤ p := hp.two_le
    have h2 : 2 * n ≤ n * p := by
      calc 2 * n = n * 2 := by ring
        _ ≤ n * p := Nat.mul_le_mul_left n hp2
    omega
  · refine le_trans hnB ?_
    calc n = n * 1 := (mul_one n).symm
      _ ≤ n * p := Nat.mul_le_mul_left n hp.one_le

/-- **Infinitude from one seed + global adjoinability.** -/
theorem solutionSet_infinite_of_adjoinableHyp {k : ℤ} (hk1 : k ≠ 1) (h : AdjoinableHyp k)
    (hseed : ∃ n ∈ A k, 1 ≤ n) :
    (solutionSet k).Infinite := by
  have key : ∀ s : ℕ, ∃ n ∈ A k, s ≤ n ∧ 1 ≤ n := by
    intro s
    induction s with
    | zero =>
        obtain ⟨n, hn, hn1⟩ := hseed
        exact ⟨n, hn, Nat.zero_le _, hn1⟩
    | succ s ih =>
        obtain ⟨n, hn, hsn, hn1⟩ := ih
        obtain ⟨p, hp, hpndvd, hpdvd, hkpow⟩ := h n hn hn1
        refine ⟨n * p, adjoin_prime_of_dvd hn hp hpndvd hpdvd hkpow, ?_, Nat.mul_pos hn1 hp.pos⟩
        have hp2 : 2 ≤ p := hp.two_le
        have h1 : n * 1 ≤ n * p := Nat.mul_le_mul_left n (by omega : 1 ≤ p)
        have h2 : n * p ≥ 2 * n := by
          calc 2 * n = n * 2 := by ring
            _ ≤ n * p := Nat.mul_le_mul_left n hp2
        omega
  rw [solutionSet_eq_A hk1] at *
  exact Set.infinite_of_forall_exists_gt (fun a => by
    obtain ⟨n, hn, hsn, -⟩ := key (a + 1)
    exact ⟨n, hn, by omega⟩)

/-- **Infinitude from one seed + eventual adjoinability.** -/
theorem solutionSet_infinite_of_adjoinableAboveHyp {k : ℤ} (hk1 : k ≠ 1) {B : ℕ}
    (h : AdjoinableAboveHyp k B)
    (hseed : ∃ n ∈ A k, B ≤ n ∧ 1 ≤ n) :
    (solutionSet k).Infinite := by
  obtain ⟨n₀, hn₀, hn₀B, hn₀1⟩ := hseed
  have key : ∀ s : ℕ, ∃ n ∈ A k, s ≤ n ∧ B ≤ n ∧ 1 ≤ n := by
    intro s
    induction s with
    | zero => exact ⟨n₀, hn₀, Nat.zero_le _, hn₀B, hn₀1⟩
    | succ s ih =>
        obtain ⟨n, hn, hsn, hnB, hn1⟩ := ih
        obtain ⟨m, hm, hnm, hmB⟩ :=
          exists_gt_mem_A_of_adjoinableAboveHyp h hn hn1 hnB
        refine ⟨m, hm, ?_, hmB, le_trans hn1 hnm.le⟩
        omega
  rw [solutionSet_eq_A hk1] at *
  exact Set.infinite_of_forall_exists_gt (fun a => by
    obtain ⟨n, hn, hsn, -, -⟩ := key (a + 1)
    exact ⟨n, hn, by omega⟩)

/-- **k=27 conditional infinitude via adjoin iteration** (seed
`174934013 ∈ A 27`, Phase 9/Phase 25 census; eventual adjoinability at
B=174934013 open — heuristically false conditional on infinitude per
Phase 33 S2 audit, since E[#qualifying primes] ≈ ω(2^n−k)/φ(D_n) → 0).
The B=5 form would be vacuous: `AdjoinableAboveHyp 27 5` is **false**
(n=5 is dead: 2^5−27=5, only prime factor divides n). -/
theorem solutionSet_infinite_27_of_adjoinableAboveHyp
    (h : AdjoinableAboveHyp 27 174934013) :
    (solutionSet 27).Infinite :=
  solutionSet_infinite_of_adjoinableAboveHyp (by norm_num) h
    ⟨174934013, mem_A_27_174934013, le_refl 174934013, by norm_num⟩

end ProofGen.Erdos479
