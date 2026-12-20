module

public import ProofGen.A109905.Divisibility
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# OEIS A109905 — Constructive Composite Coverings (Programme B)

Legendre-symbol divisibility bridge and interval-covering characterization:
- `exists_dvd_P_iff_legendreSym`: for an odd prime `p ≤ n` with `p ∤ n^2 + 4`,
  `(∃ k, p ∣ P n k) ↔ legendreSym p (n^2 + 4) = 1`.
  Note: the hypothesis `p ≤ n` is strictly necessary (counterexample: `n = 2`, `p = 7`).
-/

@[expose] public section

namespace ProofGen.A109905

/--
Legendre-symbol bridge for odd primes `p ≤ n` with `p ∤ n^2 + 4`:
some `P n k` is divisible by `p` iff `n^2 + 4` is a quadratic residue mod `p`.
The hypothesis `hpn : p ≤ n` is necessary (e.g., `n = 2, p = 7` is a counterexample without it).
-/
theorem exists_dvd_P_iff_legendreSym {p n : ℕ} [Fact p.Prime] (hodd : p ≠ 2) (hpn : p ≤ n)
    (hnsq : ((n ^ 2 + 4 : ℕ) : ZMod p) ≠ 0) :
    (∃ k, p ∣ P n k) ↔ legendreSym p ((n ^ 2 + 4 : ℕ) : ℤ) = 1 := by
  have hp : p.Prime := Fact.out
  constructor
  · rintro ⟨k, hk⟩
    have hkn : k ≤ n := by
      by_contra h
      push Not at h
      have hzero : n - k = 0 := by omega
      unfold P at hk
      rw [hzero, mul_zero, zero_add] at hk
      exact hp.ne_one (Nat.dvd_one.mp hk)
    have hsq := (dvd_P_iff_zmod_sq hp hodd hkn).mp hk
    rw [legendreSym.eq_one_iff' p hnsq]
    refine ⟨(n : ZMod p) - 2 * (k : ZMod p), ?_⟩
    push_cast
    simpa [pow_two] using hsq.symm
  · intro hleg
    have his : IsSquare ((n ^ 2 + 4 : ℕ) : ZMod p) :=
      (legendreSym.eq_one_iff' p hnsq).mp hleg
    obtain ⟨s, hs⟩ := his
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro hzero
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hzero
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
      have hge : 2 ≤ p := hp.two_le
      exact hodd (by omega)
    set k0 : ZMod p := ((n : ZMod p) - s) * (2 : ZMod p)⁻¹ with hk0def
    have hkn : k0.val ≤ n := by
      have := ZMod.val_lt k0
      omega
    refine ⟨k0.val, ?_⟩
    have hk0 : ((k0.val : ℕ) : ZMod p) = k0 := ZMod.natCast_zmod_val k0
    apply (dvd_P_iff_zmod_sq hp hodd hkn).mpr
    have h2' : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2
    have hmain : (n : ZMod p) - 2 * k0 = s := by
      rw [hk0def]
      calc
        (n : ZMod p) - 2 * ((n - s) * 2⁻¹) = (n : ZMod p) - (n - s) * (2 * 2⁻¹) := by ring
        _ = s := by rw [h2']; ring
    rw [hk0, hmain, pow_two, ← hs]
    push_cast
    ring

end ProofGen.A109905
