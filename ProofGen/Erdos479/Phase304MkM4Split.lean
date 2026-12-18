module

public import ProofGen.Erdos479.Phase128SplitChar

/-!
# Erdős Problem 479: Phase 304 — `Mk`/`M4` split-prime interface at `k = 4`

Interface lemmas relating the split-prime finsets of the two one-step
subfields

- `M4 ℓ k = ℚ(ζ_{2ℓ}, 4^{1/(2ℓ)})`, and
- `Mk ℓ k = ℚ(ζ_{2ℓ}, k^{1/(2ℓ)})`

outside the Phase 97 exception finsets `E4' ℓ k`, `Ek' ℓ k`.

At `k = 4` the two Kummer generators `4` and `k` coincide, so the split
criteria `splitCompletely_M4_iff_twoMul` / `splitCompletely_Mk_iff_twoMul`
(Phase 128) agree outside the exceptions; this is
`splitPrimesLe_Mk_four_eq_M4`.  In general, given a prime already split in
`M4`, splitting in `Mk` is equivalent to `(k · 4⁻¹)^e = 1` where
`e = (p - 1) / (2ℓ)` (`mem_splitPrimesLe_Mk_iff_ratio_of_mem_M4`), because
`4^e = 1` in that case.

No infinitude is claimed; Erdős 479 remains OPEN.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- At `k = 4` the split-prime finsets of `Mk ℓ 4` and `M4 ℓ 4` agree
outside the union of the exception finsets `E4' ℓ 4 ∪ Ek' ℓ 4`.  Both
membership criteria reduce to the same elementary condition
`2ℓ ∣ p - 1 ∧ 4^{(p-1)/(2ℓ)} = 1` (Phase 128). -/
theorem splitPrimesLe_Mk_four_eq_M4 {ℓ : ℕ} (hℓ : ℓ.Prime) (X : ℕ) :
    splitPrimesLe (Mk ℓ (4 : ℤ)) X \ (E4' ℓ 4 ∪ Ek' ℓ 4) =
      splitPrimesLe (M4 ℓ 4) X \ (E4' ℓ 4 ∪ Ek' ℓ 4) := by
  have hk : (4 : ℤ) ≠ 0 := by norm_num
  ext p
  simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
  constructor
  · rintro ⟨hpMk, hpE4, hpEk⟩
    obtain ⟨hp, hpX, h2l, h4⟩ := (mem_splitPrimesLe_Mk_iff hℓ hk hpEk).mp hpMk
    exact ⟨(mem_splitPrimesLe_M4_iff hℓ hk hpE4).mpr
      ⟨hp, hpX, h2l, by simpa using h4⟩, hpE4, hpEk⟩
  · rintro ⟨hpM4, hpE4, hpEk⟩
    obtain ⟨hp, hpX, h2l, h4⟩ := (mem_splitPrimesLe_M4_iff hℓ hk hpE4).mp hpM4
    exact ⟨(mem_splitPrimesLe_Mk_iff hℓ hk hpEk).mpr
      ⟨hp, hpX, h2l, by simpa using h4⟩, hpE4, hpEk⟩

/-- **Ratio criterion.** If `p` is split in `M4 ℓ k` and avoids both
exception finsets, then `p` is split in `Mk ℓ k` iff
`((k : ZMod p) * (4 : ZMod p)⁻¹) ^ ((p - 1) / (2ℓ)) = 1`.  Indeed `M4`
membership gives `4^e = 1` with `e = (p - 1) / (2ℓ)`, so the `k`-power
criterion is equivalent to the ratio criterion. -/
theorem mem_splitPrimesLe_Mk_iff_ratio_of_mem_M4 {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0)
    {X p : ℕ} (hpE4 : p ∉ E4' ℓ k) (hpEk : p ∉ Ek' ℓ k)
    (hp4 : p ∈ splitPrimesLe (M4 ℓ k) X) :
    p ∈ splitPrimesLe (Mk ℓ k) X ↔
      ((k : ZMod p) * (4 : ZMod p)⁻¹) ^ ((p - 1) / (2 * ℓ)) = 1 := by
  obtain ⟨hp, hpX, h2l, h4⟩ := (mem_splitPrimesLe_M4_iff hℓ hk hpE4).mp hp4
  -- `p ∉ E4'` forces `p ≠ 2` (`2 ∈ E4'`), hence `4` is invertible mod `p`.
  have hp2 : p ≠ 2 := by
    intro h
    apply hpE4
    rw [h]
    exact two_mem_E4prime hℓ k
  have hcop : Nat.Coprime 4 p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hdvd
    have h4 : p ∣ 2 ^ 2 := by
      rw [show (2 : ℕ) ^ 2 = 4 by norm_num]
      exact hdvd
    have hdvd2 : p ∣ 2 := hp.dvd_of_dvd_pow h4
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd2)
  have h4inv : (4 : ZMod p) * (4 : ZMod p)⁻¹ = 1 := by
    simpa using ZMod.coe_mul_inv_eq_one 4 hcop
  -- `4^e = 1` makes the inverse power trivial.
  have h4invpow : ((4 : ZMod p)⁻¹) ^ ((p - 1) / (2 * ℓ)) = 1 := by
    have h : ((4 : ZMod p)⁻¹) ^ ((p - 1) / (2 * ℓ)) * (4 : ZMod p) ^ ((p - 1) / (2 * ℓ))
        = 1 := by
      rw [← mul_pow, mul_comm ((4 : ZMod p)⁻¹) (4 : ZMod p), h4inv, one_pow]
    rwa [h4, mul_one] at h
  have hkey : ((k : ZMod p) * (4 : ZMod p)⁻¹) ^ ((p - 1) / (2 * ℓ))
      = (k : ZMod p) ^ ((p - 1) / (2 * ℓ)) := by
    rw [mul_pow, h4invpow, mul_one]
  rw [mem_splitPrimesLe_Mk_iff hℓ hk hpEk, hkey]
  constructor
  · rintro ⟨-, -, -, hk1⟩
    exact hk1
  · rintro hk1
    exact ⟨hp, hpX, h2l, hk1⟩

end ProofGen.Erdos479
