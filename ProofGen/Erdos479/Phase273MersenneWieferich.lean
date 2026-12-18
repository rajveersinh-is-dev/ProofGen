module

public import ProofGen.Erdos479.Phase268MersenneRestrict

/-!
# Erdős Problem 479: Phase 273 — primitive base-2 Wieferich growth on the surviving class

Implements move V4 of `research/wave21/MERSENNE_NEXT.md` §2.4.

On the surviving class `m ≡ 4 (mod 8)` of `MersenneResidual m`, the Phase-256
shape `Φ_m(2) = (m+1)^a · U` with `U ∣ m` combined with the Phase-268
polynomial gain `m (m+1)^A < Φ_m(2)` forces the `(m+1)`-adic exponent
`a = v_{m+1}(Φ_m(2))` to exceed every fixed `A`
(`factorization_gt_of_residual_failure_mod_eight_four`).  For `A = 1` this
gives `(m+1)^2 ∣ Φ_m(2) ∣ 2^m − 1`, i.e. `m + 1` is a base-2 Wieferich prime
(`wieferichTwo_of_residual_failure_mod_eight_four`).

Erdős 479 remains **OPEN**: nothing here claims that a counterexample exists,
that the surviving class is nonempty, or that any Wieferich prime of this shape
is realized; `WieferichTwo` is only a conclusion under a barrier failure.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- Base-2 Wieferich predicate: `q ^ 2 ∣ 2 ^ (q - 1) - 1` (standard definition;
distinct from `wieferichOrderPrimes`, which concerns order lifting in `A k`). -/
def WieferichTwo (q : ℕ) : Prop := q ^ 2 ∣ 2 ^ (q - 1) - 1

/-- The Phase-268 V3 threshold witness: a bound beyond which
`m (m + 1) ^ A < Φ_m(2)` for `m ≡ 4 (mod 8)`. -/
noncomputable def MersenneModEightWitness (A : ℕ) : ℕ :=
  Classical.choose (mul_pow_lt_cycloBNatAbs_two_of_mod_eight_four A)

/-- Specification of `MersenneModEightWitness`. -/
theorem mersenneModEightWitness_spec {A m : ℕ} (hm : MersenneModEightWitness A ≤ m)
    (h8 : m % 8 = 4) : m * (m + 1) ^ A < cycloBNatAbs 2 m :=
  Classical.choose_spec (mul_pow_lt_cycloBNatAbs_two_of_mod_eight_four A) m hm h8

/-- **Core step of V4.**  Under barrier failure at a residual `m ≡ 4 (mod 8)`
beyond the V3 threshold, the `(m + 1)`-adic exponent of `Φ_m(2)` exceeds `A`:
otherwise `Φ_m(2) = (m+1)^a · U ≤ (m+1)^A · m` (as `U ∣ m`), contradicting V3. -/
theorem factorization_gt_of_residual_failure_aux (A : ℕ) {m i : ℕ}
    (hm : MersenneModEightWitness A ≤ m) (hres : MersenneResidual m)
    (h8 : m % 8 = 4) (hfail : Nat.maxPrimeFac (2 ^ m - 1) ≤ m + i) (him : i < m) :
    A < (cycloBNatAbs 2 m).factorization (m + 1) := by
  have hm4 : 4 ≤ m := by
    rw [← h8]
    exact Nat.mod_le m 8
  have hm3 : 3 ≤ m := by omega
  have hlt := mersenneModEightWitness_spec hm h8
  by_contra hcon
  push Not at hcon
  obtain ⟨U, hU, hmul⟩ := residual_failure_cyclo_shape hm3 hres hfail him
  have hUle : U ≤ m := Nat.le_of_dvd (by omega) hU
  have hpow : (m + 1) ^ (cycloBNatAbs 2 m).factorization (m + 1) ≤ (m + 1) ^ A :=
    Nat.pow_le_pow_right (by omega) hcon
  have hle : cycloBNatAbs 2 m ≤ m * (m + 1) ^ A := by
    rw [← hmul]
    calc (m + 1) ^ (cycloBNatAbs 2 m).factorization (m + 1) * U
        ≤ (m + 1) ^ A * m := Nat.mul_le_mul hpow hUle
      _ = m * (m + 1) ^ A := by rw [mul_comm]
  exact absurd hlt (not_lt.mpr hle)

/-- **V4, unbounded order** (wave-21): on the surviving class, a barrier failure
forces the `(m + 1)`-adic exponent of `Φ_m(2)` past every fixed `A`. -/
theorem factorization_gt_of_residual_failure_mod_eight_four (A : ℕ) :
    ∃ M : ℕ, ∀ m i : ℕ, M ≤ m → MersenneResidual m → m % 8 = 4 →
      Nat.maxPrimeFac (2 ^ m - 1) ≤ m + i → i < m →
      A < (cycloBNatAbs 2 m).factorization (m + 1) :=
  ⟨max (MersenneModEightWitness A) 4, fun _m _i hm hres h8 hfail him =>
    factorization_gt_of_residual_failure_aux A (le_trans (le_max_left _ _) hm) hres h8
      hfail him⟩

/-- The V3 threshold witness for `A = 1`. -/
noncomputable def M1 : ℕ := MersenneModEightWitness 1

/-- **V4, Wieferich form** (wave-21): a barrier failure at a residual
`m ≡ 4 (mod 8)` makes `m + 1` a base-2 Wieferich prime.  The exponent bound at
`A = 1` gives `(m+1)^2 ∣ Φ_m(2)`, and `Φ_m(2) ∣ 2^m − 1` by the product
formula, with `m = (m + 1) - 1`. -/
theorem wieferichTwo_of_residual_failure_mod_eight_four {m i : ℕ}
    (hm : M1 ≤ m) (hres : MersenneResidual m) (h8 : m % 8 = 4)
    (hfail : Nat.maxPrimeFac (2 ^ m - 1) ≤ m + i) (him : i < m) :
    WieferichTwo (m + 1) := by
  have ha : 1 < (cycloBNatAbs 2 m).factorization (m + 1) :=
    factorization_gt_of_residual_failure_aux 1 hm hres h8 hfail him
  have hm4 : 4 ≤ m := by
    rw [← h8]
    exact Nat.mod_le m 8
  have hm3 : 3 ≤ m := by omega
  obtain ⟨U, hU, hmul⟩ := residual_failure_cyclo_shape hm3 hres hfail him
  have h2 : 2 ≤ (cycloBNatAbs 2 m).factorization (m + 1) := by omega
  have hdvd_pow : (m + 1) ^ 2 ∣ cycloBNatAbs 2 m := by
    rw [← hmul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (m + 1) h2) U
  have hm0 : m ≠ 0 := by omega
  have hdvd_mersenne : cycloBNatAbs 2 m ∣ 2 ^ m - 1 := by
    have hprod := prod_cycloBNatAbs_eq (b := 2) (N := m) (by norm_num) (by omega)
    rw [← hprod]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors_self m hm0)
  have hdvd : (m + 1) ^ 2 ∣ 2 ^ m - 1 := dvd_trans hdvd_pow hdvd_mersenne
  show (m + 1) ^ 2 ∣ 2 ^ ((m + 1) - 1) - 1
  rwa [Nat.add_sub_cancel]

end ProofGen.Erdos479
