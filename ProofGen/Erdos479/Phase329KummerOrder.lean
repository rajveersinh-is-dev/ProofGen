module

public import ProofGen.Erdos479.Phase263KummerCharRep
public import ProofGen.Erdos479.Phase237OrbitCanon

/-!
# Erdős Problem 479: Phase 329 -- the *order* of the Kummer value at `a = 4`

## What this file proves

At `a = 4`, the opaque Phase 169 Kummer value `powResidueVal169 p ℓ 4`
(`Classical.choose` of `exists_powResidueVal169`, `Phase169AvgCheb.lean:279`)
and the explicit multiplicative Kummer character
`kummerCharMod237 p ℓ ((4 : ℤ) : ZMod p)` (`Phase237KummerCharRep.lean:124`)
have the **same multiplicative order**:

`orderOf_powResidueVal169_four_eq237`:

`orderOf (powResidueVal169 p ℓ 4) = orderOf (kummerCharMod237 p ℓ ((4 : ℤ) : ZMod p))`

for prime `ℓ`, prime `p` with `2ℓ ∣ p - 1`.

## Why it holds (and what it does NOT give)

Both values are `ℓ`-th roots of unity at `a = 4`:

* `powResidueVal169 p ℓ 4` by the square clause of the Phase 169 spec
  (`powResidueVal169_spec ... .2.2 rfl`);
* `kummerCharMod237 p ℓ 4 = χ(2)²`, so its `ℓ`-th power is `χ(2)^(2ℓ) = 1`.

Hence each order divides the prime `ℓ`, so each order is `1` or `ℓ`, and it is
`1` exactly when the value is `1`.  The two values share their `1`-fibre
(`powResidueVal169_eq_one_iff_kummerChar237`), so the orders agree.

This is an *order* (equivalently, order-fibre count) statement only.  It is
**not** the exact character value `powResidueVal169 p ℓ 4 = kummerCharMod237 p ℓ 4`:
that identity `KummerCharRep237` is a documented NO-GO from the tree's
information (the value is an opaque `Classical.choice`; the spec admits several
witnesses, see `Phase263KummerCharRep.lean`).  The order equality is exactly the
part that is invariant under that ambiguity.

No character sum is bounded and no infinitude is claimed: **Erdős 479 remains
OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- **Elements of `μ_ℓ` (`ℓ` prime) with the same `1`-fibre have the same order.**
Each order divides `ℓ`, hence is `1` or `ℓ`; it equals `1` exactly on the
`1`-fibre (`orderOf_eq_one_iff`), which the two elements share. -/
theorem orderOf_eq_of_pow_eq_one_of_iff329 {x y : ℂ} {ℓ : ℕ} (hℓp : ℓ.Prime)
    (hx : x ^ ℓ = 1) (hy : y ^ ℓ = 1) (h1 : x = 1 ↔ y = 1) :
    orderOf x = orderOf y := by
  by_cases hy1 : y = 1
  · -- both are `1`
    have hx1 : x = 1 := h1.mpr hy1
    simp only [hy1, hx1, orderOf_one]
  · -- neither is `1`: both have order `ℓ`
    have hx1 : x ≠ 1 := fun h => hy1 (h1.mp h)
    have hxo : orderOf x = ℓ := by
      rcases (Nat.dvd_prime hℓp).mp (orderOf_dvd_iff_pow_eq_one.mpr hx) with h | h
      · exact absurd (orderOf_eq_one_iff.mp h) hx1
      · exact h
    have hyo : orderOf y = ℓ := by
      rcases (Nat.dvd_prime hℓp).mp (orderOf_dvd_iff_pow_eq_one.mpr hy) with h | h
      · exact absurd (orderOf_eq_one_iff.mp h) hy1
      · exact h
    rw [hxo, hyo]

/-- **Order equality at `a = 4`.**  For prime `ℓ`, prime `p` with `2ℓ ∣ p - 1`,
the opaque value `powResidueVal169 p ℓ 4` and the explicit character value
`kummerCharMod237 p ℓ 4` have the same order.

Both are in `μ_ℓ` (`ℓ`-th roots of unity) and share their `1`-fibre:
* `powResidueVal169 p ℓ 4` is in `μ_ℓ` by the `a = 4` clause of the spec;
* `kummerCharMod237 p ℓ 4 = χ(2)²`, and `χ` takes values in `μ_{2ℓ}`;
* their `1`-fibres agree by `powResidueVal169_eq_one_iff_kummerChar237`.

Since `ℓ` is prime every order dividing `ℓ` is `1` or `ℓ`, and the `1`-fibre
decides which; `orderOf_eq_of_pow_eq_one_of_iff329` packages this. -/
theorem orderOf_powResidueVal169_four_eq237 {p ℓ : ℕ} (hℓp : ℓ.Prime) (hp : p.Prime)
    (hdvd : 2 * ℓ ∣ p - 1) :
    orderOf (powResidueVal169 p ℓ 4) =
      orderOf (kummerCharMod237 p ℓ ((4 : ℤ) : ZMod p)) := by
  have hℓ : 0 < ℓ := hℓp.pos
  -- `p ≥ 3`, so `4` is a unit mod `p`
  have hp3 : 3 ≤ p := by
    have hp2 : 2 ≤ p := hp.two_le
    have h1 : 2 * ℓ ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
    have h2 : 2 ≤ ℓ := hℓp.two_le
    omega
  have h4 : ((4 : ℤ) : ZMod p) ≠ 0 := four_intCast_ne_zero263 hp hp3
  -- shared `1`-fibre
  have h1fib : powResidueVal169 p ℓ 4 = 1 ↔
      kummerCharMod237 p ℓ ((4 : ℤ) : ZMod p) = 1 :=
    powResidueVal169_eq_one_iff_kummerChar237 hℓ hp hdvd h4
  -- the opaque value lies in `μ_ℓ`
  have hzℓ : (powResidueVal169 p ℓ 4) ^ ℓ = 1 :=
    (powResidueVal169_spec p ℓ 4 hℓ hp hdvd h4).2.2 rfl
  -- the character value lies in `μ_ℓ`: `χ(4) = χ(2)²` and `χ(2)^(2ℓ) = 1`
  have h2ne : (2 : ZMod p) ≠ 0 := by
    have h2' : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have hle := Nat.le_of_dvd (by norm_num) hd
      omega
    simpa using h2'
  have hχℓ : (kummerCharMod237 p ℓ ((4 : ℤ) : ZMod p)) ^ ℓ = 1 := by
    have hχ2 : (kummerCharMod237 p ℓ (2 : ZMod p)) ^ (2 * ℓ) = 1 :=
      kummerCharMod237_pow_eq_one hp hℓ hdvd h2ne
    have h4eq : ((4 : ℤ) : ZMod p) = (2 : ZMod p) * (2 : ZMod p) := by
      push_cast
      norm_num
    rw [h4eq, map_mul]
    calc (kummerCharMod237 p ℓ (2 : ZMod p) * kummerCharMod237 p ℓ (2 : ZMod p)) ^ ℓ
        = kummerCharMod237 p ℓ (2 : ZMod p) ^ (2 * ℓ) := by
          rw [mul_pow, ← pow_add]
          ring_nf
      _ = 1 := hχ2
  exact orderOf_eq_of_pow_eq_one_of_iff329 hℓp hzℓ hχℓ h1fib

/-- The explicit Kummer character value packaged as a `z`-function
`ℕ → ℕ → ℤ → ℂ` for the orbit count: `kummerCharVal237 p ℓ a = χ_p(a)` with
`χ = kummerCharMod237`.  (A named definition keeps the applications opaque, so
the orbit-count rewrites below are syntactic.) -/
noncomputable def kummerCharVal237 (p ℓ : ℕ) (a : ℤ) : ℂ :=
  kummerCharMod237 p ℓ (a : ZMod p)

/-- **Order-fibre counts agree at `a = 4`.**  For prime `ℓ`, any AP cut-off `X`
and exception set `E`, the orbit count `O_d` (`orbitCount235`) of the opaque
value `powResidueVal169` equals that of the explicit character values
`kummerCharVal237` (`= fun p ℓ a => kummerCharMod237 p ℓ (a : ZMod p)`).

Both `z`-values are `2ℓ`-th roots of unity on the AP (the spec's first clause
and `kummerCharMod237_pow_eq_one`), so each `O_d` is the cardinality of the
order-`d` fibre (`orbitCount235_eq_card_filter_orderOf237`); the fibres agree
because the orders agree pointwise (`orderOf_powResidueVal169_four_eq237`). -/
theorem orbitCount235_powResidueVal169_eq_kummerChar237 {X ℓ : ℕ} (hℓp : ℓ.Prime)
    (E : Finset ℕ) (d : ℕ) :
    orbitCount235 powResidueVal169 X ℓ 4 E d =
      orbitCount235 kummerCharVal237 X ℓ 4 E d := by
  have hℓ : 0 < ℓ := hℓp.pos
  -- `4` is a unit mod every prime `p` in the AP
  have h4ne : ∀ {p : ℕ}, p.Prime → 2 * ℓ ∣ p - 1 → ((4 : ℤ) : ZMod p) ≠ 0 := by
    intro p hpp hdvd
    have h2p : 2 ≤ p := hpp.two_le
    have h2 : 2 ≤ ℓ := hℓp.two_le
    have h1 : 2 * ℓ ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
    exact four_intCast_ne_zero263 hpp (by omega)
  have hz169 : ∀ p ∈ apFinset169 X ℓ E, (powResidueVal169 p ℓ 4) ^ (2 * ℓ) = 1 := by
    intro p hp
    rw [mem_apFinset169] at hp
    obtain ⟨-, -, hpp, -, hdvd⟩ := hp
    exact (powResidueVal169_spec p ℓ 4 hℓ hpp hdvd (h4ne hpp hdvd)).1
  have hzχ : ∀ p ∈ apFinset169 X ℓ E, (kummerCharVal237 p ℓ 4) ^ (2 * ℓ) = 1 := by
    intro p hp
    rw [mem_apFinset169] at hp
    obtain ⟨-, -, hpp, -, hdvd⟩ := hp
    show (kummerCharMod237 p ℓ ((4 : ℤ) : ZMod p)) ^ (2 * ℓ) = 1
    exact kummerCharMod237_pow_eq_one hpp hℓ hdvd (h4ne hpp hdvd)
  rw [orbitCount235_eq_card_filter_orderOf237 (z := powResidueVal169) hℓ hz169 d,
    orbitCount235_eq_card_filter_orderOf237 (z := kummerCharVal237) hℓ hzχ d]
  have hf : (apFinset169 X ℓ E).filter (fun p => orderOf (powResidueVal169 p ℓ 4) = d)
      = (apFinset169 X ℓ E).filter (fun p => orderOf (kummerCharVal237 p ℓ 4) = d) := by
    apply Finset.filter_congr
    intro p hp
    rw [mem_apFinset169] at hp
    obtain ⟨-, -, hpp, -, hdvd⟩ := hp
    show orderOf (powResidueVal169 p ℓ 4) = d ↔
      orderOf (kummerCharMod237 p ℓ ((4 : ℤ) : ZMod p)) = d
    rw [orderOf_powResidueVal169_four_eq237 hℓp hpp hdvd]
  rw [hf]

end ProofGen.Erdos479
