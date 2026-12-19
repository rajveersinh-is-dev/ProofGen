# Phase 329 Final Report

**Module:** [`Phase329KummerOrder.lean`](../../ProofGen/Erdos479/Phase329KummerOrder.lean)
**Plan:** `KummerCharRep237` scout Move 1 (order equality at `a = 4`).

## What was done

```lean
theorem orderOf_eq_of_pow_eq_one_of_iff329 {x y : ℂ} {ℓ : ℕ} (hℓp : ℓ.Prime)
    (hx : x ^ ℓ = 1) (hy : y ^ ℓ = 1) (h1 : x = 1 ↔ y = 1) :
    orderOf x = orderOf y

theorem orderOf_powResidueVal169_four_eq237 {p ℓ : ℕ} (hℓp : ℓ.Prime) (hp : p.Prime)
    (hdvd : 2 * ℓ ∣ p - 1) :
    orderOf (powResidueVal169 p ℓ 4) =
      orderOf (kummerCharMod237 p ℓ ((4 : ℤ) : ZMod p))

theorem orbitCount235_powResidueVal169_eq_kummerChar237 {X ℓ : ℕ} (hℓp : ℓ.Prime)
    (E : Finset ℕ) (d : ℕ) :
    orbitCount235 powResidueVal169 X ℓ 4 E d =
      orbitCount235 kummerCharVal237 X ℓ 4 E d
```

Both values are ℓ-th roots of unity (`z^ℓ = 1` from the spec's square clause;
`χ(4) = χ(2)²` so `χ(4)^ℓ = χ(2)^{2ℓ} = 1`), so each order is `1` or `ℓ`, decided by
the shared 1-fibre (`powResidueVal169_eq_one_iff_kummerChar237`,
`Phase237KummerCharRep.lean:255`).  Hence every order-fibre count - and the orbit
weighted statistic at `k = 4` - agrees for the opaque and explicit values.

## Verification

- Single-file: `lake env lean` exit 0, no warnings; marker hit docstring-only.
- Full gate: `lake build` exit 0, 19394 jobs, zero `sorry` warnings.
- Axiom audit: 27854 declarations, 0 non-standard; standard axioms only.

## Remaining obligations

This matches the order, not the exact character value (documented NO-GO: the value is
an opaque `Classical.choose` whose spec admits two values).  It bounds nothing and
gives no infinitude.  Erdős 479 remains OPEN.
