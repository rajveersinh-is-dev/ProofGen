# Phase 302 — Final Report

**Module:** [`Phase302ExceptionEmpty.lean`](../../ProofGen/Erdos479/Phase302ExceptionEmpty.lean)
**Plan:** `E4'`/`Ek'` exception-set audit (full-range emptiness).

## What was done

The two exception conjuncts of `PerLevelKummerDevFour` were known only on the BV
range (Phase 291).  This phase proves the intersections are empty on the full
range, by showing the exceptional primes never split completely.

```lean
theorem orderOf_two_zmod_ne_one {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) :
    orderOf (2 : ZMod ℓ) ≠ 1

theorem fcyc_inertiaDeg_two_of_lcm ... : 𝔓.inertiaDeg ℤ = orderOf (2 : ZMod ℓ)
theorem fcyc_ramificationIdx_ell_of_lcm ... : 𝔓.ramificationIdx ℤ = ℓ - 1

theorem not_splitCompletely_M4_two {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) (k : ℤ) :
    ¬ splitCompletely (M4 ℓ k) 2
theorem not_splitCompletely_M4_ell {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) (k : ℤ) :
    ¬ splitCompletely (M4 ℓ k) ℓ

theorem card_splitPrimesLe_inter_E4'_eq_zero {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    ((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ) = 0

theorem not_splitCompletely_Mk_two ... / not_splitCompletely_Mk_ell ...
theorem fcyc_split_of_Mk_split ...
theorem card_splitPrimesLe_inter_Ek'_eq_zero_of_maxPrimeFac_lt {ℓ : ℕ} (hℓ : ℓ.Prime)
    (h3 : 3 ≤ ℓ) {k : ℤ} (hk : k ≠ 0) (hk' : Nat.maxPrimeFac k.natAbs < ℓ) (X : ℕ) :
    ((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ) = 0
```

Proof idea: in `Fcyc = ℚ(ζ_{2ℓ})`, `2` has inertia degree `orderOf (2 : ZMod ℓ) ≠ 1`
and `ℓ` has ramification index `ℓ − 1 ≥ 2`; complete splitting needs both `= 1`,
so neither splits in `M4`/`Mk`.  Since `E4' ⊆ {2, ℓ}` and `Ek' ⊆ {2, ℓ} ∪ pf(k)`,
the intersections are empty.

## Honest hypotheses

- `card_splitPrimesLe_inter_E4'_eq_zero` carries an extra `hk : k ≠ 0`
  (required by `E4'_subset`); the `k = 0` case would need separate
  discriminant/conductor work.
- The `Ek'` statement is empty only under `maxPrimeFac k.natAbs < ℓ`
  (for `ℓ ≤ maxPrimeFac k` the intersection is not empty in general).

## Verification

- Single-file: `lake env lean ProofGen/Erdos479/Phase302ExceptionEmpty.lean` → exit 0, no errors.
- Full gate: `lake build` → exit 0, 19340 jobs, zero errors, zero `sorry` warnings.
- Axiom audit: 27791 declarations, 0 non-standard; all new theorems depend only on `[propext, Classical.choice, Quot.sound]`.
- Marker scan on the file: 0 hits.

## Remaining obligations

This empties only the exception terms of `PerLevelKummerDevFour`.  The AP terms
(BDH/BV primitive mass) and the Kummer terms remain open, so the split wall and
Erdős 479 remain OPEN.
