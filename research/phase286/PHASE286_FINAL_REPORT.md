# Phase 286 — Final Report

**Module:** [`Phase286MersenneMargin.lean`](../../ProofGen/Erdos479/Phase286MersenneMargin.lean)
**Plan:** Mersenne/order scout Move 1 (AP margin capstone).

## What was done

**A named open input is closed:**

```lean
theorem mersenneMaxPrimeFacHyp_proved : MersenneMaxPrimeFacHyp

theorem half_add_one_le_of_residual_failure_mod_eight_four {m i : ℕ}
    (hm : 20 ≤ m) (hres : MersenneResidual m) (h8 : m % 8 = 4)
    (hfail : Nat.maxPrimeFac (2 ^ m - 1) ≤ m + i) (him : i < m) :
    m / 2 + 1 ≤ i
```

`MersenneMaxPrimeFacHyp` (`Phase240PPowTwo.lean:248`) says that for every
fixed `i`, the greatest prime factor of `2^m − 1` eventually beats `m + i`.

- On the residual class `m ≡ 4 (mod 8)`, `m ≥ 20`, the two-Bang AP
  dichotomy (`prime_and_orders_of_residual_failure_mod_eight_four`) gives
  the prime `q = 3m/2 + 1` with `orderOf (2 : ZMod q) ∈ {m/4, m/2}`. Both
  divide `m` (as `4 ∣ m`), so `q ∣ 2^m − 1`, and a barrier failure
  `P ≤ m + i` forces `q ≤ m + i`, i.e. `m/2 + 1 ≤ i`; with `m ≥ 2i + 2`
  this is impossible.
- The `m ≡ 2 (mod 8)` residual class is killed by V1
  (`add_lt_maxPrimeFac_of_mersenneResidual_mod_eight_two`), and the
  non-residual class by `2m + 1 ≤ P`
  (`two_mul_add_one_le_maxPrimeFac_of_not_residual`).

## Verification

- Single-file: `lake env lean ProofGen/Erdos479/Phase286MersenneMargin.lean` → exit 0, no warnings.
- Full gate: `lake build` → exit 0, 19310 jobs, zero errors, zero `sorry` warnings.
- Axiom audit: 27747 declarations, 0 non-standard; `mersenneMaxPrimeFacHyp_proved` depends only on `[propext, Classical.choice, Quot.sound]`.
- Marker scan on the file: 0 hits.

## Consequences

- `MersenneMaxPrimeFacHyp` is no longer an open input. Earlier docstrings
  calling it open/Stewart-strength (`Phase240:243-247`, `Phase249:43`,
  `Phase268:38`, `Phase269:43`) are stale descriptions of history.
- Erdős 479 itself remains OPEN: this removes the Mersenne barrier input,
  not the analytic PIT/abc-type inputs of the terminal chain.
