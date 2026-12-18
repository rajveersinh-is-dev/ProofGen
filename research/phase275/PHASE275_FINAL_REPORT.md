# Phase 275 — Final Report

**Module:** [`Phase275TwoAdicSplit.lean`](../../ProofGen/Erdos479/Phase275TwoAdicSplit.lean)
**Plan:** `research/wave21/SIGNED_BUDGET_NEXT.md` §M2 (the two-adic split).

## What was done

Two of the five memo statements are true and are proved exactly; the
other three conflate the 2-part of the modulus `d = ordFour p` with the
2-part of the unit group `(ZMod d)ˣ` (whose order `φ(d)` is even
whenever `d > 2`, including odd `d`) and are **false as written**.

Proved (kernel-checked, standard axioms):

- `orderOf_two_dvd_two_mul_pred` (M2.1): for a retained prime,
  `ord_q(2) ∣ 2(p-1)`.
- `twoPowPart_orderOf_four_eq_of_dvd_two_pow_add_one` (M2.2): on the
  `+` side `q ∣ 2^(p-1) + 1`, the 2-adic valuation of `ord_q(4)` equals
  that of `p - 1` exactly.

Refuted (documented in the header, not weakened):

- M2.3: `p = 13`, `q = 17` gives `d = 6`, `17 ∣ 2^12 + 1`,
  `17 ∈ bigPrimeDivsFour`, but the order-2 character satisfies
  `χ(17) = χ(5) = -1`.
- M2.4: at `p = 7` (`d = 3`, `bigPrimeDivsFour = {13}`) the left side
  is `1` while the right side is `0`.
- M2.5: at `p = 7`, `d = 3` is odd but `φ(3) = 2`, so the 2-primary
  filter is `{1, χ}` with `χ` of order 2 and the erased sum is `1 ≠ 0`.

## Verification

- Single-file: `lake env lean ProofGen/Erdos479/Phase275TwoAdicSplit.lean` → exit 0, no warnings.
- Full gate: `lake build` → exit 0, 19288 jobs, zero errors, zero `sorry` warnings.
- Axiom audit: 27730 declarations, 0 non-standard.

## Remaining obligations

The 2-primary half does not determine the sign of the signed budget
(the odd-primary part is the obstruction). `SignedEquidHypFour` /
`HTADFour` remain open. Erdős 479 remains OPEN.
