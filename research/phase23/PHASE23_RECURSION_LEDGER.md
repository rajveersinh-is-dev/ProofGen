# Phase 23 — Self-Recursion Ledger

Labels: [PROVED-LEAN | PROVED-INFORMAL | CONDITIONAL | COMPUTED | HEURISTIC | OPEN].

## Step R1 — HT-AD formalization

**C.** HT-AD (`νSum−Main=o(Main)`) ⟹ signed (any δ<1) ⟹ νSum→∞ given Main→∞.
**Verdict.** [PROVED-LEAN] both tracks, incl. general-δ forms. HT-AD is the
exact sufficient averaged form (S1 controls); strictly weaker than err=o.

## Step R2 — err=o ⟹ HT-AD

Per-prime `|ν_p−main_p|≤err_p` was proved inside Phase 15/16 proofs but only
one side exported. Extracted both sides [PROVED-LEAN], summed, concluded
HT-AD from err little-o. Note: err premise heuristically false (Phase 21
Parseval) — this is back-compatibility, not a route burden.

## Step R3 — k=−3 seed hunt (S1+S2)

Six certified seeds `{5,917,3223,62911,326329,395819}` [COMPUTED, powmod],
independent re-verification in the Phase 23 suite (25 records PASS).
Box p≤10⁶, q≤10⁷ complete: **no other reciprocal-pair seeds** (5/22164
admissible p hit). Kernel-formalized [PROVED-LEAN mem_A_neg_three_*].
Finite seeds do not imply infinitude (all supply theorems need ∀B).

## Step R4 — k=−3 dossier corrections (S2)

11/12 provenance corrected (Phase 12 spectrum p≤20000 → 6 distinct n, no
growth signal). Norm-form q≡1 mod 3 applies to 4^p+3, false for 2^p+3.
Base-2 chain has no abc input. Coherent-pool cap at k=−3: size 1; nested
tower depth cap 1 — no seed-iteration mechanism at −3 currently.

## Fixpoint

HT-AD is now the named averaged input with complete Lean chains; k=−3 has
six certified finite seeds in Lean and no others in the searched box.
Remaining inputs unchanged in kind: abc/ω₂, Σ1/p, HT-AD. No G1–G4 claimed.
