# Phase 157 — Self-Recursion Ledger (Mertens Contour)

Labels: [PROVED-LEAN | OPEN | REFUTED].

## Step R1 — Contour components

[PROVED-LEAN] Perron integrand rectangle bounds; ZFR rectangle
form at δ(T)≍T^{−5/4}polylog^{−1}.

## Step R2 — Conditional assembly

[PROVED-LEAN] |M(N)|≤contourErr under ZetaInvBoundHyp157 +
PerronHyp157 (named, Mathlib-absent).

## Step R3 — Obstruction

[REFUTED] contourErr≳N(logN)^{1/5} ∀T at width exponent 5/4:
Perron truncation NlogN/T vs vertical NTN^{−δ(T)} cannot both
be o(N) since δ(T)~T^{−5/4} requires T≪logN and T≫logN.

## Fixpoint

Rate route blocked at β=5/4. Phase 158: width exponent β<1
(θ=1/8-type derivative) reopens the balance.
