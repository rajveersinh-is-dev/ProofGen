# Phase 39 — Self-Recursion Ledger

Labels: [PROVED-LEAN | OPEN].

## Step R1 — Density hypothesis formalization

[PROVED-LEAN def] DensityHypFour: ∃c>0 ∃X₀ ∀X≥X₀, c·π(X) ≤ #(admLe₄ X).
S1 correction: fixed-d sectors are FINITE (p∣Φ_d(4)) — density mass sits
at bounded INDEX j=(p−1)/d (j=2: 75–89%), not fixed d. Hypothesis form
cumulative (no AP uniformity needed for the derivation).

## Step R2 — π bounds from PNT

[PROVED-LEAN] primeCounting_bounds_eventually: X/(2logX) ≤ π(X) ≤ 2X/logX
eventually, from Nat.isEquivalent_primeCounting (ratio ∈ (1/2,3/2)).

## Step R3 — Geometric-block derivation

[PROVED-LEAN] DensityHyp ⟹ Σ_{P_k}1/p→∞: blocks X_j=Y·R^j, R>16/c;
π(X_j) ≤ (c/2)π(X_{j+1}) (ratio R + log X_{j+1} ≤ 2log X_j for X_j≥R);
block count ≥ (c/2)π(X_{j+1}); block sum ≥ c/(4(j+1)L); harmonic closes.
Corollaries: divMain→∞ and DivEquid hit-existence from Density alone.

## Step R4 — Audits

S1 theory [GRH-conditional plausible | unconditional OPEN]: Hooley
fixed-index inclusion–exclusion over Q(ζ_{jm},4^{1/jm},k^{1/jm}) +
GRH-Chebotarev; unconditional tail uncontrolled. Naive δ̂_k:
0.455/0.216/0.228/0.228/0.228 vs empirical 0.398/0.195/0.218/0.222/0.216;
safe witness c=1/10.
S2 data [COMPUTED]: ratios at 10⁶ stable (0.3983/0.1949/0.2183/0.2240/
0.2151), last-decade ±0.0027; SUPPORTED ≥0.15.
S3 red team [PASS]: independent scratch proof compiles (exit 0,
standard axioms); confirms R>16/c forced by coarse π bounds,
Y≥max(X₀,Xπ,3,R), right-closed blocks; exact Mathlib names verified.

## Fixpoint

Reciprocal divergence reduced to positive lower density with complete
Lean derivation; density itself GRH-strength open. No G1–G4 claimed.
