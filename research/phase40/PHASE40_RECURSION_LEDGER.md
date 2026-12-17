# Phase 40 — Self-Recursion Ledger

Labels: [PROVED-LEAN | OPEN].

## Step R1 — Sector formalization

[PROVED-LEAN defs] sectorTwoFour (2·d_p=p−1), sectorLeFour, sectorSumFour,
SectorDensityHypFour. Subset/card lemmas proved.

## Step R2 — Chain to divergence

[PROVED-LEAN] SectorDensity ⟹ DensityHypFour (same c,X₀) ⟹
Σ_{P_k}1/p→∞ (Phase 39) ⟹ divMain→∞ ⟹ (with DivEquid) divisor hits.

## Step R3 — Unconditionality audit (S1)

[GRH NEEDED at one step] δ̂_{k,2} model matches empirical ≤0.3%.
Finite part (ℓ≤y₀) + large-ℓ part (ℓ>√X logX) unconditional; gap =
intermediate ℓ where BT ≪π(X)/ℓ insufficient, need averaged
≪π(X)/ℓ² Chebotarev for K_ℓ to ℓ≍√X (LO effective only ℓ≤(logX)^c).
Corrections: residues not non-residues; DOUBLE Möbius sum required.

## Step R4 — Sector census (S2); red team (S3, pending)

S2 census [COMPUTED exact to 10⁷]: sector/π at 10⁷: k36 0.3405,
k18 0.1474, k10 0.1873, k6 0.1985, k−30 0.1832 (sector/adm 0.75–0.89);
stable |Δ|≤0.0011 last decade; Σ_sector slopes match ratios ≤0.0025.
All 372,986 sector memberships re-verified (0 failures). Correction:
pow(4,(p−1)/2,p)=p−1 never holds ((4|p)=1) — odd j structurally 0 for
base 4 since d_p∣(p−1)/2; correct full-order check used. SUPPORTED.

## Fixpoint

j=2 sector isolated with complete chain; its density remains open
pending the error-budget verdict. No G1–G4 claimed.
