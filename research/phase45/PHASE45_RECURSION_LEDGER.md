# Phase 45 — Self-Recursion Ledger

Labels: [PROVED-LEAN | OPEN].

## Step R1 — Fiber machinery

[PROVED-LEAN] splitCompletely (e=f=1 membership form), sum_ef
(Σ_{𝔭|p} e·f = finrank via primesOver Fintype from QuasiFinite),
card_fiber_le (≤n), card_fiber_eq_of_split (=n via Σef with e=f=1),
mem_of_fiber (LiesOver bridge), ramified⊆discr divisors (finite D).

## Step R2 — Per-fiber Ψ bounds

[PROVED-LEAN] psiFiber_le (≤n·log x); psiFiber_eq_of_split
(Ψ_p = n·log p + R_p); splitError bounds (0≤R_p≤n·log x, R_p=0 for
p>√x); psiFiber_eq_zero_of_nonsplit (Galois f-uniformity ⟹ f≥2 ⟹
fiber empty for p>√x, unramified case via ∉D contrapositive).

## Step R3 — Decomposition + limits

[PROVED-LEAN] psiK_decomp_bound: |ψ_K − n·θ_split| ≤ (2n√x+n|D|)·log x
(trichotomy split/ramified/else via sum_filter twice+filter_filter).
thetaSplit_div_tendsto_of_PIT (squeeze logx/√x→0).
tendsto_split_density: π_split/π→1/n (Chebyshev subset little-o
+ π·logX/X→1 + Tendsto.div).

## Step R4 — Audits

S1: decomposition correct as stated; Galois essential exactly at
f-uniformity; E(x)≥0 so |E|=E; instance chain verified by compilation.
S2: E/(√x log x)≤0.42 decreasing (cyclotomic n≤12, x≤10⁶); densities
within 0.5%.

## Fixpoint

Isolation complete conditional on PIT: the ONLY remaining analytic
input for split densities is PIT(K_{m,n}) itself (ζ_K continuation).
No G1–G4 claimed.
